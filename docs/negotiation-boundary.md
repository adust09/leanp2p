---
title: Negotiation Termination Boundary
last_updated: 2026-12-15
tags:
  - formal-verification
  - multistream-select
  - ownership
---
# Negotiation Termination Boundary

`Libp2p.Negotiate.Boundary` proves that application termination prevents
later selection and handler installation for one originating stream/session.
It calls the existing multistream `step` and preserves its `Action` values.
The current IO host does not use this adapter. Its refinement obligations
are listed below; this change does not establish host or QUIC correctness.

## Sources and license inspection

Credit belongs to **NyxFoundation/libp2p-fv and its contributors** for the
N-05.01/N-05.02 safety questions and the distinction between wire reset and
application termination. These are the immutable snapshots used here:

| Source | Pinned commit | Contribution |
| --- | --- | --- |
| [PR #5][pr5], [negotiation notes][notes5] | `15e2b383eceb3bf7b256026c599e14dc8bf513fa` | Conditional selection and handoff goals; separate agreement and installation. This is the #5 revision audited by #7. |
| [PR #7][pr7], [boundary audit][audit7] | `fbb495651a45ed192ad63a8798152afefaebb88f` | Application termination interpretation, local ownership/atomicity obligations, and limits of finite evidence. |
| leanp2p integration base | `f7ea7f1969a086f0ff0e77dc05e269d08cc42043` | Existing `State`, `Event`, `Action`, `step`, codec, and start functions. |

Before implementation, both complete Git trees were inspected for license,
COPYING, and NOTICE files. Neither tree contains such a file. The inspected
README and package metadata provide no repository license grant. Therefore
this PR copies no upstream model, script, evidence file, or prose. It adds an
independent implementation using leanp2p definitions and credits the ideas by
reference. No Nyx package or verifier becomes a dependency.

The target's root `LICENSE`, `NOTICE`, and `CLA` were also inspected.
The new code follows the target's LGPL version 3 terms. Reusing upstream
source text would require a separate license/permission decision.

## Exact event meaning

`Context` owns one immutable `Origin`, a pair of natural numbers naming a
session incarnation and stream allocation. Peer identity and authentication
are external to this key. `start` initializes agreement and installation as
absent; the supplied core state normally comes from the existing start functions.

| Input or observation | Adapter behavior |
| --- | --- |
| `receive origin event` | Calls the real `Negotiate.step` while live and unagreed. It emits the returned actions with their origin. |
| Core `Action.select p leftover` | Records local agreement with that exact protocol and leftover. The initiator accepts the expected echo; the responder selects an offered supported ID and emits an echo. Remote receipt is outside this observation. |
| `terminate` | Commits an application-visible end. EOF, a signalled reset, an effective timeout, or owner closure must map here when they end negotiation. |
| Core error | Commits the terminal flag and reports the actual core error. |
| `wireReset` | Records a transport observation without changing application state. A discard-and-notify policy also supplies `terminate`. |
| `handoff current` | Emits one installation only with agreement, a live context, a matching authoritative origin, and no prior installation. |

RFC 9000 §3.2 permits delivery of fully received buffered data while suppressing
reset notification. Thus transport reset receipt does not establish this
adapter's termination premise. The buffered-data test supplies bytes already
held by the core, then observes reset, then reads them. It does not implement
QUIC reassembly, FIN validation, or a wire-level reset policy. See [RFC 9000][quic].

`na` remains the real core's refusal/retry path. An initiator with a remaining
proposal sends it; an exhausted list fails. A responder can refuse and continue.
An incomplete frame waits until more bytes or application termination.
The adapter does not introduce a new interpretation of these parser outcomes.

## Proof and evidence map

All theorem names below live in `Libp2p.Negotiate.Boundary`.

| Obligation | Kernel-checked result | Scope and limit |
| --- | --- | --- |
| N-05.01, no late selection after application termination | `terminalRun`, `terminationBarsLateEffects`, `endedWithoutAgreementStays` | Every finite suffix of arbitrary length emits no effects. The context and agreement remain fixed. Later termination preserves historical success. |
| N-05.02, no installation after termination | The same absorbing-state results | Applies whether agreement preceded termination or was absent. |
| N-05.02, originating stream/session | `originPreserved`, `foreignInputIgnored`, `staleHandoffIgnored`, `installationAuthorized` | Every installation requires live state and matching session/stream authority in the pre-effect state. Authentic, current keys are a caller obligation. |
| Real multistream selection | `coreStepCorrespondence`, `selectionUsesCore`, `selectionOfMem` | Each emitted selection is a selection action of the existing byte-level `step`; agreement is extracted from its action list. |
| Agreement before handoff | `agreementStep`, `agreementRun`, `installationHasPriorSelection` | From `start`, any installation has an earlier core selection with the same origin, protocol, and leftover. Arbitrarily fabricated agreed contexts are excluded by that premise. |
| Core failure | `coreErrorTerminates` | A failing live, unagreed core step commits the absorbing state. |
| Reset distinction | `wireResetIsObservation` plus buffered-data scenarios | Models the application boundary only. Transport policy correspondence remains external. |

The theorems quantify over arbitrary core states, protocol IDs, byte lists,
natural-number origin keys, and finite event lists. There is no exploration
bound or cutoff argument. This is a safety proof of the adapter transition
system for one origin. It does not prove liveness, authenticated sessions,
multi-stream scheduling, or eventual handler teardown.

`Tests/NegotiateBoundary.lean` executes finite deterministic scenarios against
the actual codec and core. It covers both roles, retry/exhaustion, mismatch,
malformed/incomplete frames, leftovers, duplicate callbacks, two session
incarnations, two stream IDs, and termination before/after agreement.
The reset scenarios distinguish retained buffered bytes from local termination.
These tests are regression evidence, with no claim of exhaustive input coverage
or a measured line/branch coverage percentage.

The upstream evidence is a separate evidence class, inspected but not rerun:

| Archived source | Reported finite evidence | Limit |
| --- | --- | --- |
| [#5 report][evidence5] | Four completed graphs with 18 / 130 / 1,062 / 4,437 states; 18 scenarios. | Finite abstract negotiation models; no parser or implementation proof. |
| [#7 report][evidence7] | Five completed graphs with 540 / 90 / 108 / 108 / 128 states; four expected probes; 20 scenarios. | Restricted models and a manual specification audit. Expected probes are not production vulnerabilities. |

No theorem here imports those results as an axiom. No model-to-Lean simulation
is claimed. This PR includes no exploit reproduction or Ethereum obligations.

## IO ownership and atomicity obligations

The host currently calls `negotiateStream` in
`packages/libp2p/host/Libp2p/Host/StreamSelect.lean` and invokes handlers in
`Host.serveStream` in `packages/libp2p/host/Libp2p/Host/Swarm.lean`.
These functions reuse `drive` and the multistream core, but do not maintain
`Boundary.Context` or call `Boundary.transition`. Their behavior is not
discharged by this proof. Code inspection alone establishes neither a concrete
race nor a full refinement to the adapter.

A host integration must establish all of these contracts:

1. **Single authoritative state.** Each stream has one current context. Every
   transition consumes its latest state. Old immutable snapshots cannot be
   replayed to publish effects after termination.
2. **Fresh ownership.** A callback captures its originating session and stream.
   Keys are not recycled while stale work exists. `handoff current` receives
   authority read from the current owner, not the callback's captured key.
   Equality of peer IDs alone supplies no stream/session authority.
3. **Atomic publication.** Validation, state update, and publication/installation
   have one linearization point with termination. Returning an effect list and
   later executing it outside that ordering does not satisfy the proof's contract.
   Queued effects must be included in that ordering or revalidated at execution.
4. **Faithful termination.** An end becomes `terminate` when it takes effect at
   the application boundary. A timeout request, raw RESET_STREAM receipt, or
   protocol refusal alone is insufficient. Owner closure reaches every owned
   stream's boundary before a later handler can be installed.
5. **Stream-bound IO.** Every byte, write, selection, and leftover belongs to the
   originating stream. Responder writes must succeed before the shell publishes
   success. The effect consumer cannot route an old result to a successor stream.

No extra Lean axiom encodes these contracts. They are external assumptions
needed to apply the adapter theorem to concurrent IO. The theorem statements
themselves refer only to the explicit pure transition system.

## Run verification

Use the root README's native build prerequisites, including `just`, OpenSSL
development headers, and working `pkg-config`. The toolchain is pinned in
`lean-toolchain`. From a clean checkout:

```sh
lake env true
scripts/hazmat-vendor.sh
lake --wfail build Tests.NegotiateBoundary
lake env lean --run scripts/verify-negotiation-boundary.lean
lake build
lake test
lake test -- +RTS -N1 -RTS
scripts/lint-imports.sh
```

The dedicated verifier audits every public boundary theorem's transitive axioms,
then runs the scenarios with a failure-sensitive exit code. Its allowlist is
Lean's `propext`, `Quot.sound`, and `Classical.choice`. Any other axiom, including
`sorryAx` or compiler-backed proof shortcuts, fails the audit. The Lean kernel,
the pinned toolchain, and the audit tool remain trusted. Compiled scenario
execution is finite evidence, separate from the kernel-checked theorems.

The existing CI build job runs the dedicated verifier before the full suites.
The new proof and scenarios perform no network IO. Preparation downloads only
the repository's existing pinned dependencies. No Quint, Java, or TLC install
is needed for this integration.

[pr5]: https://github.com/NyxFoundation/libp2p-fv/pull/5
[pr7]: https://github.com/NyxFoundation/libp2p-fv/pull/7
[notes5]: https://github.com/NyxFoundation/libp2p-fv/blob/15e2b383eceb3bf7b256026c599e14dc8bf513fa/docs/negotiation-safety.md
[audit7]: https://github.com/NyxFoundation/libp2p-fv/blob/fbb495651a45ed192ad63a8798152afefaebb88f/docs/specification-safety-audit.md
[evidence5]: https://github.com/NyxFoundation/libp2p-fv/blob/15e2b383eceb3bf7b256026c599e14dc8bf513fa/evidence/negotiation-safety/summary.json
[evidence7]: https://github.com/NyxFoundation/libp2p-fv/blob/fbb495651a45ed192ad63a8798152afefaebb88f/evidence/specification-safety/summary.json
[quic]: https://www.rfc-editor.org/rfc/rfc9000#section-3.2
