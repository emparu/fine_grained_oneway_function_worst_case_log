# A worst-case inversion gap for Boolean circuits, checked in Lean 4

## Human note
As I understand, if this is correct, a theorem in the OpenAI proof of the lower bound for the matrix multiplication exponent implies the existence of a fine grained worst-case one way function, meaning that there exists f: {0,1}^(n+O(log n)) -> {0,1}^n such that f can be computed with O(n) boolean fan in 2 logic gates, but any circuit family that gives an element of the preimage of f(x) for every x requires a number of gates that grows as Ω(n (log n)^σ), for some fixed σ > 0, at all large sizes of this form (n = 2w·2^w for all large w). The function is simple: take a list of n = 2^w·2w bits, consisting of 2^w 2w-bit binary strings, 2 positions of the list (given as two w-bit addresses), and an additional 2w-bit string. Then replace the strings in both positions by the additional one. Any circuit for the reversal task gives a circuit that decides whether some string is repeated in a list, in order to find position candidates for the input. In a computer one typically solves this with a sorting algorithm (traditionally O(n log n)) or indexing positions in memory, which is O(n) in a RAM model with arbitrarily large strings. But in a boolean circuit model, this proves that at least Ω(n (log n)^σ) gates are required. This doesn't imply a fine grained worst-case one-way function for turing machine models, since the lower bound is proved only for circuits, and the gap is only logarithmic. It is also worst case only: nothing is proved about inverting a random fraction of the outputs, so it is not a one-way function in the cryptographic sense. The upstream proof is checked in Lean but has not been refereed by a human.

Moreover, there is an attempt to prove a fractional power gap for a different function. In that case, the claim is conditional: E_s can be computed in O(n) gates, but a family of circuits for reversal (finding an element of the preimage from an element of the image of f(x) for every x) at every n is impossible if the number of gates grows as O(n^(1+σ)) for some fixed σ, provided that Boolean circuits for n × n matrix multiplication over F_2 need n^(2+ε) gates. This would require extending the matrix multiplication result, which is about arithmetic circuits, to boolean circuits. That wasn't successful.

It seems like there was no gap in order of growth, at least for functions computable in O(n) gates in unrestricted boolean circuits, until now, the biggest being a constant factor.

Note 1: In our case the input has width n+O(log n) rather than n but that extra width doesn't lead to any easy trick that allows proving that a map computable with O(n) gates requires Ω(n (log n)^σ) gates for reversal.

Note 2: (according to Claude) The result does not follow easily from OpenAI's ω = 9/4 main result alone. A different proof of ω = 9/4 that somehow avoided Theorem 2.2 would plausibly not have given the logarithmic gap.

Note 3: The models used were Claude Opus 5.5 and Claude Fable 5.2

## Introduction

This repository proves, in Lean 4 and with no hypotheses, that an explicit map has a circuit with a
linear number of gates, while every circuit that inverts it on all of its outputs is larger by a factor
that grows like a power of log N. Circuits are straight-line programs over all binary gates, and size
is the number of gates.

The lower bound rests on Theorem 2.2 of OpenAI's preprint *The matrix multiplication exponent is nine
fourths* (November 24, 2026), whose Lean proof is compiled here from source, and on Rickard Robin's
Boolean corollary of it. Neither has been refereed by a human. The axioms used are Lean's three
standard ones: `propext`, `Classical.choice` and `Quot.sound`.

## The result in one paragraph

Take `m = 2^w` words of `2w` bits, so the output has `n = 2w·m` bits. The *planting map*
`plant (2w) m` takes a word `u`, a selector of `m` bits and a list of `m` words, and writes `u` into
every selected position (at least two). Its range is exactly the set of lists in which some word
repeats. It has a circuit with `6n + 3m + 4` gates. Every circuit that returns a preimage for every
output has more than `n·(w^σ − 200)/12` gates, for some fixed `σ > 0` and all large `w`. An inverter
gives a circuit that decides whether a list has a repeated word, and the upstream theorem says that
deciding this needs about `n·w^σ` gates. The same holds for a second map, the address form, which
plants one word at two addressed positions (constant 250 instead of 200).

What this does not give: hardness on a constant fraction of random inputs, a polynomial gap, or the
value of `σ`. Sorting inverts both maps with `O(n log n)` gates, so no polynomial gap is possible
for them.

A route to a polynomial gap that is **not proved** is described in
[`docs/polynomial-gap.md`](docs/polynomial-gap.md). It would follow from a lower bound of `n^(2+ε)`
gates for Boolean circuits that multiply `n × n` matrices over F_2. Such a bound is not known, and the
9/4 theorem, which is about formal arithmetic circuits, does not imply it.

## Building

Requires [elan](https://github.com/leanprover/elan); the toolchain `leanprover/lean4:v4.34.1` and
Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (the commit pinned by openai/math at
3344da5) are fetched automatically.

    lake exe cache get                      # optional: downloads compiled Mathlib
    lake build                              # builds everything; prints the axioms of the main theorems
    lake env lean test/EvalCheck.lean       # runs the forward circuits against the maps on small sizes
    python3 scripts/layout_check.py . <build log>   # checks the statements/proofs split

Without the Mathlib cache the first build compiles about 3,400 modules and took 84 minutes on two
cores; with it, the 310 upstream modules still compile from source. Replaying the upstream modules
through `leanchecker` peaks at about 5.6 GB of memory per batch of five. The workflow in
`.github/workflows/build.yml` runs the build, the axiom check, the layout check and the evaluation
test on every push; it was written for this repository and has not yet been run on GitHub.

## The statement in Lean

`Statements/Tier5.lean`. It defines two propositions, `FGOWF.Statements.Tier5Selector` and
`FGOWF.Statements.Tier5Address`, and nothing else. The first one reads:

```lean
def Tier5Selector : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop,
    (∃ F : MCircuit, F.Computes (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w))
        ∧ F.size = 6 * (2 * w * 2 ^ w) + 3 * 2 ^ w + 4)
    ∧ (∃ G : MCircuit,
        G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w)))
    ∧ ∀ G : MCircuit,
        G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w)) →
        ((2 * w * 2 ^ w : ℕ) : ℝ) * ((w : ℝ) ^ σ - 200) < 12 * (G.size : ℝ)
```

In words: there is `σ > 0` such that for all large `w`, with `m = 2^w`, `n = 2w·m` and
`N = 2w + m + n`, (1) the planting map `{0,1}^N → {0,1}^n` has a circuit with `6n + 3m + 4` gates,
(2) it has an inverter, and (3) every circuit over all binary gates that inverts it on every point of
its range has more than `n·(w^σ − 200)/12` gates. So inversion costs a factor
`(w^σ − 200)/102 = Ω((log N)^σ)` more than computing. `σ` and the threshold on `w` come from the
upstream proof and are not explicit.

`Tier5Address` is the same for the address form `plantAddr w`, with `N = 4w + n`, forward size
`8n + 7m + 2w + 4` and the constant 250.

Both are proved in `Proofs/Tier5.lean` (`FGOWF.Proofs.tier5_selector`, `FGOWF.Proofs.tier5_address`)
with no hypotheses; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

To trust the statement, read `Statements/Circuits.lean` (the model, 71 lines), `Statements/Maps.lean`
(the maps, 76 lines) and `Statements/Tier5.lean` (70 lines). They import nothing but each other and
Mathlib's real powers.

## Layout: statements and proofs are in different folders

| Folder | Content |
|---|---|
| `Statements/` | Definitions and theorem statements. No proofs: no `theorem`, no `sorry`. |
| `Proofs/` | Everything this work proves. `Proofs/X.lean` proves the propositions of `Statements/X.lean`. |
| `OAI/`, `ListDistinct.lean` | The upstream proofs, unchanged. |

Each statement is a proposition, `def X : Prop := …`, and its proof is a theorem whose type is that
proposition, `theorem x : Statements.X := …`. So the Lean kernel itself checks that what is proved is
what is stated. The upstream repository separates statements from proofs with comparator challenge
files, which repeat the definitions and end in `sorry`; here the definitions are shared instead, and no
`sorry` occurs anywhere.

| Statement file | What it holds | Proved in |
|---|---|---|
| `Statements/Circuits.lean` | the model: `Gate`, `run`, `WF`, `output`, `MCircuit`, `Computes`, `Inverts` | definitions only |
| `Statements/Maps.lean` | the maps: `plant` (selector form), `plantAddr` (address form), `chain` | definitions only |
| `Statements/Tier5.lean` | **`Tier5Selector`, `Tier5Address`** | `Proofs/Tier5.lean` |
| `Statements/Planting.lean` | ranges of the two maps, the inverter-to-decider reduction, the conditional gaps, existence of inverters; the hypothesis `DistinctnessNeeds` | `Proofs/Planting.lean` |
| `Statements/Hardwiring.lean` | `Hardwiring`: an inverter for a program-echoing map gives an inverter for each program | `Proofs/Hardwiring.lean` |
| `Statements/ConstantFactor.lean` | `ConstantFactorGap`: `2k + 1` gates forward, at least `3k − 2` to invert, with no input from the preprints | `Proofs/ConstantFactor.lean` |
| `Statements/Linear.lean` | linear circuits and feedback systems (copied definitions); `FeedbackInverseClosed`, `AcyclicInverseHasFeedback` | `Proofs/Linear.lean` |

Five of these files (`Circuits`, `Maps`, `Planting`, `Hardwiring`, `ConstantFactor`) use core Lean
only, as do `Proofs/FGOWF/`, `Proofs/Planting.lean`, `Proofs/Hardwiring.lean` and
`Proofs/ConstantFactor.lean`. `Tier5` and `Linear` need Mathlib.

## Where each part comes from

| Path | Origin | Content |
|---|---|---|
| `OAI/` (310 modules) | github.com/openai/math, commit 3344da5, `lean/OAI/...`, unchanged | the import closure of `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList` (Theorem 2.2 of "The matrix multiplication exponent is nine fourths") |
| `ListDistinct.lean` | github.com/rille111/matmul-9-4-listdistinct, commit 0556ffa, unchanged | `ListDistinctExposition.circuit_lower`, the Boolean-circuit corollary |
| `Statements/Circuits.lean` | `Gate`, `run`, `WF`, `output` copied verbatim from Robin's file; the rest is this work | the model |
| `Statements/Linear.lean` | the definitions are verbatim copies from openai/math `lean/ComparatorChallenges/ExactFourier.lean`; the two propositions are this work | the linear model of the Fourier paper |
| the other files in `Statements/` | this work | maps and statements |
| `Proofs/FGOWF/` | this work; `Bridge.lean` contains twelve definitions copied verbatim from the two repositories | the core-Lean development: the maps' ranges, the reduction, the explicit circuits, existence of inverters, hardwiring, the constant-factor gap |
| `Proofs/FGOWFUp.lean` | this work | `upstream_bitstring`, `fine_grained_gap_unconditional` |
| `Proofs/FGOWFUp/AddressGap.lean` | this work | `fine_grained_gap_addr_unconditional` |
| `Proofs/FGOWFUp/LinearInverse.lean` | this work | `inverse_feedbackAtMost`, `inverse_of_acyclic` |
| `Proofs/Tier5.lean`, `Proofs/Planting.lean`, `Proofs/Hardwiring.lean`, `Proofs/ConstantFactor.lean`, `Proofs/Linear.lean` | this work | the theorems whose types are the stated propositions |
| `LICENSE-openai-math`, `LICENSE-matmul-9-4-listdistinct` | upstream | Apache 2.0 licenses of the copied code |

### What is upstream and what is new

The lower bound itself is upstream. Theorem 2.2 of the OpenAI paper says that every tensor network
for list distinctness has volume more than `w^σ` per input bit; its Lean proof ends in `manyList`.
Robin's `circuit_lower` derives from it that every straight-line program with `s` gates over the full
binary basis that decides whether `2^w` words of `2w` bits are pairwise distinct satisfies
`n·(w^σ − 3) < 3·(2n + 4s + 1)`. Neither says anything about inverting a function.

New here, with the mathematics each part uses:

| Part | Where | What it uses |
|---|---|---|
| The planting maps and their ranges: a list is an output exactly when it has a repeated word | `Statements/Maps.lean`, `Proofs/FGOWF/Plant.lean`, `Address.lean` | induction on lists; two selected positions carry the same word; an explicit preimage from two equal positions; binary addresses |
| Inverter ⇒ decider: run the inverter, run the map on its answer, compare with the input | `Proofs/FGOWF/Basic.lean`, `Programs.lean`, `Reduction.lean`, `Main.lean` | composition of straight-line programs; the frame property (a program only pushes new values); exact gate counts |
| Explicit linear-size circuits for both maps | `Proofs/FGOWF/Scan.lean`, `ForwardLemmas.lean`, `Forward.lean`, `Final.lean`, `AddressForward.lean` | a two-bit automaton, three gates per selector bit, that detects two selected positions; one multiplexer per output bit, written `((L ≠ U) ∧ B) ≠ L`; an address decoder that compares with constants |
| Inverters exist | `Proofs/FGOWF/Universal.lean`, `AddressFinal.lean` | Shannon expansion (every Boolean function has a circuit); a classical choice of preimage |
| The link to the upstream theorem and the final inequality | `Proofs/FGOWFUp.lean`, `Proofs/FGOWFUp/AddressGap.lean` | translation between the two encodings of programs and of inputs, by proved lemmas; linear arithmetic over the reals |
| Hardwiring a program | `Proofs/FGOWF/Complete.lean` | constants as gates; composition of circuits |
| Constant-factor gap for the chain map | `Proofs/FGOWF/Feeble.lean` | a dependency count: a gate with `g` gates before it depends on at most `g + 2` inputs; sensitivity of the inverse, shown by explicit bit flips; pigeonhole on output positions |
| Inverses in the linear feedback model | `Proofs/FGOWFUp/LinearInverse.lean` | linear algebra over a field: a block system for the inverse, regularity as a nonzero determinant, uniqueness of solutions (Mathlib's matrix inverse) |

All of it is elementary. The depth of the result is in the upstream theorem.

## What to read to trust the proof

* The statement: see above.
* The connection to upstream: `upstream_bitstring` in `Proofs/FGOWFUp.lean` restates Robin's
  `circuit_lower` for the programs of `Statements/Circuits.lean` acting on bit strings. It is proved by
  lemmas (`run_toR`, `WF_toR`, `output_toR`, `chunks_inputBits`); no identification of definitions is
  assumed.
* The upstream proof was compiled and replayed, not read as mathematics.

## What was run here

* `lake build ListDistinct` from an empty `.lake/build`: 3,338 modules (2,770 Mathlib, 310 OAI,
  257 from Mathlib's dependencies, Robin's file), 84 minutes wall clock on two cores
  (`logs/build-upstream.log`). Robin's file prints that `manyList` and `circuit_lower` depend only
  on `propext`, `Classical.choice`, `Quot.sound`.
* After the split into `Statements/` and `Proofs/`: `lake build` (`logs/build-layout.log`, 3,386 jobs,
  exit 0). The 7 statement modules and 24 proof modules were compiled; the upstream modules were not
  recompiled (`lake build ListDistinct --no-build` reported them up to date before the build). The log
  ends with `'FGOWF.Proofs.tier5_selector' depends on axioms: [propext, Classical.choice, Quot.sound]`
  and the same for `tier5_address`.
* `scripts/check_batches.sh` ran `lake env leanchecker`, which replays every declaration of the given
  modules through Lean's kernel, on the 31 modules of this work (`scripts/check_modules_layout.txt`,
  `logs/leanchecker-layout.log`): all passed.
* The same script on the 311 upstream modules again (`scripts/check_modules_upstream.txt`, batches of 5,
  `logs/leanchecker-upstream.log`): 62 of the 63 batches passed. One batch of five was killed for lack
  of memory; it peaks at about 5.6 GB, at the limit of this sandbox. Its five modules were replayed one
  at a time and passed (`scripts/check_modules_upstream_retry.txt`,
  `logs/leanchecker-upstream-retry.log`). So all 342 modules, 311 upstream and 31 of this work, have
  been replayed through the kernel in the present layout.
* `scripts/layout_check.py`: the 7 statement files hold definitions only and import nothing but each
  other and Mathlib; each of the 13 stated propositions names its proof, and the build log reports that
  proof with the standard axioms only.
* `scripts/linear_fidelity.py`: the definitions of `Statements/Linear.lean` occur verbatim in the
  upstream comparator file (35 of 35 paragraphs).
* All 310 files under `OAI/` are byte-identical to `lean/OAI/...` in openai/math at 3344da5,
  `ListDistinct.lean` is byte-identical to rille111/matmul-9-4-listdistinct at 0556ffa, and every
  package in `lake-manifest.json` is pinned to the revision openai/math's manifest pins.
* `logs/before-split/` holds the logs of the earlier builds and kernel replays, made under the old
  module names.

Mathlib's own declarations were not replayed through the kernel a second time.

## What is not formalized

* Anything about inverters that succeed only on a fraction of outputs, or that use random bits. The
  selector form is inverted on almost every random output by comparing a few words. The address form is
  not: on uniformly random inputs its output is a random list with one planted repeated word. Nothing is
  proved about random outputs for either map.
* The upper bound for inversion by sorting, and the asymptotic reading in terms of the input length.
* Valiant's universal circuit, and every attack and barrier described in the report.

## The statement about linear maps

`AcyclicInverseHasFeedback` (`Statements/Linear.lean`): if an invertible `h × h` matrix over a field
has an acyclic linear circuit with at most `S` binary gates, its inverse is realized by a regular
feedback system with at most `S + 2h` states, in the definitions of the Fourier paper's comparator
file. The feedback lower bound of that paper therefore cannot separate a linear map from its inverse by
more than `2h`.

## Tests and numerical checks

| Path | What it does |
|---|---|
| `test/EvalCheck.lean` | Evaluates both forward circuits against the maps: exhaustively for small sizes, and on pseudo-random inputs and every address pair for `w = 2, 3`. Every line prints `true`. |
| `checks/plant_check.py` | Exhaustive check of the ranges of both maps for small `w`. |
| `checks/addr_check.py` | The address form: exhaustive range check for `w = 1, 2`, and a Monte Carlo test of the few-words attack on random outputs, which inverts the selector form and fails on the address form (`addr_check.out`). |
| `checks/avg_case.py` | Monte Carlo checks of two statements about random inputs. |
| `checks/fidelity.py` | Textual identity of the copied definitions with the upstream files. Takes the paths of the two upstream checkouts and of this repository. |
| `checks/import_cone.py` | Static scan of the import closure of the upstream theorem in a checkout of openai/math. |

None of the Python checks is part of the proof.

## License

This repository is a combination of work under two licenses.

| Path | License |
|---|---|
| `OAI/` (310 files) | Apache License 2.0, from github.com/openai/math (`LICENSE-openai-math`) |
| `ListDistinct.lean` | Apache License 2.0, from github.com/rille111/matmul-9-4-listdistinct (`LICENSE-matmul-9-4-listdistinct`) |
| The definitions marked as copied in `Statements/Circuits.lean`, `Statements/Linear.lean` and `Proofs/FGOWF/Bridge.lean` | Apache License 2.0, from the same two repositories; each file names what it copied and from where |
| Everything else: the rest of `Statements/`, `Proofs/`, `test/`, `checks/`, `scripts/`, `docs/` and this README | GNU General Public License, version 3 or (at your option) any later version (`LICENSE`); SPDX: `GPL-3.0-or-later` |

The Apache-licensed files are included unchanged and keep their license. Apache License 2.0 is
compatible with GPLv3, so the repository as a whole may be distributed under the terms of the
GPLv3 or later. Mathlib is a dependency fetched at build time, under the Apache License 2.0, and is
not part of this repository.

    Copyright (C) 2026 the authors of this repository

    This program is free software: you can redistribute it and/or modify it under the terms of the
    GNU General Public License as published by the Free Software Foundation, either version 3 of the
    License, or (at your option) any later version.

    This program is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without
    even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
    General Public License for more details.
