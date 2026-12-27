# Width-one layers and identifiability in ReLU networks

**Conjecture 1(1) is true and Conjecture 1(2) is false.** In a fully connected ReLU network with three consecutive one-neuron hidden layers, every realizable function has at least continuum many distinct parameter classes. This settles both statements in Grillo and Montúfar, [*Most ReLU Networks Admit Identifiable Parameters*](https://arxiv.org/pdf/2605.03601v2#page=26), §4.5, p. 26.

[Read the four-page proof](note/WidthOne.pdf) · [Lean source](WidthOne.lean) · [Audit](AUDIT.md) · [Literature review](audit/LITERATURE.md) · [Verification log](audit/Verification.txt)

**Why the quantifier matters.** A single redundant network would leave open the possibility of some other parameter with a finite fiber. The proof starts with an arbitrary parameter. It expresses the three scalar ReLUs using two and an affine map. The remaining ReLU can add any positive shift, which the next affine map absorbs. A ratio of biases and a weight distinguishes the resulting orbits even when the network is constant.

**Audit outcome.** The original proof passed a clean Lean 4.19.0 build, kernel replay and an external Rust type checker. A [second derivation](ScalarAudit.lean) uses minimum and maximum identities and varies the output bias. [AuditBridge.lean](AuditBridge.lean) proves both clauses again in the original network model. The [literature review](audit/LITERATURE.md) explains why priority remains unverified and how the main example follows from known scalar-chain shapes.

## Results

A quotient fiber consists of all parameter choices computing the same function on every input, with hidden-neuron permutations and positive rescalings identified. The following claims concern fully connected networks with real weights and biases, ReLU hidden layers and an affine output.

| Architecture or condition | Conclusion | Lean declaration in namespace `WidthOne` |
|---|---|---|
| Three consecutive width-one hidden layers anywhere | Every nonempty quotient fiber contains an injective copy of the real line. | `real_family_in_fiber` |
| (1, 1, 1, 1, 1) | No parameter is identifiable. This proves part 1. | `conjecture_one_part_one` |
| (1, 1, 1, 1, 1) | No parameter is finitely identifiable. This refutes part 2. | `neg_conjecture_one_part_two` |
| Two consecutive width-one hidden layers anywhere | No parameter is identifiable. | `pair_no_identifiable` |
| (1, 1, 1, 1) | The clipped ramp $x\mapsto\max(3-\max(x,0),0)$ has exactly two classes. | `Ramp.exactly_two` |

The first and last numbers in an architecture tuple give the input and output dimensions. For instance, the witness is `Net 1 [1, 1, 1] 1`. The middle list records only hidden widths. No genericity or nonzero-weight assumption is made.

## Run the checks

Use Lean 4.19.0 with Lake and Git. The included toolchain file selects the version when [elan](https://github.com/leanprover/elan) is installed. Mathlib and its dependencies are pinned in the manifest. The ordinary first run needs network access and enough space for Mathlib. Run these commands from the repository root.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake --wfail build
lake env lean Statements.lean
lake env lean --run Replay.lean
```

The first command downloads precompiled imports. The build reports the axioms for the six original results and six audit results. The third command prints the definitions and theorem statements. The last loads the compiled module as data, imports its external dependencies into a fresh environment, rejects new logical axioms and direct uses of unfinished proofs, then calls `Lean.Environment.replay` on all safe project declarations. Compiler-generated unsafe helpers are excluded as in Lean's replay implementation. This is a second pass of the same kernel, with external libraries as imports.

For the additional Rust checks and a negative control, follow [the reproduction instructions](AUDIT.md#run-locally).

For an existing Mathlib v4.19.0 project, [WidthOne.lean](WidthOne.lean) alone contains the full mathematical development. With that file in the project root, run `lake env lean WidthOne.lean`. The supporting scripts are optional.

## How to audit the formalization

- `Layer.aff`, `Layer.act`, `Net` and `realize` implement the model from [§2 of the paper](https://arxiv.org/pdf/2605.03601v2#page=5). Layers use arbitrary real arrays of the prescribed shapes. A network ends in exactly one affine layer.
- `Change` consists of a permutation and positive scales. `Layer.Rel` multiplies each transformed weight by its input scale, giving the old reindexed weight times the output scale. This is row scaling with inverse column compensation. The bias is reindexed and scaled by the output scale.
- `Related` uses one change per hidden layer shared by the adjacent affine maps. The input and output changes are the identity in `symmetry`. A simultaneous change decomposes into the individual permitted permutations and rescalings, and any individual change is obtained by taking all the others to be identities. `related_realize` proves that these changes preserve realizations.
- `Orbit` is a Lean quotient by the equivalence closure of those changes. `qRealize` descends to it, and `fiber` is a set of quotient elements. `Identifiable` is uniqueness of the orbit. `FinitelyIdentifiable` is finiteness of the entire quotient fiber.
- `compress` is an identity of real functions. `prescribe_ratio` changes the parameters while fixing the architecture and function. It prescribes any nonnegative value of $b_3/(w_3 b_2)$ within the block. The denominator is positive on the constructed family. `ratio_eq_of_orbit_eq` proves the invariant, with Lean's total division applying to arbitrary intermediates. Exponentiating a real parameter provides an injection into the fiber.
- `signal_orbit` and `move_signal` prove the stronger uniqueness obstruction for a pair. `Ramp.positive_form` uses six exact evaluations to constrain a putative realization of the ramp. `Ramp.pack_cases` treats the reversed orientation too. `Ramp.exactly_two` proves equality of the whole fiber with a two-element set and proves the elements distinct.

## Prior work and scope

[Grigsby, Lindsey, Meyerhoff and Wu, §9.1](https://arxiv.org/pdf/2209.04036v2#page=46) classified the functions of all-one ReLU chains. Their shape result gives a short way to obtain the reduction used here. The extra steps construct a family for every parameter and distinguish its members modulo the allowed symmetries. The audit found no earlier explicit solution of the two clauses, but the prior classification limits the novelty of the compression argument.

The [literature review](audit/LITERATURE.md) also checks two related papers with different hypotheses. [LinearReadout.lean](LinearReadout.lean) treats the bias-free output convention in Grigsby, Lindsey and Rolnick (2023). With four singleton hidden layers and the readout weight held fixed, every fiber still contains continuum many orbits. This gives a scalar-input exception to the unrestricted wording of their Theorem 4.1. The proof for the conjecture uses three singleton hidden layers with an affine readout.

The general classification for architectures with isolated singleton layers is outside these results.

## Files and provenance

The original note and Lean proof were generated by ChatGPT for Libor Burian (Burny). The follow-up audit was also performed by ChatGPT, with a separate derivation and external proof checker. No independent human peer review is claimed.

- [Original snapshot](https://github.com/BurnyCoder/math-proof-width-one-layers-and-identifiability-in-relu-anetworks/commit/5c5fd9fc1beeb3640f97e4adcc71c36e91f1e586) and [original verification record](Verification.txt)
- [Audit report](AUDIT.md), [new verification record](audit/Verification.txt) and [checks](audit/verify.sh)
- [Original supplied PDF with content credentials](audit/input/WidthOne.pdf), [compiled note](note/WidthOne.pdf) and [Typst source](note/paper.typ)

The tested builds used the pinned dependency revisions from release and source archives through local Lake package overrides. The repository manifest uses ordinary upstream Git URLs. The Git download step was not part of the local test.

To rebuild the note with its vector plot, install the Python packages `typst==0.15.2` and `reportlab==4.4.10` and run `python3 note/compile.py`. The typesetting uses Libertinus Serif, IBM Plex Sans and DejaVu Sans Mono. These dependencies are separate from Lean.
