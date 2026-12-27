# Audit of the width-one ReLU proof

**27 December 2026 · Verdict** The proof is correct for the published arXiv formulation. Part 1 of Conjecture 1 is true and part 2 is false. No substantive error or missing genericity hypothesis was found in the [four-page note](note/WidthOne.pdf) or [original Lean development](WidthOne.lean). The scalar functions were classified in earlier work. The claim to priority for the explicit resolution remains unverified.

This is a fresh AI-assisted audit of an AI-generated proof. Its independent checks are a different mathematical derivation, a second Lean proof for the witness and a different proof checker written in Rust. It has not been reviewed by an independent human referee.

## 1. What the conjecture asks

The target is Grillo and Montúfar, *Most ReLU Networks Admit Identifiable Parameters*, [§2](https://arxiv.org/pdf/2605.03601v2#page=5) and [Conjecture 1, §4.5, p. 26](https://arxiv.org/pdf/2605.03601v2#page=26). Both clauses also appear in [v1, p. 19](https://arxiv.org/pdf/2605.03601v1#page=19). Part 2 begins “For every architecture, there exists a parameter that is finitely identifiable”.

Write $F_A(p)$ for all parameter classes in architecture $A$ computing the same function as $p$ on the entire input space. The allowed operations are hidden-unit permutations and strictly positive rescalings with inverse outgoing compensation.

| Clause | Logical requirement | Result |
|---|---|---|
| 1 | Find one architecture containing a non-output width of one for which no parameter has a singleton quotient fiber. | **Proved.** Take $(1,1,1,1,1)$. |
| 2 | For each architecture find some parameter with a finite quotient fiber. | **Refuted.** In that same architecture every parameter has an injection $\mathbb R\to F_A(p)$. |

The two endpoints give the input and output dimensions. The three intervening entries are hidden widths. The vector space of parameters is nonempty, with all eight scalar weights and biases free. The argument includes every constant and degenerate realization. One function with many representations would leave part 2 open. The universal quantifier over parameters is decisive.

The proof also works for a run of three singleton hidden layers anywhere in a larger network. Thus even a requirement of higher input or output dimension would leave witnesses, for example $(2,1,1,1,2)$. The broader classification of architectures with isolated singleton layers remains open here.

## 2. Checking the mathematical proof

### Compression and compensation

Write $R(x)=\max(x,0)$ and let $x$ denote the scalar preactivation of the first unit in the block. The expression is $F(x)=R(cR(aR(x)+b)+d)$.

* For $b\le0$, the identity $R(aR(x)+b)=R(R(a)x+b)$ follows by splitting on the signs of $x$ and $a$. If $a\le0$, both sides vanish. Otherwise negative $x$ gives zero on both sides.
* For $c\le0$ and $d\ge0$, $R(cR(y)+d)=d-R(d-R(cy+d))$. For $y\le0$ the two values are $d$. For $y\ge0$ the inner $R(cy+d)$ lies between 0 and $d$.

The order of cases in the note is exhaustive. A nonpositive $d$ fuses the last two units. With $d>0$, a nonnegative $c$ leaves the last preactivation nonnegative. With $d>0>c$, a nonpositive $b$ fuses the first pair and a positive $b$ with $a\ge0$ makes the middle ReLU redundant. In the remaining case $a,c<0$ and $b,d>0$, the middle activation is at most $b$. Hence $cb+d\ge0$ suffices to remove the last ReLU. Otherwise reflection makes $cb+d<0$ the bias at which fusion applies. These weak inequalities include every zero boundary.

The result is $F=kH+e$, where $H=R(wR(ux+v)+B)$ and $B>0$. A reduced pair with nonpositive bias can be fused to one nonnegative activation $z$, then restored as $R(z+1)-1$. This explains the strict positivity even for constants. Changing the first preactivation to $ux+v$ preserves its input width.

For $t\ge0$, the restored third neuron gives $Z_t=H+tB$. The following identity is exact before the next possible nonlinearity, component by component for any column $W$ and bias $\ell$.

$$
kW Z_t + \ell + W(e-ktB) = W F + \ell.
$$

It works whether that next affine map belongs to a hidden layer or is the output. The identity holds for every $x$, so no assumption on the range of the preceding network enters the proof.

### Distinguishing the classes

Under scales $s_2,s_3>0$ the three relevant entries transform as $b_2'=s_2b_2$, $w_3'=s_3w_3/s_2$ and $b_3'=s_3b_3$. Thus $b_3/(w_3b_2)$ is unchanged. Singleton layers have no nontrivial permutations. In the constructed family $w_3=1$, $b_2=B>0$ and $b_3=tB$, so the invariant is $t$. Lean uses total division on arbitrary parameters. The denominator is strictly positive wherever it is used to distinguish two constructed parameters. Taking $t=\exp(r)$ supplies an injection indexed by all real $r$.

### Pair obstruction and the sharp example

For two singleton hidden units, the second signal changes by a single positive factor under the allowed symmetries. If it is constant, replace it with either 0 or 1 and absorb the old contribution into the next bias. Those two signals cannot be positive multiples. In the nonconstant case, the note replaces the signal $z$ by $z+1$ or $b-z$ and compensates in the next affine map. A nonconstant signal cannot be proportional to either replacement in the stated cases. The Lean proof runs this argument by contradiction, first forcing constancy and then using the zero signal.

For $g(x)=R(3-R(x))$, write a general realization as $vR(wR(ux+a)+b)+d$. Nonconstancy forces $u,w,v$ all nonzero. When $u>0$, the samples at 0 and 1 force the first neuron to be active at 1. The preactivations of the second neuron at 3 and 4 are distinct, yet their outputs agree. They must both be nonpositive, forcing $d=0$. The other four sampled outputs are positive, so equality at $-1,0$ forces both corresponding first activations to vanish. Then $b>0$, $vb=3$, and subtraction of the equations at 1 and 2 gives $vwu=-1$. Substitution gives $a=0$. These are exactly the scales $u$ and $b/3$ of the first representative. For $u<0$, apply the positive case to $3-f(3-x)$, using $3-g(3-x)=g(x)$. The two representatives have distinct output biases, 0 and 3. This proves exhaustiveness. The samples give necessary constraints on an arbitrary exact realization. Equality of the representatives on every input is checked separately.

## 3. Checking what Lean formalizes

| Mathematical object | Implementation in [WidthOne.lean](WidthOne.lean) | Audit |
|---|---|---|
| Fully connected ReLU network | ``Layer``, ``Net``, ``realize`` | Arbitrary real arrays and biases, ReLU after each hidden map, affine output. |
| Architecture | ``Valid``, ``Net 1 [1, 1, 1] 1`` | Positive dimensions. The witness has three actual hidden layers, so the convention on indexing the input is immaterial. |
| Permuting and scaling | ``Change``, ``Layer.Rel``, ``Related`` | The same coordinate change is shared by adjacent maps. Both endpoint changes are identities. |
| Orbits | ``symmetry``, ``orbit``, ``qRealize`` | The equivalence closure is taken before forming a quotient. Realization respects the relation. |
| Full fiber | ``fiber``, ``Identifiable``, ``FinitelyIdentifiable`` | Equality is function equality, with no restriction to a sample or generic subset. Finiteness is on the set of orbits. |
| Quantifiers | ``conjecture_one_part_one``, ``neg_conjecture_one_part_two`` | An existential architecture for part 1 and the negation of the universal architecture statement for part 2. |

For a layer with input change $(\pi,s)$ and output change $(\rho,t)$ the code requires

$$
W'_{ij}s_j=t_iW_{\rho(i),\pi(j)},\qquad b'_i=t_i b_{\rho(i)}.
$$

Since every $s_j$ is strictly positive, these are exactly the usual formulas. Permute the layers first and then rescale each new coordinate. Matrix row changes commute with changes to its columns, giving these equations. Conversely, taking every change except one to be the identity realizes each stated generator. This checks both inclusions of the intended equivalence. The quotient's equality is therefore appropriate even at zero weights.

## 4. A second derivation for the witness

[ScalarAudit.lean](ScalarAudit.lean) imports only Mathlib and defines the eight real parameters directly. It avoids the five-case fusion argument and the internal bias ratio. Set $s=ca$, $T=cb+d$ and $D=R(d)$. Distributing multiplication over maxima gives three formulas.

| Condition | $F(x)$ |
|---|---|
| $c\ge0$ | $D+R(sR(x)+T-D)$ |
| $c<0$ and $s\ge0$ | $\min(\max(sx+T,R(T)),D)$ |
| $c<0$ and $s<0$ | $\min(\max(sx+T,0),\min(R(T),D))$ |

For the last two rows use $\min(\max(y,l),h)=h-R((h-l)-R(y-l))$. This identity holds even when $h<l$. Hence $F=kH+e$ with $k$ equal to $1$ or $-1$ and $H$ a pair of ReLUs. No positive second bias is needed.

For readout $mF+n$ with $m\ne0$, replace the third activation by $H+\exp(r)$, set the final weight to $mk$ and set its bias to $me+n-mk\exp(r)$. These output biases are injective in $r$. When $m=0$, use third activation $\exp(r)$, final weight 1 and bias $n-\exp(r)$. This handles even a zero original readout. The final bias is fixed under **every** permitted hidden-layer symmetry.

[AuditBridge.lean](AuditBridge.lean) reads all eight coordinates from the original architecture, proves equality of evaluations, proves output-bias invariance along the generated relation and derives both clauses again in ``AuditBridge.answers``. The bridge shares the definitions and the basic proofs needed to define the quotient realization. The [export inventory](audit/Verification.txt) shows that the alternative derivation has no dependency on the original compression, ratio, family, pair, ramp or conjecture theorems.

## 5. Rechecking and reproducibility

A fresh extraction of the original project and a separate clean checkout of the expanded sources passed with warnings treated as errors. The test used the Lean 4.19.0 release and local copies of the manifest revisions through Lake package overrides, with the Mathlib cache for imported modules. The original source SHA-256 is ``c0d9287cdaa47a3b91eae4a1d4edcebd354f418cd19e56f07a23b13530dba804``. See the [original snapshot](https://github.com/BurnyCoder/math-proof-width-one-layers-and-identifiability-in-relu-anetworks/commit/5c5fd9fc1beeb3640f97e4adcc71c36e91f1e586) and [new verification log](audit/Verification.txt).

The [attached PDF](audit/input/WidthOne.pdf) consists of the [project PDF](note/WidthOne.pdf) followed by a content-credentials update. Extracted text and all four rendered pages match. Recompiling the note also reproduced the text and all page pixels at 144 dpi.

``Replay.lean`` rechecked 170 safe declarations in Lean, starting from the external imports. The external check used [lean4export](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d) and [Nanoda](https://github.com/coproduct-opensource/nanoda/tree/6ba649836ff52755d77bbe5bc732a129b7173486), a separate Rust implementation. Each batch includes transitive dependencies. Counts overlap.

| Batch | Requested theorems | Declarations independently checked | Outcome |
|---|---:|---:|---|
| Original proof | 6 | 13,189 | Passed |
| Alternative proof and bridge | 3 | 13,119 | Passed |
| Bias-free readout corollary | 3 | 13,005 | Passed |

All twelve results use only ``propext``, ``Classical.choice`` and ``Quot.sound``. No project axioms, unfinished proofs or trusted compiler evaluation were needed. The checker required the named theorem bodies. As a negative control a temporary copy replaced the proof of the negation of part 2 with a sort expression. Nanoda rejected the modified term with the expected type error. The underscores in the printed theorem summaries suppress proof bodies for display.

### Run locally

Use Linux with Git, Bash, Python 3 and Lean via elan. From the repository root, fetch the precompiled imports and run the Lean checks.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
bash audit/verify.sh
```

To reproduce both kernel checks, also install Rust with Cargo (tested with Rust 1.89.0). The following commands build the pinned external tools in a temporary directory. They use standard HTTPS Git access. The audit environment used downloaded source archives at the same revisions.

```sh
set -eu
deps=$(mktemp -d)
git clone https://github.com/leanprover/lean4export.git "$deps/export"
git -C "$deps/export" checkout --detach bae5a4a9c1cddec1fd97a82907cb5be9da884b2d
(cd "$deps/export" && lake build lean4export)
git clone https://github.com/coproduct-opensource/nanoda.git "$deps/nanoda"
git -C "$deps/nanoda" checkout --detach 6ba649836ff52755d77bbe5bc732a129b7173486
(cd "$deps/nanoda" && cargo build --locked --release)
export LEAN4EXPORT="$deps/export/.lake/build/bin/lean4export"
export NANODA="$deps/nanoda/target/release/nanoda_bin"
bash audit/verify.sh --external
```

The [script](audit/verify.sh) prepares temporary exports, checks their [inventories](audit/check_export.py), runs the external checker and performs the [negative control](audit/negative_control.py). A kernel checks the encoded statements. Scholarly priority and the match between natural language and formal definitions require the separate literature and mathematical checks in this audit.

## 6. Novelty and related results

The [literature review](audit/LITERATURE.md) gives the search scope, 18 citing records, a short reduction from the earlier scalar-chain classification and two apparent conflicts with prior wording. I found no earlier explicit resolution of Conjecture 1. The most defensible contribution is the all-parameters conclusion modulo the specified symmetries and its formal verification. The reduction of scalar function shapes is established prior work.

The separate [bias-free model](LinearReadout.lean) addresses the scalar-input case of Grigsby, Lindsey and Rolnick (2023) under their different output convention. It uses four singleton hidden layers. Neither that corollary nor the separate observation about Proposition 10 of Gegenfurtner, Grillo and Montúfar is needed to settle the target conjecture.
