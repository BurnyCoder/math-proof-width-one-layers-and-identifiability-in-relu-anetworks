# Literature and priority check

**Search date** 27 December 2026. **Finding** I located no earlier explicit resolution of both clauses or proof of the obstruction for every quotient fiber. Priority is unverified. The scalar reduction follows quickly from earlier work. A claim of a new classification of scalar ReLU functions would be erroneous.

## What was searched

I compared Conjecture 1 in [v1, p. 19](https://arxiv.org/pdf/2605.03601v1#page=19) and [v2, p. 26](https://arxiv.org/pdf/2605.03601v2#page=26) of Grillo and Montúfar. The [NeurIPS listing](https://neurips.cc/virtual/2026/poster/153608) and [public reviews](https://acceptodds.com/papers/neurips2026-153608) provide context. The analysis below is tied to those two arXiv versions. Direct retrieval of a separate OpenReview PDF was blocked by a site challenge.

Searches covered the web, arXiv full text, GitHub code, [OpenConjecture](https://huggingface.co/datasets/OpenConjecture/openconjecture) and [MathDB](https://mathdb.com/p/vef352b8246d/conjecture-on-identifiable-parameters-in-relu-architectures). I used the identifier and title, the phrases “finitely identifiable” and “width-one identifiability”, scalar chains, hidden symmetries, functional dimension, quotient fibers and combinations with the authors' names. I checked for corrections or counterexamples to the related 2023 theorem. The MathDB record showed no submitted solutions and no refreshed progress summary. Its abbreviated description of the quotient should be read alongside §2 of the original paper.

## The closest antecedent

[Grigsby, Lindsey, Meyerhoff and Wu, §9.1, pp. 46–47](https://arxiv.org/pdf/2209.04036v2#page=46) give five shapes for a chain of scalar ReLUs, closed under another affine map followed by ReLU (Lemma 9.5). The output of the three-unit block in our problem is exactly such a function of its first scalar preactivation. The last affine readout in the target problem lies outside the block.

To see how little more is needed, let $R(x)=\max(x,0)$. Write the output as $kH+e$, with $H$ a pair of ReLUs whose second bias is positive. The following choices cover every shape in that classification.

| Shape of block output | $H$ | $k$ | $e$ |
|---|---|---|---|
| Constant $C$ | $R(0 \cdot R(x)+1)$ | $1$ | $C-1$ |
| Hinge $p+mR(ux+v)$ | $R(R(ux+v)+1)$ | $m$ | $p-m$ |
| Ramp $p+m\min(R(x-\alpha),L)$, $L>0$ | $R(L-R(x-\alpha))$ | $-m$ | $p+mL$ |

Here $m$ is nonzero for nonconstant shapes. A negative slope and a positive slope on the bounded segment are both allowed. The third ReLU can compute $H+t$ for any $t\ge 0$. The next affine map undoes the shift. A nonzero scalar readout then gives distinct output biases. In a larger network one can use the internal bias ratio in [the proof](../WidthOne.lean) even if the following weights are zero.

The published dimension bound alone would leave open exceptional fibers, just as the map $(x,y)\mapsto x^2+y^2$ has a one-point fiber at zero. The **shape classification** is stronger evidence of overlap. It yields the reduction above, leaving the shift, the separation of orbits and the quantifiers over the whole fiber. The pointwise obstruction is a short consequence of known structure. I found no claim of this consequence in that paper.

## Forward citations

An [OpenAlex query](https://api.openalex.org/works?filter=cites:W7160447338&per_page=50) for citations of [W7160447338](https://openalex.org/W7160447338) returned 18 records. I searched the extracted text of 14 PDFs for the source identifier, names and the mathematical terms above, and inspected relevant passages. For the other four, Zenodo denied PDF retrieval. I screened the DataCite descriptions. Coverage links point to the corresponding OpenAlex records. This was a targeted screen. A different phrasing, an uncited result or a recently uploaded paper could be missed.

| Work | Coverage | Relevance to this problem |
|---|---|---|
| [The Symmetries of Three-Layer ReLU Networks](https://arxiv.org/abs/2605.18319) | [Full text](https://openalex.org/W7161718229) | Non-hiding and hiding symmetries for two hidden layers. See the scalar caveat below. |
| [Identifiable Equivariant Networks are Layerwise Equivariant](https://raw.githubusercontent.com/mlresearch/v306/main/assets/shahverdi26a/shahverdi26a.pdf) | [Full text](https://openalex.org/W7126196520) | Layerwise equivariance under identifiability hypotheses. |
| [Singular Learning and Occam's Razor in Deep Monomial Networks](https://arxiv.org/abs/2606.28464) | [Full text](https://openalex.org/W7166714967) | Monomial activations and singular learning. |
| [Linear Independence of Polynomial Compositions and Identifiability of Deep Neural Networks](https://arxiv.org/abs/2608.27113) | [Full text](https://openalex.org/W7204671235) | The width-one result uses polynomial activations. |
| [Implicit Bias of SGD in Multivariate ReLU Networks: Effective Width Collapse](https://arxiv.org/abs/2607.03613) | [Full text](https://openalex.org/W7167633404) | SGD and effective width in multivariate ReLU models. |
| [On the identifiability and semi-algebraicity of ReLU neuromanifolds](https://arxiv.org/abs/2606.02826) | [Full text](https://openalex.org/W7163370601) | Geometry of ReLU parameter spaces and identifiability. No all-scalar counterexample found. |
| [Every Layer Counts: An Exponential L₂ Depth Hierarchy for ReLU Networks](https://arxiv.org/abs/2608.23877) | [Full text](https://openalex.org/W7204232127) | Exact depth separation. |
| [Beyond Loss Convergence: The Geometric Convergence Index and the Crystallization Horizon of Transformer Manifolds](https://doi.org/10.5281/zenodo.23002581) | [Description](https://openalex.org/W7214109465) | Geometry of optimization in Transformers. |
| [Conservation Laws from Data Symmetry in Neural Networks](https://arxiv.org/abs/2606.10913) | [Full text](https://openalex.org/W7164152262) | Conservation laws from data symmetry. |
| [From Fibers to Flows](https://doi.org/10.5281/zenodo.22159139) | [Description](https://openalex.org/W7204641604) | Parameter redundancy and continuous-time dynamics. |
| [Formalizing the Intrinsic Dimension of Objective Landscapes by a Generalized Notion of Co-dimension](https://arxiv.org/abs/2610.39674) | [Full text](https://openalex.org/W7224942901) | Intrinsic dimension of objective landscapes. |
| [Defining equations for two-block shallow ReLU pattern varieties](https://arxiv.org/abs/2611.23846) | [Full text](https://openalex.org/W7236683583) | Shallow ReLU pattern varieties. |
| [The Thermodynamics of Neural Optimization: Critical Surfing, Persistent Individual Ballistic Flow, and the Kinematic Rail](https://doi.org/10.5281/zenodo.22697472) | [Description](https://openalex.org/W7213511613) | Neural optimization dynamics. |
| [Sharp Covering-Number Bounds for Feedforward ReLU Networks via Parameter Symmetries](https://arxiv.org/abs/2611.15300) | [Full text](https://openalex.org/W7226023267) | Covering numbers and parameter symmetries. |
| [Renormalized Entropy from Symmetries: Simplicity Bias and Neural Heat Death](https://arxiv.org/abs/2611.27889) | [Full text](https://openalex.org/W7238746240) | Parameter symmetries and entropy. |
| [Flat oceans: vast convex invariance at the end of training](https://arxiv.org/abs/2611.35280) | [Full text](https://openalex.org/W7241644325) | Convex sets of functional invariance. |
| [Rescaling shapes the geometry and dynamics of learning in ReLU networks](https://arxiv.org/abs/2612.06200) | [Full text](https://openalex.org/W7242636701) | Geometry of rescaling and learning. |
| [When Rotations Determine an Isotropic Network and What Width and Saturation Hide](https://doi.org/10.5281/zenodo.25243203) | [Description](https://openalex.org/W7252429568) | Rotations and isotropic tanh activation. |

## Checking apparent conflicts

### Two hidden layers

[Gegenfurtner, Grillo and Montúfar, arXiv:2605.18319v1](https://arxiv.org/pdf/2605.18319v1#page=8) treat generic parameters. Their Theorem 13 explicitly assumes the first hidden width is at least two. The scalar example lies outside that theorem. Proposition 16 constructs some redundant parameters in deeper networks. An existence example cannot exclude finite fibers elsewhere.

There is a separate boundary issue in Proposition 10 and Lemma 46. Section 6 starts with $n_1\le d$. The proof invokes [Theorem 2](https://arxiv.org/pdf/2605.18319v1#page=4), which also requires $d,n_1>1$. If the rigidity claim in Proposition 10 is read as including $d=n_1=n_2=m=1$, the ramp in the note supplies a counterexample. Consider

$$
R(3-R(x))=3-R(3-R(3-x)).
$$

The first-layer breakpoints are 0 and 3. No positive rescaling can interchange them. In each representation the hidden breakpoints are distinct and each neuron is active somewhere. All three weights are nonzero, so each nonempty masked scalar product has rank one and each empty mask gives rank zero. These observations check [Definition 19](https://arxiv.org/pdf/2605.18319v1#page=15) in this example. The second weight is negative and its bias positive, so [Definition 7](https://arxiv.org/pdf/2605.18319v1#page=7) does not give hiding. The theorem about the two orbits is formalized. This comparison to the other paper's genericity assumptions is a mathematical reading of its text.

### A linear output without a bias

[Grigsby, Lindsey and Rolnick, ICML 2023, Theorem 4.1 and equation (2)](https://proceedings.mlr.press/v202/grigsby23a/grigsby23a.pdf#page=3) state an existence result under $n_0=k\le n_\ell$ for all layers. [Definition F.4](https://proceedings.mlr.press/v202/grigsby23a/grigsby23a.pdf#page=24) requires transitivity under the hidden permutations and scalings. Their readout is linear, so dropping the output bias from our three-hidden-unit example would require a new argument.

[LinearReadout.lean](../LinearReadout.lean) addresses exactly that convention. Take **four** hidden units in series, all widths one, with a bias-free final output. Apply the three-unit construction to the map ending at the *preactivation* of unit four. This preserves that preactivation, hence the fourth ReLU output and the final function, with the readout weight unchanged. The internal ratio still separates a continuum of orbits. Embedding the model by setting the last bias to zero preserves the allowed symmetries, since every generator fixes this bias.

This rules out even a single parameter with transitive fiber for $(1,1,1,1,1,1)$. The architecture satisfies the displayed inequalities. Thus the literal statement of Theorem 4.1 needs a qualification if it includes $k=1$. The transverse pairwise intersections used in [Theorem E.1](https://proceedings.mlr.press/v202/grigsby23a/grigsby23a.pdf#page=21) cannot occur in a one-dimensional domain. The example says nothing about the theorem restricted to $k\ge2$. [Phuong and Lampert, Theorem 1](https://openreview.net/pdf?id=Bylx-TNKvH#page=2) already impose a minimum hidden width of two.

## Priority assessment

I would describe the result as an explicit solution to the two statements in the cited preprint, with a short derivation from prior scalar-chain theory and a machine-checked proof. The internal invariant for arbitrary surrounding widths, the pair obstruction, the exact two-orbit example and the formalizations are candidates for distinct contributions. None of these priority claims has been independently certified by a literature database or a peer reviewer.
