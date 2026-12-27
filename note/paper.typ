#set document(title: "Width-one layers and identifiability in ReLU networks", author: "ChatGPT")
#let ink = rgb("#172f46")
#let teal = rgb("#006f63")
#let grey = rgb("#486174")
#let rule = rgb("#bbced6")
#let tint = rgb("#eef5f5")
#let sans = ("IBM Plex Sans", "DejaVu Sans")
#let mono = ("DejaVu Sans Mono", "Liberation Mono")
#let sansline(body, size: 9pt, color: grey, weight: "regular") = text(font: sans, size: size, fill: color, weight: weight, body)
#let tag(body) = sansline(body, size: 9pt, color: teal, weight: "bold")
#let section(body) = block(above: 16pt, below: 9pt, breakable: false)[#sansline(body, size: 14pt, color: ink, weight: "bold")]
#let title(body) = block(above: 0pt, below: 12pt)[#set par(leading: 5pt)
  #sansline(body, size: 23pt, color: ink, weight: "bold")]
#let code(body) = text(font: mono, size: 8.6pt, fill: teal, body)
#let bar() = line(length: 100%, stroke: 0.6pt + rule)
#let inset(body) = block(width: 100%, inset: (x: 11pt, y: 8pt), fill: tint, stroke: (left: 2pt + teal), above: 9pt, below: 9pt, body)
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 21mm),
  header: context [
    #tag[DEEP LEARNING THEORY] #h(1fr) #sansline[ReLU identifiability  /  Research note]
    #v(-1pt)
    #bar()
  ],
  footer: context [
    #bar()
    #v(-1pt)
    #sansline[27 December 2026] #h(1fr) #sansline[Width-one layers] #h(1fr) #tag[#counter(page).display("1") / 4]
  ])
#set text(font: "Libertinus Serif", size: 11.95pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 1.08em)
#show math.equation.where(block: true): set block(above: 7pt, below: 7pt)
#show link: set text(fill: teal)
#show strong: set text(fill: ink)
#let cite(num) = text(fill: teal, weight: "bold", size: 9pt)[\[#num\]]
#let qed = h(1fr) + box(square(size: 5.5pt, fill: teal))
#title[Width-one layers and identifiability \
in ReLU networks]
#sansline[Prepared for Libor Burian (Burny)  ·  Proof and Lean formalization by ChatGPT]
#v(5pt)

Can the function computed by a neural network determine its weights and biases up to the usual symmetries? Grillo and Montúfar ask in Conjecture 1 #cite(1) whether some architectures have no identifiable parameters and whether every architecture admits at least one parameter with only finitely many classes realizing its function.

#inset[
  *The answer to the first question is yes. The answer to the second is no.* \
  In architecture $(1,1,1,1,1)$, every realizable function has at least as many distinct parameter classes as there are real numbers. This includes constant functions and all degenerate cases.
]

#section[1  /  What counts as a different network?]
Write $R(x)=max(x,0)$. A hidden layer applies $R$ coordinatewise to $W x+b$. The output is affine. All widths are positive integers and all parameters are real. In the architecture tuple, the first and last entries give input and output dimensions.

We identify parameters under hidden-neuron permutations and positive rescalings. A rescaling multiplies all incoming weights and the bias of a neuron by $s>0$ and divides all its outgoing weights by $s$. For fixed architecture $cal(A)$, the *quotient fiber* of $f$ is
$ cal(F)_cal(A)(f) = { [theta] : f_(theta) (x) = f(x) " for every input " x }. $
A parameter is identifiable if this set has one element and finitely identifiable if it is finite.

#section[2  /  The role of consecutive layers]
*Theorem 1.* If three consecutive hidden layers have width one, every nonempty quotient fiber admits an injection from $RR$. The surrounding layers can have arbitrary widths.

*Theorem 2.* Two consecutive width-one hidden layers rule out singleton fibers. A finite fiber is still possible. In architecture $(1,1,1,1)$, the function $g(x)=R(3-R(x))$ has exactly two classes.

#v(1pt)
#image("ramp.pdf", width: 100%)
#v(-4pt)
#block[#set par(justify: false, leading: 5.2pt)
#sansline(size: 9.3pt)[*One function, many networks.* Add a third hidden layer that computes $R(g(x)+3t)=g(x)+3t$ for $t>=0$. Subtract $3t$ in the output layer. The resulting networks all compute $g$, and the output bias distinguishes them. Theorem 1 gives a construction that works for every realizable function.]]

#pagebreak()
#title[Three units leave a free parameter]
#tag[PROOF OF THEOREM 1]

Call the first unit’s scalar preactivation $x$. It is an affine function of the preceding layer. The three units together compute
$ F(x) = R(c R(a R(x)+b)+d). $
We first show that for suitable real $u,v,w,B,k,e$, with *$B>0$*, we can write
$ F(x) = k H(x) + e, quad H(x) = R(w R(u x + v) + B). $ <compression>
The positive bias $B$ lets us tell the representations apart even when $F$ is constant.

#section[3  /  Compress the block]
We use two identities. For $b<=0$, splitting at $x=0$ and $a=0$ gives
$ R(a R(x) + b) = R(R(a)x+b). $ <fuse>
For $c<=0$ and $d>=0$, splitting at $y=0$ gives
$ R(c R(y) + d) = d - R(d - R(c y + d)). $ <flip>
Indeed, both sides equal $d$ for $y<=0$. For $y>=0$, $R(c y+d)$ lies between $0$ and $d$, so the right side equals $R(c y+d)$.

Any affine function of $R(A R(x)+D)$ already has the desired form if $D>0$. If $D<=0$, the first identity reduces this expression to one ReLU $z=R(R(A)x+D)$. Use $z=R(z+1)-1$ to restore the second unit with positive bias. This also covers zero coefficients.

Now exhaust the cases in order. Each line gives either the desired form directly or an affine function of a two-unit expression just handled.

#block(inset: (x: 4pt), above: 6pt, below: 6pt)[
  #set par(leading: 0.5em, spacing: 0.92em)
  *1.* If $d<=0$, fuse the last pair to obtain $R(R(c)(a R(x)+b)+d)$.

  *2.* If $d>0$ and $c>=0$, the last ReLU acts as the identity. Thus $F=c R(a R(x)+b)+d$.

  *3.* Now $d>0$ and $c<0$. If $b<=0$, fuse the first pair to get $R(c R(R(a)x+b)+d)$.

  *4.* Now $b>0$. If $a>=0$, the middle ReLU acts as the identity, giving $R(c a R(x)+c b+d)$.

  *5.* For $a<0$, the middle activation is at most $b$. If $c b+d>=0$, the last ReLU again acts as the identity. Otherwise apply the second identity at $y=a R(x)+b$ and then the first at bias $c b+d<0$. This gives
  $ F(x)=d-R(d-R(R(c a)x+c b+d)). $
]
This completes the reduction. Changing the first affine map from $x$ to $u x+v$ implements the new first preactivation without changing any width.

#section[4  /  Restore the third unit and distinguish the classes]
For $t>=0$ set $Z_t=R(H+t B)=H+t B$. Replace the next affine map $y arrow.r.bar W y + ell$ by
$ z arrow.r.bar k W z + ell + W(e-k t B). $
At $z=Z_t$ it returns $W F + ell$ exactly, so the entire network computes the same function as before.

Write $b_2,b_3$ for the second and third biases of the block and $w_3$ for the weight between them. Under positive rescalings $s_2,s_3$, both $b_3$ and $w_3 b_2$ acquire the factor $s_3$. The layers are singletons, so permutations have no effect. In the new family the denominator is positive and the invariant satisfies
$ frac(b_3, w_3 b_2) = frac(t B,B) = t. $
Distinct $t$ give distinct classes. Taking $t=exp(r)$ proves the injection for $r in RR$. #qed

#pagebreak()
#title[Two units can leave exactly two choices]
#tag[PROOF OF THEOREM 2]

#section[5  /  A consecutive pair always obstructs uniqueness]
Write $x$ for the scalar preactivation of the first unit, and $z=R(w R(x)+b)$ for the second unit’s output. Regard $z$ as a function of the original network input. Under any composition of the allowed symmetries, $z$ changes only by a positive constant factor. The permutations and rescalings in the preceding layers cancel against their outgoing weights.

If $z$ is constant, force the second unit to output either zero or one by taking its weight to be zero. In either case, set the next weight column to zero and add its old contribution to the next bias. This preserves the full network output. The two constant signals cannot differ by a positive scale.

For nonconstant $z$, construct a replacement $z'$ in the same pair of layers.

- If $b<=0$, fusion gives $z=R(R(w)x+b)$. Use it as the first unit and set $z'=R(z+1)=z+1$.
- If $b>0$ and $w>=0$, increasing the second bias by one also gives $z'=z+1$.
- If $b>0$ and $w<0$, the reflection identity gives $z'=R(b-R(w x+b))=b-z$.

In each case $z=k z'+e$ with $e != 0$. Absorb this affine change in the next layer. If the two parameter sets belonged to one class, then $z'=s z$ for some $s>0$. This forces $(1-k s)z=e$, which contradicts nonconstancy if $1-k s != 0$ and contradicts $e != 0$ otherwise. #qed

#section[6  /  Count the representations of a ramp]
Consider $g(x)=R(3-R(x))$. Write a general network of architecture $(1,1,1,1)$ as
$ f(x)=v R(w R(u x+a)+b)+d. $
The reflection identity gives two realizations,
$ g(x) = R(3-R(x)) = 3-R(3-R(3-x)). $
Their output biases are $0$ and $3$. Hidden symmetries preserve this bias, so their classes are distinct. To rule out a third class, suppose $f=g$.

*Positive orientation.* Assume $u>0$. Since $g$ is nonconstant, $w v != 0$. The six values of $g$ at $-1,0,1,2,3,4$ are $3,3,2,1,0,0$. The first unit must be positive at $1$, since otherwise it vanishes at both $0$ and $1$. Thus it is active at $1,2,3,4$.

The second preactivations at $3$ and $4$ differ, yet their ReLU values coincide. Both values are zero, so $d=0$. At $-1,0,1,2$ the second unit is active. Equality at $-1$ and $0$ forces $R(a-u)=R(a)=0$. Hence $b>0$ and $v b=3$. The samples at $1,2$ give
$ v(w(u+a)+b)=2, quad v(w(2u+a)+b)=1. $
Subtracting gives $v w u=-1$, and substitution gives $a=0$. The hidden scales $u$ and $b/3$ take the first representative to these parameters.

*Negative orientation.* If $u<0$, the function $3-f(3-x)$ also equals $g$ and has positive first weight. The positive case yields $3u+a=0$, $b>0$, $w(-u)=-b/3$, $-v b=3$ and $d=3$. These are exactly the parameters obtained from the second representative with positive scales $-u$ and $b/3$. The case $u=0$ would make $f$ constant. This exhausts the fiber. #qed

#pagebreak()
#title[Scope and verification]

#section[7  /  What the counterexample settles]
Grillo and Montúfar #cite(1) formulate Conjecture 1 immediately after Remark 4.14. Part 1 asks for an architecture with a non-output layer of width one and no identifiable parameter. Part 2 asserts, “For every architecture, there exists a parameter that is finitely identifiable”.

Theorem 1 supplies a single witness for both conclusions. For $(1,1,1,1,1)$ the quotient fiber of every parameter is infinite. Thus Part 1 holds and Part 2 fails. Theorem 2 shows that a run of two cannot by itself rule out finite fibers. These theorems do not classify architectures whose width-one layers are all isolated.

*Earlier work.* Grigsby, Lindsey, Meyerhoff and Wu #cite(2) classify the shapes of scalar ReLU chains and establish a functional dimension of four for long all-one architectures under their output convention. Their classification explains why compression is plausible. A dimension bound alone cannot exclude an exceptional finite fiber. For instance, $(x,y) arrow x^2+y^2$ has a singleton fiber over zero despite mapping a plane to a line. The proof here constructs representatives in every nonempty fiber and separates them by a rescaling invariant.

Gegenfurtner, Grillo and Montúfar #cite(3) analyze symmetries in networks with two hidden layers. Their Theorem 13 assumes a first hidden width of at least two and generic parameters. Our pair result fixes both widths to one and allows all parameters and arbitrary surrounding layers.

#section[8  /  Correspondence with Lean]
The source uses real weights indexed by finite sets. The list in #code[Net] records only hidden widths. The relation #code[Related] implements a permutation and positive scales at every hidden layer with inverse column compensation. Its equivalence closure defines the quotient. Both external coordinate systems stay fixed. Equality of realizations means equality on all real inputs.

#block(above: 9pt, below: 10pt)[
  #set text(size: 10.4pt)
  #set par(justify: false)
  #table(
    columns: (50%, 50%), inset: (x: 7pt, y: 4.3pt),
    stroke: (x: none, y: 0.45pt + rule),
    fill: (_, y) => if y == 0 {tint},
    [#tag[Mathematical result]], [#tag[Declaration in WidthOne]],
    [Real-indexed family in each fiber], [#code[real_family_in_fiber]],
    [Conjecture 1, part 1], [#code[conjecture_one_part_one]],
    [Negation of part 2], [#code[neg_conjecture_one_part_two]],
    [Two consecutive singleton layers], [#code[pair_no_identifiable]],
    [The ramp has exactly two classes], [#code[Ramp.exactly_two]],
  )
]

Lean 4.19.0 with Mathlib v4.19.0 checked the proofs. A separate run replayed the project’s kernel declarations against its external imports. The main theorems use only #code[propext], #code[Classical.choice] and #code[Quot.sound]. The literature search found no earlier resolution of the two-part conjecture as stated. Priority remains unverified.

#section[References]
#block[
  #set par(justify: false, leading: 4pt, spacing: 7.7pt)
  #set text(size: 10.35pt)
  #cite(1) M. Grillo and G. Montúfar. _Most ReLU Networks Admit Identifiable Parameters._ #link("https://arxiv.org/abs/2605.03601v2")[arXiv:2605.03601v2] (2026), §2, pp. 5–6 and Conjecture 1, p. 26.

  #cite(2) J. E. Grigsby, K. Lindsey, R. Meyerhoff and C. Wu. _Functional dimension of feedforward ReLU neural networks._ #link("https://arxiv.org/abs/2209.04036v2")[arXiv:2209.04036v2] (2026), §9.1, Theorem 9.1 and Lemmas 9.5–9.6.

  #cite(3) J. M. Gegenfurtner, M. Grillo and G. Montúfar. _The Symmetries of Three-Layer ReLU Networks._ #link("https://arxiv.org/abs/2605.18319v1")[arXiv:2605.18319v1] (2026), §6, Theorem 13 and Appendix F.1.
]
