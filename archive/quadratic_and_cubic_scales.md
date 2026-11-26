Erdős problem 20 asks whether, for each fixed number of petals, every sunflower-free family of distinct k-element sets has size at most exponential in k. Three distinct sets form a sunflower when their three pair intersections are equal. The project has a cubic construction at pair cap eight and constructions of every fixed polynomial degree. For the cubic construction, a line and its forced sixth point give quadratic bounds on broad classes of deletions to cap six. At cap four, compatibility between the local point links and global pair counts is still unresolved.

# Fixed mates for polynomial masks in prime field coordinates

At every positive density, the fixed-position lower-tail bound holds when the first mask is selected by a bounded number of polynomial tests of total degree at most four in prime-field coordinates. The coordinate basis, coefficients, ranks, chart ratio and second mask are arbitrary. For a first mask with no restrictions there is a separate conclusion at the prescribed origin. Only a bounded number of chart ratios can give a substantial lower-tail deficit. A third result classifies all characteristic-five line sums that are functions of the mate. The general fixed-mask question is still open.

## The fixed-position second moment

Put V = F as a vector space over k = 𝔽₅. Let A be selected by membership of (P₁(x),…,Pₘ(x)) in an arbitrary subset of kᵐ, where m is fixed and each P has coordinate degree at most four. Omitting the input zero is allowed. Write D(A) for the expectation of ∏ⱼ1_A(t+jd) on uniform independent t,d ∈ F, including d = 0. Write π_A(u) = mᵣ,ₐ(u)/(q−5) for a nonzero mate. Uniformly over these masks and all allowed r, the following holds as e tends to infinity.

```math
\mathbb E_{u\in F^\times}\left|\pi_A(u)-D(A)\right|^2=o_m(1),\qquad
\sup_{B\subseteq F^\times}\left|\frac{N_r(A,B)}{q^2}-\frac{|B|}{q}D(A)\right|=o_m(1).
```

Here Nᵣ(A,B) sums the marked counts on B. The second conclusion follows from the first by Cauchy–Schwarz and the factor (q−5)/q. Density Hales–Jewett gives D(A) ≥ dδ > 0 at density δ for large e. Hence the lower tail has order q². The same lower bound applies if a first mask contains a dense subset of the stated form. One example is a trace test on a quadratic norm in a quadratic field extension. As a polynomial in prime-field coordinates this test has degree two even as its degree in the single field variable grows on the order of √q. [Density Hales–Jewett](https://arxiv.org/abs/0910.3926)

## Reducing the second moment to polynomial phases

For u ≠ 0 the substitution z = (t−u)/d yields exactly one marked description for every z outside k. Set g(z) = (1−r)/(z⁵−z), f(z) = 1+zg(z) and Rⱼ(z) = f(z)+jg(z). Then d = ug(z) and t+jd = uRⱼ(z). The five basepoints and four generators account for twenty descriptions of the same geometric line. Thus π_A(u) is the average of ∏ⱼ1_A(uRⱼ(z)) over z outside k.

Write χ(a) = exp(2πia/5) on k. For any five coordinate polynomials Qⱼ of degrees at most s ≤ 4, put Φ(t,d) = ∑ⱼQⱼ(t+jd), μ = Eₜ,𝒹χ(Φ(t,d)), and h(u) = E_zχ(∑ⱼQⱼ(uRⱼ(z))). We prove ‖h−μ‖₂ → 0, uniformly in the coefficients and r. Fourier expansion on the finite group k⁵ᵐ gives the mask theorem and also covers different bounded functions of polynomial tests at the five slots.

For constants the claim is immediate. In degree one the phase on the ordinary plane is a constant plus Tr(at+bd). If (a,b) ≠ (0,0) its ordinary mean is zero. At the pin the nonconstant term is Tr(uH(z)) where H = a+(1−r)(az+b)/(z⁵−z). This rational function is nonconstant and has degree at most five. Averaging the squared pin mean over all u, additive orthogonality gives Pr(H(z)=H(w)) ≤ 5/(q−5). Removing u = 0 changes the mean by O(1/q).

## The top degree on ordinary lines

For 2 ≤ s ≤ 4, let Tⱼ be the symmetric s-linear polarization of the homogeneous degree-s part of Qⱼ, normalized so that its diagonal is that part. This uses the invertibility of s! in k. Define the tensors below for a ∈ k and 0 ≤ h ≤ s.

```math
S_a=\sum_{j\in k}(a+j)^s T_j,\qquad
W_h=\sum_{j\in k} j^h T_j,\qquad
S_a=\sum_{h=0}^s\binom{s}{h}a^{s-h}W_h.
```

The partition rank of an s-linear form is the least number of products of forms on complementary nonempty groups of its arguments that sum to it. If every Sₐ has bounded partition rank over k, then all Wₕ have bounded partition rank by interpolation in a at s+1 distinct elements of k. Each diagonal form Hₕ(x) = Wₕ(x,…,x) is a sum of boundedly many products of polynomials of degrees strictly below s.

Write [Xʰ] for formal coefficient extraction. Symmetry and multilinearity give the following identity. Each extracted coefficient is a fixed linear combination of evaluations at s+1 prime-field values of X, because the degree in X is at most s.

```math
\sum_{j\in k} Q_j^{(s)}(t+jd)
=\sum_{h=0}^s [X^h]\,H_h(t+Xd).
```

Therefore χ(Φ) is a bounded function of boundedly many lower-degree polynomial values at the original slots t+jd. Its finite Fourier expansion is a bounded sum of products of lower-degree slot phases. This proves the induction step in the bounded-rank case for both ordinary and pinned averages.

## Transferring high rank to two lines with the same mate

For clarity, high rank in this proof means a sequence of partition ranks tending to infinity. Along any sequence contradicting uniform convergence, pass to a subsequence on which all five ranks are bounded or one Sₐ has rank tending to infinity with a fixed a. In the latter case the degree-s tensor of Φ(t,d) has rank tending to infinity since its restriction to (t,d) = (av,v) is Sₐ. If T polarizes the top part of a scalar phase P, successive additive differencing bounds |Eχ(P)| to the power 2ˢ by the multilinear bias of s!T. Over k, partition rank tending to infinity forces analytic rank tending to infinity, so this bias tends to zero. In particular μ → 0. [Janzer, partition rank and analytic rank](https://arxiv.org/abs/1902.11207)

For the pinned average, square first and use two independent parameters z,w outside k. The phase in u is the difference of ∑ⱼQⱼ(Rⱼ(z)u) and its value with w in place of z. The following argument forces high rank for its degree-s tensor for almost all pairs (z,w), uniformly in w.

Extend scalars to the algebraic closure of k. The e linear coordinates Yᵢ(x) = x raised to 5ⁱ, for 0 ≤ i < e, diagonalize multiplication by any element of F. They are linearly independent since a nonzero linearized polynomial of degree at most 5 to the power e−1 cannot vanish on all q field elements. In these coordinates multiplication by v has diagonal entries v raised to 5ⁱ. The coefficients of a tensor defined over k satisfy cyclic Frobenius covariance: shifting every coordinate index by one modulo e raises the corresponding coefficient to its fifth power. This follows by applying Frobenius to evaluation on prime-field basis vectors, where the tensor value belongs to k. In these split coordinates the tensor of the pinned difference has entries

```math
C_{i_1,\ldots,i_s}(z,w)=\sum_{j\in k}(T_j)_{i_1,\ldots,i_s}
\left(\prod_{\nu=1}^s R_j(z)^{5^{i_\nu}}-
      \prod_{\nu=1}^s R_j(w)^{5^{i_\nu}}\right).
```

Three rank facts give a bounded set of coordinates on which high rank can be tested. Geometric rank is the codimension over the algebraic closure of the tuples of s−1 vectors whose contraction leaves the zero linear form. It is at most partition rank over the algebraic closure. Indeed, from each term of a partition-rank decomposition take the factor independent of the last vector. Their joint zero set lies in the contraction zero set and has codimension at most their number. Over finite fields Baily and Lampert bound partition rank in terms of geometric rank. Over the algebraic closure Kazhdan, Lampert and Polishchuk bound partition rank above by a degree-dependent multiple of geometric rank. Karam’s subtensor theorem detects arbitrarily high partition rank on coordinate sets of bounded size, in any prescribed bases. [Baily and Lampert, Theorem 2.3](https://arxiv.org/pdf/2410.00248) · [Kazhdan, Lampert and Polishchuk, Theorem 1.2](https://arxiv.org/pdf/2104.10198) · [Karam, Theorem 1.4](https://arxiv.org/abs/2207.08030)

Fix an integer H. High partition rank of Sₐ over k first gives high rank over the algebraic closure by the finite-field comparison and the lower bound on partition rank by geometric rank. Karam applied in the split coordinates now gives a subtensor of Sₐ of sufficiently large partition rank that its geometric rank exceeds H. Its coordinate index sets together contain at most L = L(s,H) distinct indices. The largest gap between them on the cyclic list of e Frobenius indices has size at least ⌈e/L⌉. Rotate every index by the same offset so they all lie between 0 and J ≤ e−⌈e/L⌉. Frobenius covariance preserves the geometric rank of the witness. This rotation is what makes the following polynomial root count tend to zero in proportion.

On the selected subtensor of C(z,w), change coordinates in each argument by the diagonal factors (z−a) raised to 5ⁱ. At z = a the rescaled coefficients are regular. Indeed (z−a)Rⱼ(z) tends to (r−1)(a+j). The term containing w vanishes. The value is precisely the witness of Sₐ multiplied in each argument by the invertible diagonal with entries (r−1) raised to 5ⁱ. It has geometric rank greater than H.

For fixed coordinate dimensions the locus of geometric rank at most H is Zariski closed. Projectivize the joint variables of the homogeneous contraction equations. The fibre dimension of this projective family is upper semicontinuous. Thus finitely many polynomials in the tensor entries cut out this locus, with degrees bounded for the finitely many formats of size at most L. Some defining polynomial is nonzero at the rescaled limit. After substitution and clearing denominators it is a nonzero polynomial in z of degree at most Cₛ,ᴴ 5ᴶ. This degree bound follows from the bounded degrees of the Rⱼ and a common denominator raised to at most s5ᴶ. It holds for every fixed w outside k. Away from poles the coordinate scalings preserve rank. Consequently at most Oₛ,ᴴ(q raised to 1−1/L) values of z fail the rank test for each w.

At all other pairs the restricted tensor has geometric rank greater than H, so the full difference tensor has partition rank greater than H over k. Partition rank cannot increase under scalar extension or restriction to coordinates. The same differencing and analytic-rank bound used on the ordinary plane makes the average over u arbitrarily small by taking H large. First let e tend to infinity for fixed H, then let H grow. This proves Eᵤ|h(u)|² → 0 in the high-rank case and completes the induction. For quadratics the entire witness argument reduces to a nonvanishing fixed-order matrix minor and the elementary Gauss-sum estimate.

## How many chart ratios can fail at the fixed origin

An independent argument applies to every first mask A. Let M be its number of geometric lines and M_H the number with H = d⁴. The invariant C = t⁵−Ht is constant on each line. A line is specified by the pair (H,C) since the kernel of t ↦ t⁵−Ht is exactly its direction. Represent it by the ordinary line w = Hv+C in an auxiliary F-plane. If K(v,w) counts the represented lines through (v,w), the pin test at ratio r is exactly K(ru,u⁵) = mᵣ,ₐ(u)/20 for u ≠ 0.

Each represented line has q points. Two distinct represented lines with different slopes meet once and two parallel ones do not meet. Counting ordered pairs gives the following identity. The map (r,u) ↦ (ru,u⁵) is a bijection on (F×)².

```math
\sum_{v,w\in F}\bigl(K(v,w)-M/q\bigr)^2=qM-\sum_H M_H^2.
```

Fix b = ⌈δq⌉ and 0 < κ < 1. Allow Bᵣ to be chosen separately as the b least-covered mates for each r. If their unmarked sum is less than (1−κ)bM/q, Cauchy–Schwarz on Bᵣ costs at least κ²bM²/q² of the displayed sum of squares. Therefore the number of deficient admissible ratios is at most q²(qM−∑M_H²)/(κ²bM²), bounded in terms of δ and κ because M ≫δ q². In particular this argument averages over chart coefficients while leaving the original first mask in its prescribed position. An adversarial ratio can belong to this bounded set.

## Classifying exact line sums in characteristic five

For every e ≥ 3 and every admissible r, suppose a,b are functions on F× with values in F and every line L with nonzero mate u satisfies ∑ₓ∈ᴸ a(x) = b(u). Then b vanishes identically and a is the restriction to F× of a polynomial of total prime-coordinate degree at most three, with coefficients in F. Conversely all these functions give zero line sums. This includes functions with values in 𝔽₅. It rules out encoding a nonzero mate label exactly by summing arbitrary input labels. For e = 2 there is only one line at each nonzero mate and nonzero profiles do occur.

Every function on F× has a unique expansion in the powers xⁿ, 0 ≤ n ≤ q−2. All lines at u are the dilates uL of lines at one. Comparing coefficients as u varies, a nonzero coefficient of b would require an exponent n with a nonzero constant value c for ∑ₓ∈ᴸ xⁿ on all lines at one. The constant exponent gives sum five, hence zero. For n > 0 one would in particular have

```math
\sum_{j\in\mathbb F_5}(x+j)^n=c\,T_1(x)^n\qquad(x\notin\mathbb F_5).
```

Write s(n) for the sum of the base-five digits of n. In prime-field coordinates the left side has degree at most s(n)−4 because it is the fourth finite difference of xⁿ in direction one. The operator equality (shift−1)⁴ = 1+shift+⋯+shift⁴ holds in characteristic five.

Here is the degree of the right side. The function xⁿ has exact coordinate degree s(n). Its restriction to any linear hyperplane retains that degree whenever s(n) ≤ 4(e−1). To see this, the algebra of functions in prime-field coordinates Xᵢ has relations Xᵢ⁵ = Xᵢ. The top-degree algebra obtained from its degree filtration has relations Xᵢ⁵ = 0. Over F the conjugate linear coordinates Yᵢ(x) = x raised to 5ⁱ are a basis and obey these truncated-power relations as well. The leading monomial of xⁿ is ∏Yᵢ raised to nᵢ where nᵢ are the digits. A hyperplane has equation Tr(hx) = 0 with h ≠ 0, so every coefficient is nonzero in the Y-coordinates. Eliminate one Yᵢ by this equation. There is a surviving monomial exactly when the other e−1 digits have enough room below exponent five to absorb nᵢ, namely when s(n) ≤ 4(e−1). Its multinomial coefficient is nonzero since nᵢ ≤ 4, and different allocations yield different monomials. This argument applies to the restriction in the associated graded algebra because any e−1 remaining linear coordinates are independent on the hyperplane. The linear surjection T₁ onto its image hyperplane preserves the degree of any function on that image by existence of a linear section.

If four does not divide n, the proposed equality extends to the kernel 𝔽₅ with both sides zero. The degree comparison rules it out for s(n) ≤ 4(e−1). If four divides n, the left side equals −1 on the kernel and the right side is zero there. The difference would be minus the indicator of the kernel, of exact coordinate degree 4(e−1) as the product of e−1 independent zero-coordinate tests. This rules out s(n) < 4(e−1). Thus any survivor has h = q−1−n > 0 of digit sum at most four.

Rotating the digits replaces h by 5ʲh modulo q−1 and raises the putative constant value to a Frobenius power. For a chosen rotation write h′ for the positive representative. The reciprocal power sum below would be constant over q−5 values of z. The identity below makes the obstruction explicit. Each summand has a private pole because a numerator root of Rⱼ is ν−j with ν⁴ = r, and the four fourth roots are distinct multiples of ν by 𝔽₅×. Different slots have disjoint numerator roots since ν is outside 𝔽₅. None of these points is a denominator root. The reciprocal sum is therefore a nonconstant rational function of degree at most 20h′. Constancy on the finite parameter set would force 20h′ ≥ q−5.

```math
R_j(z)=\frac{(z+j)^4-r}{(z+j)^4-1},\qquad
\sum_{j\in\mathbb F_5}R_j(z)^{-h'}=c'\quad\text{would be required}.
```

There are at most four occupied digit positions. Rotating after a largest gap gives a representative h′ at most four times 5 raised to the power e−⌈e/4⌉. For e ≥ 9 this gives 20h′ < q−5. For e = 6, 7, 8, enumerating sums of at most four powers of five gives largest least orbit representatives 756, 3,256 and 16,276, respectively. Each meets the same strict bound. The candidate exponents in the three remaining dimensions are listed below. Exhaustive field arithmetic checks every allowed r, comparing the reciprocal sums across its lines at one. In each case no candidate gives a common nonzero value.

| Field size | Remaining reciprocal exponents | Ratios checked |
| -: | - | -: |
| 125 | 6, 7, 8, 11, 12, 16, 31, 32 | 93 |
| 625 | 31, 32, 36, 52, 56, 156 | 468 |
| 3,125 | 156 | 2,343 |

Finally, if the mate profile is zero, each active exponent of a must have ∑ⱼ(x+j)ⁿ zero for x outside 𝔽₅. For n ≥ 4 this polynomial has ordinary degree at most n−4 < q−5, so it vanishes identically. Its nonzero terms in the binomial expansion correspond to positive multiples k of four whose base-five digits are at most those of n. This follows from (1+X)ⁿ = ∏(1+X raised to 5ⁱ)ⁿⁱ in characteristic five. Such a k exists exactly when s(n) ≥ 4, because any four individual powers of five from the digits have sum divisible by four. Thus precisely the exponents with s(n) ≤ 3 remain. They are coordinate polynomials of degree at most three, and every cubic has zero fourth differences. This proves the classification.

## Finite checks and the remaining inference

The following first masks are explicit quadratic, cubic and quartic coordinate tests. The independent checks enumerate the complete lines in each direction in the first chart and enumerate all mate counts using dilation of the lines at one. The bottom fifth means the q/5 smallest nonzero-mate bins, counted with the twenty descriptions per line. At q = 125 each of these examples has bottom fifth zero.

| Field size | Coordinate degree | First mask size | Complete unmarked lines | Marked bottom fifth |
| -: | -: | -: | -: | -: |
| 625 | 2 | 364 | 1,932 | 2,300 |
| 625 | 3 | 374 | 1,656 | 1,660 |
| 625 | 4 | 354 | 1,237 | 920 |
| 3,125 | 2 | 1,874 | 50,844 | 143,460 |
| 3,125 | 3 | 1,859 | 39,861 | 104,300 |
| 3,125 | 4 | 1,819 | 32,499 | 80,080 |

The separate 1,155-point greedy first mask at q = 3,125 has only 2,781 complete lines. Checking all 2,343 admissible ratios at the original position gives between 1,218 and 1,408 empty nonzero mates per ratio. Every bottom-624 sum is zero when the second mask can depend on the ratio. The dual plane square sum is 16,412,045. The finite ratio bound uses the actual line count, so these results coexist with the asymptotic bounded-exception theorem. The verifier also checks degree reduction at all 625 ordered pairs over 𝔽₂₅ for s = 2, 3, 4, the split tensor coordinates and the specialization at each of the five poles. Run with standard Python 3. `fixed_mask_tail.py` *(external verifier script, not bundled in this repository)*

In the cubic construction, each retained six-point pattern has at most two owners at pair cap six, and there are O(q⁴) ambient patterns. The polynomial theorem supplies order q² marked patterns per row at every fixed common density when the first chart contains a dense subset cut out by boundedly many degree-four coordinate tests. This forces O(q²) such rows with arbitrary deletions in the sibling chart. The tests and bases may vary by row. In the general deletion problem the first mask can have unbounded complexity and the construction prescribes a particular ratio.

A sufficient next target is the weighted generalized von Neumann estimate below for arbitrary one-bounded functions. Here U⁵ is the additive Gowers norm on F, and the average omits d = 0. The estimate must hold uniformly in the prescribed admissible r, for some function ρ tending to zero at zero.

```math
\left|\mathbb E_{t,\,d\ne0} b(T_d(t))\prod_{j\in\mathbb F_5} f_j(t+jd)\right|
\le \rho\!\left(\min_j\|f_j\|_{U^5(F)}\right)+o(1).
```

To see sufficiency, approximate 1_A by its conditional expectation g on a bounded factor generated by prime-coordinate quartics so that the residual has U⁵ norm at most ε. The finite-field inverse theorem and the standard energy increment give this approximation. A large residual norm provides a quartic phase of positive correlation, and adjoining it increases the squared L² norm of the conditional expectation by a fixed amount. Characteristic five admits classical quartics at this degree. The proved factor theorem applies to g. Since 0 ≤ g ≤ 1 and its mean is at least δ, the set where g ≥ δ/2 has density at least δ/2, giving a uniform positive lower bound for D(g). Telescoping the five factors would cost at most 5ρ(ε)+o(1) by the proposed estimate. Choosing ε for this positive margin would prove the all-density lower tail. A proof for the residual of small U⁵ norm is still needed. [Tao and Ziegler, Theorem 1.9](https://arxiv.org/abs/0810.5527)

## Eliminating the mate mask from the remaining estimate

There is an explicit next reduction for the weighted norm estimate. Take two marked lines at the same mate with generators d and ℓ, fourth powers H = d⁴ and K = ℓ⁴, and gap h between their basepoints. For H ≠ K the three field elements (d,ℓ,h) determine both basepoints and the common mate uniquely. Indeed, subtracting the two chart equations gives t = ru+J. Substituting back gives

```math
J=\frac{h^5-Kh}{K-H},\qquad
u=\frac{(J^5-HJ)^{1/5}}{1-r},\qquad
t=ru+J,\qquad t'=t+h.
```

Here the fifth root is the inverse Frobenius in F. Substitution also proves the converse for every h. To see what this removes, put G(u) = q⁻¹ times the sum of ∏ⱼ fⱼ(t+jd) over marked descriptions at u. The supremum of the weighted average over |b| ≤ 1 is its normalized L¹ norm up to the factor q/(q−1) if d is sampled uniformly from F×. Since |G(u)| ≤ 1 at nonzero mates and |G(0)| ≤ 5, vanishing of this L¹ norm and of its squared L² norm are equivalent. Expanding the latter counts pairs of marked lines at a common mate. Pairs with H = K contribute O(1/q), as each marked line has at most twenty parallel descriptions with that mate. Contributions at u = 0 also total O(1/q).

Set Δᵥf(x) = f(x) times the complex conjugate of f(x+v). With t supplied by the preceding formula, the exact nonparallel part of the normalized squared L² norm is

```math
\frac{1}{q^3}\!\sum_{\substack{d,\ell\ne0\\d^4\ne\ell^4}}\sum_{h\in F}
      \prod_{j\in\mathbb F_5}\Delta_{\,h+j(\ell-d)} f_j(t+jd).
```

For each fixed d,ℓ,j, the increment h+j(ℓ−d) is uniform as h varies. The Gowers recursion gives that the sixteenth power of the additive U⁴ norm of Δᵥf, averaged over v, is the thirty-second power of the U⁵ norm of f. Thus a slot of small U⁵ norm typically has a derivative of small U⁴ norm. Cancellation in the displayed three-variable average is the missing inference. Its basepoint t depends on the same h that chooses the derivative. Bounding the derivative in a fresh uniform basepoint does not justify that inference. The verifier checks the parametrization and the resulting signed energy identity against all 216,000 nonparallel gap cases over 𝔽₂₅, across all 18 admissible ratios.

# Lower tails for fixed masks

For arbitrary fixed masks the asserted lower bound holds at every common density at least δ₀, the unique real root of 30δ³ − 55δ² + 38δ − 10, approximately 0.711546518. At every positive density, only a bounded number of translations of the first mask can have a substantial lower-tail deficit, even if the second mask is chosen after seeing the translation. This proves the fixed-position bound for pullbacks from any additive quotient with growing fibres. The all-density assertion for arbitrary fixed masks is open.

## The chart equations and the extremal second mask

Let F = 𝔽q, q = 5ᵉ, and let r be a non-fourth-power in F×. Two charts with coefficients h and h′ at the same height have row entries at⁵ + hbt + C and au⁵ + h′bu + C respectively. Put r = h′/h. Suppose two distinct original rows agree on all inputs of t + d𝔽₅ in the first chart. Subtract their two equations at t+d and at t. Their leading differences satisfy Δa·d⁵ + hΔb·d = 0. Two distinct owners have Δa ≠ 0, since otherwise Δb and their common-height scalar difference would both be zero. The row is determined by (a,b,C) at a fixed height, so the labels would coincide. Dividing by Δa, the intercept difference is determined by t⁵−d⁴t. The common input in the sibling chart is the unique u satisfying

```math
u^5-rd^4u=t^5-d^4t,\qquad u=T_d(t).
```

The left side is an additive bijection since its kernel is trivial. The map T_d is 𝔽₅-linear in t and has kernel d𝔽₅. It is constant on the geometric line, and two parallel lines have different mates. Changing the generator of the line multiplies d by an element of 𝔽₅×, preserving d⁴. The five possible basepoints and four possible generators give exactly twenty descriptions of each unmarked line. If there are several owners, the calculation for two owners gives the same u for each pair. Their output there also agrees.

Let N(A,B) denote the sum of mᵣ,ₐ(u) over u ∈ B. For |B| = ⌈δq⌉ the minimum is the sum of the ⌈δq⌉ smallest counts, including their multiplicities. Thus any lower bound uniform in B of that size proves the requested lower tail. Define D(A) = Eₜ,𝒹 ∏ⱼ1_A(t+jd), with all t,d ∈ F in this average. At density δ, choose a dimension n in which every set of density at least δ/2 contains an affine line, by density Hales–Jewett. A random affine n-flat has expected red density at least δ, so at least a fixed fraction of such flats have density at least δ/2. Double counting their lines gives D(A) ≥ dδ > 0 for all sufficiently large e. The diagonal d = 0 contributes at most 1/q. [Density Hales–Jewett theorem](https://arxiv.org/abs/0910.3926)

## A localized one-point incidence bound

For any additive subgroup H ≤ F, any C ⊂ F and any B ⊂ F×, put η = |H|/q and β = |B|/q. The following estimate has an absolute error constant, independent of the subgroup and of r.

```math
q^{-2}\sum_{t\in C}\sum_{d\in H\setminus\{0\}}1_B(T_d(t))
=\eta\,\frac{|C|}{q}\,\beta+O(q^{-1/4}).
```

For u ≠ 0 write K_H(t,u) for the number of generators on the left mapping t to u. At t = u or t = ru it is zero. Else write d = (t−u)w. The equation becomes w⁴ = (t−u)/(t−ru) and K_H counts these roots weighted by 1_H((t−u)w). For a single u this degree-four cover of the t-line is geometrically irreducible, branched at u and ru. For u,v with the four branch points u,ru,v,rv distinct, the two covers together give a geometrically irreducible degree-sixteen curve. Over the algebraic closure, the two classes are independent modulo fourth powers, as seen from the valuations at their private zeros. The curve is tamely ramified at four points and its smooth projective model has genus nine by Riemann–Hurwitz.

Expand 1_H(x) as η times the sum of the additive characters with frequency in H⊥, using the absolute trace pairing. The coefficients have total absolute value one. The trivial characters in the joint count give q + O(√q) points before multiplication by η². For any nontrivial frequency pair the phase is a linear combination of (t−u)wᵤ and (t−v)wᵥ. If the coefficient of the first is nonzero it has a simple pole above t = ru, while the second term is regular there. The other case uses rv. All degrees and the genus are bounded. The Weil–Bombieri character-sum bound therefore gives O(√q) for each nontrivial phase. Omitting branch points and points at infinity costs O(1). The same argument with a single cover gives EₜK_H(t,u) = η + O(q⁻¹ᐟ²). Hence for generic u,v the centered product has mean O(q⁻¹ᐟ²). Only O(q) ordered pairs of nonzero mates have coincident branch points, and the kernels are bounded by four. Cauchy–Schwarz in t now gives the displayed estimate against arbitrary C. [Rational character sums on curves, Theorem 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.68/LIPIcs.ICALP.2026.68.html)

## Three moments of the missing inputs

Fix a small ε > 0. There is an affine subspace V = x₀+H of codimension at most ⌈2/ε⌉ on which A has density at least δ and the complement C = V ∖ A has every nonconstant normalized additive Fourier coefficient at most ε in modulus. Indeed, if a coefficient exceeds ε, the densities of A on the five parallel hyperplane cosets have mean α and mean absolute deviation greater than ε. Some exceeds α+ε/2. Iterate until this increment is unavailable. For a fixed ε the dimension of the final H tends to infinity with e.

Sample t uniformly in V and d uniformly in H, allowing d = 0 in the moments. Let X count the missing slots among t+jd for j ∈ 𝔽₅, with repetitions when d = 0. Write γ = |C|/|V|. Let b = 1 when d ≠ 0 and T_d(t) ∈ B, and put b = 0 otherwise. A single slot is uniform on V and two distinct slots are independent. For three distinct slots the Fourier expansion of their joint C-test has main term γ³. Each other term contains three nonzero frequencies in fixed nonzero ratios. Bounding one coefficient by ε and applying Parseval to the other two bounds their total contribution by ε. The localized incidence estimate, applied after replacing t by t+jd within V, supplies the mixed first moment. Uniformly in B and r,

```math
\begin{aligned}
\mathbb E X&=5\gamma,&\mathbb E\binom X2&=10\gamma^2,&\mathbb E\binom X3&=10\gamma^3+O(10\epsilon),\\
\mathbb E b&=\beta+o_\epsilon(1),&&\mathbb E[bX]&=5\beta\gamma+o_\epsilon(1).
\end{aligned}
```

The incidence error after normalization is at most a constant times q⁻¹ᐟ⁴/η² and tends to zero for fixed ε. The following pointwise certificate holds for all twelve choices of X ∈ {0,…,5} and b ∈ {0,1}. It can be checked by substitution.

```math
b\,1_{\{X=0\}}\ \ge\ -\tfrac23 X+\binom X2-\binom X3+b(1-X/3)+3\,1_{\{X=5\}}.
```

Discarding the last positive term first, the main lower bound is F(γ,β) = β − (10+5β)γ/3 + 10γ² − 10γ³. It decreases in γ, since 20γ−30γ² ≤ 10/3, and increases in β for γ < 3/5. For δ > δ₀ this yields

```math
F(\gamma,\beta)\ \ge\ F(1-\delta,\delta)
=\frac{30\delta^3-55\delta^2+38\delta-10}{3}>0.
```

The polynomial is strictly increasing, since its derivative is positive on the real line. Choose ε small compared with the last positive margin and then e large enough for the localized incidence error. At least a positive fraction of |V|² ordered pairs contribute to N(A,B). Since V has bounded codimension, this is a positive fraction of q². For orientation, the main fraction on V is at least 7/96 at δ = 3/4 and 5/1029 at δ = 5/7, before the error terms.

At δ = δ₀ retain the last term of the certificate. Write γ₀ = 1−δ₀. When γ ≤ γ₀/2 the polynomial already has a strict positive margin. When γ ≥ γ₀/2, density Hales–Jewett on V gives a positive lower bound for Pr(X=5) depending only on γ₀. Choose ε after taking the smaller of these two margins. This proves the endpoint. The argument also tolerates a sufficiently small, unspecified decrease of δ below δ₀ by continuity. It gives no claimed numerical improvement below δ₀.

## An exact second moment over translations

For any collection of M unmarked lines in F, let M_D count its lines of direction D = d𝔽₅. For s,u ∈ F let nₛ(u) count the translated lines L+s with mate u. If the chosen lines are precisely the lines contained in A, then 20nₛ(u) is the marked count at u for (A+s) ∖ {0} whenever u ≠ 0. Indeed a line through zero has mate zero, so deleting zero from a translated mask changes only that bin. In this case M = (q²D(A)−|A|)/20.

A line of direction D and mate u moves to the mate u+T_D(s), where T_D = T_d is independent of the generator. For D ≠ E the additive map T_D−T_E is bijective. If T_D(x) = T_E(x) = v, subtracting the chart equations gives x = rv. Substitution gives x⁵ = v⁵, hence x = v = 0 since r ≠ 1. Two distinct parallel lines therefore never collide after translation, while each ordered pair of lines in distinct directions collides at precisely one s. Diagonal pairs contribute once for each s. Counting these ordered pairs gives both identities below.

```math
\sum_{s,u} n_s(u)^2=qM+M^2-\sum_D M_D^2,\qquad
\sum_{s,u}\left(n_s(u)-M/q\right)^2=qM-\sum_D M_D^2.
```

This argument uses the same second-moment principle as the finite-plane point–line incidence identity of Murphy and Petridis. The bijective differences above make it apply to the mate maps of these charts. [Murphy and Petridis, A point-line incidence identity in finite fields](https://arxiv.org/abs/1601.03981)

For each s allow an arbitrary choice Bₛ ⊂ F× of b mates, with β = b/q. Call s deficient if the unmarked count on Bₛ is less than (1−κ)βM, for 0 < κ < 1. Apply Cauchy–Schwarz at s to the centered mate counts and to 1_Bₛ−β. The squared norm of the latter on F is b(1−β). Summing the first norm over deficient s gives

```math
\#\{s\ {\rm deficient}\}\le
\frac{q^2(1-\beta)(qM-\sum_D M_D^2)}{\kappa^2 b M^2}
\le \frac{(1-\beta)q^2}{\kappa^2\beta M}.
```

For A of density at least δ and b = ⌈δq⌉, one has M ≫δ q² in sufficiently large fields. Taking Bₛ to be the b smallest bins gives at most Oδ,κ(1) exceptional translations, independent of r and q. For example, taking κ = 1/2 gives a marked lower tail of at least 10βM at every other translation. The prescribed origin can belong to this exceptional set.

## What simultaneous poor coverage forces on the first mask

If an additive subgroup U fixes A, then nₛ = n₀ for s ∈ U. Applying the identity just to those shifts gives the following discrepancy estimate for any B ⊂ F× of density β. Adding or removing zero from an entire periodic mask leaves every nonzero bin unchanged.

```math
\left|\frac{N(A,B)}{q^2}-\frac{20\beta M}{q^2}\right|
\le \frac{20\sqrt{\beta(1-\beta) M}}{q\sqrt{|U|}}.
```

Consequently every first mask pulled back under a surjective 𝔽₅-linear map P with growing kernel satisfies the original bound against every dense second mask. This allows the dimension of the quotient and its retained set to vary without restriction. For an exact pullback P⁻¹(S), ordinary progression density is exactly D(S) on the quotient because (P(t),P(d)) is uniform there.

More generally |N(A+s,B)−N(A,B)| ≤ 5q |(A+s) △ A|, where the masks can be taken on F and the mate set avoids zero. A changed marked line must change at some one of its five slots, and fixing that slot and d determines t and u. Suppose the prescribed-position count is o(q²) on a sequence at common density δ. Choose dδ as in the ordinary progression estimate. For all large q one has 20βM ≥ δdδ q²/2. It follows, for example, that only Oδ(1) shifts s can satisfy |(A+s) △ A| ≤ δdδ q/40. Each such shift would otherwise be deficient at κ = 1/2, even against the same original second mask. This is a structural condition on any asymptotic counterexample.

## Reproducing and lifting the finite obstruction

Take K = 𝔽₃₁₂₅ represented by X⁵+4X+2 over 𝔽₅ and r its primitive element X. The deterministic greedy example has |A₀| = 1,155, |B₀| = 624 and N(A₀,B₀) = 0. Exhaustion of the 97,344 candidate unmarked lines at B₀ confirms this. Direct enumeration of the ordinary red lines gives M = 2,781, ∑ᴰM_D² = 12,541 and 20M+|A₀| = 56,775 marked ordinary progressions with d = 0 included. Independent enumeration over all 3,125 shifts and all mates gives ∑ₛ,ᵤ nₛ(u)² = 16,412,045, exactly the predicted value.

For the fixed B₀ the marked counts at red shifts encoded by 0, 1, 5, 25, 125, 625 are respectively 0, 11,620, 10,700, 11,300, 10,660 and 10,920. The sorted lower tail with b = 624 is zero at all 3,125 shifts. Each shift misses between 1,202 and 1,408 nonzero mates. In this one field M < q. The bounded-exception theorem uses M ≫δ q² as q grows and gives no contradictory finite bound here.

Let F be the degree-n extension of K, of order 3,125ⁿ, and lift A₀ through the relative trace P from F onto K. Its kernel has size 3,125 to the power n−1. For every sequence of admissible ratios and any second masks of density tending to 624/3,125, the discrepancy estimate gives the following strictly positive limiting marked count, including when the second mask is the trace pullback of B₀.

```math
\lim_{n\to\infty}\frac{N(P^{-1}A_0,B)}{|F|^2}
=\frac{624}{3125}\,\frac{56775}{9765625}
=\frac{1417104}{1220703125}=0.0011608915968.
```

## A nonlinear lift through many coordinate copies

The collision identity also rules out forming a dense counterexample by taking a threshold of independent copies of the finite mask. First, for any S ⊂ F of L ≥ 1 translations, suppose |A △ (A+s)| ≤ τq for every s ∈ S. Compare the marked count at zero to the average count over S, with B fixed. The cost of that comparison is at most 5τq² by the five-slot estimate. Apply Cauchy–Schwarz over S and the mate bins, then the exact second moment, to obtain the following inequality simultaneously for every B.

```math
\left|\frac{N(A,B)}{q^2}-\frac{20\beta M}{q^2}\right|
  \le 5\tau+\frac{20\sqrt{\beta(1-\beta)M}}{q\sqrt L}.
```

Fix a finite field K of characteristic five and a nontrivial mask A₀ ⊂ K of density p. Identify the degree-n extension of K additively with Kⁿ in any K-basis. For fixed real z, place x in Aₙ when at least kₙ of its n coordinates belong to A₀, where kₙ is the ceiling of np+z√(np(1−p)). Zero may be omitted. Write Φ for the standard normal distribution function and α = 1−Φ(z). The red density tends to α. Shifting a single coordinate can change the threshold decision only when exactly kₙ−1 of the other coordinates pass. The maximum point mass of Binomial(n−1,p) is Oₚ(n⁻¹ᐟ²), by Stirling’s formula. Taking one nonzero shift on each of the n coordinate axes gives L = n and τ = Oₚ(n⁻¹ᐟ²), uniformly in the field representation. Removing zero costs at most two extra points in each symmetric difference.

For uniform independent t,d in Kⁿ, the five indicators 1_A₀(tᵢ+jdᵢ) in coordinate i have common mean p and variance p(1−p). Every distinct pair is independent since the corresponding two linear forms are invertible coordinates on K². The resulting five-dimensional indicator vectors are independent across i. The multivariate central limit theorem gives five independent standard normals for the standardized slot totals in the limit. The boundary of their threshold event has probability zero, hence D(Aₙ) → α⁵. Removing zero from Aₙ changes D by at most 5/|F|.

Therefore for any admissible ratios and any sequence of second masks with densities tending to β, the normalized marked count tends to βα⁵. With z = 0 and β = 1/2 the limit is 1/64. This holds in particular for a threshold lift of the 1,155-point first mask at q = 3,125, even if the second mask is chosen independently at every extension to minimize coverage.

## Changing the basis while fixing the origin

Even lifts with no approximate additive periods fail in a typical field basis. Fix a finite base field K of characteristic five. Let F/K grow, let g be uniform in the invertible K-linear maps of F, and let A ⊂ F× be arbitrary, with no restriction on its coordinate complexity. For each given admissible r one has the following estimate, uniform in r and A. The supremum is inside the expectation, so the second mask may depend on the observed basis.

```math
\mathbb E_g\ \sup_{B\subseteq F^\times}
\left|\frac{N(gA,B)}{q^2}-\frac{|B|}{q}D(A)\right|^2
=O_K(q^{-1}).
```

In particular, at positive density the proportion of bases where the fixed-mask lower tail fails by a fixed positive amount is O_K,δ(1/q). Every map used here fixes zero. Arbitrary coordinate templates, including binary parity functions of many copies of the original finite mask, must be placed in an exceptional basis to yield an asymptotic counterexample for a prescribed ratio. The bound holds for each given ratio with the same constant.

Fix a nonzero mate u. Its ℓ = (q−5)/20 lines are parametrized by z = (t−u)/d outside 𝔽₅, where d = u(1−r)/(z⁵−z). Each contributes twenty parameters. Given one of its inputs t, the only possible direction satisfies d⁴ = (t−u)⁵/(t−ru), with no solution at t = ru. Therefore the lines at u are disjoint. Each direction also supplies at most one such line.

For K = 𝔽₅ each line spans a two-dimensional linear space through zero. At most thirty lines in the fibre have spans meeting the span of a given line in a nonzero vector. Indeed there are six one-dimensional spaces in that plane. For a representative x of one of them, a different span can contain x either because its direction is x𝔽₅ or because its affine line contains one of the four nonzero multiples of x. Each possibility gives at most one line. In the field of the greedy example, the verifier checks all 156 lines at pin one. Including the diagonal, their span overlaps number 1,028 ordered pairs, ranging from 3 to 14 per line.

For a general fixed K, discard the O_K(1) lines with t,d dependent over K. Writing t = cd for c ∈ K produces a polynomial in d of degree at most five and nonzero constant term u⁵. Next fix any nonzero x and ask how many line spans can contain it. Write x = a t+b d with a,b ∈ K. If a = 0 then b fixes the generator d and hence at most one line. Otherwise set y = x/a and c = b/a. Substituting t = y−cd into the mate equation gives

```math
u^5-rd^4u=y^5-y d^4+(c-c^5)d^5.
```

This polynomial condition on d cannot hold identically since its constant and fourth-degree coefficients would give y = u = ru. For each (a,b) it has at most five solutions. There are only O_K(1) nonzero x in a fixed two-dimensional K-plane. Thus at most O_K(1) other line spans meet that plane. All but O_K(q) ordered pairs in a pin fibre have combined span of dimension four over K.

For a line with independent t,d, the pair of coordinates g⁻¹(t),g⁻¹(d) is a uniform ordered K-independent pair. Unconditioned uniform pairs fail independence with probability O_K(1/q), so the chance that its five points belong to gA is D(A)+O_K(1/q). For a pair of lines with combined span of dimension four, the four coordinates are uniform conditional on independence. Four independent uniform field elements fail that condition with probability O_K(1/q). Their two red-line tests have unconditioned joint mean D(A)². The O_K(q) exceptional ordered line pairs in the fibre have bounded indicators. Summing the first and second moments therefore gives E_g(n_gA(u)−ℓD(A))² = O_K(q) uniformly in u.

Sum this bound over the q−1 nonzero mates and apply Cauchy–Schwarz to the sum of the deviations on B. Multiplying by twenty converts the unmarked count into N. Since 20ℓ/q = 1−5/q, replacing the normalized centre by (|B|/q)D(A) costs at most 5/q. This proves the stated estimate. Its use for the gap at the origin is to exclude counterexamples stable under a positive fraction of origin-preserving changes of basis.

## A second obstruction tested by exact arithmetic

Five independent fair binary indicators of missing slots can have a mate indicator equal to their sum modulo two. It is then independent of any four slots and is zero when all five slots are present. Thus even independence of every four-slot marginal would leave a gap at density one half. To test whether a genuine field mask has this mechanism, ask if a binary function a on F× can have its sum over each line determined solely by the nonzero mate.

With g primitive in F×, let P_L be the sum of the monomials of degrees log_g(x) over the five x of each line L at mate 1. The binary equations for a pin u are the cyclic translates of the differences between the equations at pin 1. In the ring 𝔽₂[X]/(Xᵠ⁻¹−1), their common kernel has dimension deg gcd(Xᵠ⁻¹−1, P_L−P_L₀ over L). Reversing the cyclic coordinates to convert correlation to multiplication preserves the dimension. This also follows by noting that their generated ideal is the gcd ideal and that its annihilator has the displayed dimension.

To enumerate L, put z = (t−1)/d outside 𝔽₅, d = (1−r)/(z⁵−z), and t = 1+zd. The equivalent parameters are (z+j)/a for j ∈ 𝔽₅ and a ∈ 𝔽₅×. In polynomial-basis coordinates choose constant digit zero and first nonzero higher digit one. The verified dimensions, with multiplicities over all allowed ratios, are as follows.

| Field size | Dimension of binary solution space | Number of ratios |
| -: | -: | -: |
| 25 | 24 | 18 |
| 125 | 1 | 92 |
| 125 | 2 | 1 |
| 625 | 1 | 468 |
| 3,125 | 1 | 2,343 |

In particular, constants exhaust the binary solutions in the field of the 1,155-by-624 example. The calculation excludes this exact parity mechanism there. Its range is finite. Run `python3 fixed_mask_tail.py` with standard Python to regenerate the masks, verify the pointwise inequality, check the line equations in the small field, compute the collision sums and exhaust the binary equations. `fixed_mask_tail.py` *(external verifier script, not bundled in this repository)*

## Cap six and the inference still needed

A single retained chart line fixes at most one line-and-mate pattern for its owners. For two or more owners the chart equation fixes both the mate and their common output. A retained six-point pattern belongs to at most two rows, since at cap six three owners would have precisely those six points as every pair intersection. The ambient chart plane F² has at most q²(q²−1)/20 unmarked affine 𝔽₅-lines. Thus ≥c q² marked configurations on each of n rows give n = O_c(q²), including rows with different masks. The same conclusion holds for a whole family if a fixed positive fraction of its rows qualify. The project’s fixed-leading-coordinate deletion with two common markers removed attains q².

The high-density result therefore proves this quadratic cap-six bound when a common-height chart pair on those rows retains both densities at least δ₀. The growing-period result proves it at any fixed positive density when the first mask on those rows has a period subgroup of uniformly growing size, allowing a single omitted zero. The earlier arbitrary-deletion retention estimate gives a lower bound of 1/50−ε in each individual chart outside Oε(q²) rows, so neither conclusion settles arbitrary deletions. A fixed-mask theorem at one common density strictly below 1/50 would suffice for that application.

For the gap in the collision argument, fix B of size ⌈δq⌉ and choose as an abstract collection every geometric line whose original mate lies outside B. There are order q² such lines for fixed δ < 1 since each nonzero mate has (q−5)/20 lines. Its count on B is exactly zero at s = 0 and it obeys both collision identities. For the actual problem the collection must contain exactly the lines spanned completely by a single dense input set A. The inference still missing is that such a collection cannot put o(q²) lines on a positive-density B at the prescribed origin along an unbounded sequence. Equivalently, seek ε > 0 depending only on δ such that at most (δ−ε)q nonzero mates have fewer than εq marked red descriptions. Each mate has at most q−5 descriptions, so a positive lower tail also implies such a bound after reducing ε. The preceding restrictions show that it suffices to resolve this for masks with only boundedly many approximate additive periods at the stated tolerance.

A specific sufficient estimate is the following fixed-position second moment for the full lines of A, uniformly in r and dense A. In its expansion the off-diagonal terms are pairs of complete red lines with the same mate, which are disjoint at every nonzero mate. If the lower tail were o(q²) on b = βq pins, Cauchy–Schwarz on their indicator would instead force a positive normalized second moment of at least β(M/q²)²/(1−β)−o(1). The exact translated identity controls its sum over shifts but gives no decay for the single term s = 0. This isolates the ten-input correlation that the next proof would have to estimate.

```math
q^{-3}\sum_{u\in F}\bigl(n_0(u)-M/q\bigr)^2=o_\delta(1).
```

# Dense masks and the point forced by an affine line

25 November 2026. A full line of five retained inputs in one chart of the cubic construction determines a sixth point in the other chart of the same height. The main result here permits the retained inputs in one chart to be defined by a fixed number of polynomial trace tests of any fixed degree, and permits an arbitrary dense set of inputs in the other. At cap six, a three-sunflower-free deletion with these properties has O(q²) rows. A fixed leading-coordinate subfamily attains q² with all public chart inputs retained. In characteristic three the same theorem gives a four-point test. The proof also gives a separate bound with the first mask completely arbitrary. Its line mates meet every sum of two dense sets and almost every additive translate of any dense set.

## Lines with a prescribed mate

Let F = 𝔽q with q = pᵉ for a fixed odd prime p and e ≥ 2, and take r ∈ F× outside the subgroup of (p−1)st powers. In the construction r is the ratio of the two chart coefficients at one height. A line whose inputs are t + jd for j ∈ 𝔽p and d ≠ 0 forces its owners to agree at input u in the other chart. Write u = T_d(t). The map T_d is 𝔽p-linear, its kernel is d𝔽p, and the equation below determines it uniquely because the left side has zero kernel.

```math
u^p-rd^{p-1}u=t^p-d^{p-1}t.
```

Write π_A(u) for the fraction of the lines with nonzero mate u whose p inputs all belong to A ⊂ F. Write D(A) for the ordinary progression density Eₜ,𝒹 ∏ⱼ1_A(t+jd), including d = 0. For |A| ≥ δq the density Hales–Jewett theorem and averaging over fixed-dimensional affine subspaces give D(A) ≥ c(p,δ) > 0 for all sufficiently large q. The estimate is uniform in A. [Density Hales–Jewett theorem](https://arxiv.org/abs/0910.3926)

Fix u ≠ 0. Set z = (t−u)/d. As z runs through F outside 𝔽p, there is one description of a line with marked first input and marked generator for each z. Explicitly,

```math
d=u g(z),\quad t=u f(z),\quad g(z)=\frac{1-r}{z^p-z},\quad f(z)=1+z g(z),\quad \frac{t+jd}{u}=\frac{(z+j)^{p-1}-r}{(z+j)^{p-1}-1}.
```

Conversely every marked line with this mate gives back its z. Its inputs avoid zero. Each unmarked line has p(p−1) descriptions, hence there are exactly (q−p)/(p(p−1)) lines at u. These lines are disjoint as sets of inputs. For a given t and u, the value of d raised to p−1 is forced by (t−u)ᵖ/(t−ru). If the denominator vanishes there is no solution for u ≠ 0. All possible d then give the same direction and the same line.

This yields a sharp limitation on any estimate uniform in every mate for arbitrary A. One can omit one input of each line at a chosen u, leaving q−(q−p)/(p(p−1)) inputs and no complete line at that u. This is the largest such mask when the unused zero input is allowed. In the opposite direction, a Bernoulli mask of fixed density α gives a binomial count at each nonzero u because its lines are disjoint. Chernoff’s inequality and a union bound show that, with probability tending to one, π_A(u) = αᵖ + Oₚ(√(log q/q)) simultaneously for all nonzero u.

## Polynomial tests on the inputs of the line

Let A be specified by membership of (Tr H₁(x),…,Tr H_M(x)) in some subset of 𝔽pᴹ, where the Hᵢ are ordinary polynomials over F of degrees at most D and Tr is the absolute trace. The coefficients, the accepted trace vectors and r may all depend on q. For D ≥ 1 and q larger than D, there is a set E ⊂ F× satisfying the following estimates, with constants in the error depending only on p. Any positive-density subset of this form contained in a larger mask gives the corresponding lower bound for that larger mask.

```math
|E|\le p^{pM}D^2,\qquad \pi_A(u)=D(A)+O_p\!\left(\frac{p^{pM}D}{\sqrt q}\right)\quad(u\in F^\times\setminus E).
```

The exceptional set can be taken empty when every exponent in the trace polynomials, after removing factors of p, has base-p digit sum at most p−1. In particular it is empty for all tests of degree at most 2p−2. Thus characteristic five covers degrees through eight at every nonzero mate, and characteristic three covers degrees through four. For a fixed number of tests and degrees o(√q), the displayed general estimate still reaches every dense mate set.

To prove the estimate, expand the joint test at the p points by the characters of (𝔽p)ᵖᴹ. There are pᵖᴹ characters, each with coefficient of modulus at most one. Inside a trace, a monomial of degree pk with coefficient a can be replaced by one of degree k with coefficient a raised to 1/p. After repeating this reduction, the phase for one character is an additive constant plus the trace of a sum of homogeneous pieces in the two variables t,d. Each nonzero piece is of the form

```math
H_n(t,d)=\sum_{j\in\mathbb F_p} c_{n,j}(t+jd)^n,\qquad 1\le n\le D,\quad p\nmid n.
```

If there is no nonzero piece, the character takes the same constant in both counts. In the ordinary plane, choose a direction on which the highest nonzero homogeneous part does not vanish and sum along its parallel lines. The one-variable Weil bound gives O(D/√q) for the normalized nonconstant character average, since that leading degree is prime to p.

For a nonzero homogeneous piece, Rₙ(z) = Hₙ(f(z),g(z)) is nonconstant. Indeed, f/g = P(z) = (zᵖ−rz)/(1−r) and 1/g = R(z) = (zᵖ−z)/(1−r). Constancy of Rₙ would imply Hₙ(P(z),1) = cR(z)ⁿ. The choice c = 0 forces Hₙ = 0. Otherwise translate z by a nonzero ν in the algebraic closure with νᵖ⁻¹ = r. The polynomial P is unchanged, while R(z+ν) = R(z)−ν. Those two nth powers have different zeros. This proves the assertion.

Each Rₙ is regular at infinity and has poles only at s ∈ 𝔽p of order at most D. On fixing u, the full nonconstant part is ∑ₙuⁿRₙ(z). Choose a nonzero Laurent coefficient from some Rₙ at a pole s, and write its pole order as k₀pʲ with p ∤ k₀. Denote by bₙ,ₖ the coefficient of (z−s)⁻ᵏ. In an additive character a term b/(z−s)ᵏᵖ can be replaced by b¹ᐟᵖ/(z−s)ᵏ. Put J = ⌊logₚD⌋. Raising the reduced coefficient at order k₀ to the pᴶ power yields the polynomial in u

```math
\sum_{n,j:\,k_0p^j\le D} b_{n,k_0p^j}^{\,p^{J-j}}\,u^{\,np^{J-j}}.
```

This polynomial is nonzero. Its exponents are distinct because the n are prime to p, and at least one chosen coefficient is nonzero. Its degree is at most Dpᴶ ≤ D². Outside its roots the reduced rational function has a pole of order prime to p. The Weil–Bombieri bound for additive character sums on the line gives Oₚ(D/√q). The normalization excludes the p points of 𝔽p, which changes the average by Oₚ(1/q). Taking the union over characters proves the general estimate. [Rational-function bound, Theorem 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.68/LIPIcs.ICALP.2026.68.html)

For the assertion at every u, let n be the highest surviving degree and let w ≤ p−1 be its digit sum. At a possible pole s ∈ 𝔽p the coefficient of order n is a nonzero scalar times ∑ⱼ cₙ,ⱼ(s+j)ⁿ = ∑ⱼ cₙ,ⱼ(s+j)ʷ. If this vanished for all s, the polynomial of degree at most w on the right would be zero. Its coefficients would give ∑ⱼ cₙ,ⱼjᵐ = 0 for 0 ≤ m ≤ w. Every nonzero binomial coefficient in (t+jd)ⁿ uses an exponent k whose base-p digits are bounded by those of n. Thus jᵏ = j raised to the digit sum of k, and that sum is at most w. It follows that Hₙ = 0, a contradiction. The full order-n pole at some s survives all lower-degree terms and has order prime to p for every u ≠ 0.

## The first degree where a single mate can change the density

The threshold 2p−2 is sharp for agreement with ordinary progression density at every mate. In the full (t,d)-plane the defining relation already has degree p. Tests on the individual inputs xⱼ = t+jd first produce the following exceptional trace mask at degree 2p−1. Fix a nonzero mate v and write

```math
H_v(X)=X^{2p-1}-v^p X^{p-1}+rv X^{2p-2}.
```

On every line pinned at v, ∑ⱼHᵥ(xⱼ) = 0 in F. Indeed, if h = dᵖ⁻¹ and C = tᵖ − ht, then xⱼᵖ = C + hxⱼ. Summing powers gives ∑xⱼᵖ⁻¹ = −h, ∑xⱼᵖ = 0, ∑xⱼ²ᵖ⁻² = −h² and ∑xⱼ²ᵖ⁻¹ = −hC. The third equality follows by expansion since the binomial coefficient of index p−1 in degree 2p−2 vanishes modulo p. With C = vᵖ−rhv these identities give the stated zero.

On the ordinary plane the vector (Tr Hᵥ(xⱼ))ⱼ is equidistributed on 𝔽pᵖ up to Oₚ(q⁻¹ᐟ²) per cell. For every nonzero vector of character coefficients cⱼ the leading homogeneous part of degree 2p−1 is nonzero. Its first p binomial coefficients are nonzero and the Vandermonde matrix on 𝔽p is invertible. The high-degree term thus gives the ordinary-plane character bound.

At the specified mate v the same vector is equidistributed, with the same error order, on the hyperplane of vectors with coordinate sum zero. Here is a check of all its characters. Put Mᵢ = ∑ⱼcⱼjⁱ. When M₀ or M₁ is nonzero, at some s ∈ 𝔽p the highest pole of order 2p−1 survives because ∑ⱼcⱼ(s+j)²ᵖ⁻¹ = sM₀+M₁. Otherwise use xⱼᵖ = C+hxⱼ and C = vᵖ−rvh to rewrite Hᵥ(xⱼ) = hC + h²xⱼ + rvC xⱼᵖ⁻². Only the last term survives upon summing against the cⱼ. If the cⱼ are not constant, ∑ⱼcⱼ(t+jd)ᵖ⁻² is nonzero, since the moments through p−2 have as their common nullspace exactly the constants. It has a pole of full order p−2 somewhere by the low-degree argument. There C has a pole of order p−1. Their product has pole order 2p−3, prime to p for p ≥ 5. At p = 3 the conditions M₀ = M₁ = 0 already imply constant coefficients. This proves cancellation for every nonconstant coefficient vector, while the sum identity treats all the constant vectors.

For a single trace cell A, ordinary density D(A) is p⁻ᵖ + Oₚ(q⁻¹ᐟ²), while π_A(v) is p¹⁻ᵖ + Oₚ(q⁻¹ᐟ²). Choosing instead the complement of one trace cell gives a pinned deficit of (p−1)/pᵖ + Oₚ(q⁻¹ᐟ²) relative to the ordinary density. Indeed, among p-tuples omitting one symbol there are ((p−1)ᵖ−(p−1))/p with sum zero. This identifies the first degree where pointwise agreement can fail for the row masks themselves. It is nine in characteristic five and five in characteristic three.

## Arbitrary line masks and additive Fourier coefficients of their mates

Now let A be arbitrary. Put L_A(u) = q⁻¹∑ₜ,𝒹 1{d ≠ 0, T_d(t) = u} ∏ⱼ1_A(t+jd). Its mean is D(A)−|A|/q². At u ≠ 0 it equals (1−p/q)π_A(u). The zero mate accounts for only Oₚ(1/q) in normalized averages. For ψ(x) = exp(2πi Tr(x)/p), use the normalized Fourier coefficient f̂(w) = Eₓ f(x)ψ(−wx). For every nonzero w, uniformly in A and r,

```math
|\widehat{L_A}(w)|\le C_p q^{-1/2^p}.
```

The proof works with different functions fⱼ of modulus at most one at the p line inputs. Write Φ(x) = xᵖ and use the trace pairing to take adjoints. Since T_d(t) = dT₁(t/d), the coefficient of t in the character ψ(wT_d(t)) is k(d) = K(d)/d, where K(d) = T₁\*(wd) is additive in d. For a useful algebraic description put V = (Φ⁻¹−rI)⁻¹(wd) and Y = Φ⁻¹V. Then K(d) = (Φ⁻¹−I)V, so

```math
V=\frac{wd-K(d)}{1-r},\qquad Y=wd+rV,\qquad Y-rY^p=wd.
```

Apply Cauchy–Schwarz once for each j along translations (t,d) ↦ (t−jh,d+h). At that step the jth input and its previously shifted copies stay fixed, so their bounded factors drop out. Equivalently, average over the fibres of t+jd, apply Cauchy–Schwarz, and expand the square with a new uniform shift h. After p steps the original absolute average raised to 2ᵖ is bounded by the average of the alternating product of 2ᵖ translates of the mate phase, taken to be zero when its direction is zero.

Let sω = ∑ⱼωⱼhⱼ and εω = (−1) to the power ∑ωⱼ. The new directions are d+sω. The shifts sω are distinct except on at most Oₚ(1/q) of all choices of h, by the union bound on their nontrivial linear equalities. For fixed shifts and d with all new directions nonzero, the average over t vanishes unless ∑ω εω k(d+sω) = 0. By additivity of K this says K(d)S(d) + U(d) = 0, where

```math
S(X)=\sum_\omega \frac{\epsilon_\omega}{X+s_\omega},\qquad U(X)=\sum_\omega \frac{\epsilon_\omega K(s_\omega)}{X+s_\omega}.
```

Distinct poles give S ≠ 0, so its zeros cost Oₚ(1) values of d. Else K(d) = −U(d)/S(d). Insert this rational function into the formulas for V and Y. The resulting rational function Y(X) cannot satisfy Y(X)−rY(X)ᵖ = wX identically. A finite pole persists under the pth power, and a polynomial of positive degree would give a left side of degree divisible by p. A constant also fails since w ≠ 0. On clearing denominators the nonzero polynomial has degree bounded in terms of p alone. Only Oₚ(1) further d survive. This proves the stated Fourier bound after taking the 2ᵖth root.

Two consequences hold for an arbitrary fixed A of density at least δ. First, any B of density at least δ with Fourier ℓ¹ norm growing more slowly than q raised to 1/2ᵖ has at least c(p,δ)q² marked configurations for all large q. More generally this holds when B contains C+D for any two sets each of density at least δ. The normalized convolution 1_C ∗ 1_D is supported on B, has mean at least δ², and has Fourier ℓ¹ norm at most one by Cauchy–Schwarz. This also covers a translate of such a sumset. A bounded number of affine trace conditions on B are an immediate special case of the Fourier bound.

Second, fix arbitrary A and B of density at least δ. For all but Oₚ,δ(q¹⁻²ᐟ²ᵖ) translations b, the pair A,B+b has at least c(p,δ)q² marked configurations. In fact the variance over b of Eᵤ L_A(u)1_B(u−b) is ∑w≠0 |L̂\_A(w)|² |1̂\_B(w)|² ≤ Cₚ²q⁻²ᐟ²ᵖ. Its mean is the product of the two means, bounded below by density Hales–Jewett. This gives exceptional fraction Oₚ,δ(q⁻¹ᐟ¹⁶) in characteristic five and Oₚ,δ(q⁻¹ᐟ⁴) in characteristic three.

## Two independent translations and other fixed masks

For two distinct prime-field directions d𝔽p and e𝔽p, the difference T_d−T_e is a bijection. Indeed, T_d(t) = T_e(t) = u implies t = ru by subtracting the defining equations. Substitution gives tᵖ = uᵖ and hence t = u = 0. Likewise T_d−I is bijective. These are exact finite identities.

Let A contain m unmarked lines, of which m_D lie in direction D. Translate A by s and B by b, independently and uniformly, and count the m translated lines whose mate belongs to B+b. Put β = |B|/q and include the zero input for this count. A line of original mate u contributes when u+T_d(s)−b ∈ B. For lines in distinct directions these two tests are independent, since the difference map just proved bijective makes the pair of arguments uniform on F². Therefore the expectation is βm and the variance is at most β(1−β)∑ᴰm_D² ≤ β(1−β)qm/p. If A and B have fixed positive densities, at most Oₚ,δ(q) out of the q² shift pairs give fewer than βm/2 lines. Even under a single common translation, b = s, the expectation is exactly βm because T_d−I is bijective. Removing lines through zero changes any count by only Oₚ(q).

For a further fixed-mask case, let A ∩ F× be a union of cosets of a multiplicative subgroup of fixed index m and put α = |A ∩ F×|/(q−1). Then π_A(u) = αᵖ + Oₚ,ₘ(q⁻¹ᐟ²) for every u ≠ 0, irrespective of B. Expand each mask in multiplicative characters on the quotient, and use the formula for (t+jd)/u above. For different j the numerator roots are disjoint. In the algebraic closure they are shifts of ν𝔽p× where νᵖ⁻¹ = r and ν ∉ 𝔽p, and none is a denominator root. Thus any nontrivial character tuple has a zero with nontrivial character exponent unique to that factor. The multiplicative Weil bound gives square-root cancellation. [Weil bounds for rational character sums](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)

The two masks can also both be arbitrary in their fixed positions when |A|/q = α > 1−1/p+ε. With β = |B|/q, the normalized marked count is at least β(1−p(1−α)) − Oₚ(q⁻¹ᐟ²). To prove this, first count a single input x paired with u. For nonzero x,u and s = x/u outside {1,r}, the number of allowed generators is p−1 if (s−1)/(s−r) is a (p−1)st power and zero otherwise. Expanding this kernel on F× gives a constant term 1 + Oₚ(q⁻¹ᐟ²) and every nonconstant Fourier coefficient is Oₚ(q⁻¹ᐟ²). Indeed, in the character sums the factors at 1 and r have distinct zeros or poles and the Fourier character in s is unramified there. When the character of (s−1)/(s−r) is trivial, orthogonality gives the same estimate. Thus the probability of a missing specified line input together with a mate in B is (1−α)β + Oₚ(q⁻¹ᐟ²). Sum this loss over the p inputs. Omitting the zero cases changes only Oₚ(1/q).

## What this proves for sunflower families

In the paired charts an ambient line with at least two original owners uniquely fixes the sibling chart point, including its output, as established in the cubic construction. A line with one owner also yields at most one pattern. There are at most q²(q²−1)/(p(p−1)) affine lines in the chart plane viewed over 𝔽p. If positive-density masks give c q² marked configurations per row, divide by p(p−1) to count distinct line-and-mate patterns in it. At cap p+1 each such (p+1)-point pattern has at most two owners in a three-sunflower-free family. Double counting gives O(q²) rows, uniformly when the density and complexity bounds are fixed. Input zero can be discarded without affecting these conclusions.

At p = 5 this rules out a superquadratic cap-six deletion of the cubic construction in which a positive fraction of rows have a dense subset defined by boundedly many polynomial trace tests of bounded degree in one chart. The other chart can retain an arbitrary dense set. The same conclusion holds for a fixed number of tests and uniformly bounded degrees D(q) = o(√q). The previous retention theorem guarantees positive density in each individual chart outside O(q²) rows. With the roles of the charts exchanged, the arbitrary-line-mask result also rules out a dense sumset in any one chart on a positive fraction of such rows. Both conclusions allow different masks and coefficients in every row. At p = 3 the same counting bound applies to rows containing the stated dense masks in an aligned common-height pair of cubic Frobenius charts at cap four. It does not require a density assertion for uncoordinatized cap-four families.

The order q² is attained with every public chart intact. In the cap-eight construction fix the leading coordinate a and take all q² choices of b,c. Each pair has intersection size eight and every row contains the same four a-markers. Delete two of those common markers from all rows. Every pair now meets in six points, and removing a fixed common set preserves the sunflower test. Deleting all four instead gives constant pair intersection four on the same q² rows. The widths are 12q and 12q−2 respectively. Direct checks at q = 5 covered all 300 pairs and 2,300 triples for each deletion. At q = 25 every one of the 195,000 pairs of the 625 rows had the asserted size for each deletion.

The owner count also gives a statement without a pair cap. If each of n sunflower-free rows of width k supplies c q² such patterns, some fixed (p+1)-set belongs to at least c′n/q² rows. Removing those common points from their owners preserves distinctness and sunflower-freeness. With a cap d ≥ p+1 this gives n ≤ Cq² M₃(k−p−1,d−p−1). This supplies a link of smaller width when the incidence geometry is present. Finding sufficiently large common intersections in arbitrary exponential-size families is the broader criterion for problem 20 formulated by Chizewer. [Chizewer, Question 1.7](https://arxiv.org/abs/2307.01374)

## The remaining fixed-mask problem

For arbitrary dense A, the Fourier bound controls each additive frequency separately. To reach an arbitrary fixed dense B by a second-moment argument, it would suffice to prove the stronger estimate below, uniformly over A and the allowed ratios r. It counts two lines in A with the same prescribed mate. Here fⱼ(z) = (t+jd)/u is the rational function above.

```math
\frac{1}{q-1}\sum_{u\ne0}\left(\frac{1}{q-p}\sum_{z\notin\mathbb F_p}\prod_{j\in\mathbb F_p}1_A(uf_j(z))-D(A)\right)^2=o(1).
```

An estimate on this sum would force a positive density of complete line-and-mate patterns in every pair of fixed dense masks and settle arbitrary deletions to cap six in the four-chart construction. The polynomial theorem proves it for the stated trace masks of bounded complexity. For a general indicator the sum of the absolute values of its normalized Fourier coefficients can be as large as order √q, which absorbs the saving in the individual coefficient bound. The degree-(2p−1) example shows why a bounded number of exceptional pins must be allowed, and the construction deleting one point per line shows why a pointwise arbitrary-mask estimate fails. A counterexample to the displayed variance bound would still have to miss almost all lines on a positive-density set of pins to defeat the original lower-bound target. The general cap-four case and the exponential conjecture remain open. [Problem status](https://mathworld.wolfram.com/SunflowerConjecture.html)

## Finite checks

The fixed-characteristic polynomial literature includes distribution results for translated patterns x + P(y), and distinguishes the hypotheses needed to reach arbitrary input sets. The pinned calculation here uses the field equation between two chart evaluations, which yields a rational parametrization and explicit exceptional fibres. Historical priority for these paired-chart estimates has not been established. [Ackelsberg and Bergelson](https://arxiv.org/abs/2303.00100) · [Kuca on polynomial progressions](https://arxiv.org/abs/2001.05220)

The verifier reconstructs each mate by inverting its defining linear map and compares it with the rational parametrization. It exhausts all 4 admissible ratios in 𝔽₉, all 18 in 𝔽₂₅, all 13 in 𝔽₂₇ and one ratio in 𝔽₁₂₅. It checks disjointness and exact size of every nonzero fibre, invertibility for every pair of directions, every nonzero additive adjoint frequency, and the translation mean and variance identities on masks in the three smaller fields. The numbers of unmarked lines per nonzero mate are respectively 1, 1, 4 and 6.

At q = 27 and 125, direct matrix reduction gives full rank for the monomials of total degree at most p−1 on the pin at one, and exactly one relation through degree p. Direct power sums give the predicted resonance at degree 5 and 9, respectively, with the pin at one the unique nonzero mate where the specified field sum vanishes identically. Ten samples of distinct-shift cubes in each field checked the rational obstruction for every admissible direction. These tests use exact finite-field arithmetic. The asymptotic estimates use the proofs above.

The following counts use one trace cell of the degree-(2p−1) polynomial with pin v = 1. Each ordinary-plane denominator counts all ordered pairs (t,d), including d = 0. The computation groups nonzero mates by multiplication and counts scalars by bit intersections. At q = 729 and q = 3,125 an independent loop over all (t,d) reproduces both counts.

| Field size | Characteristic | Full lines at pin 1 | Full progressions in the plane | Density ratio |
| -: | -: | -: | -: | -: |
| 729 | 3 | 18 / 121 | 24,813 / 531,441 | 3.1861 |
| 59,049 | 3 | 1,041 / 9,841 | 129,144,537 / 3,486,784,401 | 2.8560 |
| 3,125 | 5 | 1 / 156 | 4,590 / 9,765,625 | 13.6384 |
| 78,125 | 5 | 7 / 3,906 | 2,029,995 / 6,103,515,625 | 5.3883 |
| 390,625 | 5 | 41 / 19,531 | 47,222,905 / 152,587,890,625 | 6.7831 |

The same computation counted pairs of lines sharing a mate by recording the full distribution over nonzero mates. At q = 78,125 the sum of the squared line counts was 227,840, with 21,728 empty mates out of 78,124. At q = 390,625 the squared sum was 16,529,718, with 998 empty mates out of 390,624. The displayed two-line mean square was 8.389 × 10⁻⁸ and 1.577 × 10⁻⁸, respectively, for these particular masks.

Arbitrary fixed masks can avoid every match in the finite fields tested. At q = 3,125, a deterministic-seed greedy search found 1,155 line-chart inputs and 624 mate-chart inputs with zero matched lines among all 97,344 lines at those mates. At q = 729 in characteristic three it found 154 and 145 inputs, respectively, with zero matches among 17,545 lines. The verifier regenerates the masks and checks every edge. These finite examples test the role of relative position. An asymptotic counterexample would require densities bounded below along an unbounded sequence of fields.

### Reproducing the mate checks

```python
"""Exact finite checks for pointwise and averaged forced-mate identities."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


class Field:
    def __init__(self, p, modulus):
        e = len(modulus)
        self.p, self.q = p, p**e
        self.all = range(self.q)
        digits = [tuple(x//p**i % p for i in range(e)) for x in self.all]

        def pack(values):
            return sum((v % p) * p**i for i,v in enumerate(values))

        def multiply(a,b):
            seq = [0]*(2*e-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    seq[i+j] += x*y
            for i in range(2*e-2,e-1,-1):
                for j,c in enumerate(modulus):
                    seq[i-e+j] -= seq[i]*c
            return pack(seq[:e])

        self.add = [[pack(a+b for a,b in zip(x,y)) for y in digits] for x in digits]
        self.mul = [[multiply(x,y) for y in digits] for x in digits]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [0]+[row.index(1) for row in self.mul[1:]]
        self.frob = [self.power(x,p) for x in self.all]
        self.tr = []
        for x in self.all:
            s,y = 0,x
            for _ in range(e):
                s,y = self.add[s][y],self.frob[y]
            assert s<p
            self.tr.append(s)

    def sub(self,a,b):
        return self.add[a][self.neg[b]]

    def power(self,x,e):
        y = 1
        while e:
            if e%2:
                y = self.mul[y][x]
            x = self.mul[x][x]
            e //= 2
        return y


def rank(f, rows):
    pivots = {}
    for values in rows:
        v = values[:]
        for i in sorted(pivots):
            c = v[i]
            if c:
                v = [f.sub(x,f.mul[c][y]) for x,y in zip(v,pivots[i])]
        i = next((i for i,x in enumerate(v) if x),None)
        if i is not None:
            pivots[i] = [f.mul[f.inv[v[i]]][x] for x in v]
    return len(pivots)


def polynomial_checks(f,r,patterns):
    p,q,add,mul = f.p,f.q,f.add,f.mul
    if q<=p*p+p:
        return
    resonances = []
    for u in range(1,q):
        values = []
        for line in patterns[u]:
            d = f.sub(line[1],line[0])
            total = 0
            for x in line:
                term = add[f.sub(f.power(x,2*p-1),f.power(x,p-1))][mul[r][f.power(x,2*p-2)]]
                total = add[total][term]
            ratio = f.power(d,p-1)
            predicted = add[mul[f.sub(1,f.frob[u])][ratio]][mul[mul[r][f.sub(u,1)]][f.mul[ratio][ratio]]]
            assert total==predicted
            values.append(total)
        if not any(values):
            resonances.append(u)
    assert resonances==[1]
    for D in [p-1,p]:
        mons = [(i,j) for i in range(D+1) for j in range(D+1-i)]
        rows = []
        for z in range(p,q):
            d = mul[f.sub(1,r)][f.inv[f.sub(f.frob[z],z)]]
            t = add[1][mul[z][d]]
            rows.append([mul[f.power(t,i)][f.power(d,j)] for i,j in mons])
        assert rank(f,rows)==len(mons)-int(D==p)
    print("degree checks",q,"first planar relation",p,"univariate resonance",2*p-1,
          "unique field-sum resonance",resonances)


def cube_check(f,r,K,w,rng):
    p,q,add,mul = f.p,f.q,f.add,f.mul
    offsets, signs = [0], [1]
    for h in rng.sample(range(1,q),p):
        offsets += [add[s][h] for s in offsets]
        signs += [f.neg[s] for s in signs]
    if len(set(offsets))!=len(offsets):
        return None
    zeros = 0
    for d in f.all:
        denominators = [add[d][s] for s in offsets]
        if 0 in denominators:
            continue
        S,R,frequency = 0,0,0
        for sign,s,y in zip(signs,offsets,denominators):
            factor = mul[sign][f.inv[y]]
            S = add[S][factor]
            R = add[R][mul[factor][K[s]]]
            frequency = add[frequency][mul[factor][K[y]]]
        assert frequency==add[mul[K[d]][S]][R]
        if not frequency:
            zeros += 1
            if S:
                candidate = mul[f.neg[R]][f.inv[S]]
                Y = add[mul[w][d]][mul[r][mul[f.sub(mul[w][d],candidate)][f.inv[f.sub(1,r)]]]]
                assert f.sub(Y,mul[r][f.frob[Y]])==mul[w][d]
    return zeros


def verify(f, all_ratios):
    p,q,add,mul = f.p,f.q,f.add,f.mul
    nonzero = range(1,q)
    powers = [f.power(x,p-1) for x in f.all]
    ratios = [x for x in nonzero if x not in powers]
    rng = Random(q)
    for r in ratios if all_ratios else ratios[:1]:
        directions = {}
        for d in nonzero:
            directions.setdefault(powers[d],d)
        maps = {}
        for a,d in directions.items():
            perm = {f.sub(f.frob[u],mul[mul[r][a]][u]):u for u in f.all}
            assert len(perm)==q
            maps[a] = [perm[f.sub(f.frob[t],mul[a][t])] for t in f.all]
        for left,right in combinations(maps.values(),2):
            assert len({f.sub(x,y) for x,y in zip(left,right)})==q
        for row in maps.values():
            assert len({f.sub(x,t) for t,x in enumerate(row)})==q

        patterns = defaultdict(dict)
        for a,d in directions.items():
            for t,mate in enumerate(maps[a]):
                line = tuple(sorted(add[t][mul[j][d]] for j in range(p)))
                assert patterns[mate].setdefault(line,a)==a
        assert len(patterns[0])==(q-1)//(p-1)
        for u in nonzero:
            lines = patterns[u]
            assert len(lines)==(q-p)//(p*(p-1))
            assert len({x for line in lines for x in line})==p*len(lines)
            trials = Counter()
            for z in range(p,q):
                d = mul[mul[u][f.sub(1,r)]][f.inv[f.sub(f.frob[z],z)]]
                t = add[u][mul[z][d]]
                line = tuple(sorted(add[t][mul[j][d]] for j in range(p)))
                assert lines[line]==powers[d] and maps[powers[d]][t]==u
                trials[line] += 1
            assert set(trials.values())=={p*(p-1)} and len(trials)==len(lines)

        # The additive adjoint is derived by inverting the trace-dual equation.
        dual_preimage = {f.sub(y,mul[r][f.frob[y]]):y for y in f.all}
        assert len(dual_preimage)==q
        for w in nonzero:
            K = [f.sub(mul[w][d],mul[f.sub(1,r)][f.frob[dual_preimage[mul[w][d]]]])
                 for d in f.all]
            for a,d in directions.items():
                frequency = mul[K[d]][f.inv[d]]
                assert all(f.tr[mul[w][u]]==f.tr[mul[frequency][t]]
                           for t,u in enumerate(maps[a]))
            for _ in range(8):
                x,y = rng.randrange(q),rng.randrange(q)
                assert K[add[x][y]]==add[K[x]][K[y]]
            if w==1 and r==ratios[0] and q in (27,125):
                result = []
                while len(result)<10:
                    count = cube_check(f,r,K,w,rng)
                    if count is not None:
                        result.append(count)
                print("distinct-shift cubes",q,len(result),"zero-frequency range",min(result),max(result))

        if q<=27:
            A = {t for t in f.all if rng.random()<0.77}
            B = {t for t in f.all if rng.random()<0.47}
            chosen = [(u,a) for u,lines in patterns.items() for line,a in lines.items()
                      if set(line)<=A]
            by_dir = Counter(a for u,a in chosen)
            counts = []
            diagonal = []
            for shift in f.all:
                moved = [add[u][maps[a][shift]] for u,a in chosen]
                for offset in f.all:
                    count = sum(f.sub(u,offset) in B for u in moved)
                    counts.append(count)
                    if shift==offset:
                        diagonal.append(count)
            n = len(chosen)
            assert sum(counts)==q*len(B)*n and sum(diagonal)==len(B)*n
            # Same-direction line pairs give the only possible covariance.
            centered = sum((q*x-n*len(B))**2 for x in counts)
            assert centered <= q*q*len(B)*(q-len(B))*sum(v*v for v in by_dir.values())
        if p==3 and q==9 and r==ratios[0]:
            edges = {u:next(iter(lines)) for u,lines in patterns.items() if u}
            assert all(len(lines)==1 for u,lines in patterns.items() if u)
            for u,edge in edges.items():
                largest = max(mask.bit_count() for mask in range(1<<q)
                              if any(not (mask>>v & 1) for v in edge))
                assert largest==q-len(patterns[u])
        if r==ratios[0]:
            polynomial_checks(f,r,patterns)
            # Actual pinned counts for a nonlinear trace mask; values may fluctuate.
            A = {t for t in f.all if f.tr[f.power(t,p-1)]!=1}
            data = [sum(set(line)<=A for line in patterns[u]) for u in nonzero]
            print("q",q,"p",p,"directions",len(maps),"lines per nonzero pin",
                  len(patterns[1]),"trace-mask size",len(A),"pinned line range",min(data),max(data))
    print("ratios checked",q,len(ratios) if all_ratios else 1)


if __name__=="__main__":
    for p,modulus,all_ratios in [(3,[1,0],True),(5,[2,0],True),
                                 (3,[1,2,0],True),(5,[1,1,0],False)]:
        verify(Field(p,modulus),all_ratios)
```

### Reproducing the exceptional density and two-line counts

```python
"""Compare the exceptional pin with the exact complete-plane density."""

from fractions import Fraction
from random import Random


class LogField:
    def __init__(self,p,coeffs):
        self.p = p
        e = len(coeffs)
        q = self.q = p**e
        self.period = q-1
        self.chunk = p**((e+1)//2)

        def digit_add(a,b):
            out,place = 0,1
            while a or b:
                out += (a%p+b%p)%p*place
                a,b,place = a//p,b//p,place*p
            return out

        self.tab = [[digit_add(x,y) for y in range(self.chunk)] for x in range(self.chunk)]
        corrections = [sum(((-i*c)%p)*p**j for j,c in enumerate(coeffs)) for i in range(p)]
        self.logs = [-1]*q
        self.exp = []
        x = 1
        for k in range(q-1):
            assert self.logs[x]==-1 and x!=0
            self.exp.append(x)
            self.logs[x] = k
            x = self.add((p*x)%q,corrections[(p*x)//q])
        assert x==1
        self.tr_basis = []
        for i in range(e):
            x = p**i
            s = 0
            for _ in range(e):
                s = self.add(s,x)
                x = self.pow(x,p)
            assert s<p
            self.tr_basis.append(s)

    def add(self,a,b):
        c = self.chunk
        return self.tab[a%c][b%c]+c*self.tab[a//c][b//c]

    def pow(self,x,n):
        return self.exp[(self.logs[x]*n)%self.period] if x else 0

    def mul(self,x,y):
        return self.exp[(self.logs[x]+self.logs[y])%self.period] if x and y else 0

    def sub(self,x,y):
        return self.add(x,self.mul(self.p-1,y))

    def trace(self,x):
        s = 0
        for c in self.tr_basis:
            s += c*(x%self.p)
            x //= self.p
        return s%self.p


def compare(p,coeffs):
    f = LogField(p,coeffs)
    q,m,r = f.q,f.period,p  # r is the primitive indeterminate.
    assert f.exp[1]==r
    expected = f.trace(r)  # H_1(1)=r.

    def in_mask(x):
        a = f.sub(f.pow(x,2*p-1),f.pow(x,p-1))
        return f.trace(f.add(a,f.mul(r,f.pow(x,2*p-2))))==expected

    bits = bytearray((m+7)//8)
    for i,x in enumerate(f.exp):
        if in_mask(x):
            bits[i//8] |= 1<<(i%8)
    mask = int.from_bytes(bits,"little")
    universe = (1<<m)-1

    def good_scalars(points):
        # Bit i is one exactly when scalar exp[i] sends every point into A.
        common = universe
        for x in points:
            k = f.logs[x]
            assert k>=0
            common &= (mask>>k) | ((mask&((1<<k)-1))<<(m-k))
        return common

    total_nonzero_lines,pinned_lines,blocks = 0,0,0
    support = []
    planes = []
    for z in range(p,q,p):
        digit = z//p
        while not digit%p:
            digit //= p
        if digit%p!=1:
            continue
        # One representative under z -> (z+j)/a, j,a in F_p, a nonzero.
        d = f.mul(f.sub(1,r),f.pow(f.sub(f.pow(z,p),z),-1))
        t = f.add(1,f.mul(z,d))
        line = [f.add(t,f.mul(j,d)) for j in range(p)]
        good = good_scalars(line)
        if q<=3125:
            support.append([f.logs[x] for x in line])
        pinned_lines += good & 1
        total_nonzero_lines += good.bit_count()
        carry,level = good,0
        while carry:
            if level==len(planes):
                planes.append(carry)
                break
            carry,planes[level] = carry & planes[level],carry ^ planes[level]
            level += 1
        blocks += 1
    assert blocks==(q-p)//(p*(p-1))
    zero_lines = good_scalars(range(1,p)).bit_count()//(p-1) if in_mask(0) else 0
    size = mask.bit_count()+int(in_mask(0))
    ordered = p*(p-1)*(total_nonzero_lines+zero_lines)+size
    if q<=3125:
        elements = [x for x in range(q) if in_mask(x)]
        kept = set(elements)
        direct,pin = 0,0
        for d in range(q):
            shifts = [f.mul(j,d) for j in range(1,p)]
            h = f.pow(d,p-1)
            target = f.sub(1,f.mul(r,h))
            for t in elements:
                if all(f.add(t,s) in kept for s in shifts):
                    direct += 1
                    if d and f.sub(f.pow(t,p),f.mul(h,t))==target:
                        pin += 1
        assert direct==ordered and pin==p*(p-1)*pinned_lines
    density = Fraction(ordered,q*q)
    ratio = Fraction(pinned_lines,blocks)/density
    squares,occupied = 0,0
    for i,s in enumerate(planes):
        occupied |= s
        squares += (1<<(2*i))*s.bit_count()
        for j in range(i):
            squares += (1<<(i+j+1))*(s & planes[j]).bit_count()
    mean = Fraction(total_nonzero_lines,m*blocks)
    second_moment = Fraction(squares,m*blocks*blocks)-2*mean*density+density*density
    assert second_moment>=0
    print("q",q,"mask size",size,"pin",pinned_lines,"of",blocks,
          "ambient",ordered,"of",q*q,"ratio",round(float(ratio),5),
          "empty pins",m-occupied.bit_count(),"two-line mean-square",float(second_moment),
          "squared count",squares,flush=True)
    if q<=3125:
        greedy_masks(p,m,support)


def greedy_masks(p,m,lines):
    """Produce a checked finite pair of masks with no matched configuration."""
    rng = Random(20261125+m)
    pins = rng.sample(range(m),m//5)
    incidence = [[] for _ in range(m)]
    edges = []
    for b in pins:
        for line in lines:
            edge = [(x+b)%m for x in line]
            for v in edge:
                incidence[v].append(len(edges))
            edges.append(edge)
    largest = set()
    for _ in range(3):
        order = list(range(m))
        rng.shuffle(order)
        counts = bytearray(len(edges))
        selected = set()
        for x in order:
            if all(counts[i]<p-1 for i in incidence[x]):
                selected.add(x)
                for i in incidence[x]:
                    counts[i] += 1
        if len(selected)>len(largest):
            largest = selected
    assert all(any(x not in largest for x in edge) for edge in edges)
    print("configuration-free fixed masks",m+1,"red",len(largest),
          "blue",len(pins),"tested lines",len(edges),flush=True)


if __name__=="__main__":
    for p,coeffs in [(3,[2,1,0,0,0,0]),(3,[2,1,0,1,0,0,0,0,0,0]),
                     (5,[2,4,0,0,0]),(5,[2,3,0,0,0,0,0]),(5,[3,2,1,0,0,0,0,0])]:
        compare(p,coeffs)
```

# Cubic size at pair cap eight

25 November 2026. Let M₃(k,d) be the maximum number of distinct k-sets with all pair intersections of size at most d and no three sets with equal pair intersections. For q = 5ᵉ there are q³ sets of width 12q + 2 whose pair intersections have exactly the two sizes 3 and 8. The graph of eight-point pairs mixes across all subsets of size much larger than q². The previous construction in this project gave a lower bound of order k²√log k at cap 28. Together with the recorded quadratic bound at cap three, the new construction puts the least fixed cap permitting superquadratic growth between four and eight, inclusive.

```math
M_3(k,8)=\Omega(k^3),\qquad M_3(k,D_m)\ge c_m k^m\quad(m\ge2),\qquad D_m\le(4m)^{m-1}.
```

The second inequality comes from a separate induction given below. Both statements concern three petals. The unrestricted conjecture asks for an upper bound exponential in k for each fixed number of petals.

## An intersecting family for the equal-height fibres

Use a field F of odd order q. For each (u,v) ∈ F² take the two graphs t ↦ v + ju² − tu, with j = 0,1 and t ∈ F in disjoint copies of the plane. Add a marker for u and a symbol shared only by the two rows (u,v),(u,w) for every w ≠ v. The width is 3q. Rows with different u meet once in each graph. Rows with the same u share their marker and one pair symbol. Thus all pairs meet in exactly two points.

A triple containing two rows with the same u has their pair symbol as a witness. For three different u, equality of all pair intersections forces both graphs to have a common point in their respective planes. At the three parameter values u, both v and v + u² would then be affine functions of u. Their difference is u², which cannot agree with an affine function at three distinct values. This proves that the family is three-sunflower-free.

## Four charts and two heights

Let F = 𝔽q with q = 5ᵉ. Fix a nonsquare η and write Q(a,b) = a² − ηb², so Q vanishes only at (0,0). Choose one h from each of the four cosets of fourth powers in F×. Assign two to height 0 and two to height 1, writing εh for the assigned height. A row has label (a,b,c) ∈ F³ and height scalars Cj = c + jQ(a,b). Give each row the following points. Tags distinguish all charts, heights and types of auxiliary points.

```math
(h,t,a t^5+h b t+C_{\epsilon_h}),\qquad h\text{ in the four chosen cosets' representatives},\quad t\in F^\times.
```

At each height j, rows with a fixed Cj receive the preceding two-intersection family on labels (a,b) in a separate copy for (j,Cj). Add four markers for a, three for b, the q points (b,t,c + at) in a separate graph, and a symbol private to each pair with the same (a,b) and different c. Thus the width is 4(q−1) + 2·3q + 4 + 3 + q + (q−1) = 12q + 2.

For a pair with distinct leading labels, first count matches using all inputs, including zero, in the four charts. The two zero slots at height j contribute two matches exactly when the height scalars agree. The auxiliary family replaces these slots by exactly the same number of matches. If u = Δa and v = Δb are both nonzero, exactly one h makes −hv/u a fourth power. The additive map t ↦ ut⁵ + hvt has kernel of size five there and is bijective in the three other charts. A singular chart contributes zero or five matches according to the intercept. All extra markers and vertical symbols contribute zero for this pair.

When a agrees and b differs, the four maps are bijective and the four a-markers match. When b agrees and a differs, the four maps are bijective, the three b-markers match and the extra graph meets once. If both leading entries agree, the rows share exactly the seven markers and their private symbol. This gives intersection size 3 or 8 in every case. For each row the number of three-point neighbours is 4q(q−1)²/5. In each of the (q−1)² nonaxis directions the singular intercept misses its image for 4q/5 possible values of c. The remaining q³−1−4q(q−1)²/5 neighbours have overlap eight.

## Why three rows cannot form a sunflower

A vertical pair has a private point. If a pair agrees in one height scalar, its two points in that height fibre force the third row into the same fibre, where the preceding auxiliary family rules out a sunflower. In a candidate triple, all three leading labels are therefore distinct and the three scalars are distinct at each height. Fix two rows. At least three of their difference maps are bijections. All the corresponding common inputs are nonzero. Two of those charts have one height and a third has the other height.

Each of these common points gives a linear equation on the lifted label (a,b,c,Q(a,b)) with normal (t⁵,ht,1,εh). Two normals at the same height are independent. Proportionality would give equality from their third coordinates, then the same t by injectivity of Frobenius, then the same h since t ≠ 0. The opposite-height normal is outside their span because its last coordinate has a different ratio to its third. A common core of three rows would put all three lifted points on an affine line in F⁴.

Along that line the leading coordinates vary as x + τv for v ≠ 0. The last coordinate of the lift has quadratic coefficient Q(v) ≠ 0, whereas the last coordinate on the line is affine in τ. Three distinct row parameters are impossible. To cover every sufficiently large width k, use the largest power of five with 12q + 2 ≤ k and pad each row with its own new points. Then q > (k−2)/60 and every intersection is preserved.

## Mixing and the smallest cap compatible with minimum intersection three

Let H be the adjacency matrix on the q³ rows for the pairs meeting in eight, and let J be the all-ones matrix. In the usual counting norm one has ‖H − J/5‖op ≤ 2q². Consequently disjoint or overlapping row sets S,T with min(|S|,|T|)/q² → ∞ have eight-point edge density tending to 1/5. Every underlying point occurs in at most q² rows. This gives a globally mixed, diffuse superquadratic example at cap eight.

To see the norm bound, Fourier transform the c-coordinate at each (a,b). At frequency zero the entry for a nonaxis pair of leading labels is q/5, for a nontrivial axis pair it is q, and on the diagonal it is q−1. Subtracting the zero block of J/5 gives absolute row sums at most 2q². At a nonzero frequency w, choose ρ with ρ⁴ = −hv/u in the singular chart. Its image is uρ⁵ times the trace-zero hyperplane, since z ↦ z⁵−z has precisely that image. The modulus of its Fourier coefficient is q/5 when wuρ⁵ belongs to 𝔽₅× and zero otherwise. The height shift contributes a phase. For fixed u ≠ 0, h and w, the condition fixes at most one ρ⁴ and hence at most one v. There are at most 4(q−1) nonaxis entries per row. The axis entries vanish except for the diagonal −1. The block is Hermitian and its norm is at most 1 + 4q(q−1)/5. This proves the estimate.

Here is the threshold in the diffuse regime. Choose two independent uniform rows, with replacement, and write Y for their overlap and px for the frequency of point x. Put μ = E Y = ∑pₓ². If Pxy is the probability that one row contains both x and y, then P − ppᵀ is a covariance matrix. Expanding its squared norm, using pᵀ(P−ppᵀ)p ≥ 0, and retaining the diagonal squares gives

```math
\mathbb E[Y(Y-1)]=\sum_{x\ne y}P_{xy}^2\ \ge\ \mu^2-2\sum_x p_x^3+\sum_x p_x^4.
```

For n/k² → ∞, max px → 0, and fixed t ≤ Y ≤ d off the diagonal, the diagonal contribution is o(1), μ is bounded and ∑pₓ³ = o(1). The inequality (Y−t)(Y−d) ≤ 0 off the diagonal yields μ² − (t+d−1)μ + td ≤ o(1). Its discriminant forces d ≥ (√t+1)² for positive t and d ≥ t. For t = 3 the least integer cap is eight, attained by the construction. This argument leaves smaller minimum intersections available at cap four.

## From cubic size to every fixed polynomial degree

For each fixed m ≥ 2 there are constants Aₘ and Dₘ and a prime p depending only on m such that, for every q = pᵉ, one can place qᵐ distinct rows of width at most Aₘq with all pair intersections between 1 and Dₘ and no three-sunflower. Every point has frequency at most 1/q. One may take Dₘ ≤ (4m)ᵐ⁻¹. The width depends only on m and q and is identical for all rows. Private padding and the bounded ratio between successive q give M₃(k,Dₘ) ≥ cₘkᵐ at every sufficiently large k.

For the stated quantitative bound choose a prime 2m < p < 4m by Bertrand’s postulate. Use this same p at every stage. The construction itself works whenever p−1 ≥ 2m−3 and p is odd. Start in dimension two with the 3q-width family above. At a higher stage label a row (a,c) with a ∈ Fˢ and c ∈ F, where s+1 is the current dimension. Choose H = 2s−1 representatives h of distinct cosets of (F×)ᵖ⁻¹. Define the following linear maps over 𝔽p.

```math
L_{a,h}(t)=\sum_{i=0}^{s-1}a_i h^{(p^i-1)/(p-1)}t^{p^i}.
```

For a ≠ 0, the sum over the H charts of dim𝔽p ker Lₐ,ₕ is at most s−1. For a direct proof, take λh in the algebraic closure with λhᵖ⁻¹ = h. Then Lₐ,ₕ(t) = λh⁻¹Pₐ(λht), where the ith term of Pₐ(X) is aᵢ times X raised to pⁱ. Frobenius to the qth power acts on λhF with eigenvalue h⁽ᑫ⁻¹⁾⁄⁽ᵖ⁻¹⁾. These eigenvalues in 𝔽p× are distinct for our chosen cosets, so the corresponding spaces are linearly independent in a common extension. The sum of the embedded kernels lies in the root space of the nonzero polynomial Pₐ, whose degree is at most pˢ⁻¹. This proves the bound. In particular every nonzero leading difference is bijective in at least s charts.

Use ℓ = 1 + ⌈s/2⌉ heights. Height zero has Q₀ = 0. For the remaining heights take the quadratic forms on successive coordinate pairs x² − ηy² with fixed nonsquare η, using x² alone for a final unpaired coordinate. They have no common zero direction except 0. Put Cⱼ = c + Qⱼ(a). In each height and each chart include (j,h,t,Lₐ,ₕ(t) + Cⱼ) for t ≠ 0. In a fresh namespace for every (j,Cⱼ), give the row labelled a its copy of the previous s-dimensional construction. For fixed a, include one point private to each unordered pair of distinct c-values among the q rows over a.

Every pair meets. A vertical pair shares its private point. A pair equal in some scalar meets in the corresponding auxiliary fibre. A nonvertical pair different in all scalars meets at a nonzero input in every bijective chart. The first two cases also exclude a sunflower through the pair, by privacy or by the induction hypothesis and the disjoint fibre namespaces.

For three rows that survive those two exclusions, take differences d and b of their leading labels from the first row. Write ΔCⱼ, Δ′Cⱼ for the corresponding scalar differences. If all pair intersections were equal, at each height the two other rows would share the first pair’s point in at least s different charts. Putting λⱼ = Δ′Cⱼ/ΔCⱼ, this supplies a nonzero root of L\_{b−λⱼd,h} in each of those charts. The kernel bound forces b = λⱼd. Since d ≠ 0 all ratios are the same λ, and pairwise distinct leading labels give λ ∉ {0,1}. Height zero gives Δ′c = λΔc. For every other height, subtraction yields

```math
0=Q_j(a+\lambda d)-Q_j(a)-\lambda\bigl(Q_j(a+d)-Q_j(a)\bigr)=\lambda(\lambda-1)Q_j(d).
```

At least one Qⱼ(d) is nonzero. This contradiction closes the induction. The construction uses the total kernel bound twice. First it supplies common points of two rows. Then it shows that covering all those same points forces a third row’s leading difference to be proportional to the first one.

Let Kᵣ be the exact width at stage r. Take D₂ = 2, K₂ = 3q. For r = s+1 the following recurrences suffice.

```math
K_{s+1}=\ell\big((2s-1)(q-1)+K_s\big)+(q-1),\qquad D_{s+1}=\ell\big(D_s+p^{s-1}+2s-2\big).
```

The cap bound follows because a chart of kernel dimension u contributes at most pᵘ matches and the maximum of ∑pᵘ with ∑u ≤ s−1 is pˢ⁻¹ + H − 1. A vertical pair has just one common point. For s+1 ≤ m, ℓ ≤ m and p ≥ 2m give Dᵣ ≤ 4m pʳ⁻² by induction, hence the claimed Dₘ. A public point occurs in exactly qˢ rows by freedom in c. An auxiliary fibre contains qˢ rows in total and a vertical point belongs to two rows. These observations prove the frequency bound.

No single polynomial degree can bound M₃(k,d) for all fixed d, even if the multiplicative constant can depend on d and the maximum point frequency vanishes. For each fixed m the construction is polynomial in k. Letting m grow in this specific recursion still gives a subexponential family. Indeed Kₘ ≥ 3q·∏\_{s=2}^{m−1}(1+⌈s/2⌉), whose product has logarithm m log m + O(m). Hence m = O(log k/log log k) and log(qᵐ) = O((log k)²/log log k). For an exponential-scale approach the relevant published criterion asks whether a sufficiently large Cᵏ family must contain a pair with intersection at least c k. [Chizewer, Question 1.7](https://arxiv.org/abs/2307.01374)

For comparison, a maximal disjoint subfamily of a three-sunflower-free family has at most two rows. Their union hits every row. Some point therefore belongs to at least n/(2k) rows. Removing it from its link preserves sunflower-freeness and lowers the pair cap by one. Iterating and using the previously established quadratic cap-three bound gives M₃(k,d) = O_d(kᵈ⁻¹) for each d ≥ 3. Between this upper bound and the new lower constructions, the dependence of the polynomial degree on the cap remains undetermined.

## Sharp obstruction to reducing the cubic construction to cap five by deletion

Keep any selection of rows from the four-chart, characteristic-five construction. Delete points independently in each row, with arbitrary dependence between all choices. If the resulting rows are distinct, have pair cap at most five and are three-sunflower-free, their number is O(q²). Conversely, at a fixed height and a fixed height scalar one can keep just the two-intersection auxiliary family on all q² row labels. Thus the order q² is attained. The upper bound allows different final widths.

Each full row in one public chart is, before removing input zero, the graph of an affine 𝔽₅-linear map on F. It is an e-dimensional affine flat in a 2e-dimensional ambient space over 𝔽₅. A subset of density δ in an e-flat contains at least cδq² affine five-point lines for e sufficiently large. Indeed, choose a dimension mδ in which every subset of density at least δ/2 contains a line, by density Hales–Jewett. A uniform affine embedding of that dimension into the e-flat sees density at least δ/2 with probability at least δ/2. The affine group acts transitively on lines, so double counting and the constant number of lines in the test flat give the stated lower bound. [D. H. J. Polymath, density Hales–Jewett theorem](https://arxiv.org/abs/0910.3926)

The ambient chart has q²(q²−1)/20 lines. A retained line can have at most two owners at cap five, since three owners would have precisely that line as every pair intersection. At cap four it has at most one. Thus in a given chart there are Oδ(q²) rows retaining at least δq inputs. In a hypothetical sequence with n/q² → ∞ the mean retained width w̄ in each chart is o(q).

Let mₜ𝓏 count all selected original rows with output z at input t in one chart and rₜ𝓏 those still containing that point. On the complete q³-label probability space, outputs at distinct inputs are independent and uniform. Their difference is a nonzero linear form in (a,b), and c is uniform at both heights. The mean-zero subspaces of functions of the different outputs are orthogonal. Projecting the indicator of the selected labels onto these spaces gives the first bound below. The second uses r ≤ m, ∑r = nw̄, and Cauchy–Schwarz.

```math
\sum_{t\ne0,z}(m_{tz}-n/q)^2\le q^2n,\qquad \frac{\sum_{t,z}r_{tz}^2}{n^2}\le\frac{\bar w}{q}+\frac{q}{\sqrt n}\sqrt{1+q^2/n}.
```

Consequently two uniform selected rows have a common retained chart point with probability o(1). A shared auxiliary point requires equality of a, b, C₀ or C₁. Each of these four coordinates has fibres of size at most q² in the full construction, so this contributes at most 4q²/n. Three random rows are distinct and pairwise disjoint with probability tending to one. This contradicts sunflower-freeness and proves the quadratic bound.

## Every one of the four charts must retain positive density

There is a quantitative complement valid under arbitrary deletions with no cap assumption. If n/q² → ∞ and the selected, trimmed rows are distinct and three-sunflower-free, their mean retained width in each individual public chart is at least (1/50 − o(1))q. For each ε > 0, at most Oε(q²) rows can have width at most (1/50 − ε)q in a specified chart, by applying the mean bound to those rows alone.

Fix a watched chart h\* and let h₀ be the other chart at its height β. Call the other height α. Choose slope v = −ρ⁴/h₀ in (q−1)/4 ways, fixing one ρ for each v. For w ≠ 0, partition label space into the q² lines of direction (1,v,w) in coordinates (a,b,Cα). The singular chart for these leading differences is h₀. The two α charts are bijective and each gives a single common nonzero chart point along the entire line, because the difference equation divided by the line parameter is independent of the row.

On such a line use parameter τ with leading direction (1,v). Its β scalar is a quadratic C\* + Bτ + Aτ² with A = (β−α)Q(1,v) ≠ 0. Colour the rows by Tr((B+2Aτ)/ρ⁵) ∈ 𝔽₅. Use two groups of colours, {1,2} and {3,4}. For any pair in one group the trace of the β secant slope divided by ρ⁵ is their average and is nonzero. The β scalars differ and the singular chart has no hit. The four auxiliary coordinate labels differ as well. The two α points and one unique point in h\* therefore comprise all the original common points of this pair.

Join a pair in a group when both rows retain its h\* point. An independent set in this graph has at most four rows. Restricted to such a set, all pair intersections are determined by the retained subsets of the same two α points. At most four masks on two symbols, with repetitions, can avoid three equal pair intersections. One verification observes that a mask can occur at most twice and enumerates the 3⁴ possible multiplicities. Two copies of each singleton attain four. By Turán’s theorem a group of size s has at least s²/8 − s/2 joined pairs.

For fixed v, each row has nonzero colour for at least 4q/5−1 of the q−1 choices of w. Its derivative is w plus a fixed linear expression in the row’s leading entries, so the trace takes each colour on q/5 choices before excluding w = 0. Average the two groups on the q² lines and then w and v. A joined pair is counted at most once because its leading slope v and its scalar slope w determine its line. With θ = (4q/5−1)/(q−1), Cauchy–Schwarz gives

```math
\sum_{t,z}\binom{r_{tz}}2\ge\frac{(q-1)^2}{4}\left(\frac{\theta^2n^2}{16q^2}-\frac n2\right).
```

Combine this estimate with the preceding upper bound on ∑r²/n². When n/q² → ∞ the lower bound on that quantity tends to 1/50, which proves the claim. If the watched chart is completely omitted, each group already has at most four rows, giving the explicit bound n ≤ 8q²/θ.

## What a five-point line forces at cap six

Let h,h′ be the two charts of one height and put r = h′/h. A five-point line in a row of chart h at inputs t + jρ, j ∈ 𝔽₅, determines a single common point in h′ for every original row containing the line. Two distinct owners have leading difference proportional to (1,−ρ⁴/h), by subtracting two chart equations. Their intercept difference is thus determined by the value t⁵−ρ⁴t. The forced mate is at the unique input u solving the equation below, and its output agrees for all owners. Uniqueness holds because r is outside the subgroup of fourth powers. A line avoiding input zero has u ≠ 0.

```math
u^5-r\rho^4u=t^5-\rho^4t,\qquad t=\rho P(z),\quad u=\rho R(z),\qquad P(z)=\frac{z^5-rz}{1-r},\quad R(z)=\frac{z^5-z}{1-r}.
```

The parametrization follows by writing z = (t−u)/ρ. The forced mate is independent of the base input and the generator chosen for the same line. A line with at most one original owner already determines at most one retained pattern. For a line with more owners, the preceding calculation forces the same mate for every one. The six-point pattern therefore has at most two retained owners in a cap-six sunflower-free subfamily. The number of possible patterns per chart is O(q⁴), bounded by the number of ambient affine lines.

Suppose the retained inputs of one row contain t\*+U in h and u\*+W in h′, allowing input zero to be omitted. Here U,W are 𝔽₅-linear subspaces of codimensions a,b ≤ M, possibly different for every row. There are at least c(M)q² compatible line-and-mate patterns in that row for a positive c(M) depending only on M. Hence any cap-six sunflower-free deletion contains at most C(M)q² rows of this form. This applies in particular to deletions by affine trace conditions.

For a proof require ρ ∈ U, ρP(z) ∈ t\*+U, ρR(z) ∈ u\*+W. Let U⊥,W⊥ be the annihilators under the field trace. The 2a+b conditions on ρ have full rank unless l + mP(z) + nR(z) = 0 for a nonzero triple from U⊥ × U⊥ × W⊥. The polynomials 1,P,R are independent over F since r ≠ 1. Each triple excludes at most five z, so at most 5(5²ᵃ⁺ᵇ−1) z are exceptional. Also exclude P(z) ∈ 𝔽₅ and R(z) = 0 to keep all inputs nonzero, costing at most 30 more. Each remaining z has q/5²ᵃ⁺ᵇ choices of ρ before discarding zero. Every resulting line and its mate have exactly 20 descriptions, from five base inputs and four generators. Double counting with the preceding ambient bound proves the claim for all sufficiently large q.

## Next test at caps six and four

For arbitrary input sets A,B ⊂ F of densities at least δ, establish or disprove the following bound with a positive constant independent of the extension degree and the allowed r. A counts inputs retained in h and B those retained in h′.

```math
\#\{(\rho,z):\rho\ne0,\ \rho(P(z)+j)\in A\ \ (\forall j\in\mathbb F_5),\ \rho R(z)\in B\}\ \ge\ c_\delta q^2.
```

The retention theorem gives constant density in both charts for all but O(q²) rows of a hypothetical larger sunflower-free deletion. The displayed estimate would therefore settle the cap-six deletion question for arbitrary masks. Counting lines in A alone leaves the mate’s membership in B undetermined. The same line-and-mate algebra works for two common-height Frobenius charts in characteristic three with cube in place of fifth power and nonsquare r. There it forces a four-point pattern, giving a direct test at cap four for that class of constructions. The general cap-four family need not possess a field coordinatization. Its unresolved constraint is to realize the locally triangle-free point links and the globally mixed four-point pairs in a superquadratic family, or prove they are incompatible.

## Precedents, independent checks and scope

The bound on the total kernel dimension is the linearized Reed–Solomon mechanism across conjugacy classes. The elementary eigenvalue proof above specializes it to the present field and coordinates. The nonlinear heights, the sunflower-free height fibres and the treatment of equal leading labels establish the sunflower conclusions here. Chizewer gives upper bounds for restricted intersections and states the exponential-scale equivalence in Question 1.7. Axante, Budala, Chitic, Dumitru and Nacu’s recursive study addresses unrestricted lower bounds and several small widths. These comparisons establish methodological precedents. Historical priority for the exact cap-eight and degree-m statements has not been determined. [Martínez-Peñas](https://arxiv.org/abs/1710.03109) · [Chizewer](https://arxiv.org/abs/2307.01374) · [Sunflower-Free Uniform Families](https://arxiv.org/abs/2609.06175)

The first verifier builds the actual sets. For q = 5 it checked all 7,750 pairs on 125 rows of width 62, finding 4,000 overlaps of size three and 3,750 of size eight. It checked all 317,750 triples for equal pair intersections. For q = 25 it checked 20,910 pairs on a reproducible sample of 205 rows of width 302. It exhaustively counted the fibres of all difference maps at q = 5,25,125, a total of 96, 2,496 and 62,496 maps respectively. It also found an explicit three-sunflower after each of the four possible whole-chart deletions at q = 25.

The same verifier checks the two-symbol mask maximum, each nonaxis Fourier support for q = 5,25 and every forced-mate parametrization for q = 5,25,125 in each ordered pair of sibling charts. At q = 125, each chart had 744 input lines avoiding zero and each line’s pattern had its predicted 20 parametrizations. For the indicated pair of trace-coset masks, exactly 120 field parameters had independent trace constraints and there were 120 solutions, in each of the four chart choices.

The second verifier tests the first stage beyond cubic. Over fields of sizes 7 and 49 it exhausts the 57 and 2,451 projective directions of a three-coefficient linearized polynomial in five charts. The total kernel dimension never exceeds two. It constructs 88 rows of the four-parameter family over the prime field of size seven, including vertical and equal-height cases. All 3,828 pair intersections have sizes from 1 to 66, each width is 348, and all 109,736 triples pass. These are exhaustive polynomial-direction checks in the two specified fields and a sample of the four-parameter rows. The induction proves the result for all extension degrees.

### Verifier for the cubic construction and deletion identities

```python
"""Exact checks for four characteristic-five charts and a one-chart deletion."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


class Field:
    def __init__(self, modulus):
        # Coefficients below the leading term of a monic polynomial over F_5.
        e = len(modulus)
        self.q = q = 5**e
        digits = [tuple((a // (5**i)) % 5 for i in range(e)) for a in range(q)]

        def encode(v):
            return sum((d % 5)*5**i for i,d in enumerate(v))

        def mul(a,b):
            out = [0]*(2*e-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    out[i+j] += x*y
            for i in range(len(out)-1,e-1,-1):
                for j,z in enumerate(modulus):
                    out[i-e+j] -= out[i]*z
            return encode(out[:e])

        self.plus = [[encode(x+y for x,y in zip(a,b)) for b in digits] for a in digits]
        self.times = [[mul(a,b) for b in digits] for a in digits]
        self.neg = [a.index(0) for a in self.plus]
        assert all(1 in a for a in self.times[1:])
        self.inv = [0]+[a.index(1) for a in self.times[1:]]
        self.sq = [self.times[a][a] for a in range(q)]
        self.four = [self.sq[b] for b in self.sq]
        self.five = [self.times[a][self.four[a]] for a in range(q)]
        self.eta = next(a for a in range(1,q) if a not in self.sq)
        self.hs = []
        assigned = set()
        for h in range(1,q):
            if h not in assigned:
                self.hs.append(h)
                assigned.update(self.times[h][v] for v in self.four if v)
        assert len(self.hs)==4 and len(assigned)==q-1
        self.tr = []
        for a in range(q):
            x,t = a,0
            for _ in range(e):
                t = self.plus[t][x]
                x = self.five[x]
            assert t<5
            self.tr.append(t)

    def sub(self,a,b):
        return self.plus[a][self.neg[b]]

    def norm2(self,a,b):
        return self.sub(self.sq[a],self.times[self.eta][self.sq[b]])


def build(f, labels, omit=None):
    q, add, mul = f.q, f.plus, f.times
    names, rows = {}, []
    for a,b,c in labels:
        output = set()

        def add_point(*name):
            output.add(names.setdefault(name,len(names)))

        for height,C in enumerate((c,add[c][f.norm2(a,b)])):
            for j in (2*height,2*height+1):
                if j!=omit:
                    h = f.hs[j]
                    for t in range(1,q):
                        value = add[add[mul[a][f.five[t]]][mul[mul[h][b]][t]]][C]
                        add_point("public",j,t,value)
            # Rows with fixed height value receive an intersecting, cap-two family.
            for j,t in product(range(2),range(q)):
                value = f.sub(add[b][f.sq[a] if j else 0],mul[t][a])
                add_point("height",height,C,"graph",j,t,value)
            add_point("height",height,C,"slope",a)
            for d in range(q):
                if d!=b:
                    add_point("height",height,C,"pair",a,min(b,d),max(b,d))
        for z in range(4):
            add_point("a marker",a,z)
        for z in range(3):
            add_point("b marker",b,z)
        for t in range(q):
            add_point("b graph",b,t,add[c][mul[a][t]])
        for d in range(q):
            if d!=c:
                add_point("vertical",a,b,min(c,d),max(c,d))
        assert len(output)==12*q+2-(q-1 if omit is not None else 0)
        rows.append(output)
    return rows


def direct(f, all_triples):
    q = f.q
    if all_triples:
        labels = list(product(range(q),repeat=3))
    else:
        rng = Random(25)
        labels = sorted({tuple(rng.randrange(q) for _ in range(3)) for _ in range(130)}
                        | {(1,1,c) for c in range(q)}
                        | {(0,b,1) for b in range(q)}
                        | {(a,0,f.neg[f.norm2(a,0)]) for a in range(q)})
    sets = build(f,labels)
    sizes = Counter(len(a & b) for a,b in combinations(sets,2))
    assert set(sizes)=={3,8}
    if all_triples:
        assert sizes[3]==len(sets)*4*q*(q-1)**2//10
        rows = [sum(1<<v for v in a) for a in sets]
        for a,b,c in combinations(rows,3):
            assert (a & b)!=(a & c) or (a & b)!=(b & c)
    print("direct",q,"rows",len(sets),"width",12*q+2,"pair counts",sorted(sizes.items()),
          "triples",comb(len(sets),3) if all_triples else 0)


def linearized(f):
    q, add, mul = f.q,f.plus,f.times
    # Count all fibres of all difference maps; no trace/root formula is used.
    counts = Counter()
    for a,b in product(range(q), repeat=2):
        if a==b==0:
            continue
        bad = 0
        for h in f.hs:
            freq = Counter(add[mul[a][f.five[t]]][mul[mul[h][b]][t]] for t in range(q))
            profile = tuple(sorted(Counter(freq.values()).items()))
            counts[profile] += 1
            if len(freq)!=q:
                bad += 1
                assert set(freq.values())=={5}
        assert bad==int(a!=0 and b!=0)
    print("all chart difference maps",q,sum(counts.values()),sorted(counts.items()))


def deletion(f, omit):
    q, add, mul = f.q,f.plus,f.times
    dense_height = 1-omit//2
    lone = omit ^ 1
    sign = 1 if dense_height==0 else 4
    u,v = 1,f.neg[f.inv[f.hs[lone]]]
    A = mul[sign][f.norm2(u,v)]
    assert A and f.hs[lone]!=0
    # Lines with (a,b,C_dense)=(t,b0+tv,C0+tw) and w!=0.
    checked = 0
    for b0,C0,w in product(range(q),range(q),range(1,q)):
        base_derivative = mul[2][f.sub(0,mul[f.eta][mul[b0][v]])]
        B = add[w][mul[sign][base_derivative]]
        seen = {}
        for t in range(q):
            a,b = t,add[b0][mul[t][v]]
            C = add[C0][mul[t][w]]
            c = f.sub(C,f.norm2(a,b)) if dense_height else C
            color = f.tr[add[B][mul[2][mul[A][t]]]]
            if color:
                seen.setdefault(color,[]).append((a,b,c))
        for group in seen.values():
            for p,r in combinations(group,2):
                a,b,c = p
                d,e,g = r
                C1 = add[c][f.norm2(a,b)] if lone//2 else c
                C2 = add[g][f.norm2(d,e)] if lone//2 else g
                assert C1!=C2
                assert all(add[add[mul[a][f.five[x]]][mul[mul[f.hs[lone]][b]][x]]][C1]
                           !=add[add[mul[d][f.five[x]]][mul[mul[f.hs[lone]][e]][x]]][C2]
                           for x in range(q))
            checked += comb(len(group),3)
            if checked and len(group)>=3:
                sets = build(f,group[:3],omit=omit)
                first,second,third = sets
                assert first & second == first & third == second & third
                print("deleted chart",q,omit,"sunflower",group[:3],"core",len(first & second))
                return
    assert q==5 and checked==0


def mask_bound():
    maxima = []
    for counts in product(range(3), repeat=4):
        masks = [m for m,n in enumerate(counts) for _ in range(n)]
        if all(a & b != a & c or a & b != b & c for a,b,c in combinations(masks,3)):
            maxima.append(len(masks))
    assert max(maxima)==4
    print("two-point mask maximum",max(maxima))


def fourier_supports(f):
    q, add, mul = f.q, f.plus, f.times
    by_row = Counter()
    for u,v in product(range(1,q),repeat=2):
        h,rho = next((h,t) for h in f.hs for t in range(1,q)
                     if mul[u][f.four[t]]==f.neg[mul[h][v]])
        image = {add[mul[u][f.five[t]]][mul[mul[h][v]][t]] for t in range(q)}
        support = {w for w in range(1,q) if all(f.tr[mul[w][x]]==0 for x in image)}
        check = {w for w in range(1,q) if mul[mul[w][u]][f.five[rho]] in range(1,5)}
        assert support==check and len(support)==4
        for w in support:
            by_row[u,w] += 1
    assert set(by_row.values())=={4} and len(by_row)==(q-1)**2
    print("singular Fourier supports",q,len(by_row),"each size four transversally")


def mate_patterns(f):
    q, add, mul = f.q, f.plus, f.times
    for k in range(4):
        h, other = f.hs[k],f.hs[k^1]
        r = mul[other][f.inv[h]]
        den = f.inv[f.sub(1,r)]
        multiplicities = Counter()
        indep_z = 0
        coset_points = 0
        lam = 5 if q>5 else 1
        for z in range(q):
            P = mul[den][f.sub(f.five[z],mul[r][z])]
            R = mul[den][f.sub(f.five[z],z)]
            adj = mul[lam][R]
            independent = all(add[mul[i][P]][mul[j][adj]]>=5
                              for i,j in product(range(5),repeat=2) if i or j)
            solutions = 0
            for rho in range(1,q):
                t,u = mul[rho][P],mul[rho][R]
                target = f.sub(f.five[t],mul[f.four[rho]][t])
                assert f.sub(f.five[u],mul[mul[r][f.four[rho]]][u])==target
                line = tuple(sorted(add[t][mul[j][rho]] for j in range(5)))
                if 0 not in line:
                    assert u!=0
                    multiplicities[line,u] += 1
                if f.tr[rho]==0 and f.tr[t]==1 and f.tr[mul[lam][u]]==2:
                    assert all(f.tr[x]==1 for x in line)
                    solutions += 1
            if independent:
                indep_z += 1
                assert 125*solutions==q
            coset_points += solutions
        assert all(n==20 for n in multiplicities.values())
        assert len({line for line,u in multiplicities})==len(multiplicities)==(q-1)*(q-5)//20
        if q==125:
            assert indep_z and coset_points
        print("forced mates",q,k,len(multiplicities),"lines",indep_z,
              "independent parameters",coset_points,"trace-coset solutions")


if __name__=="__main__":
    mask_bound()
    for modulus in ([0],[2,0],[1,1,0]):
        f = Field(modulus)
        linearized(f)
        mate_patterns(f)
        if f.q<=25:
            fourier_supports(f)
            direct(f,all_triples=(f.q==5))
        if f.q==25:
            for omit in range(4):
                deletion(f,omit)
```

### Verifier for the four-parameter stage

```python
"""Check the four-parameter construction and the total kernel dimension."""

from collections import Counter
from itertools import combinations, product
from random import Random


def kernel_check(extension):
    p = 7
    q = p**(1+int(extension))

    def plus(x,y):
        return (x%p+y%p)%p + p*((x//p+y//p)%p)

    def times(x,y):
        a,b,c,d = x%p,x//p,y%p,y//p
        return (a*c-b*d)%p + p*((a*d+b*c)%p)  # X squared equals -1.

    def power(x,n):
        result = 1
        while n:
            if n%2:
                result = times(result,x)
            n //= 2
            x = times(x,x)
        return result

    modes = {}
    for h in range(1,q):
        modes.setdefault(power(h,(q-1)//(p-1)),h)
    assert len(modes)==6
    terms = []
    for h in list(modes.values())[:5]:
        terms.append([(t,times(h,power(t,p)),times(power(h,p+1),power(t,p*p)))
                      for t in range(q)])
    mult = [[times(x,y) for y in range(q)] for x in range(q)]
    add = [[plus(x,y) for y in range(q)] for x in range(q)]
    histogram = Counter()
    for lead in range(3):
        for tail in product(range(q),repeat=2-lead):
            a,b,c = (0,)*lead+(1,)+tail
            nullities = []
            for table in terms:
                zeros = sum(add[add[mult[a][x]][mult[b][y]]][mult[c][z]]==0 for x,y,z in table)
                nullities.append({1:0,p:1,p*p:2}[zeros])
            budget = sum(nullities)
            assert budget<=2 and nullities.count(0)>=3
            histogram[budget] += 1
    print("three leading coefficients",q,"projective directions by total nullity",sorted(histogram.items()))


def symbols(label):
    p = 7
    s = len(label)-1
    if s==1:
        a,b = label
        for j,t in product(range(2),range(p)):
            yield ("base graph",j,t,(b+j*a*a-t*a)%p)
        yield ("base marker",a)
        for v in range(p):
            if v!=b:
                yield ("base pair",a,min(v,b),max(v,b))
        return
    vec,c = label[:-1],label[-1]
    heights = [0]
    for i in range(0,s,2):
        b = vec[i+1] if i+1<s else 0
        heights.append((vec[i]**2-3*b*b)%p)  # 3 is a nonsquare mod 7.
    for i,height in enumerate(heights):
        value = (c+height)%p
        for h in range(1,2*s):
            # Over the prime field Frobenius fixes t and the norm coefficient is h**j.
            slope = sum(x*h**j for j,x in enumerate(vec))%p
            for t in range(1,p):
                yield ("public",i,h,t,(value+t*slope)%p)
        for point in symbols(vec):
            yield ("height fibre",i,value,point)
    for d in range(p):
        if d!=c:
            yield ("vertical",vec,min(c,d),max(c,d))


def direct():
    rng = Random(20261125)
    labels = set(rng.sample(list(product(range(7),repeat=4)),65))
    labels.update((1,2,3,c) for c in range(7))
    labels.update((a,b,1,0) for a,b in product(range(4),repeat=2))
    rows = [set(symbols(label)) for label in sorted(labels)]
    assert all(len(row)==348 for row in rows)
    pairs = {(i,j):rows[i] & rows[j] for i,j in combinations(range(len(rows)),2)}
    sizes = [len(pair) for pair in pairs.values()]
    assert min(sizes)==1 and max(sizes)<=225
    triples = 0
    for i,j,l in combinations(range(len(rows)),3):
        assert pairs[i,j]!=pairs[i,l] or pairs[i,j]!=pairs[j,l]
        triples += 1
    print("four-parameter rows",len(rows),"width",348,"pairs",len(pairs),
          "observed range",min(sizes),max(sizes),"triples",triples)


if __name__=="__main__":
    kernel_check(False)
    kernel_check(True)
    direct()
```

# A point link with quadratically many private triples

23 November 2026. There are three-sunflower-free families of width k and pair cap four in which every row through a specified point x has Θ(k²) private triples through x. Both sides of its point link have equal size. The pairs meeting only at x have density 2/3 across the sides, with vanishing discrepancy on all large subsets, and density zero within either side. Every pair of distinct rows has exactly one shared point carrying opposite signs. Thus an O(k) count at a single point fails even after averaging over all rows through that point. The construction has quadratic size. A second copy gives the required global intersection frequencies, while exposing a large cut that a superquadratic example must avoid.

## The two finite fields

Let q be a power of three. Choose s distinct nonzero square slopes in 𝔽q, with 1≤s≤(q−1)/2, and use every intercept c in 𝔽q. At x put m=qs rows on each of two sides. A row on the first side contains the q grid points (t,bt+c). A row on the second side contains (t,bt³+c). Give every grid incidence the same sign, and the two sides opposite signs at x. Within a side, different slopes give one grid intersection and distinct rows of equal slope give none.

On opposite sides with slopes b=u² and d=v², substitute t=(u/v)r. The difference dt³−bt is (u³/v)(r³−r). The map r↦r³−r has kernel 𝔽₃ and image the hyperplane of absolute trace zero. Indeed its image has q/3 elements and lies in the kernel of the surjective trace. For a fixed row and a fixed opposite slope, precisely q/3 of the q intercepts yield three common grid points. The others yield none.

Two auxiliary lists enforce the sign condition within a side. Let Q be the least power of two at least q. Inject the slope labels and intercept labels into 𝔽Q, writing their images B,C. Fix λ of absolute binary trace one. In list h=0,1 the row contains the point with input t and output C+Bt+h√B for every t in 𝔽Q. Give this incidence sign (−1) to the power Tr(λBt²). Each side uses its own lists. For B≠B′ there is one meeting input tₕ in each list. With ΔB=B+B′ one has t₁+t₀=1/√ΔB. The two disagreement bits therefore sum in 𝔽₂ to

```math
\operatorname{Tr}\bigl(\lambda\,\Delta B(t_0^2+t_1^2)\bigr)=\operatorname{Tr}(\lambda)=1.
```

Exactly one auxiliary meeting separates the two rows. For a fixed side and slope add two common direction markers of constant sign and one point private to each pair of distinct intercepts, with opposite signs at its two owners. Distinct slopes share none of these markers or private points. All rows now have width k=2q+2Q+2. Within a side every pair intersects in four points and has one conflict. Across sides the intersection has size one or four and its only conflict is x. A sunflower of three rows would place all three pairwise sign differences on the same core. On that core each coordinate contributes an even number to the sum of the three pairwise Hamming distances, while three distances of one sum to three. This proves sunflower-freeness.

## Exact mixing and private triples

Let H be the m by m matrix of the cross pairs meeting in four points, and J the all-ones matrix. Each row and column of H has sum m/3. Fourier transform the intercept variable over 𝔽q. The zero-frequency slope matrix of H has all entries q/3. For a nonzero frequency w the (b,d) entry is q/3 when w=±v/u³ and zero otherwise, by character orthogonality on the trace hyperplane. Square-root representatives are taken modulo sign. As either slope varies with the other fixed, its normal ±v/u³ is distinct, since cubing permutes 𝔽q. Each nonzero-frequency block is q/3 times a partial permutation. At least one such block is nonzero. It follows, in the ordinary unnormalized operator norm, that

```math
\|H-J/3\|_{\mathrm{op}}=q/3,\qquad
\left|e_H(U,V)-|U||V|/3\right|\le(q/3)\sqrt{|U||V|}.
```

The singleton graph is the cross complement. Its discrepancy divided by m² tends to zero whenever s→∞, including 1≪s≪q. Any two grid points in a cross four-point intersection belong to at most one row on each side, since two different rows on one side share at most one grid point. Together with x those points thus form a private triple with exactly the original two owners. Each row has m/3 cross four-point partners and exactly 3(m/3)=m private triples arising from conflicts at x. With all square slopes, m=q(q−1)/2. Every unordered pair of that row’s q grid points occurs exactly once among these witnesses. The residual triples of grid inputs are the affine lines of 𝔽q viewed as a vector space over 𝔽₃. The construction attains the immediate pair-counting ceiling on these q points.

## Two points with the correct global frequencies

Make a second copy with a new distinguished point and nonsquare slopes, keeping the same public grid. Use a disjoint set of auxiliary points and reverse the sign on every grid incidence in this copy. For slopes in the same nonsquare class the earlier kernel proof gains only a common nonzero scale. Between copies, curves of the same type meet once because their slopes differ. For different types the slope ratio is a nonsquare, so the additive difference has trivial kernel and is a bijection. Thus every cross-copy pair meets once and its signs disagree there. The parity proof covers the combined family, and the private triples through each distinguished point persist.

With both slope classes complete, each copy has 2m rows and the family has n=4m=2q(q−1) rows. Every row has exactly 4m/3−1 four-point partners. Globally the fraction of four-point pairs tends to 1/3 and the fraction of singleton pairs to 2/3. Between the two halves the four-point density is exactly zero. Each distinguished point is present in half the rows. These explicit failures of mixing and diffuseness separate this construction from a superquadratic critical family. A literal third copy using a third disjoint nonempty set of linear slopes on this grid and its own auxiliary points would create a sunflower. Through any grid point take one linear row from each copy. The three pair intersections would equal that grid point. This last observation assumes full intercept classes and no added shared points between copies.

# A quadratic upper bound from the multiplicities of four point intersections

Let ℋ be the set of distinct four-point intersections in an arbitrary three-sunflower-free family of n rows, each of width at most k and pair cap four. A member of ℋ belongs to exactly two rows. Three owners would make a sunflower since the cap is four. Write D for the maximum, over unordered pairs of ground points, of the number of members of ℋ containing that pair. Set D=0 when ℋ is empty. The following bound holds without assumptions on group actions or signs.

```math
n=O\!\left(k^2\sqrt{\max\{1,D\}}\right).
```

Here is a finite count that also applies to a chosen collection 𝒞 of four-point intersections. Write mᵤᵥ for the number of rows containing u,v and hᵤᵥ for the number of members of 𝒞 containing u,v. If the latter counts are bounded by d, distinct four-sets use distinct pairs of owners. Hence hᵤᵥ≤min(d,binom(mᵤᵥ,2))≤mᵤᵥ√(d/2). Summing the six contributions of each four-set gives

```math
6|\mathcal C|\le n\binom{k}{2}\sqrt{d/2}.
```

If the asserted big-O estimate failed, take a sequence with n/(k²√max(1,D))→∞. The established cap-four reduction supplies a positive-fraction critical subfamily of n′ rows. On it the number of four-point pairs is (1/6+o(1))(n′)². The bound D passes to this subfamily, and the finite inequality contradicts n′/(k²√max(1,D))→∞. In particular, families of ternary projective subspaces satisfying the cap and sunflower hypotheses have size O(k²), even for arbitrary row selections. Their four-point intersections are projective lines and each pair of points determines one line. More generally a proposed collection covering a fraction f of the four-pairs on a critical slice needs d≥(2−o(1))(fn′/binom(k,2))² for fixed f>0.

## A finite bound with a variable intersection size

There is a direct extension beyond fixed cap four. Suppose all rows are nonempty, have width at most k, and the family is three-sunflower-free. Suppose every nonsingleton pair intersection has size at least r≥2, and at most t rows own any fixed pair of ground points, with t≥1. No upper bound on the intersection sizes is needed. Then

```math
n\le4k\left(1+\frac{(k-1)(t-1)}{r-1}\right).
```

Indeed at a fixed x, remove x from its owner rows. A residual row meets at most (k−1)(t−1)/(r−1) other residual rows. Count shared points and use the minimum intersection size r−1 whenever the residual intersection is nonempty. A maximal disjoint subfamily of these residual rows has at most two members, since three would lift to a sunflower with core x. Its closed neighborhoods in the graph of intersecting residual rows cover the link. Thus at most 2(1+(k−1)(t−1)/(r−1)) rows contain x. In the original family the union of at most two maximal-disjoint representatives covers all rows by at most 2k point links. For an intersecting original family, one representative suffices and the bound gains a factor of two.

If the only intersection sizes are 0, 1 and r, each r-set has exactly two owners when it occurs as a pair intersection. A bound d on the number of distinct r-intersections through any pair of points therefore gives binom(t′,2)≤d for its number t′ of joint owners. One may take t=⌊(1+√(1+8d))/2⌋. For projective subspaces over any field of finite order q, with pair intersections at most a projective line, take r=q+1 and t=2. This proves the explicit bound 4k(1+(k−1)/q), including fields whose order grows with k.

For arbitrary intersection sizes there is a weaker direct conversion from distinct sets to joint owners. Among m≥1 sunflower-free rows there are at least m−1 distinct sets realized as pair intersections. If m≥2 choose an inclusion-maximal such set S. Any two of its owners intersect in precisely S, by maximality. It therefore has exactly two owners. Remove one, which eliminates the label S, and apply induction. Thus if at most d distinct realized intersections contain any given ground pair, there are at most d+1 joint owners of such a pair. With r=2 the finite bound applies even when the maximum intersection size is unrestricted. Dependence on d is essential in this argument.

## What must happen at two shared points

For distinct ground points u,v form a graph Gᵤᵥ with one edge ab for each repeated four-set {u,v,a,b}. Summing over only pairs with at most d edges gives at most n·binom(k,2)√(d/2) edge occurrences, by the same finite count. On a hypothetical superquadratic critical slice, a uniformly sampled four-point pair followed by two of its four points therefore almost surely lands in a graph with more than d edges for every d=o((n/k²)²).

In the branch where almost every pair has exactly one conflicting sign, the previous private-triple count gives a further condition in those same large graphs. Each private triple of a four-point pair gives three degree-one endpoint occurrences. For {u,v,a} the vertex a is a leaf in Gᵤᵥ, and the other two choices of the retained pair give two more leaves. There are twelve endpoint occurrences per shared four-set. At least 1/4−o(1) of them must be leaves, or at least (1+2γ)/4−o(1) using the earlier fraction γ of cyclic remaining triples. Discarding the small graphs above loses o(1) of the total sampling mass. A concrete next test is to use the common owner rows behind the different Gᵤᵥ to force a leaf fraction strictly below 1/4, or to realize that fraction in a diffuse construction. The single-point model proves why a bound inside one link cannot resolve this test.

One large graph can exceed the proposed threshold. In the construction take its distinguished point x and any public grid point z. Exactly 2s rows own x,z, one for each slope on each side, and all pairs among these rows give four-sets. Thus G(x,z) has binom(2s,2) edges. Each of the s² cross pairs contributes an isolated edge because its two remaining grid points cannot appear with z in another row on either side. The isolated-edge proportion is at least s/(2s−1), tending to 1/2. This calculation and the direct checks at q=9 make compatibility across many pairs of ground points essential even for the two-point test.

# A global test for retaining parts of rows

On a critical subfamily choose entirely arbitrary subsets Pᵢ⊆Vᵢ, possibly using the full incidence information. For a uniformly sampled ordered pair of distinct rows write Y=|Vᵢ∩Vⱼ| and Z=|Pᵢ∩Pⱼ|. Every such choice satisfies

```math
\mathbb E|Z-1|\ge5/9-o(1).
```

This also holds without a fixed pair cap if, for independent uniform row indices including equality, the maximum point frequency, the disjoint-pair probability, and E[(Y−1)(Y−4)1{Y≥5}] all tend to zero in a three-sunflower-free sequence. These are the hypotheses of the point-link theorem below. They make diagonal first and second moment contributions negligible. The error in the bound is uniform over the retained subsets.

To prove it, write h=EZ, e=E[(Z−1)₊], b=Pr(Z=0)=1−h+e, and α=Pr(Y=4,Z=0). For each x let aₓ⁺,aₓ⁻ be the fractions of all rows retaining x on each side of its original link, and put δₓ=aₓ⁺−aₓ⁻. Cut convergence uniformly controls the set of retained owners at each point. The number of ordered retained singleton edges, in probability units, is (4/3)∑aₓ⁺aₓ⁻+o(1)=(h−∑δₓ²)/3+o(1). Indeed each link contributes its squared owner frequency times its cut error, summable to o(1), and h equals ∑(aₓ⁺+aₓ⁻)² up to the vanishing diagonal error. The original singleton mass is 2/3+o(1). Splitting according to whether its point was retained gives

```math
2b+e=1+3\alpha+\sum_x\delta_x^2+o(1),
\qquad e\ge(2h-1)/3-o(1).
```

For the second estimate write rₓ for the frequency of x in the retained rows and Cₓᵧ for the covariance of their two incidence indicators. For independent rows, with h₀=∑rₓ² and Dᵢ=∑ₓ∈Pᵢ rₓ, expansion gives

```math
\mathbb E[Z(Z-1)]=h_0^2+2\operatorname{Var}(D_i)+\sum_{x\ne y}C_{xy}^2-2\sum_xr_x^3+\sum_x r_x^4.
```

The cubic correction tends to zero since max rₓ→0 and h₀ is bounded. Off the diagonal, Z(Z−1)≤4(Z−1)₊ up to the stated tail, whose mean is o(1). Thus e≥h²/4−o(1). Now E|Z−1|=1−h+2e. For h≤2/3 use the quadratic lower bound, whose resulting expression decreases to 5/9 on that interval. For h≥2/3 the linear bound gives (1+h)/3−o(1). These prove the claim.

The equality pattern in this scalar calculation is h=2/3, b=4/9 and e=1/9. A sampling model realizes it asymptotically. With probability 2/3 take a uniform point of PG(d,3), otherwise take a uniform projective line, and retain a fixed hyperplane. It contains a fraction tending to 1/3 of points and a fraction tending to 1/9 of lines. Every other line meets it once. This gives limiting error 5/9 in the sampling model. The four-point multiplicity theorem above rules out realizing all those lines as the repeated four-sets in a superquadratic incidence family. Sharpness of the 5/9 bound for actual rows remains open. In the opposite direction, retaining each ground point independently with probability t gives expected error 1/3+(2/3)(t+(1−t)⁴)+o(1). Taking t=1−4⁻¹ᐟ³ gives a deterministic choice with error at most 1−2⁻⁵ᐟ³+o(1), about 0.6850.

## Precedents and reproducibility

Restricted-intersection sunflower bounds are studied by Chizewer. Janzer, Jin, Sudakov and Wu study how large a subfamily can avoid specified intersection sizes. Exactly one opposite coordinate is also the one-neighborly code condition in the work of Grytczuk, Kisielewicz and Przesławski. These provide context for the separate ingredients. Historical priority for the combined construction or the quantitative bounds is unestablished. The unrestricted conjecture remains open. [Chizewer](https://arxiv.org/abs/2307.01374) · [Janzer, Jin, Sudakov and Wu](https://arxiv.org/abs/2504.15264) · [Neighborly boxes and bipartite coverings](https://arxiv.org/abs/2402.02199) · [Statement and status of problem 20](https://mathworld.wolfram.com/SunflowerConjecture.html)

The checks below enumerate actual sets and incidence signs. At q=9 the two-point construction has 144 rows of width 52. All 10,296 pairs and 487,344 triples were checked, including an independent direct sunflower test. At q=27 it has 1,404 rows of width 120. All 984,906 pairs had one conflict, 657,072 met once, 327,834 met four times, and each row had 351 private triples through its distinguished point. Additional tests used a single distinguished point and a five-slope restriction. Integer Fourier sums verify the mixing calculation. At q=9 direct matrix products also check the centered operator identity. The projected moment identity was checked exactly on 512 incidence masks, and projective points and lines were enumerated through PG(5,3). The two cap-free finite counts were also checked on all 3,003 nonempty three-sunflower-free families of nonempty subsets of a four-point ground set.

```python
"""Direct checks of the signed two-sided point link, using Python's standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


class Field:
    def __init__(self, p, lower):
        # The modulus is X**len(lower) + sum(lower[i] * X**i).
        degree = len(lower)
        q = p**degree
        self.q = q
        digits = [tuple((x // p**i) % p for i in range(degree)) for x in range(q)]

        def encode(coefficients):
            return sum((u % p) * p**i for i, u in enumerate(coefficients))

        def multiply(a, b):
            result = [0] * (2*degree - 1)
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    result[i+j] += u*v
            for i in range(2*degree-2, degree-1, -1):
                for j, coefficient in enumerate(lower):
                    result[i-degree+j] -= result[i]*coefficient
            return encode(result[:degree])

        self.add = [[encode(u+v for u, v in zip(a,b)) for b in digits] for a in digits]
        self.mul = [[multiply(a,b) for b in digits] for a in digits]
        assert all(1 in self.mul[x] for x in range(1,q))
        self.neg = [row.index(0) for row in self.add]
        self.square = [self.mul[x][x] for x in range(q)]
        self.cube = [self.mul[x][self.square[x]] for x in range(q)]
        self.trace = []
        for x in range(q):
            t, total = x, 0
            for _ in range(degree):
                total = self.add[total][t]
                t = self.square[t] if p == 2 else self.cube[t]
            assert total < p
            self.trace.append(total)


def check(q, slope_count=None, enumerate_rows=False, two_roots=False):
    f_mod = {3:[0],9:[1,0],27:[1,2,0],81:[2,1,0,0]}
    g_mod = {3:[1,1],9:[1,1,0,0],27:[1,0,1,0,0],81:[1,1,0,0,0,0,0]}
    f, g = Field(3, f_mod[q]), Field(2, g_mod[q])
    squares = set(f.square) - {0}
    slopes = sorted(squares)
    if slope_count is not None:
        slopes = slopes[:slope_count]
    s, Q = len(slopes), g.q
    m, width = q*s, 2*q+2*Q+2
    lam = g.trace.index(1)
    root = [g.square.index(x) for x in range(Q)]
    directions = [slopes]
    if two_roots:
        directions.append(sorted(set(range(1,q))-squares)[:s])
    labels = [(color,side,b,c) for color,bs in enumerate(directions)
              for side,b,c in product(range(2),bs,range(q))]
    pt = {}

    def point(name):
        return pt.setdefault(name, len(pt))

    roots = [point(("root",color)) for color in range(len(directions))]
    rows, negative, pool = [], [], set()
    for color, side, b, c in labels:
        x = roots[color]
        row, minus = {x}, {x} if side else set()
        for t in range(q):
            inp = f.cube[t] if side else t
            z = point(("grid",t,f.add[f.mul[b][inp]][c]))
            row.add(z)
            pool.add(z)
            if color:
                minus.add(z)
        for h, t in product(range(2), range(Q)):
            v = c ^ g.mul[b][t] ^ (root[b] if h else 0)
            z = point(("binary",color,side,h,t,v))
            row.add(z)
            if g.trace[g.mul[lam][g.mul[b][g.square[t]]]]:
                minus.add(z)
        for marker in (0,1):
            row.add(point(("direction",color,side,b,marker)))
        for d in range(q):
            if d != c:
                z = point(("pair",color,side,b,min(c,d),max(c,d)))
                row.add(z)
                if c>d:
                    minus.add(z)
        assert len(row) == width
        rows.append(row)
        negative.append(minus)

    n = len(rows)
    assert n==2*m*len(directions) and len(pool)==q*q
    # The group labels b,c are used only to generate sets. Intersections below
    # are calculated directly from point identifiers.
    witnesses = [set() for _ in rows]
    degrees = [0] * n
    four_degrees = [0] * n
    core_counts = Counter()
    cross_matrix = [[0]*m for _ in range(m)] if q==9 else None
    pair_count = Counter()
    masks = [] if enumerate_rows else None
    for i, row in enumerate(rows):
        if enumerate_rows:
            masks.append(sum(1 << v for v in row))
        for j in range(i):
            common = row & rows[j]
            conflicts = {v for v in common if (v in negative[i]) != (v in negative[j])}
            assert len(conflicts)==1 and len(common) in (1,4)
            if labels[i][0]!=labels[j][0]:
                assert len(common)==1 and common <= pool
                pair_count["different roots",1] += 1
                continue
            x = roots[labels[i][0]]
            across = labels[i][1]!=labels[j][1]
            pair_count[across,len(common)] += 1
            if len(common)==4:
                four_degrees[i] += 1
                four_degrees[j] += 1
                if q==9:
                    core_counts.update(combinations(sorted(common),2))
            if across:
                assert conflicts=={x}
                if len(common)==4:
                    a = common - {x}
                    assert a <= pool
                    if cross_matrix is not None and labels[i][0]==0:
                        cross_matrix[j][i-m] = 1
                    degrees[i] += 1
                    degrees[j] += 1
                    for uv in combinations(sorted(a),2):
                        for l in (i,j):
                            assert uv not in witnesses[l]
                            witnesses[l].add(uv)
            else:
                assert len(common)==4 and len(common & pool)<=1
    assert pair_count[True,4]==len(directions)*m*m//3
    assert pair_count[False,4]==len(directions)*m*(m-1)
    assert pair_count["different roots",1]==(4*m*m if two_roots else 0)
    assert all(v==4*m//3-1 for v in four_degrees)
    assert all(d==m//3 for d in degrees)
    assert all(len(pairs)==m for pairs in witnesses)
    if 2*s==q-1:
        assert all(len(pairs)==comb(len(row & pool),2) for row,pairs in zip(rows,witnesses))
    if enumerate_rows:
        for a,b,c in combinations(masks,3):
            assert (a & b)!=(a & c) or (a & b)!=(b & c)
    if q==9:
        owners = Counter()
        for row in rows:
            owners.update(combinations(sorted(row),2))
        assert all(core_counts[pair]==comb(v,2) for pair,v in owners.items())
        assert max(core_counts.values())==comb(q,2)
        centered = [[3*v-1 for v in row] for row in cross_matrix]
        def dot(a,b):
            return sum(u*v for u,v in zip(a,b))
        gram = [[dot(a,b) for b in centered] for a in centered]
        for g_row,c_row in zip(gram,centered):
            assert [dot(g_row,col) for col in zip(*centered)]==[q*q*x for x in c_row]
        for x,z in product(roots,pool):
            owners_here = [i for i,row in enumerate(rows) if x in row and z in row]
            assert len(owners_here)==2*s
            endpoint_degree, cross_edges = Counter(), []
            for i,j in combinations(owners_here,2):
                edge = (rows[i] & rows[j])-{x,z}
                assert len(edge)==2
                endpoint_degree.update(edge)
                if labels[i][1]!=labels[j][1]:
                    cross_edges.append(edge)
            assert len(cross_edges)==s*s
            assert all(endpoint_degree[v]==1 for edge in cross_edges for v in edge)
    # For every slope pair, find its Fourier support by integer sums over the
    # set of actual intercept differences giving intersections on the grid.
    support = Counter()
    for b,d in product(slopes,repeat=2):
        image = {f.add[f.mul[d][f.cube[t]]][f.neg[f.mul[b][t]]] for t in range(q)}
        assert len(image)==q//3
        modes = []
        for w in range(1,q):
            counts = Counter(f.trace[f.mul[w][c]] for c in image)
            if counts[0]==len(image):
                modes.append(w)
            else:
                assert counts[0]==counts[1]==counts[2]
        assert len(modes)==2
        for w in modes:
            support["row",w,b] += 1
            support["col",w,d] += 1
    assert max(support.values())==1
    if 2*s==q-1:
        assert len(support)==2*s*(q-1)
    print(f"q={q}, Q={Q}, slopes={s}, roots={len(directions)}, rows={n}, width={width}, "
          f"pairs={comb(n,2)}, singleton={pair_count[True,1]+pair_count['different roots',1]}, "
          f"four_across={pair_count[True,4]}, four_within={pair_count[False,4]}, "
          f"private_through_root_per_row={m}, Fourier_norm={q//3}, "
          f"triples_checked={comb(n,3) if enumerate_rows else 0}")


def projective_marginals(d):
    # Enumerate PG(d,3) lines independently by normalizing nonzero vectors.
    def norm(a):
        first = next(v for v in a if v)
        return tuple(first*v % 3 for v in a)
    points = {norm(v) for v in product(range(3),repeat=d+1) if any(v)}
    lines = set()
    for a,b in combinations(points,2):
        other = [norm(tuple((u+j*v)%3 for u,v in zip(a,b))) for j in (1,2)]
        lines.add(frozenset([a,b]+other))
    assert all(len(line)==4 for line in lines)
    assert len(lines)*6==comb(len(points),2)
    plane = {a for a in points if a[0]==0}
    spectrum = Counter(len(line & plane) for line in lines)
    assert set(spectrum) == {1,4}
    assert 6*spectrum[4]==comb(len(plane),2)
    # Choose a uniform point with probability 2/3, a uniform line with 1/3.
    error = (Fraction(2,3)*Fraction(len(points-plane),len(points))
             + Fraction(spectrum[4],len(lines)))
    print(f"PG({d},3): points={len(points)}, hyperplane={len(plane)}, "
          f"lines_meeting_once={spectrum[1]}, contained={spectrum[4]}, mean_error={error}")


def scalar_checks():
    # The lower envelope follows from two analytic inequalities in the note.
    for k in range(201):
        h = Fraction(k,100)
        e = max(h*h/4,(2*h-1)/3)
        assert 1-h+2*e>=Fraction(5,9)
    h = Fraction(2,3)
    assert 1-h+2*max(h*h/4,(2*h-1)/3)==Fraction(5,9)
    # Direct finite form of the factorial-moment identity, including diagonals.
    parent = [{0,1,2,3},{1,2,3},{0,1,2},{0,1},{2,3}]
    for mask in range(1 << 9):
        selected = [{x for x in row if mask >> ((3*i+x)%9) & 1}
                    for i,row in enumerate(parent)]
        n = len(selected)
        p = [Fraction(sum(x in row for row in selected),n) for x in range(4)]
        h = sum(x*x for x in p)
        d = [sum(p[x] for x in row) for row in selected]
        var = sum((v-h)**2 for v in d)/n
        cov = sum((Fraction(sum(x in r and y in r for r in selected),n)-p[x]*p[y])**2
                  for x,y in product(range(4),repeat=2) if x!=y)
        z = [len(a & b) for a,b in product(selected,repeat=2)]
        assert Fraction(sum(u*(u-1) for u in z),n*n)==(
            h*h+2*var+cov-2*sum(u**3 for u in p)+sum(u**4 for u in p))
    print("Verified the projected covariance identity on 512 incidence masks.")


def intersection_labels():
    points = list(range(1,16))
    forbidden = [sum(1 << (v-1) for v in (a,b,c))
                 for a,b,c in combinations(points,3) if (a & b)==(b & c)==(a & c)]
    checked = 0
    for mask in range(1,1 << 15):
        if any(mask & triple == triple for triple in forbidden):
            continue
        selected = [v for v in points if mask & (1 << (v-1))]
        labels = {a & b for a,b in combinations(selected,2)}
        assert len(labels)>=len(selected)-1
        k = max(a.bit_count() for a in selected)
        t = max(1,max(sum((a & z)==z for a in selected)
                      for z in points if z.bit_count()==2))
        s = min((v.bit_count() for v in labels if v.bit_count()>=2), default=2)
        assert (len(selected)-4*k)*(s-1)<=4*k*(k-1)*(t-1)
        checked += 1
    print(f"Verified both cap-free finite counts on {checked} nonempty sunflower-free "
          "families on a four-point ground set with nonempty rows.")


if __name__ == "__main__":
    check(3, enumerate_rows=True)
    check(9, enumerate_rows=True)
    check(27)
    check(27, slope_count=5)
    check(9, enumerate_rows=True, two_roots=True)
    check(27, two_roots=True)
    for dimension in (2,3,4,5):
        projective_marginals(dimension)
    scalar_checks()
    intersection_labels()
```

# A sharp quadratic bound for families with two orbits of row pairs

23 November 2026. Let n distinct sets have width at most k and pair intersections of size at most four. Suppose a group of permutations of the ground set preserves the family and has at most two orbits on unordered pairs of distinct sets. If the family has no three-member sunflower, then n=O(k²). There are k-uniform examples of order k² with actual intersection sizes one and four and with one orbit for each size. The upper bound has an absolute implicit constant. The proof uses an asymptotic contradiction and does not compute that constant.

For the upper bound, suppose n/k²→∞. The established cap-three result implies max pₓ=o(1), where pₓ is the fraction of rows containing x. Indeed, removing x from those rows leaves a cap-three sunflower-free family. In any cap-four countersequence there is a positive-fraction subfamily with negligible disjoint-pair density. If that density stays positive, take the neighbors of a vertex of linear degree in the triangle-free disjointness graph. The moment identity below then forces both sizes one and four to occur in that subfamily. Each pair orbit has a single intersection size. Hence the original family has exactly those two sizes everywhere and one orbit for each. It is on the entire original family that we now apply the one-or-four law and use the group action.

For independent uniform rows I,J write Y=|Vᵢ∩Vⱼ| and μ=E Y=∑pₓ². The original family has μ→2 and limiting probabilities 2/3 and 1/3 for sizes one and four. The self-pair contribution to the second moment is at most k²/n. For a point x, let Jₓ join distinct owners whose whole intersection is x. Sampling x with weights pₓ²/μ, its normalized adjacency converges in cut distance to the balanced two-side kernel with value 2/3 across and zero within. These statements are proved in the point-link section below.

## Choosing the same partition under every symmetry

There is an intrinsic choice of a complete bipartite graph at a point. When the least adjacency eigenvalue of Jₓ is negative and simple, take the positive and negative coordinates of a real eigenvector as its two classes, omitting zeros. Otherwise take no graph. The two classes, as an unordered pair, are preserved by relabelling. For a typical link this rule gives two classes of relative size 1/2+o(1) and puts all but o(|Lₓ|²) singleton edges across them. In the limiting kernel the least eigenvalue is −1/3, simple and separated from the rest. After relabelling, cut convergence for bounded kernels implies operator-norm convergence, so the normalized least eigenfunction converges in L² up to sign to the balanced ±1 eigenfunction. Its signs recover the partition, with vanishing zero mass. This also supplies finite whole-vertex partitions for the earlier limit theorem. [Convergence of spectra, Theorem 6.7](https://www.ias.edu/sites/default/files/math/csdm/11-12/llovasz_convergent_sequences_of_dense_graphs_ii.pdf)

Fix η=1/8. Use these bipartite graphs only at points with pₓ≥η/k. There are at most k²/η such points since ∑pₓ≤k. Let L(i,j) count the selected graphs in which rows i,j lie on opposite sides. Before the cutoff the mean is 1+o(1), by summing twice the product of the two class frequencies. The cutoff costs at most η/2 in that mean, since ∑light pₓ²≤η. The probability of a singleton pair left uncovered is at most η+o(1). Since their orbit has mass 2/3+o(1) and L is invariant, every singleton pair has L=1. Write b for the common integer value on four-point pairs. Now 1−η/2−o(1)≤E L≤1+o(1), whereas E L=2/3+b/3+o(1). Thus b=1. The bipartite graphs partition the edges of the complete graph on n rows.

The Graham–Pollak theorem gives at least n−1 bipartite graphs in such a partition. For a short proof let aₓ,bₓ be the indicator vectors of the sides. If there were fewer than n−1 graphs, a nonzero vector u could be chosen perpendicular to the all-ones vector and to every aₓ. Then uᵀ(J−I)u=−‖u‖², while the sum of 2(uᵀaₓ)(uᵀbₓ) is zero. Here J denotes the all-ones matrix. Therefore n≤1+k²/η on the putative countersequence, a contradiction. Once diffuseness is assumed directly, this argument only needs absence of singleton-core sunflowers in the exact one-or-four family. [Graham–Pollak and biclique coverings](https://www.cs.tau.ac.il/~nogaa/PDFS/gp.pdf)

A version with different symmetries also holds. For an exact one-or-four k-uniform family, transitivity on incidences (row,point) and on four-point pairs gives the same O(k²) conclusion. Every link is then regular and all are isomorphic. On a critical sequence its degree is (1/3+o(1))m on m owners. In a triangle-free link every vertex neighborhood is independent. By the two-side cut limit, an independent set has o(m) vertices on at least one of the two approximate sides, uniformly over such sets. Each vertex therefore has more than (1/4+ε)m neighbors on one side, for a fixed ε>0. Two vertices pointing to the same side have a common neighbor and cannot be adjacent. This gives an exact bipartition of all the vertices. The minimum degree exceeds m/4, so there can only be one nontrivial component and all vertices belong to it. The exact split is canonical and balanced by regularity. Every singleton edge crosses it. Transitivity makes L constant on four-point pairs, hence one there as well. All active points have equal frequency, so their number is k²/μ=O(k²) and Graham–Pollak applies.

## A quadratic construction with the required symmetry

A version of the earlier two-list quadratic construction supplies the lower bound. Use any odd prime power q≡3 mod 4 and rows (b,c)∈𝔽q². In row (b,c) include (h,s,t,c+hb²−tb) for h,s∈{0,1} and t∈𝔽q. Also include one point private to each unordered pair of different rows with the same b. The two copies indexed by s make the four-point intersections explicit. Every row has width 5q−1. Equal-b pairs share a single private point. For different b there is exactly one common input t in each h list, giving four points in all.

A triple with a repeated b has a point that belongs to exactly two rows. For three different b’s, a four-point core would require the three points (b,c) to lie on a common line and the three points (b,c+b²) to lie on a common line. Their difference would make a monic quadratic equal to an affine function at three distinct inputs. This proves sunflower-freeness.

Ground permutations induce all maps (b,c)↦(αb+β,α²c+γb+δ), α≠0. On the h list send t to t′=αt+γ/α+2hβ and the displayed output z to α²z+δ+hβ²−βt′, preserving h and s. Send a private point by its two owners. These maps are transitive on ordered pairs with different b. For equal b the nonzero c difference scales by a square. Since −1 is a nonsquare when q≡3 modulo 4, allowing reversal of an unordered pair makes all such pairs one orbit. This gives n=q² at width 5q−1. For intermediate widths one can add private row points. The choices q=3^(2j+1) differ successively by a factor of nine, so the lower order k² holds for all sufficiently large k.

## When symmetry forces many singleton-core sunflowers

Consider an exact one-or-four family with n/k²→∞, max pₓ→0, and one orbit of row pairs for each size. Allow sunflowers. Let S₁ be the probability that three independent uniform rows form a singleton-core sunflower. Then liminf k S₁≥1/324. This is also valid for a diffuse cap-four sequence with n/k²→∞ and vanishing disjoint-pair density in which, with probability tending to one under the pₓ² weights, the point links are vertex-transitive on an odd number of owners. For that alternative the two-orbit hypothesis is unnecessary.

For the first assertion, an infinite subsequence with no singleton-core sunflower was excluded by the preceding bipartite partition proof. Every singleton pair has a unique core x, so the points supporting a singleton pair form one orbit. Their links are isomorphic and edge-transitive, and each now contains a triangle. Inactive points have vanishing total pₓ² weight since a typical link is regular in the limit at degree d=1/3, even when sunflowers are allowed. In a nonbipartite edge-transitive graph a negative eigenvalue cannot be simple. A real eigenvector for a simple eigenvalue transforms by ±1. Negativity requires some edge with coordinates of opposite signs. Edge-transitivity makes every edge cross these two sign classes, a contradiction. In the alternative case a negative simple eigenvector for a vertex-transitive graph would have constant nonzero absolute value and sum zero. Its two signs would require equal-sized classes, impossible at odd order.

Any nonzero negative limiting eigenvalue consequently has multiplicity at least two, by convergence of the ordered eigenvalues. From the point-link trace argument below the negative magnitudes sum to at most d. The largest is at most d/2. Thus t(C₃)≥d³−(d/2)²d=1/36 and t(C₄)≤d⁴+(d/2)³d=1/72 in each typical limit. Cauchy–Schwarz on the point weights gives k S₁≥(∑pₓ² t(C₃,Jₓ))², and μ→2 yields 1/324. The three-equal-part kernel with weight 1/2 between different parts and zero inside has eigenvalues 1/3, −1/6, −1/6. It attains both spectral constants as a graph kernel. Existence of an extremal incidence family is separate.

## What remains without row symmetry

For any h bipartite graphs on n rows with separation counts L(i,j), the following finite defect inequality is useful. A missing or multiply covered ordered pair contributes the squared error shown.

```math
\sum_{i\ne j}(L(i,j)-1)^2\ \ge\ \frac{n^2}{h+1}-n.
```

Let T have entries L(i,j) and zero diagonal. The matrix J−T has at most h+1 positive eigenvalues, since its quadratic form vanishes on the subspace perpendicular to the all-ones vector and to one class indicator from each bipartite graph. Its trace is n. Cauchy–Schwarz on the positive eigenvalues bounds n² by (h+1)tr((J−T)²). Balanced blow-ups of a partition of the complete graph into stars give equality. Thus h=O(k²) and O(1) incorrect partners per row still force n=O(k²) at pair cap four. Under exact one-separation for every pair, a superquadratic construction would need at least n−1−k²/η separating points of frequency below η/k for every fixed η>0. Those points carry at most η total squared frequency.

There is also a restriction involving four points together. Use balanced point-link signs σₓ(i) on owners of x and put sₓ(i)=0 on nonowners, sₓ(i)=σₓ(i) on owners. Hereafter L counts opposite signs over all common points. On the critical sunflower-free subfamily let B=∑ₓ≠ᵧ(E sₓsᵧ)². The point-link sign calculation below gives E[(L−1)²]=B/4+o(1). If B→0, orient every unordered pair of different ground points as follows. Put pₓᵧ=Pr(x,y∈Vᵢ) and aₓᵧ=E[σₓ | x,y∈Vᵢ]. Direct the arrow from x to y if |aₓᵧ|>|aᵧₓ|. Break ties arbitrarily, including pairs that never co-occur. A sink in a set of vertices is a vertex receiving arrows from every other vertex of that set.

For almost every row pair sharing four points, its four common points have a sink in this orientation. The sink is exactly their one opposite-sign coordinate. In contrast, sample a uniform row and within it four points independently with weights proportional to pₓ. The sink probability tends to 1/2. These two samples have asymptotically the same distribution on a random ordered pair of their points, in total variation. Thus a candidate with B→0 must put its repeated four-point intersections on a special half of the within-row four-point patterns as measured by this test.

## Proof of the four-point test

Weight ordered different pairs x,y by pₓᵧ², whose sum tends to 4 by E[Y(Y−1)]→4. On their common owners the two binary signs have means a=aₓᵧ, b=aᵧₓ and product mean c. In the normalized pair weights E(a²+b²)→1 and E c²→0. The first identity follows from ∑ₓᵧ(E sₓ1ᵧ)²=E[YZ]→2 with Z=∑sₓ(I)sₓ(J), and negligible diagonal ∑(E sₓ)². The second is B→0. Put s=max(|a|,|b|), t=min(|a|,|b|). Binary signs obey s+t≤1+|c|, whence a²+b²≤s+|c| and t≤1−s+|c|. Thus E(1−s)→0 and E t→0. For almost every weighted point pair its outgoing endpoint has essentially one fixed sign, while the incoming endpoint is asymptotically balanced. The four points of a typical four-intersection row pair contain six such point pairs, with vanishing aggregate probability of a disagreement at an outgoing endpoint. The weights pₓᵧ² count independent owner pairs exactly, and row diagonals cost O(k²/n). There is exactly one sign disagreement on almost every four-intersection pair. Its point must receive all three arrows.

To compute the within-row comparison, in a typical link let rᵧ=pₓᵧ/pₓ for y≠x and Uₓ={y\:x→y}. The covariance identity gives ‖r−p‖₂=o(1). On this link the residual incidence Gram Rₓ is 2J+σσᵀ plus o(1) in normalized cut norm, by the two-side limit and Rₓ≈3(J−Jₓ). Use the eigenvector signs above, assigning any signs on negligible zero coordinates. Testing Rₓ with σ gives ∑ᵧ rᵧ²aₓᵧ²=1+o(1). The preceding two-bit calculation shows ∑ᵧ rᵧ²|1{y∈Uₓ}−aₓᵧ²|=o(1) for typical x, by averaging with pₓ². Hence ∑ᵧ∈Uₓ pᵧ²=1+o(1) and ∑ᵧ∉Uₓ rᵧ²aₓᵧ²=o(1).

For an owner i of x put g(i)=∑ᵧ∈Uₓ∩Vᵢ pᵧ. It has link mean 1+o(1) and negligible correlation with σ. For the sign correlation, replace Uₓ by all y≠x, at o(1) cost by Cauchy–Schwarz. This gives the mean of σ(i)(D(i)−pₓ), where D(i)=∑ᵧ∈Vᵢpᵧ is close to 2 in link L¹. The part f of g perpendicular to 1 and σ is uniformly bounded since D(i)≤4+k/n and the classes are balanced. Testing the cut approximation to Rₓ on f gives ∑ᵧ(E[f1ᵧ | x])²=o(1). Therefore E[f² | x]=E[fg | x]=o(1) by Cauchy–Schwarz with the vector (pᵧ1{y∈Uₓ}). This proves g(i)→1 in link mean square. The measure pₓ² times a uniform owner is the measure of a uniform row times its weight pₓ for the incidence x. Since D(i)→2, almost every weighted vertex of a typical row has both incoming and outgoing within-row weight approaching one half after normalization.

Point repetitions in four independent draws within a typical row have vanishing probability since max pₓ→0. The chance that a specified draw receives all three arrows tends to (1/2)³, and distinct sinks cannot coexist. This proves the within-row probability 1/2. For the pair marginals, the repeated-four-set sample is within o(1) in total variation of weights pₓᵧ²/4 on ordered distinct points. The within-row sample is within o(1) of weights pₓpᵧpₓᵧ/4 since D(i)→2. Both are within o(1) of pₓ²pᵧ²/4 by ∑ₓ≠ᵧ(pₓᵧ−pₓpᵧ)²=o(1).

An explicit example shows the limitation of pair marginals. In a field of prime order q≡3 mod 4, orient x→y when y−x is a nonzero square. The square multipliers and translations act transitively on unordered pairs. Both a uniform four-subset and one conditioned to have a sink therefore have exactly uniform unordered pair marginals, also uniform for a random ordering. In the unconditioned sample the sink probability is q·binom((q−1)/2,3)/binom(q,4)=(q−5)/(2(q−2)), approaching 1/2. In the conditioned sample it is one. Take q≥7. This gives two measures with the required discrepancy. Constructing actual row sets with these two sampling laws remains open.

The alternative B bounded away from zero also requires structure on a growing scale. For the signed matrix with rows (sₓ(i))ₓ, the operator norm of Eᵢ[s(i)s(i)ᵀ] tends to zero. To see this, restrict to any positive-fraction subfamily A. Diffuseness, the negligible disjoint fraction and the cap pass to A. The inherited signs still put almost all singleton edges across their two classes, including in the squared-frequency weighted links of A. On a typical link of A, any set with o(m²) internal singleton edges has size at most (1/2+o(1))m by the two-side cut limit. Both inherited classes therefore have size (1/2+o(1))m. It follows that ∑ₓ(E[1_A sₓ])²=o(1), uniformly by the subsequence argument. For |A|=o(n) use |Zᵢⱼ|≤4 off diagonal and the diagonal bound k/n. Applying Cauchy–Schwarz to any two row subsets gives cut norm o(1) for the normalized signed row Gram Z. Cut-to-operator convergence for its bounded off-diagonal entries and the O(k/n) diagonal bound prove the claim, since the two Gram matrices have the same nonzero normalized eigenvalues. Removing the diagonal of Eᵢ[s(i)s(i)ᵀ] costs at most max pₓ in operator norm. Its remaining squared Frobenius norm is B. If B stays positive, no bounded-rank matrix can approximate these signed correlations to vanishing Frobenius error.

## A repeated triple must often identify its two owners

There is a further test using actual row multiplicities. Call a ground triple T private to a row pair if exactly those two rows contain T. On the critical subfamily with B→0, at least 1/3−o(1) of the row pairs sharing four points have a private triple containing the unique point where their signs disagree. Equivalently, a single three-point witness identifies both original rows for at least this fraction of four-point pairs. The four-point pair orbits and their symmetries play no role in this conclusion.

Here is the exact counting identity underlying the test. It works for every signed incidence family and every integer t≥1. For a t-subset T let m⁺(T),m⁻(T) count its owners according to the product of their signs on T, and m(T) be their sum. For a row pair put y=|Vᵢ∩Vⱼ| and l=L(i,j). A binomial coefficient outside its range is zero. Double counting pairs of owners with opposite product signs gives

```math
\sum_{i<j}\ \sum_{\substack{0\le a\le t\\ a\ \mathrm{odd}}}
\binom{l}{a}\binom{y-l}{t-a}
=\sum_{|T|=t}m^+(T)m^-(T).
```

Sample T with weight binom(m(T),2), then an unordered pair of distinct owners uniformly. If m≥3, the probability of opposite parity is at most floor(m²/4)/binom(m,2)≤2/3. If m=2 it is zero or one. Therefore the probability of m=2 and opposite parity is at least three times the overall opposite-parity probability minus two. The constant is tight for this scalar inequality: one two-owner subset of split 1+1 and one three-owner subset of split 1+2 give four collision slots, three of opposite parity.

At t=3 the number of slots is 4N₄+N₃, with Nⱼ denoting the number of distinct unordered pairs of intersection size j. Here N₃=o(N₄). In a four-point pair with one conflict, exactly three of its four triples have odd parity difference. For B→0 the overall odd fraction therefore tends to 3/4. At least 1/4−o(1) of all slots are both odd and private, giving at least (1−o(1))N₄ such triples. A typical four-point pair can supply at most three, all containing its conflicting point. This proves the claimed 1/3 bound. The use of distinct owners is important at this third moment, since row-diagonal contributions need not be negligible on the superquadratic scale.

For general B on the same critical slice, let πⱼ=Pr(L=j | Y=4). The odd triple fraction is 3π₁/4+π₂/2+π₃/4+π₄+o(1). The identities E[L | Y=4]=1+o(1) and E[L(L−1) | Y=4]=3B/4+o(1) bound this fraction below by 3/4−3B/8−o(1). Thus odd private triples account for at least 1/4−9B/8−o(1) of collision slots. In particular, a model with vanishing private-triple mass needs B≥2/9−o(1), and that correlation energy must have diverging effective rank by the previous paragraph.

In the B→0 branch the same count gives a width bound with an explicit leading constant. Since ∑ m(T)²=∑ᵢ binom(|Vᵢ|,3)+2(4N₄+N₃), the inequality ∑m⁺m⁻≤∑m²/4 implies ∑ᵢ binom(|Vᵢ|,3)≥4N₄−o(n²). Using N₄=(1/6+o(1))n² yields n≤(1/4+o(1))k³ on this critical slice. It leaves room between quadratic and cubic size. A sharper target is to bound, for a typical row and a fixed conflicting point in it, how many different pairs of its other points can serve as these private witnesses.

## Counting witnesses at a specified conflicting point

On the B→0 branch let γ denote the fraction of four-point pairs whose three points other than the unique sink form a directed cycle. Give the o(1) irregular pairs any convention. In each good common quadruple, the three triples containing the sink all have that sink and odd parity difference. The remaining triple has even parity difference and has a sink exactly when it is transitive. Consequently the number of collision slots on ground triples having a sink is (4−γ)N₄+o(n²). There are 3N₄+o(n²) odd slots among them. A restriction to triples with a sink is legitimate here because the orientation is fixed on the ground, independent of their owners.

For each ground point x write Dₓ for the number of good four-point pairs distinguished at x, and Rₓ for the number for which the remaining triple is transitive with sink x. Let Uₓ count odd private triples with sink x, via their unique row pair. Assign the collision slots just counted to their own triple sinks. There are 3Dₓ+Rₓ slots at x, up to errors whose absolute sum over x is o(n²), and 3Dₓ odd slots up to the same type of error. The parity inequality applied separately at each x gives

```math
U_x\ge 3D_x-2R_x-e_x,\qquad e_x\ge0,\quad \sum_x e_x=o(n^2).
\qquad \sum_x U_x\ge (1+2\gamma)N_4-o(n^2).
```

Thus at least (1+2γ)/3−o(1) of the four-point pairs have a private triple through their conflicting point. For row i and conflicting point x each such triple uses a different pair of incoming neighbors of x inside Vᵢ as its two other points. The exact local capacity is at most binom(d⁻ᵢ(x),2), where d⁻ᵢ(x) counts these incoming neighbors. This is a test on actual rows and point multiplicities.

Restricting also the squared-multiplicity upper bound to triples with a sink shows that their total owner count is at least (4+2γ)N₄−o(n²). It is at most n·binom(k,3). Thus n≤(1/(4+2γ)+o(1))k³ on this slice. If the slice is k-uniform and all used points have the same frequency, within-row point sampling is uniform. Its approximately regular tournaments have a transitive triple with probability 3/4+o(1): any one specified draw receives both arrows with probability 1/4+o(1), and there is at most one sink. In this case the upper count improves to (3/4+o(1))n·binom(k,3), giving n≤(3/(16+8γ)+o(1))k³. Neither count bounds the number of eligible incoming pairs linearly in k, which would be the saving needed here for a quadratic estimate.

## Precedents and finite checks

The exact biclique partition bound is classical. Restricted-intersection sunflower bounds were studied by Chizewer. Limaye, Sane and Shrikhande studied triangle-free quasi-symmetric designs with intersection sizes zero and y, under the additional incidence assumptions of a 2-design. The point-link argument above works without those design equations. Published examples with block intersections one and four include the planes of PG(4,3). Independent review and historical priority of the specific deductions in this checkpoint remain open. [Graham–Pollak and extensions](https://www.cs.tau.ac.il/~nogaa/PDFS/gp.pdf) · [Restricted-intersection sunflower bounds](https://arxiv.org/abs/2307.01374) · [Triangle-free quasi-symmetric designs](https://doi.org/10.1016/0012-365X\(87\)90189-0) · [Designs with intersection numbers differing by three](https://users.aber.ac.uk/tpd/papers/qsd-difference-three-postprint.pdf)

The table gives unordered counts for the sunflower-free construction. Direct evaluation verified both pair classes, every triple and transitivity of the displayed group on each class.

| Field order q | Rows | Width | One-point pairs | Four-point pairs | Triples checked |
| -: | -: | -: | -: | -: | -: |
| 3 | 9 | 14 | 9 | 27 | 84 |
| 7 | 49 | 34 | 147 | 1,029 | 18,424 |
| 11 | 121 | 54 | 605 | 6,655 | 287,980 |

As a positive test, the 1,210 planes of PG(4,3) have width 13 and meet in one or four points. The owners at a point correspond to the 130 projective lines in PG(3,3). Direct enumeration gives 81 skew lines per line and 48 common skew lines for each skew pair. Therefore there are 505,440 ordered singleton triangles per link and 10,193,040 unordered singleton-core sunflowers overall. The 1,210 projective lines in PG(4,3) each lie in 13 planes, giving 346,060 unordered four-core sunflowers. The field example tests orbit and intersection conventions at finite size.

The tournament pair marginals agreed exactly at q=7,11,19,43. All 1,819 empirical two-bit distributions with 1 through 12 observations satisfied the signed moment and bias inequalities in exact arithmetic. The three-part kernel gave 1/36 and 1/72 exactly, and three balanced blow-ups attained equality in the defect bound. The subset-parity identity also agreed by independent row and owner counts for t=1 through 5 on a 21-row test, giving 521, 1,202, 1,769, 1,657 and 1,178 opposite-parity collisions respectively. All 64 orientations on four labeled points gave 32 without a sink, 24 transitive and eight with a sink and a cyclic remainder. Each verified the three marked triple count.

## The next obstruction for problem 20

The point-link construction above resolves the earlier question about the number of witnesses through one conflicting point. It can be quadratic even on every row of a balanced link with the predicted cut limit. The two-orbit theorem addresses the case with symmetry. In an asymmetric critical family the two-point graphs of repeated four-sets must fit on the same diffuse row family, and the alternative branch still requires signed correlations of diverging rank.

There is a precise scale requirement for transferring a cap bound to the unrestricted three-petal question. If for some fixed 0<α<1 every sunflower-free k-family with pair cap below t=⌈αk⌉ has size at most Cᵏ, form the graph joining rows that share at least t points. Its independence number is at most Cᵏ. In an n-row family some row has at least n/Cᵏ−1 neighbors, and one t-subset of that row occurs in at least (n/Cᵏ−1)/binom(k,t) of them. Removing that common core preserves sunflower-freeness. If F(k) denotes the unrestricted maximum this gives F(k)≤Cᵏ(1+binom(k,t)F(k−t)). The geometric shrink in k makes log F(k)=O(k). This reduction explains the unfinished transfer: the proved quadratic theorem controls pair cap four with symmetry, while this sufficient condition requires a uniform exponential estimate up to a positive fraction of k. [Chizewer, Question 1.7 and Section 4](https://arxiv.org/pdf/2307.01374)

## Reproducing the symmetry and four-point checks

The following verifier uses only the Python standard library. It constructs the finite set families, their pair orbits, the projective point link and the two four-point distributions.

```python
"""Finite checks for canonical point-link partitions. Uses only the standard library."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def charts(q):
    labels = list(product(range(q), repeat=2))
    symbols, rows = {}, []
    for b, c in labels:
        points = [(h, s, t, (c+h*b*b-t*b) % q)
                  for h, s in product(range(2), repeat=2) for t in range(q)]
        points += [("pair", b, min(c, d), max(c, d)) for d in range(q) if c != d]
        bits = 0
        for x in points:
            bits |= 1 << symbols.setdefault(x, len(symbols))
        assert bits.bit_count() == 5*q-1
        rows.append(bits)
    classes = {1: set(), 4: set()}
    for i, j in combinations(range(len(rows)), 2):
        common = (rows[i] & rows[j]).bit_count()
        assert common == (1 if labels[i][0] == labels[j][0] else 4)
        classes[common].add((i, j))
    for A, B, C in combinations(rows, 3):
        assert A & B != A & C or A & B != B & C
    images = {1: set(), 4: set()}
    for alpha in range(1, q):
        for beta, gamma, delta in product(range(q), repeat=3):
            def image(b, c):
                return ((alpha*b+beta) % q)*q + (alpha*alpha*c+gamma*b+delta) % q
            first = image(0, 0)
            for overlap, last in ((1, image(0, 1)), (4, image(1, 0))):
                images[overlap].add(tuple(sorted((first, last))))
    assert images == classes
    print("symmetric family", q, len(rows), 5*q-1, len(classes[1]), len(classes[4]),
          comb(len(rows), 3))


def tournament(q):
    squares = {i*i % q for i in range(1, q)}
    assert len(squares) == (q-1)//2 and q-1 not in squares
    frequency = Counter()
    with_sink = 0
    for Q in combinations(range(q), 4):
        sinks = [x for x in Q if all(y == x or (x-y) % q in squares for y in Q)]
        assert len(sinks) <= 1
        if sinks:
            frequency.update(combinations(Q, 2))
            with_sink += 1
    assert len(frequency) == comb(q, 2) and len(set(frequency.values())) == 1
    prob = F(with_sink, comb(q, 4))
    assert prob == F(q-5, 2*(q-2))
    print("tournament", q, with_sink, comb(q, 4), prob, next(iter(frequency.values())))


def spectral_and_rank():
    # The regular three-class kernel has edge weight 1/2 off the diagonal classes.
    def cycle(t):
        closed = sum(all(path[i] != path[(i+1) % t] for i in range(t))
                     for path in product(range(3), repeat=t))
        return F(closed, 6**t)
    assert (cycle(3), cycle(4)) == (F(1, 36), F(1, 72))
    # A balanced blow-up of a Graham-Pollak partition attains the defect bound.
    for c, m in ((3, 5), (5, 7), (7, 2)):
        n, h = c*m, c-1
        masks = [(set(range(j*m, (j+1)*m)), set(range((j+1)*m, n)))
                 for j in range(c-1)]
        error = 2*sum((1-sum((i in A and j in B) or (j in A and i in B)
                             for A, B in masks))**2 for i, j in combinations(range(n), 2))
        assert (error+n)*(h+1) == n*n
    print("spectral extremizer and rank defect", cycle(3), cycle(4))


def projective_planes():
    q = 3
    def projective(v):
        pivot = next(t for t in v if t)
        inv = pow(pivot, -1, q)
        return tuple(t*inv % q for t in v)
    points = sorted({projective(v) for v in product(range(q), repeat=4) if any(v)})
    index = {v: i for i, v in enumerate(points)}
    lines = set()
    for u, v in combinations(points, 2):
        span = {projective(tuple((a*x+b*y) % q for x, y in zip(u, v)))
                for a, b in product(range(q), repeat=2) if a or b}
        assert len(span) == q+1
        lines.add(sum(1 << index[w] for w in span))
    lines = sorted(lines)
    adjacency = [sum(1 << j for j, other in enumerate(lines) if a & other == 0)
                 for a in lines]
    assert len(lines) == 130 and all(a.bit_count() == 81 for a in adjacency)
    common = [(adjacency[i] & adjacency[j]).bit_count()
              for i, j in combinations(range(len(lines)), 2) if not lines[i] & lines[j]]
    assert set(common) == {48}
    local_ordered = 2*sum(common)
    singleton_triples = 121*local_ordered//6
    four_triples = 1210*comb(13, 3)
    print("planes in PG(4,3)", local_ordered, singleton_triples, four_triples)


def two_bit_laws():
    cases = 0
    patterns = list(product((-1, 1), repeat=2))
    for counts in product(range(13), repeat=4):
        n = sum(counts)
        if not 1 <= n <= 12:
            continue
        a = F(sum(z*x for z, (x, y) in zip(counts, patterns)), n)
        b = F(sum(z*y for z, (x, y) in zip(counts, patterns)), n)
        c = F(sum(z*x*y for z, (x, y) in zip(counts, patterns)), n)
        s, t = sorted((abs(a), abs(b)), reverse=True)
        double = F(2*(counts[0]*counts[3]+counts[1]*counts[2]), n*n)
        assert 4*double == 1-a*a-b*b+c*c
        assert s+t <= 1+abs(c)
        assert a*a+b*b <= s+abs(c)
        assert t <= 1-s+abs(c)
        cases += 1
    print("exact two-bit distributions", cases)


def triple_parities():
    rng = Random(418)
    rows = [{x: rng.choice((-1, 1)) for x in range(13) if rng.randrange(3)}
            for unused in range(21)]
    totals = []
    for t in range(1, 6):
        counts = {}
        for row in rows:
            for T in combinations(sorted(row), t):
                parity = sum(row[x] == -1 for x in T) % 2
                counts.setdefault(T, [0, 0])[parity] += 1
        owners = sum(a*b for a, b in counts.values())
        direct = 0
        for A, B in combinations(rows, 2):
            joint = A.keys() & B.keys()
            num = sum(A[x] != B[x] for x in joint)
            direct += sum(comb(num, j)*comb(len(joint)-num, t-j)
                          for j in range(1, t+1, 2))
        assert direct == owners
        all_pairs = sum(comb(a+b, 2) for a, b in counts.values())
        private_odd = sum(a == b == 1 for a, b in counts.values())
        assert private_odd >= 3*owners-2*all_pairs
        totals.append(owners)
    print("exact subset parity counts", totals)


def four_tournaments():
    edges = list(combinations(range(4), 2))
    types = Counter()
    for directions in product((0, 1), repeat=6):
        arcs = {(a, b) if bit else (b, a) for (a, b), bit in zip(edges, directions)}
        def sink(Q):
            return next((x for x in Q if all(y == x or (y, x) in arcs for y in Q)), None)
        top = sink(range(4))
        if top is None:
            types["no sink"] += 1
            continue
        cyclic = sink([x for x in range(4) if x != top]) is None
        total = sum(sink(T) is not None for T in combinations(range(4), 3))
        marked = sum(sink(T) == top for T in combinations(range(4), 3))
        assert total == 4-int(cyclic) and marked == 3
        types["cyclic remainder" if cyclic else "transitive"] += 1
    assert types == {"no sink": 32, "cyclic remainder": 8, "transitive": 24}
    print("four-vertex tournaments", dict(types))


if __name__ == "__main__":
    for prime in (3, 7, 11):
        charts(prime)
    for prime in (7, 11, 19, 43):
        tournament(prime)
    spectral_and_rank()
    projective_planes()
    two_bit_laws()
    triple_parities()
    four_tournaments()
```

For projectively related chart labels, the earlier proof forces a four-point sunflower above quadratic size at mean deletion 3q/5. A quadratic relabelling avoids every four-point core on q³ rows, yet at least 55.9% of its original singleton-core sunflowers survive those deletions asymptotically. The comparison below now proves that O(q) added points per row cannot destroy all those sunflowers and any others present while keeping pair cap four. The final family must have O(q²) rows at this budget.

# Two equal sides in a typical point link

23 November 2026. In a three-sunflower-free family with pair intersections at most four and many more rows than the square of the maximum row size, the critical subfamily described below has a unique limiting point-link graph. Its two sides each contain half the owners of the point. Pairs meeting only at that point have density zero within each side and density 2/3 across the two sides. Across any two subsets occupying fixed positive fractions of the opposite sides the same density holds in the cut limit. A point is sampled in proportion to the square of its owner count. The assertion concerns probability tending to one under that sampling.

This is a necessary condition on a hypothetical family. The two sides are chosen separately at each point. Compatibility of the different choices is an additional problem. The derivation also works with unbounded pair intersections when the upper-tail quantity below vanishes.

## The exact cost of intersections above four

For final rows Vᵢ, take independent uniform row indices I,J, including equality. Put Y=|Vᵢ∩Vⱼ|, pₓ=Pr(x∈Vᵢ), μ=E Y=∑pₓ², D(i)=∑ₓ∈Vᵢ pₓ and Cₓᵧ=Pr(x,y∈Vᵢ)−pₓpᵧ. Write T=E[(Y−1)(Y−4) 1{Y≥5}]. Expanding the factorial-moment identity from the earlier proof gives the following exact equation.

```math
(\mu-2)^2+2\operatorname{Var}D+\sum_{x\ne y}C_{xy}^2+2\Pr(Y\in\{2,3\})
=4\Pr(Y=0)+T+2\sum_xp_x^3-\sum_xp_x^4.
```

Consider a sequence with max pₓ→0, Pr(Y=0)→0, and T→0. For Y≥5 we have Y²≤25(Y−1)(Y−4)/4, so μ stays bounded. Each nonnegative term on the left tends to zero. It follows that μ→2, the probabilities of one and four tend to 2/3 and 1/3, and all other sizes have vanishing second-moment contribution. In the cap-four countersequence the previous subfamily selection supplies these hypotheses. The diagonal contribution is at most K²/n when the maximum row size is K=o(√n). The argument in this section only requires these three limiting hypotheses and absence of a three-member sunflower.

## Why the point link has only two sides

Choose x with probability pₓ²/μ and let Lₓ be its owners. Let Jₓ join distinct owners meeting only in x. This graph is triangle-free. The residual intersection matrix Rₓ(i,j)=|(Vᵢ∩Vⱼ){x}| on its owners is a positive semidefinite Gram matrix. For typical x, Jₓ differs from the all-ones matrix minus Rₓ/3 by o(1) in average absolute entry. In the weighted average over x the error off the row diagonal is bounded by the expectation of Y times the error for a pair of intersection size Y. Sizes one and four give zero error, and all other sizes have negligible second moment. The row-diagonal error also vanishes, using T for widths above four and the bound 16/n otherwise. The link size tends to infinity in probability since ∑ₓpₓ²/|Lₓ|=E|Vᵢ|/n→0.

For z≠x put p(z|x)=Pr(z∈Vᵢ | x∈Vᵢ). The weighted sum ∑ₓpₓ²∑z≠x (p(z|x)−p_z)² equals ∑ₓ≠z Cₓz²=o(1). Also ∑ₓpₓ² E[|D−2| | x]=E[D|D−2|]=o(1) by Cauchy–Schwarz. For a typical x and any A⊂Lₓ of relative size at least ε, the vector p(z|A), z≠x, has Euclidean norm at most ε⁻¹‖p(·|x)‖₂=Oε(1). The mean of Rₓ on A×Lₓ therefore equals ∑z≠x p(z|A)p(z|x)=E[D | A]−pₓ+o(1)=2+o(1), uniformly for such A. Every cut limit of typical Jₓ is regular of degree d=1/3.

For a bounded mean-zero test function, the limiting quadratic form of Jₓ is nonpositive, since the constant matrix contributes zero and Rₓ is positive semidefinite. This passes to a cut limit by testing bounded functions on both coordinates. Continuum tests on a step kernel can first be averaged on its vertex cells. Write the limiting operator as dΠ−N, where Π projects onto constants and N is positive semidefinite on their orthogonal complement. Every finite partition projection P preserving constants has tr(PJP)≥0, the sum of nonnegative integrals on diagonal cells divided by their measures. Thus tr(PNP)≤d. Taking increasing dense partitions gives tr N≤d. Triangle-freeness gives tr(J³)=0 and therefore tr(N³)=d³. If aⱼ are the eigenvalues of N, the inequalities ∑aⱼ³≤(∑aⱼ)³≤d³ are equalities. Exactly one aⱼ is positive, equal to d.

It follows that the limit kernel is d(1−f(s)f(t)), with ∫f=0 and ∫f²=1. Nonnegativity on pairs from the same set where f>1 or f<−1 forces |f|≤1 almost everywhere. Thus f is +1 and −1 on sets of equal measure. This proves the uniqueness claim by graphon compactness. For ordinary finite vertex signs, pull back the two classes of the limiting partition and assign each vertex independently according to the fractions of its cell in the two classes. Expected within-class edge density tends to zero and the imbalance has vanishing variance, so deterministic signs with both properties exist.

## Counting singleton-core sunflowers from four-cycles

The regularity and conditional negative quadratic form in the link proof were established before using triangle-freeness. Keep the diffuse hypotheses max pₓ→0, Pr(Y=0)→0 and T→0, now allowing sunflowers. Let tₘ(x) be the homomorphism density of the cycle Cₘ in Jₓ, counting ordered maps with replacement, and put bar tₘ=∑ₓpₓ²tₘ(x)/μ. At m=3 this counts ordered triangles divided by |Lₓ|³. At m=4, backtracking walks are included, contributing o(1) in typical links. Then

```math
\frac94\left(\frac{2}{81}-\bar t_4\right)-o(1)
\ \le\ \bar t_3\ \le\
3\left(\frac{2}{81}-\bar t_4\right)+o(1),
\qquad
\frac1{81}-o(1)\le \bar t_4 \le \frac2{81}+o(1).
```

Proof. In every typical cut limit the constant eigenvalue is d=1/3. Write the remaining eigenvalues as −d aⱼ with aⱼ≥0 and ∑aⱼ≤1, by the partition-trace argument. Then t₃=d³(1−∑aⱼ³) and t₄=d⁴(1+∑aⱼ⁴). Since ∑aⱼ⁴≤∑aⱼ³, the upper triangle bound follows. For the lower bound put f(a)=4a³−3a⁴. For s=a+b≤1, f(s)−f(a)−f(b)=12ab s(1−s)+6a²b²≥0. The function f increases on [0,1], so ∑f(aⱼ)≤f(1)=1. Rearranging gives the factor 9/4. Compactness transfers the inequalities to typical finite links with o(1) errors, and boundedness permits averaging. The constants 9/4 and 3 are optimal in this spectral class: use d(1−aσ(s)σ(t)) for a balanced sign σ, taking a→1 or a=0 respectively. Realization of every such kernel by a set family is a distinct question.

This gives a count on the original rows. Let S₁ be the probability that three independent uniform rows form a sunflower with singleton core, and let k̄=∑ₓpₓ be mean row width. A triangle in a point link has a unique core x, so S₁=∑ₓpₓ³t₃(x) exactly. Cauchy–Schwarz gives k̄S₁≥(∑ₓpₓ²t₃(x))²=μ² bar t₃². Consequently, if bar t₄≤2/81−ε+o(1) for a fixed ε>0, then

```math
\liminf \bar k\,S_1\ \ge\ \frac{81}{4}\,\epsilon^2 .
```

Thus a fixed four-cycle deficit forces Ωε(n³/k̄) distinct ordered singleton-core sunflowers. A three-sunflower-free sequence must have bar t₄→2/81. A uniformly mixed density-1/3 link has four-cycle density 1/81. In the two-side limit every fixed odd cycle has density zero and C₂ₘ has density 2/3²ᵐ for m≥2. At degree 1/3 these polynomial inequalities were also checked by exact rational matrix products on 165 regular step kernels with up to three nonconstant eigenvalues. The specific cap-four target is to force a strict deficit from compatibility between point links, or to exhibit an incidence system achieving equality while also avoiding four-point cores.

## A test for whether the choices at different points fit together

Let sₓ(i) be the chosen sign when row i contains x and zero otherwise. Assign arbitrary signs on atypical links. For two rows let L count shared points with opposite signs and let Z=∑ₓsₓ(I)sₓ(J), so 2L=Y−Z. Almost every singleton pair has L=1. Weighted balance gives E Z=∑ₓ(E sₓ)²=o(1), hence E L=1+o(1) and E[L | Y=4]=1+o(1). In particular at least 3/4−o(1) of all pairs have an opposite sign somewhere. On size-four pairs the conditional probability of L≥1 is at least 1/4−o(1). Both statements include negligible exceptional sizes.

```math
B=\sum_{x\ne y}\bigl(\mathbb E[s_x(I)s_y(I)]\bigr)^2,\qquad
\mathbb E[L(L-1)]=B/4+o(1),\qquad
B/16-o(1)\le\Pr(L=0)\le B/8+o(1).
```

Indeed E[Y²]→6, E[YZ]→2 by conditioning on sizes one and four, and E[Z²]=μ+B exactly. Expanding L(L−1) gives the formula. Also E[(L−1)₊]=Pr(L=0)+o(1). For L=2,3,4 the ratio L(L−1)/(L−1) is 2,3,4 respectively. The tail is negligible under T→0.

For any signing of a family of width at most k, make a graph H joining distinct rows with L=0. Sample one fair independent sign on each ground point. A row matches every one of its signs with probability at least 2⁻ᵏ. All simultaneously matched rows form a clique in H. Consequently n≤2ᵏω(H). This finite inequality has no cap or field hypothesis. Bounding ω(H) by Cᵏ for an appropriate signing would give the exponential bound in the three-petal case of problem 20. The local theorem controls the proportion of exceptional pairs. A bound on their largest clique is a separate requirement, and T can also be large in general families.

## An exponential target and a counterexample to fixed colors

Suppose an intersecting k-uniform three-sunflower-free family has maximum distinct-pair intersection size d. Assign colors to incidences, and require that every pair with intersection size less than d disagrees in color on at least one shared point. At each x sample a color independently according to a distribution Pₓ. Give row i cost ℓᵢ=∑ₓ∈Vᵢ −log₂ Pₓ(cᵢₓ). The surviving rows matching all their colors have every pair intersecting in exactly d points. Fix a surviving row A. Each other surviving row B determines a different d-subset A∩B of A, because if two had the same subset their mutual intersection would be that subset and the three would be a sunflower. The number of survivors is at most 1+binom(k,d). Taking expectations and using Jensen gives

```math
n\le 2^{\,\mathbb E_i\ell_i}\left(1+\binom{k}{d}\right).
```

Consequently, an average cost O(k) with an absolute constant for all such intersecting families would imply the three-petal case of problem 20. Any sunflower-free family has a maximal disjoint subfamily of at most two rows. Its union has at most 2k points and covers the other rows by at most 2k intersecting stars, including the chosen rows for k≥1. Applying the bound to these stars costs a factor at most 2k, which is absorbed by an exponential. The empirical conditional color distribution at each x minimizes the mean cost for fixed incidence colors.

One fixed number of colors at every point cannot accomplish this separation in general. Let G be any triangle-free graph, give all rows a common point x, and give each nonadjacent pair of vertices one new point shared by just its two rows. If necessary, use private points to equalize widths and distinguish rows. Pairs meet only at x exactly on the edges of G. Every triple contains a nonedge whose private pair point occurs exactly twice, so the family is sunflower-free and has pair cap two. A coloring separating the singleton pairs must properly color G at x. The 5-cycle already rules out two colors. Mycielski’s triangle-free graphs require arbitrarily many. This obstruction permits small total cost: assigning unique colors at x alone costs log₂|G| per row, and these examples have width at least |G|/2 up to rounding by Mantel. [Mycielski’s construction](https://doi.org/10.1016/S0012-365X%2899%2900033-3)

The construction was checked on the 5-cycle and its next two Mycielski graphs. They give 5, 11 and 23 distinct rows of widths 3, 8 and 19. Direct verification of all 10, 165 and 1,771 triples found no sunflower and recovered the prescribed singleton graph at x. These finite families have a point of full frequency, outside the diffuse hypothesis of the two-side theorem.

# Arbitrary and randomly shuffled cubic charts

A row has one graph t↦at³+bt+c in each of two disjoint copies of 𝔽q², for q=3ʲ. In each chart the coefficient triples are distinct. A final row may omit original points and add points anywhere. Let δq bound the mean number of missing points across both graphs and let w be the mean number of points outside the row’s own original graphs. Throughout the chart results, distinct final rows meet in at most four points and have no three-member sunflower.

For every two injective label assignments, n=Oδ(q²+w²) whenever δ<2−2√(2/3)=0.3670068381…. If a uniformly random permutation matches the q³ labels of the two charts, then with probability tending to one n=Oδ(q²√log q+w²) whenever δ<2−2√(18/37)=0.6050283351…. The second bound holds simultaneously for every selected row set and every allowed modification after the permutation is revealed. In particular δ=3/5 is covered. On all q³ rows it forces w=Ω(q³ᐟ²).

## One sixth of the same row pairs

In a contradiction sequence, pass to a positive-fraction subfamily with individual total retention above a slightly relaxed threshold and width K=Oδ(q+w)=o(√n). For a strict margin this follows from the bounded total of 2q original points and Markov for added width. The disjoint-pair and cap-three arguments in the preceding proof then give the one-or-four slice. All subsequent probabilities refer to that slice. An arbitrarily small fixed slack in retention is allowed when making the selection.

In one chart write X for original overlap and D for its one-agreement graph. On the leading coefficient plane (a,b), D consists of differences in g=(q+3)/2 directions, comprising the two axes and the nonaxis directions where the additive difference permutes the field. Put D(p,p)=0. Different intercepts at the same leading pair are disjoint. Let J be the all-ones matrix. The additive characters give eigenvalues g(q−1) on constants and q−g or −g elsewhere, hence ‖D−J/2‖op=O(q). Equivalently, H=D+gI satisfies H²=qH+g(g−1)J by intersecting lines of different directions.

For each final point z, let m_z(p) count its owners with leading pair p. Summing the quadratic form for D−J/2 over z compares E[1{X=1}Y] with E Y/2. The total squared multiplicity is at most nK+4n(q−1). A diagonal row contributes its width. Each row has at most q−1 other rows with the same leading pair, and each such pair contributes at most four. The error after dividing by n² is O(q(K+q)/n)=o(1). Without the Y weight the bound is O(q²/n). Therefore Pr(X=1)=1/2+o(1) and E[1{X=1}Y]=1+o(1). The one-or-four law now forces

```math
u=\Pr(X=1,\ Y=4)=1/6+o(1).
```

For this chart let ρ=∑ₓPr(x originally present and retained)², and let e be the sum of squares of the off-diagonal old-to-final membership covariances. The previous covariance identity becomes 9v+ρ+e=1+o(1) for v=Pr(X=0,Y=4). Within the owners retaining each x, the original one-agreement graph is a quasirandom host of density 1/2. At least half its ordered edge mass must be removed to eliminate its triangles. Each removed edge ends with intersection four, up to o(n²) exceptions. It is counted at its unique original point. Thus u≥ρ/4−o(1), giving ρ≤2/3+o(1). Each of the q² chart positions contributes a squared retained frequency, so a mean retained fraction r gives ρ≥r². Summing the two retention bounds yields the arbitrary-label threshold above.

The relative Mantel step used here and below follows by passing the host and a triangle-free subgraph jointly to a dense cut limit. A host of constant density p has subgraph kernel between zero and p. The support of the latter is triangle-free almost everywhere. Ordinary Mantel, applied by sampling, gives it ordered mass at most 1/2, so the removed ordered mass is at least p/2. This holds on retained owner sets where operator error divided by size tends to zero. Sets of retained owners of size at most εn/q have total squared size at most εn² in each chart, since their total size is at most nq.

## A numerical incompatibility between two charts

Write G={Y=4} and gᵢⱼ=Pr(G,X₁=i,X₂=j) for i,j∈{0,1,3}, ignoring negligible diagonals. Let v_h=Pr(G,X_h=0), R=ρ₁+ρ₂, and e₁,e₂ be the two covariance remainders. The row and column with index 1 both have mass 1/6+o(1), and the entire table has mass 1/3+o(1). Thus the block with neither index equal to one has the same mass as g₁₁ up to o(1). In particular

```math
v_1+v_2=g_{10}+g_{01}+g_{11}-g_{33}+g_{00}+o(1)
=\frac{2-R-e_1-e_2}{9}+o(1).
```

Suppose the raw (3,3) graph has density 1/36+o(1) on the selection, and that on the retained point fibres, in each chart orientation, the hosts with original types (1,0) and (1,1) converge to constants 1/6 and 1/4 on all fibres of appreciable squared mass. Relative Mantel gives g₁₀≥ρ₁/12−o(1), g₀₁≥ρ₂/12−o(1), and g₁₁≥max(ρ₁,ρ₂)/8−o(1). A (1,1) pair can be counted from both charts, so the last inequality uses their maximum. Since g₃₃ is bounded by the raw (3,3) mass,

```math
\frac{2-R}{9}+o(1)\ \ge\ v_1+v_2\ \ge\ \frac{7R}{48}-\frac1{36}-o(1),
\qquad R\le\frac{36}{37}+o(1).
```

Cauchy–Schwarz on the two charts gives R≥(2−δ)²/2 before the arbitrarily small trimming margin. At δ=3/5 this is 49/50. The lower and upper counts at that retention are respectively 829/7200 and 816/7200. Their difference 13/7200 is positive and survives a sufficiently small fixed margin. For deterministic labels the same calculation gives a test: use the actual minimum triangle-deletion counts on the three hosts and the actual raw (3,3) density in the first displayed equality. Any surviving example must compensate for this gap through these quantities or the hypotheses of the chart estimate must be outside their range.

## Uniformity after a random permutation

Here the row selection and erasures may depend on the entire permutation. Set N=q³. For the global adjacency Bⱼ of original overlap j, j=0,1,3, the centered matrices Bⱼ−pⱼJ have operator norm O(q²), with (p₀,p₁,p₃)=(1/3,1/2,1/6). The assertion for j=1 follows from the direction matrix repeated over q intercepts. If G₀ is the raw agreement-count matrix including its diagonal, then G₀−J is a sum of q mutually orthogonal scaled projections with eigenvalue q². Two different evaluations of a uniform coefficient triple are independent, as the two evaluation functionals are linearly independent. Now B₃=(G₀−B₁−qI)/3 and B₀=J−I−B₁−B₃. On a full original point fibre of q² rows the first-chart one-agreement matrix has centered norm O(q).

Sampling lemma. Let B be symmetric of order N with |Bᵢⱼ|≤1 and ‖B‖op≤Λ. On v fixed vertices use any fixed symmetric matrix A with entries bounded by one. Restrict a uniform permutation π to these vertices. With failure probability at most N⁻ᴰ, the operator norm of the entrywise product Aᵢⱼ Bπ(i),π(j) is at most C_D(vΛ/N+√(v log N)+1). The constant can cover any prescribed polynomial number of fixed masks at once. The result allows the same permutation to be used throughout.

Proof of the sampling lemma. For disjoint row and column blocks of sizes r,s with r+s≤2N/3, expose the column labels first and write M for the N by s matrix of the sampled columns of B. At each draw the next outer product is positive semidefinite, has norm at most N, and has conditional mean bounded by 3Λ² I/N since the sum over unused columns is at most BBᵀ. Thus ‖M‖²≤C(sΛ²/N+N log N) except with arbitrarily small inverse-polynomial probability. For each row position its sampled row of M is multiplied coordinatewise by the prescribed row mask. Its outer product has norm at most s. Conditional on previous draws its mean is bounded by 3‖M‖² I/N, by summing the remaining rows and conjugating by a diagonal contraction. Applying the bound again gives rectangular norm at most C(√(rs)Λ/N+√((r+s)log N)).

For completeness, if 0≤Hᵢ≤L I and E[Hᵢ | past]≤vᵢ I for deterministic vᵢ, Golden–Thompson and exp(Hᵢ/L)≤I+(e−1)Hᵢ/L give E tr exp(∑Hᵢ/L)≤d exp((e−1)∑vᵢ/L) in dimension d. Markov proves both estimates with logarithm log(d/η) for failure probability η. To reconstruct a symmetric matrix, split its vertex set into four as equal parts as possible, then bisect each part recursively. Cross blocks at a given binary level are disjoint, so that level costs the maximum norm. The four-part top level costs at most three times the maximum. The geometric sums of v/2ʲ and √(v/2ʲ) give the asserted bound, with a bounded diagonal and an adjustment of the absolute constant for small N. A union bound covers all blocks and masks.

Apply the lemma globally to the first (3) indicator masked by the centered second (3) indicator. After adding back the first density, the centered (3,3) adjacency has norm O(q²). On every one of the q² full point fibres of each chart, mask the centered opposite-chart (0) and (1) indicators by the first-chart one-agreement graph. This gives errors O(q√log q) around 1/6 and 1/4, respectively. The reverse orientation uses π⁻¹, also uniform. All of these events hold together with probability tending to one. For n≫q²√log q the global estimate is o(n) and the fibre estimate is o(n/q). Restrict to selected retained owners and apply the preceding small-fibre and relative Mantel arguments. Combining this with n≫w² yields the uniform big-O assertion by contradiction.

## Checks, precedents and next target

Field arithmetic gave the same weighted one-agreement sum by row-pair enumeration and by leading-pair multiplicities. At q=3,9,27 the respective ordered sums were 440, 36,556 and 2,022, using all 27 and 729 labels in the first two tests and a fixed sample of 601 in the third. The direction-matrix polynomial held entrywise in all three fields. All 421,200 injections of four positions into the 27 labels at q=3 gave exactly 32,224/65 for the mean fourth trace of a scaled masked matrix, agreeing with a separate count by repeated vertex pattern. This checks the sampling convention. The concentration estimate is analytic.

The unrestricted tail identity agreed on both sides after scaling by n⁴, giving 45,789,097 on a 33-row test. Signed-Gram expansions agreed by independent row and column counts. A 5-cycle has the required absence of triangles but gives quadratic form +2 on the mean-zero vector (1,1,0,−1,−1), so the conditional sign of the quadratic form is essential. Finite checks verify the identities and constants. No decision about asymptotic existence follows from the finite examples.

The graph limit and quasirandomness methods build on Lovász–Szegedy and Chung–Graham–Wilson. Smith’s one-positive-eigenvalue characterization for finite unweighted graphs is a spectral precedent. The limiting weighted kernel here follows from the regularity and trace argument above. Matrix concentration and restricted-intersection sunflower bounds are established techniques. Independent review and the historical priority of the particular chart and link deductions remain open. [Dense graph limits](https://arxiv.org/abs/math/0408173) · [Quasi-random graphs](https://mathweb.ucsd.edu/~ronspubs/89_05_quasi_graphs.pdf) · [Finite spectral precedent](https://doi.org/10.1016/S0195-6698\(80\)80004-7) · [Matrix concentration](https://doi.org/10.1007/s10208-011-9099-z) · [Chizewer on restricted intersections](https://arxiv.org/abs/2307.01374) · [Erdős problem 20](https://www.erdosproblems.com/20)

The next construction test at 3q/5 is to bound the actual triangle-deletion costs and the raw (3,3) density together for an adversarial permutation on n≫q² rows. The random calculation loses √log q at the point-fibre operator estimate, leaving the interval between q² and q²√log q with w=O(q). At cap four the independent numerical target is to force the weighted point-link four-cycle density below 2/81 by a fixed amount on a critical subfamily. This would count singleton-core sunflowers directly. The other possible route at equality is to force a four-point core. The two-orbit theorem above resolves this test for the indicated symmetric families. The private-triple and signed-correlation tests address the asymmetric equality case. For the unrestricted direction the next structural question is whether the independently obtained point signs can force a bound on cliques of rows with no opposite shared sign. Any extension must also handle a significant upper-intersection tail or remove it with controlled loss. Neither the general cap-four quadratic bound nor an improved upper bound for unrestricted problem 20 follows here. For an exact one-or-four family the sharper encoding target is to color the remaining singleton edges at a total average cost O(k). On arbitrary families the corresponding target is to distinguish all submaximum intersection pairs at that cost, allowing high-chromatic point links to use larger alphabets.

## Reproducing the new finite checks

The Python source below needs NumPy. It includes its own finite-field arithmetic. The spectral norms printed for one shuffled fibre are finite illustrations of the quantities being bounded. The fourth trace and incidence identities are tested in exact integer or rational arithmetic.

```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
import numpy as np

class Field:
    def __init__(self, q):
        mod = {3: [0], 9: [1, 0], 27: [1, 2, 0]}[q]
        self.q = q
        degree = len(mod)
        vectors = [[x // 3**i % 3 for i in range(degree)] for x in range(q)]

        def number(digits):
            return sum((v % 3) * 3**i for i, v in enumerate(digits[:degree]))

        add, mul = [], []
        for a in vectors:
            add.append([number([x+y for x, y in zip(a, b)]) for b in vectors])
            row = []
            for b in vectors:
                poly = [0]*(2*degree-1)
                for i, x in enumerate(a):
                    for j, y in enumerate(b):
                        poly[i+j] += x*y
                for i in range(len(poly)-1, degree-1, -1):
                    for j, c in enumerate(mod):
                        poly[i-degree+j] -= poly[i]*c
                row.append(number(poly))
            mul.append(row)
        self.add, self.mul = np.array(add), np.array(mul)
        self.neg = np.array([row.index(0) for row in add])
        self.inv = np.array([0]+[row.index(1) for row in mul[1:]])
        self.cube = np.array([mul[mul[x][x]][x] for x in range(q)])
        self.eta = next(i for i in range(1, q) if i not in {mul[x][x] for x in range(q)})
        self.trace = np.zeros(q, dtype=int)
        power = np.arange(q)
        for _ in range(degree):
            self.trace = self.add[self.trace, power]
            power = self.cube[power]
        assert np.all(self.trace < 3)

    def sub(self, a, b):
        return self.add[a, self.neg[b]]

    def div(self, a, b):
        return self.mul[a, self.inv[b]]


def chart(q):
    f = Field(q)
    t = np.arange(q)
    leads = np.array(list(product(t, repeat=2)))
    a, b = leads.T
    base = f.add[f.mul[a[:, None], f.cube], f.mul[b[:, None], t]]
    # One root of the linearized difference is equivalent to bijectivity.
    D = (np.sum(base[:, None, :] == base[None, :, :], axis=2) == 1).astype(np.int64)
    g = (q + 3) // 2
    H = D + g * np.eye(q*q, dtype=np.int64)
    assert np.all(D.sum(axis=1) == g*(q-1))
    assert np.array_equal(H @ H, q*H + g*(g-1))
    if q == 27:
        rng = np.random.default_rng(27)
        ids = rng.choice(q**3, 601, replace=False)
    else:
        ids = np.arange(q**3)
    lead, ci = ids // q, ids % q
    values = f.add[base[lead], ci[:, None]]
    X = np.sum(values[:, None, :] == values[None, :, :], axis=2)
    assert np.array_equal(X == 1, D[lead[:, None], lead])
    assert set(X[~np.eye(len(ids), dtype=bool)]) <= {0, 1, 3}
    rng = np.random.default_rng(91+q)
    idx = rng.permutation(len(ids))
    # Every final row uses two points in each of two separate namespaces.
    # All off-diagonal final intersections therefore respect cap four.
    final = np.zeros((len(ids), 2*q*q), dtype=np.int64)
    for row in range(len(ids)):
        for chart_no, key in enumerate((row, idx[row])):
            for s in ((key+2) % q, (key+3) % q):
                final[row, chart_no*q*q+s*q+values[key, s]] = 1
    Y = final @ final.T
    direct = int(np.sum((X == 1)*Y))
    multiplicities = np.zeros((q*q, final.shape[1]), dtype=np.int64)
    np.add.at(multiplicities, lead, final)
    pushed = int(np.sum(multiplicities*(D @ multiplicities)))
    assert direct == pushed
    norm2 = max(abs(2*g*(q-1)-q*q), 2*abs(q-g), 2*g)
    assert abs(2*direct-int(Y.sum())) <= norm2*int(np.sum(multiplicities**2))
    print("direction and weighted-support check", q, len(ids), direct, pushed, F(norm2, 2))
    return X, D


def trace_terms(M):
    # The three terms for a closed four-walk without adjacent equal vertices.
    S = M*M
    two = int((S*S).sum())
    wedge = int((S.sum(axis=1)**2).sum()) - two
    total = int(((M @ M)**2).sum())
    return (total-2*wedge-two, wedge, two)


def injection_check(X, D):
    N = len(X)
    A = D[np.ix_([0, 1, 3, 5], [0, 1, 3, 5])].copy()
    assert np.linalg.matrix_power(A, 4).trace() > 0
    # Six times the centered indicator for three original agreements.
    B = 6*(X == 3).astype(np.int64)-1
    np.fill_diagonal(B, 0)
    a4, a3, a2 = trace_terms(A)
    b4, b3, b2 = trace_terms(B)
    prediction = F(a4*b4, N*(N-1)*(N-2)*(N-3))
    prediction += F(2*a3*b3, N*(N-1)*(N-2)) + F(a2*b2, N*(N-1))
    injections = np.array(list(permutations(range(N), 4)), dtype=np.int16)
    total = 0
    for group in np.array_split(injections, 20):
        T = A*B[group[:, :, None], group[:, None, :]]
        total += int(((T @ T)**2).sum())
    observed = F(total, len(injections))
    assert a4 and a3 and prediction == observed
    print("injections and mean fourth trace", len(injections), observed)


def signed_checks():
    rng = np.random.default_rng(606)
    X = rng.integers(-1, 2, size=(33, 19))
    M = np.abs(X)
    Y, Z = M @ M.T, X @ X.T
    L = (Y-Z)//2
    assert np.all(2*L == Y-Z)
    assert np.all(L >= 0)
    assert int((Z*Z).sum()) == int(((X.T @ X)**2).sum())
    assert int((Y*Z).sum()) == int(((M.T @ X)**2).sum())
    assert 4*int((L*(L-1)).sum()) == int((Y*Y-2*Y*Z+Z*Z-2*Y+2*Z).sum())
    n = len(M)
    p = M.sum(0)
    mu = int(p@p)
    cov = n*(M.T@M)-p[:, None]*p
    np.fill_diagonal(cov, 0)
    var = n*int((M@p)@(M@p))-mu*mu
    left = (mu-2*n*n)**2+2*var+int((cov*cov).sum())+2*n*n*int(np.sum((Y==2)|(Y==3)))
    tail = int(((Y-1)*(Y-4)*(Y>=5)).sum())
    right = n*n*(4*int((Y==0).sum())+tail)+2*n*int(sum(p**3))-int(sum(p**4))
    assert left == right
    # A triangle-free graph with conditional negative type need not be regular.
    # Check the regular case and the five-cycle obstruction by exact polynomial tests.
    for m in (2, 3, 7):
        H = np.zeros((2*m, 2*m), dtype=np.int64)
        H[:m, m:] = H[m:, :m] = 1
        assert np.linalg.matrix_rank(H) == 2
        assert np.trace(np.linalg.matrix_power(H, 3)) == 0
    C = np.roll(np.eye(5, dtype=np.int64), 1, axis=1)
    C = C+C.T
    f = np.array([1, 1, 0, -1, -1])
    assert sum(f) == 0 and int(f@C@f) > 0
    R = F(49, 50)
    low, high = 7*R/48-F(1,36), (2-R)/9
    assert low-high == F(13, 7200)
    print("signed identities, five-cycle witness, ledger", int(f@C@f), low, high, low-high)
    print("tail defect scaled by n^4", left, right)


def mixed_fibre_experiment(q):
    f = Field(q)
    t = np.arange(q)
    labels = np.array(list(product(t, repeat=3)))
    a, b, c = labels.T
    outputs = f.add[f.add[f.mul[a[:, None], f.cube], f.mul[b[:, None], t]], c[:, None]]
    rng = np.random.default_rng(331+q)
    perm = rng.permutation(q**3)
    sample = np.flatnonzero(outputs[:, 0] == 0)
    U, V = outputs[sample], outputs[perm[sample]]
    first = np.sum(U[:, None] == U[None, :], axis=2)
    second = np.sum(V[:, None] == V[None, :], axis=2)
    counts, norms = [], []
    for j, density in [(0, F(1, 6)), (1, F(1, 4))]:
        W = (first == 1) & (second == j)
        counts.append(int(W.sum()))
        eig = np.linalg.eigvalsh(W.astype(float)-float(density))
        norms.append(round(float(abs(eig).max()), 4))
    if q == 9:
        X = np.sum(outputs[:, None] == outputs[None, :], axis=2)
        W = (X == 3) & (X[perm[:, None], perm] == 3)
        count33 = int(W.sum())
        assert count33 == 2*sum((X[i, :i] == 3) @ (X[perm[i], perm[:i]] == 3).astype(np.int64)
                                for i in range(len(X)))
        print("global raw 33 count", count33)
    print("mixed fibre ordered counts and centered norms", q, counts, norms)


def high_chromatic_link_checks():
    edges = {tuple(sorted((i, (i+1) % 5))) for i in range(5)}
    size = 5
    for _ in range(3):
        sets = [{"x"} for i in range(size)]
        for i, j in combinations(range(size), 2):
            if (i, j) not in edges:
                sets[i].add((i, j))
                sets[j].add((i, j))
        width = max(map(len, sets))
        for i, row in enumerate(sets):
            row.update(("private", i, j) for j in range(width-len(row)))
        assert all(len(row) == width for row in sets)
        for i, j in combinations(range(size), 2):
            assert len(sets[i] & sets[j]) == (1 if (i, j) in edges else 2)
        triples = 0
        for a, b, c in combinations(sets, 3):
            assert a&b != a&c or a&b != b&c
            triples += 1
        print("triangle-free link realization", size, width, triples)
        nxt = set(edges)
        for i, j in edges:
            nxt.update([(j, size+i), (i, size+j)])
        nxt.update((size+i, 2*size) for i in range(size))
        edges, size = nxt, 2*size+1


def cycle_supersaturation_check():
    signs = np.array(list(product((-1, 1), repeat=3)), dtype=np.int64)
    v, d = len(signs), F(1, 3)
    cases = 0
    for weights in product(range(9), repeat=3):
        if sum(weights) > 8:
            continue
        # W/24 is a nonnegative regular step kernel of degree 1/3.
        W = 8-(signs*np.array(weights)) @ signs.T
        W2 = W @ W
        t3 = F(int((W*W2).sum()), (24*v)**3)
        t4 = F(int((W2*W2).sum()), (24*v)**4)
        assert t3 == d**3*(1-sum(F(a, 8)**3 for a in weights))
        assert t4 == d**4*(1+sum(F(a, 8)**4 for a in weights))
        deficit = 2*d**4-t4
        assert F(9, 4)*deficit <= t3 <= 3*deficit
        cases += 1
    print("exact cycle and triangle inequalities", cases)


if __name__ == "__main__":
    X, D = chart(3)
    injection_check(X, D)
    chart(9)
    chart(27)
    signed_checks()
    mixed_fibre_experiment(9)
    mixed_fibre_experiment(27)
    high_chromatic_link_checks()
    cycle_supersaturation_check()
```

# Linear added width fails for the quadratic construction

23 November 2026. The linear-width question at mean deletion 3q/5 is settled for the quadratic construction in this checkpoint. On the full q³ rows, eliminating all three-member sunflowers while keeping pair cap four requires at least a constant times q√q added points per row on average. On arbitrary selections, O(q) added points permit at most O(q²) rows. An explicit family of q² rows attains that size. Points added on the original chart grounds are allowed.

The proof note includes a second derivation on fresh ground, the fourth-moment proof for arbitrary height functions, and the source and verifier as PDF attachments. *Pair intersections under chart deletions* *(external PDF attachment, not bundled in this repository)*

In the cumulative table n is the number of rows, w the mean number of points added beyond a row’s own reference graphs, and δq the maximum permitted mean number of missing points across the two graphs. Each δ is fixed strictly below its indicated threshold. All statements assume pair cap four and sunflower-freeness in the final family.

| Relation between chart labels | Sufficient mean deletion threshold in units of q | Size bound |
| - | -: | - |
| Quadratic height c+a²−ηb² and complementary slopes | 0.7350889359… | O(q²+w²) |
| Complementary slopes and height λc+H(a,b) for arbitrary H, λ≠0 | 0.7350889359… | O(q²+w²+q^(5/4)m^(3/4)), where m counts occupied (a,b) pairs |
| Two arbitrary injective chart label assignments | 0.3670068381… | O(q²+w²) |
| Uniform random permutation of all q³ labels, simultaneously over subsequent row selections | 0.6050283351… | O(q²√log q+w²) with probability tending to one |

The thresholds in order are 2−2√(2/5) for both complementary-slope cases, 2−2√(2/3) for arbitrary labels and 2−2√(18/37) for the random permutation. For arbitrary H, the projection term is at most q^(11/4). If the selection occupies a fixed positive fraction of possible intercepts per occupied leading pair on average, that size bound simplifies to O(q²+w²). The earlier result through 0.11516q gives the stronger quadratic lower bound on mean added width for the full quadratic row set at those smaller budgets.

## The same row pairs before and after deletions

Compare the original sets Oᵢ with the final sets Vᵢ on the same n row indices. Sample two rows independently. Let X,Y be their respective pair intersection sizes. Let pₓ,sᵧ be the old and final point frequencies, and let Bₓᵧ be the covariance of old membership at x with final membership at y in the same row. The retained incidence mass ρ is the sum, over ground points x, of the squared fraction of rows retaining x. The following identity is exact with Dₒ(i)=∑ₓ∈Oᵢ pₓ and Dᵥ defined analogously.

```math
\mathbb E[XY]-\mathbb EX\,\mathbb EY
=2\operatorname{Cov}(D_O,D_V)+\sum_{x,y}B_{xy}^2.
```

To test the size bound, suppose n/(q²+w²) diverges. Keep a positive fraction of rows with individually bounded width and slightly more than the required minimum retention. The final disjoint-pair graph is triangle-free, so either disjoint pairs already have vanishing density or the neighbors of a high-degree vertex form a positive-fraction intersecting subfamily. Cap three on each point link implies that its owner count is o(n) at this width. The one-or-four argument then gives pair probabilities 2/3 and 1/3 and vanishing variance of Dᵥ. The complementary original systems have the same properties on this selection: axis exceptions are negligible, both charts together have pair cap four, and each original point has at most q² owners. The paper gives an elementary proof of the moment argument including the cap-three reduction.

Let t₁₄ be the fraction of pairs switching from one original common point to four final common points. Expanding the previous identity gives a constraint on the sum of all the pointwise correlations, including reuse of an added point across different links.

```math
9t_{14}+\rho+\sum_{x\ne y}B_{xy}^2=2+o(1).
```

In the other direction, for each original point x look just at its retained owners and join two when their entire original intersection was {x}. If bₓ is the minimum number of unordered edges to remove to make this graph triangle-free, then 2∑bₓ/n²≤t₁₄+o(1). Indeed the pairs still meeting in exactly {x} must form a triangle-free graph. Every counted pair began as a singleton at exactly one x. This comparison applies to general set systems satisfying the two intersection laws.

In the quadratic family the original singleton graph has density 1/3 and operator error O(q) in each full point link. This gives the same limiting density on the selected owner sets that contribute appreciably. Relative Mantel then forces t₁₄≥ρ/6−o(1). Covariance gives t₁₄≤(2−ρ)/9+o(1). Thus ρ≤4/5+o(1), whereas Cauchy–Schwarz on the 2q² original points gives ρ≥(2−δ)²/2 before the arbitrarily small trimming margin. At 70% retention the two required switching fractions are at least 49/300 and at most 17/150. Their gap is exactly 1/20.

A second proof is available when additions lie on fresh ground. Let S and H₄ be the means of fresh pair intersections contributed by original singleton and saturated pairs, over all ordered pairs. The final intersection mean gives S+H₄=2−ρ+o(1). Counting zero agreements in the opposite chart on each added point’s support gives S≤2H₄+o(1). Every singleton pair that loses its point needs at least one new common point except for the negligible final disjoint pairs. Each intact singleton pair switching to size four needs three. Together these give S≥2/3+ρ/6−o(1), again forcing ρ≤4/5+o(1).

## Arbitrary height functions and unrelated labels

For λc+H(a,b) with arbitrary H, in the link of a first input t the oscillating part Tₜ of the singleton adjacency matrix is a sum over signed directions u≠0. Its coefficients contain the character ψ(γt/u), with γ=λ/η−λ^(1/3) nonzero. Averaging tr(Tₜ⁴) over inputs leaves closed four-step walks with ∑1/uⱼ=0. For fixed first three leading pairs with different first and third points, choosing the signed third direction determines the fourth. The last two lines have at most one intersection except when they coincide, which fixes their slope. Consequently Eₜ tr(Tₜ⁴)≤(12q+16)m³ on any m leading pairs. The inverse chart has the same form. Bessel’s inequality for the independent pairs of evaluations bounds the squared owner-count deviations in each chart by q²n. These estimates yield the projection-sensitive bound in the table.

For a single chart the original overlap X is 0, 1 or 3. Its mean is 1+o(1). If u and v are respectively the fractions switching from 1 to 4 and from 0 to 4, the cross-covariance argument gives 6u+9v+ρ+∑ₓ≠ᵧBₓᵧ²=2+o(1). The original one-agreement host inside a point link comprises approximately half the affine directions, with operator error O(q). Hence u≥ρ/4−o(1), again forcing ρ≤4/5+o(1). Mean retention strictly above 2/√5 in even one chart contradicts that bound. This was the earlier sufficient deletion threshold 2−4/√5 for arbitrary labels. The one-sixth identity above gives the improved threshold in the current table.

## Checks and the next unresolved case

At q=9 the two independent evaluations of the mixed overlap sum over all 729 labels both gave 2,046,528. A separate 211-row test had negative row-degree covariance and still satisfied the exact identity. Direct chart evaluations and independent counts of signed walks matched the fourth-moment calculation over fields of size 3, 9 and 27. The matching q²-row construction passed all 85,320 triple checks at q=9 and all pair checks at q=9,27.

At 3q/5 the quadratic chart and, above q²√log q on linear added width, the random-permutation model are covered. A completely adversarial label assignment on superquadratic selections remains open. For complementary slopes, 9(2∑bₓ/n²)+∑ₓ≠ᵧBₓᵧ²≤1.02+o(1) is necessary at 70% retention. An individual input can have an empty singleton graph for arbitrary heights, so poorly mixing links must be controlled across a selection. The new mixed-intersection test above gives an additional constraint for unrelated assignments. The unrestricted conjecture and historical priority of the chart bounds remain open.

# Repairing singleton pairs in the quadratic construction

23 November 2026. Use the two disjoint cubic charts with the anisotropic quadratic permutation of coefficients defined below. Take any n distinct rows from the q³ possible rows. Delete at most δq original chart entries per row on average, and add points on disjoint fresh ground with mean number w per row. Require pair cap four and absence of three-member sunflowers. For every fixed δ below the threshold in the following display, n = Oδ(q² + qw). In particular linear added width forces quadratic size. On the full construction the mean added width must be quadratic. The earlier sufficient threshold was 0.040032… on the full row set.

```math
\delta_* = 2-\frac{2(2+\sqrt{70})}{11}=0.1151635881\ldots
```

At the original target δ=0.6, any linear-width completion on a superquadratic selection must alter at least 8.375%−o(1) of the originally saturated pairs, improving the previous 2.4167% bound for the full selection. A saturated pair originally shares four chart points. Altering it here means losing a common chart point and acquiring a common fresh point. The new numerical threshold is sufficient. No matching construction at this threshold is known from this argument.

## The exact extremum for one link

Fix an original point x in either chart. Let V be its owners in the selection and v=|V|. Let A be those retaining x and B those deleting it. Take W to consist of pairs whose original intersection equals {x}. In W keep an edge in J exactly when its endpoints have disjoint sets of fresh points. Every triangle of J must have exactly two A vertices. In all other cases the three original singleton intersections become equal after deletion, and no pair in that triangle has a common fresh point. Edges of W outside J therefore count distinct original singleton pairs which must acquire fresh points.

For any graph on a+b vertices with these triangle restrictions and fixed color sizes a,b, its exact maximum edge count is

```math
\left\lfloor a^2/4\right\rfloor+
\max_{\lceil b/2\rceil\le t\le b}\{t(b-t)+at\}.
```

To prove this, clone nonadjacent vertices of the same color by whole twin classes. Copy the neighborhood of the higher-degree class to the lower-degree class. If degrees tie, choose either direction. New triangles have a representative of exactly the same colors before cloning. The number of edges never decreases. The two classes merge, and an existing same-color twin class cannot split because all its vertices have the same adjacency to each cloned class. This process terminates with each color complete multipartite. The monochromatic triangle restrictions leave at most two parts per color. If the larger B part has size t, any A vertex sees at most t vertices of B, because it cannot see both parts. Balance A, use both B parts, and join every A vertex to all of the larger B part to attain the bound. This construction includes empty parts.

With h=a/v, the minimum number of missing edges in the complete host, divided by v² and up to O(1/v), is F(h) below. Optimize the quadratic in t, whose unconstrained maximum occurs at v/2.

```math
F(h)=\begin{cases}(1-h^2)/4&0\le h\le 1/2,\\[2pt]
1/2-h+3h^2/4&1/2\le h\le 1.\end{cases}
```

In a host of density p that converges in cut norm to the constant p, the minimum number of host edges that must be discarded is (pF(h)+o(1))v², uniformly over colorings. For the lower bound, pass to any convergent subsequence of the subgraphs J with the two colors retained in the limit. Colored compactness follows by partition-preserving graphon compactness, or by applying regularity starting with the two color classes. The limiting kernel K satisfies 0≤K≤p almost everywhere, since the rectangle inequality holds before passing to the limit. The colored triangle counting lemma makes every forbidden triangle density zero. The support graphon 1[K>0] also has zero densities for those triangles. A finite independent vertex sample from that support almost surely obeys the finite extremum. Taking expectations and then sending sample size to infinity bounds its unordered edge mass by 1/2−F(h). Multiplying by p bounds the edge mass of K. This contradiction argument makes the error uniform. Intersecting the extremizing multipartite template with the host attains the bound locally by cut convergence. Local attainability concerns one graph and its coloring.

## Summing over arbitrary selections

The earlier spectral estimate in the quadratic chart gives operator norm at most 3q for W−J₀/3 in every full point link, where J₀ is all ones. Restriction to selected owners preserves this upper bound. Consequently for v/q tending to infinity these hosts converge in cut norm to p=1/3. The saturated-pair graph in the same link converges to the constant 2/3. It is the complementary graph up to the diagonal and at most 2(q−1) exceptional neighbors per owner, from coefficient differences on the axes, where the pair agrees twice in total.

For either chart separately write vₓ for the selected owner count at point x. There are q² such points and the mean is n/q. On the full row set, distinct input positions give independent uniform outputs: their two evaluation forms are linearly independent, also after permuting the full label set. Thus the subspaces of mean-zero functions of each output are mutually orthogonal. The squared norm of the projection of the centered selection indicator onto one such subspace in counting measure equals q⁻² times the sum of squared deviations of that input’s q counts. Bessel’s inequality gives

```math
\sum_x(v_x-n/q)^2\le q^2n.
```

Suppose n/q² tends to infinity. In each chart ∑vₓ²=(1+o(1))n², and ∑|vₓ²−(n/q)vₓ|=o(n²) by Cauchy–Schwarz. Links with vₓ at most half of n/q contribute o(n²) squared mass by the variance estimate. The remaining links have vₓ/q tending uniformly to infinity. Thus every uniform local error may be summed at cost o(n²). Write E for averaging over both charts with weights vₓ² and let hₓ be the retained fraction in that link. Then E hₓ is at least 1−δ/2−o(1).

Let R count all original singleton pairs with a shared fresh point. Each belongs to one link. Let L count the number of common original points lost by saturated pairs, counting a point only once per pair even if both owners delete it. The host extremum bounds R from below. In each link the saturated edges which lose its point are all saturated edges except those induced on A. Mixing for the saturated graph evaluates both counts. Hence

```math
R\ge \tfrac23 n^2\,\mathbb E F(h_x)-o(n^2),\qquad
L=\tfrac23 n^2\,\mathbb E(1-h_x^2)+o(n^2).
```

Let H count shared fresh points on originally saturated pairs, with multiplicity. Pair cap four gives H≤L. For a fresh point with s carriers, in one chart the number of carrier pairs with no original agreement is at most (q−1)s/2 plus twice the number with three agreements in that chart. This follows by summing the agreeing-pair counts at the q positions, as in the previous width proof. Each original singleton has zero agreements in its opposite chart, and a three-agreement pair is saturated with a unique three-agreement chart. Summing the inequality in both charts over fresh points gives R≤(q−1)nw+2H. It applies to all singleton pairs, extending the earlier use on the selected cliques.

```math
\frac{(q-1)w}{n}\ge \frac23\,\mathbb E\!\left[F(h_x)+2h_x^2-2\right]-o(1).
```

The function inside the expectation is convex on both branches with matching derivative at 1/2. It increases on the upper branch. For δ≤1, Jensen gives a lower bound of (2/3)(11h²/4−h−3/2)−o(1) with h=1−δ/2. Its positive zero gives δ\* above. For example, at δ=0.10 the coefficient is 0.02125. If n/(q²+qw) were unbounded below the threshold, a subsequence would satisfy n/q²→∞ and qw/n→0, contradicting the displayed bound. This establishes the finite big-O claim.

## The remaining cost at the target budget

At δ=0.6 the tangent to F at h=0.7 lies below F on both branches. Its slope is positive, so E F(hₓ)≥67/400−o(1). Thus R≥(67/600−o(1))n². If w=O(q) and n/q²→∞ then H≥(67/1200−o(1))n². A saturated pair contributes at most four to H, while there are (1/6+o(1))n² saturated pairs by summing the saturated edge counts over the two charts and dividing by four. This gives the 67/800 fraction of altered saturated pairs. The earlier 55.9% survival theorem concerned triples before additions. This result constrains which pairs must participate in the additions.

At uniform retention 0.7 the allowed loss L has leading term 0.34n², whereas the lower bound on H has leading term only 67n²/1200. The pair counts are compatible. This intermediate count left open how to bound the efficiency of the same fresh point across different links. For one chart the exact zero-agreement count on its support equals the preceding upper bound minus one half the sum of (sₜᵧ−s/q)² over all input-output cells, where sₜᵧ counts carriers in that cell. The later covariance identity records the effect of point reuse across links. It resolves the linear-width question for the quadratic example. The sharp single-link extremum also applies to any other construction with a quasirandom original singleton host. Global quasirandomness alone gives no such link estimate for an arbitrary cap-four family.

## Verification and precedents

Exhaustive enumeration of the admissible graphs for every color size on three through seven vertices agreed with the exact finite formula. With seven vertices the maxima for 0 through 7 retained vertices were 12, 12, 13, 14, 16, 16, 15, 12. Repeating the earlier q=9 mask with 3,936 deletions, row-pair enumeration and separate link enumeration both gave L=137,939. Endpoint incidence charging gave 167,916, including 29,977 double charges. The equality L=167,916−29,977 checks the correction for a point deleted at both owners. These are independent checks of finite identities. The threshold follows from the asymptotic proof.

The finite proof uses Zykov symmetrization. The transfer uses dense graph limit compactness and triangle counting. Chizewer studies the general restricted-intersection sunflower problem. The width bound here is for the specified quadratic label assignment and fresh ground, and its priority has not been independently established. [Zykov symmetrization, section 2.2](https://epub.sub.uni-hamburg.de/epub/volltexte/2020/111865/pdf/839.pdf) · [Lovász and Szegedy on dense graph limits](https://arxiv.org/abs/math/0408173) · [Lovász on cut distance and the counting lemma](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf) · [Chizewer on restricted intersections](https://arxiv.org/abs/2307.01374)

```javascript
function finite(v){
 const pairs=[],index=Array.from({length:v},()=>Array(v));for(let j=1;j<v;j++)for(let i=0;i<j;i++){index[i][j]=pairs.length;pairs.push([i,j]);}
 const all=(1<<(v+1))-1,byEdge=pairs.map(()=>[]);
 for(let k=2;k<v;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
 let allow=0;for(let a=0;a<=v;a++)if([i,j,k].filter(t=>t<a).length===2)allow|=1<<a;
 byEdge[index[j][k]].push([(1<<index[i][j])|(1<<index[i][k]),allow]);}
 const best=Array(v+1).fill(0);let graphs=0;
 function dfs(e,g,ok,num){if(!ok)return;if(e===pairs.length){graphs++;for(let a=0;a<=v;a++)if(ok>>a&1)best[a]=Math.max(best[a],num);return;}
 dfs(e+1,g,ok,num);for(const [m,s] of byEdge[e])if((g&m)===m)ok&=s;dfs(e+1,g|(1<<e),ok,num+1);}
 dfs(0,0,all,0);
 const expected=best.map((_,a)=>{const b=v-a;let max=0;for(let t=Math.ceil(b/2);t<=b;t++)max=Math.max(max,t*(b-t)+a*t);return Math.floor(a*a/4)+max});
 if(expected.some((x,i)=>best[i]!==x))throw Error("extremum");return {v,best,graphs};}
console.log([3,4,5,6,7].map(finite));
```

# Four common points under a projective change of labels

A first-chart row with label P = (a,b,c) contains the q input-output pairs of fₚ(t) = at³ + bt + c. All first labels are distinct. A second, disjoint chart uses the same polynomial family with label Φ(P). Here Φ is an invertible projectivity on the part of coefficient space where its denominator is nonzero. The labels may also undergo a common field automorphism. Count actual missing original incidences in the final row as dₚ. The number and location of every other point are unrestricted.

```math
\Phi(P)=\frac{AP+b_0}{c_0^{\mathsf T}P+d},\qquad \begin{pmatrix}A&b_0\\c_0^{\mathsf T}&d\end{pmatrix}\in\mathrm{GL}_4(\mathbb F_q).
```

For every fixed ε > 0 there are positive constants Cε and cε, uniform over the maps and deletion patterns, with the following property. Assume each pair of rows meets in at most four points.

```math
\mathbb E_P d_P\le(2-2/\sqrt3-\epsilon)q,\quad N\ge C_\epsilon q^2
\quad\Longrightarrow\quad
\#\{\text{three-member sunflowers with four chart points as core}\}\ge c_\epsilon N^3/q^2.
```

The sufficient threshold is 0.845299…q before the fixed margin. The size exponent two is attained. Its proof has two steps. First, at one sufficiently intact row, find many directions supplying four particular retained points. Second, count how often three rows keep the same four points on one coefficient line.

# Evaluation normals and two cubic curves

Write v(t) = (t³,t,1)ᵀ and C(t) = [v(t)] in the projective plane of evaluation normals. A line with covector u contains C(t) precisely when the evaluation at t is constant on P + 𝔽q u. If R = Φ(P), then Dₚ = A − R c₀ᵀ is nonsingular. A kernel vector would make the images of (u,0) and (P,1) under the original four-dimensional matrix proportional. Along an admissible coefficient line the directions correspond by the identity below.

```math
\Phi(P+hu)-R=\frac{hD_Pu}{c_0^{\mathsf T}(P+hu)+d}.
```

Thus the two curves of normals for this row are C and SC, with S = Dₚᵀ. A field automorphism can be absorbed by a bijection of first inputs and outputs. Let r and s be the retained fractions on the two curves. On a projective line ℓ write i,j for their retained occupancies, distinguishing the two charts even for coincident normals. Both are at most three. Call a line rich when i+j ≥ 4. We prove that r+s ≥ 2/√3 + γ forces at least aγ q² rich lines for any fixed γ > 0.

Suppose otherwise. Take a sequence with o(q²) rich lines and pass to limiting densities. For coincident cubics, at least (r+s−1)q−O(1) normals belong to both retained sets. Pairs among them give distinct rich lines up to multiplicity three. For distinct cubics, the equation XZ² = Y³ on S v(t) is a polynomial of degree at most nine. It supplies at most nine shared parameter points. The bounded exceptions and the points at infinity contribute O(q) joined pairs.

# Incidence estimates and three possible relative positions

For an external point y = [α³,β,1] the line through y and C(t) is a first-curve trisecant when the equation below has a nonzero solution. The three inputs are t, t+u, t−u. Apart from t = α or β, the indicator is one half times one plus the quadratic character of (t−α)(t−β). The character sum is −1 by a fractional linear change of variable, so y lies on exactly (q−3)/6 trisecants.

```math
u^2=\frac{(t-\alpha)^3}{t-\beta}.
```

Columns of these characters with distinct unordered branch pairs have inner product O(√q), by the one-variable Weil bound on their product. At most two columns share an unordered pair. Cauchy–Schwarz gives an incidence count |U||Y|/2 + O(q^(7/4)) for arbitrary input subsets U and external column sets Y of sizes at most q. The same estimate holds upon exchanging the curves. If L₁ denotes all first-curve trisecants, this gives the identity below. On a nonrich line with j > 0, the factor 2−i is nonnegative. The reversed identity then yields r,s ≤ 2/3.

```math
\frac1{q^2}\sum_{\ell\in L_1}j_\ell(2-i_\ell)=s/3-rs/2+o(1).
```

Mark e₀ = [1,0,0] and e₁ = [0,1,0] for the first curve, and their two images under S for the second. For the covector l of a joined line, its two trisecant signs are χ(−(l·e₀)(l·e₁)) and the analogous expression for the second marks. Indeed a known root of at³+bt+c extends to three distinct roots exactly when −b/a is a nonzero square. The zeros of either sign cost O(q) joined pairs.

If the marked pairs differ as unordered sets, the product of their signs has mean o(1) even on arbitrary dense retained subsets. Cancel shared factors. For a fixed y on the second curve the remaining character polynomial is Pᵧ(t) = ∏ det(v(t),y,E) over the two or four remaining marks E. For all but O(1) choices of y one factor has an odd-multiplicity finite root with C(t) away from the marks. To see this choose E, exclude y on the first cubic, at infinity, at a mark or on a line joining two marks. If E is a finite point of the first cubic also exclude Ee₀ and Ee₁. The line Ey then has an odd root away from E. Its other factors do not vanish there since their lines meet Ey only at y. Each excluded projective line contains at most three second-curve points.

Given this root, at most twelve other columns y′ can cancel it, since y′ must lie on a line through the root point and a remaining mark. The product polynomial otherwise has an odd root and degree at most 24. Weil and Cauchy–Schwarz give the claim. The proportion of all joined retained pairs whose line is a trisecant to both curves, normalized by q², is therefore κrs+o(1) with κ=1/4. Coincident unordered marked pairs with agreeing signs give κ=1/2 by the first incidence estimate.

On a nonrich line of both types with ij>0, the only possibilities are (1,1), (1,2), (2,1). Hence j(2−i)+i(2−j) ≥ ij. Summing it with the preceding identities gives (r+s)/3 ≥ (1+κ)rs. Since r,s ≤ 2/3, their product is at least 2(r+s)/3−4/9. This gives r+s ≤ 10/9 for distinct marks and r+s ≤ 1 for coincident marks with agreeing signs. Both bounds suffice.

# The case of opposite signs

If the unordered marked pairs coincide and the signs are opposite, each first trisecant meets exactly one second input, called its mate, and the same holds in reverse. Both leading terms are nonzero there, and the other additive polynomial is a permutation. We need the distribution of this mate on ternary affine subspaces as well as on the full field.

Let H=t₀+V be a coset of codimension h over 𝔽₃ and m=3ʰ. For each regular external y the count of its trisecants contained in H is q/(6m²)+O(√q). To see this put A=α−β and parameterize the pair (t,u) by w outside 𝔽₃. Each trisecant is represented six times.

```math
u=\frac{A}{w^3-w},\qquad t=\alpha+\frac{Aw}{w^3-w}.
```

Expand the indicators u∈V and t∈H in additive characters of the trace annihilator. Every nonconstant phase has form A(c+ew)/(w³−w) plus a constant. At least two simple poles remain, excluding an Artin–Schreier phase. The Weil–Bombieri bound for rational functions gives the stated estimate.

For U⊂H and an arbitrary set Y on the second curve, let Iᵥ(t,y) indicate that the joined trisecant has direction u∈V. Then ∑ Iᵥ over U×Y is |U||Y|/(2m)+O(q^(7/4)). For details, expand Iᵥ as the average over c in the annihilator of the sum of ψ(cu) over the solutions u²=Dᵧ(t), with coefficient 1/(2m). Here Dᵧ=(t−α)³/(t−β). Its column sum is q/(2m)+O(√q) by the preceding parametrization. For two disjoint branch pairs the degree-four cover u²=Dᵧ, v²=Dᵧ′ is geometrically irreducible by independence of square classes. Four branch locations, with two points of index two over each, give genus one by Riemann–Hurwitz. Infinity is unramified.

On this curve a nontrivial phase cu+ev has a simple pole over β or β′. The other summand is regular there. Bounded pole degree and Weil–Bombieri give O(√q). The trivial phase contributes q+O(√q) by Hasse–Weil. The centered indicator columns consequently have inner product O(√q). At most twelve other branch pairs per column share a root, by intersections with four fixed projective lines. Cauchy–Schwarz proves the estimate, uniformly on cosets of each fixed codimension.

Fix a coset H and let a be its first deletion density. On a uniformly chosen ternary line of H write X for the number of its three deleted first inputs and B for the indicator that its mate is deleted. H has (q/m)(q/m−1)/6 lines. The last two estimates and the assumption of o(q²) rich lines imply the following relations, uniformly at bounded codimension.

```math
\Pr(B=0)=s+o(1),\qquad \mathbb E[X\,1_{\{B=0\}}]=3as+o(1),\qquad \Pr(X=0,B=0)=o(1).
```

Choose H without increasing a until its deletion indicator has all nonconstant normalized Fourier coefficients at most η. A coefficient larger than η gives an index-three subcoset of density at least η/2 below the current mean, by the mean absolute deviation of the three subcoset means. At most ⌈2/η⌉ descents suffice. For three points x,y,−x−y in the resulting coset, Fourier expansion and Parseval bound the nontrivial terms by η for the indicator and its complement. After removing repeated inputs, Pr(X=0)=(1−a)³+O(η)+o(1) and Pr(X=3)=a³+O(η)+o(1).

Since s>0 and almost every kept mate needs a first deletion, 3a≥1−o(1). Also E[XB] ≤ 2(Pr(B=1)−Pr(X=0,B=1))+Pr(X=3). Substitution, first taking q to infinity at fixed η and then η to zero, yields a limiting r′ in [r,2/3] satisfying the next inequality.

```math
s(3r'-1)\le 3(1-r')r'^2.
```

Choose the more retained chart first, so r≥s. If r≤1/√3 the sum is already at most 2/√3. Otherwise put f(x)=3x²(1−x)/(3x−1). Both f(x) and x+f(x) decrease on [1/√3,2/3]. For the latter the derivative numerator, setting z=2/3−x, is 18z³−9z²−1/3<0. Since f(1/√3)=1/√3, we get r+s≤r+f(r)≤2/√3. This contradiction proves the required row assertion.

# From directions to distinct sunflowers

A fixed positive fraction of the rows meet the individual budget with ε/2 in place of ε. Each supplies at least a positive constant times q² directions. For each such row and direction select one four-set of retained chart points constant on that coefficient line. There are q²(q²+q+1) affine coefficient lines, each carrying at most six original constant points across the two charts, since the line maps into a single second coefficient line and two distinct cubic graphs agree at at most three inputs. Hence there are at most M=15q²(q²+q+1) groups indexed by a line and a four-set, with total memberships S₀≥cNq².

```math
\sum_{\text{groups}}\binom{v}{3}\ \ge\ \frac{(S_0-2M)_+^3}{6M^2}.
```

Any three members of a group share its four points. The cap four makes every pair intersection exactly those points. Two labels determine the coefficient line, and each row chose one group on that line, so every counted triple is distinct. Convexity gives the displayed inequality and the claimed count. The finitely many smaller fields can be absorbed in Cε.

For an arbitrary injective second assignment π and any invertible matrices Dₚ chosen separately by row, form all ordered pairs of lines (P+𝔽q u, π(P)+𝔽q Dₚu). If the family is sunflower-free at the same budget, at least cεNq² distinct line pairs must occur. Apply the row assertion with Dₚᵀ. At most fifteen four-sets can be chosen on a fixed pair of lines and each can have at most two owners there. In particular a map covered by b projectivities has N=Oε(bq²). Piecewise semilinear maps give the same bound by using each piece’s field coordinates on the individually good rows.

For sharpness in the complementary affine case, take q² labels (0,b,c) and (0,ηb,c) with η a nonsquare. Give each row the two separate auxiliary lists (m,c−mb) and (m,c+b²−mb), and add a point private to each pair with the same b. Two different slopes meet once in each chart and once per auxiliary list. A repeated b in a triple has a private pair point. Three distinct b’s cannot be collinear in both lists, since subtracting their affine equations would make a monic quadratic vanish at three inputs. Thus every triple has a point in exactly two rows even after arbitrary chart deletions. The size of each set is at most 5q−1.

# A quadratic example with no core of size four

Let η be a nonsquare and take all n=q³ labels with the following second assignment.

```math
\pi(a,b,c)=(a,\eta b,c+a^2-\eta b^2).
```

If both nonconstant coefficient differences are nonzero, precisely one of the two additive differences permutes the field. The other gives zero or three agreements. If just one coefficient difference vanishes, the pair meets once in each chart. If both vanish the different intercepts give disjoint graphs. Thus the two original charts have pair cap four.

Any four-point core would have a triple in one chart and a singleton in the other. Sharing three inputs in one chart fixes a coefficient line, because two different evaluation normals are independent. Along a first-label line with direction (u,v,w) and nonconstant leading coefficients, any fixed second output is a quadratic in the line parameter with nonzero quadratic coefficient u²−ηv². A given output value has at most two owners on that line. The inverse change has quadratic part −a²+b′²/η and gives the reverse argument. Hence every four-set shared by a pair has precisely two owners. This anisotropic quadratic assignment already appears in the earlier research record.

More generally, a cap-four partial family admits a sunflower-free completion of unrestricted width on fresh ground exactly when no four points have three owners. Give each pair currently meeting in at most three points a fresh point exclusive to that pair. A triple involving any such pair now has a point in exactly two rows. If all three pair intersections were already full, they could all be equal only if four points had three owners. Conversely the cap protects every four-point core through all additions. The width that this construction consumes is the remaining constraint.

# Sharp survival of the original singleton cores

On all q³ rows of the quadratic example, let δq be the permitted mean number of deletions out of the 2q chart entries per row. Before any fresh points are added, count the original singleton-core sunflowers that remain sunflowers. The minimum surviving fraction over all admissible deletion choices is given by the formula below. Surviving cores may be empty or the original singleton.

```math
1-3p^2(1-p)+O(q^{-1}),\qquad p=\max\{\,2/3,\,1-\delta/2\,\},\qquad 0\le\delta\le2.
```

Fix an original chart point and its fibre of v=q² owners. Join two owners when the fixed point is their entire original intersection. The earlier record proves that its adjacency matrix W satisfies ‖W−J/3‖ ≤ 3q in operator norm, with J the all-ones matrix. This applies to either chart, using the inverse quadratic for the second. The estimate implies that the number of ordered triangles with vertices in any three prescribed subsets is their size product divided by 27, with error O(qv²). Replace the three edge factors by 1/3 one at a time. With the third vertex fixed, the other two factors are test vectors of norm at most √v.

If h is the retained fraction of owners in this fibre, exactly two retentions destroy an original singleton-core triangle. Then one pair keeps the point and the other two have empty intersection. Zero, one or three retentions preserve the sunflower. It follows that the fibre loses proportion 3h²(1−h)+O(1/q). All 2q² fibres have v³/162+O(qv²) original unordered triangles apiece and each original singleton-core triple belongs to exactly one fibre.

The concave majorant of 3h²(1−h) equals 3h/4 up to h=1/2 and the cubic thereafter. On the first interval the difference is 3h(h−1/2)². The mean of h is at least 1−δ/2. Jensen’s inequality and the maximum of the majorant at 2/3 give the formula’s lower bound. For sharpness choose exactly ⌈2nqp⌉ retained incidences uniformly among the 2nq incidences. Every original triple has two retentions with probability 3p²(1−p)+O(1/(nq)). At least one such mask realizes the expected loss or more.

At δ=3/5 the sharp asymptotic fraction is 559/1000. At least 343/1000−o(1) of the original singleton-core triples even keep the same singleton, by applying Jensen to h³. The same uniform thinning attains that value asymptotically. These are statements about the original singleton-core triples. The deletion may also create new sunflowers.

# A width bound for arbitrary erasures in the quadratic example

Select any n labels of the same anisotropic quadratic family. Let d̄ be the mean number of erased chart entries per row and w̄ the mean number of added points on disjoint fresh ground. Assume that the resulting family has cap four and no three-member sunflower. Set g(x)=(1−y)²+y² for y=min(x,1/2) and x≥0. Then

```math
\bar w\ge \frac{n}{18q}\,g\!\left(\frac{\bar d}{2(q-1)}\right)-\frac q3-\frac{4q-3}{3}\,\bar d.
```

Here is the lower count behind this inequality. Page 78 of the earlier record constructs M=q³(q−1) edge-disjoint cliques of pairs, each with the same first-chart point and no second-chart agreement. Each selected row has q(q−1)/3 memberships and at most q/3 memberships at any individual first input. For completeness, fix a point fₚ(x)=y, coordinatize its fibre by (a,b), and restrict the other intercept K to lines with slope −u²/η, with u taken modulo sign. The two nonzero values of Tr((∂K)/u³), with derivative in direction (1,−u²/η), determine the two clique classes. The secant derivative of a quadratic is the average of its endpoint derivatives. In one nonzero class the trace of the secant is nonzero, hence the singular second polynomial has no common point. A pair fixes its first point and direction. As x varies, the trace determining membership has the form Tr((A+Bx)/u) with B ≠ 0. Exactly one x has zero numerator and every other gives q/3 directions with nonzero color. This gives the stated counts.

Write d_f and d_g for the two mean deletion counts. Of S=nq(q−1)/3 first-clique memberships, at most D≤nq d_f/3 lose their clique’s point. Within each clique split owners by retention of the point. Three in the same class remain a sunflower before additions, so the graph of pairs with disjoint added sets is triangle-free in each class. For class sizes a,b, Mantel’s theorem forces at least (a²+b²)/4−(a+b)/2 pairs sharing a fresh point. Write R_f for the number of these repaired pairs in the edge-disjoint first-chart cliques. Summing and using Cauchy–Schwarz in each class gives

```math
R_f\ge \frac{(S-D)^2+D^2}{4M}-\frac S2
\ge\frac{n^2(q-1)}{36q}g\!\left(\frac{d_f}{q-1}\right)-\frac{nq(q-1)}6.
```

Reverse the two charts to get R_g. By convexity of g, their sum is at least n²(q−1)g(d̄/(2(q−1)))/(18q)−nq(q−1)/3.

For an upper count, let v be the support size of a fresh point z, and H\_{g,z} the number of support pairs with three original second-chart agreements. Each of the q input positions contributes at least (v²/q−v)/2 agreeing pairs. A pair agrees originally zero, one or three times in this chart. Thus at most (q−1)v/2+2H\_{g,z} pairs have zero original agreements. The pairs counted by R_f had zero, so summing over fresh points and reversing charts gives the following inequality.

```math
R_f+R_g\le(q-1)n\bar w+2\sum_z(H_{f,z}+H_{g,z}).
```

A pair in the last sum originally shared four points. Its chart with three agreements is unique. By the final cap, its number of shared fresh points is bounded by its number of erased original common points. A single erased incidence at one row belongs to at most L=(q−1)(4q−3)/6 original four-point pairs. To see this fix its first input x. For each nonaxis slope m=Δb/Δa and t=Δa≠0, agreeing here fixes Δc=−t(x³+mx). For the (q−1)/2 slopes on which the first additive difference has a kernel of size three, all q−1 choices of t give four agreements. For each remaining nonaxis slope, the second difference has the kernel of size three. Its intercept difference divided by t is affine in t with nonzero coefficient 1−ηm² and must lie in a set of size q/3. At most q/3 choices work. Axis pairs never give four. The inverse quadratic gives the same bound for a second-chart incidence. Hence the last sum in the display is at most Ln d̄ before its factor two. Combining the bounds proves the claim.

On all n=q³ rows and d̄≤δq with fixed 0≤δ<1, this gives the following explicit cost. In particular it is quadratic for any fixed δ<25−√623=0.0400320513…, including δ=0.04. At zero deletions it recovers the earlier width bound.

```math
\frac{\bar w}{q^2}\ge \frac{1-25\delta+\delta^2/2}{18}-o(1).
```

At δ=3/5 any hypothetical sunflower-free completion with w̄=O(q) still needs at least (29/1800−o(1))n² shared fresh-point incidences counted on formerly full pairs. Indeed g(3/10)=29/50 in the lower bound for R_f+R_g, and (q−1)n w̄=o(n²). A formerly full pair contributes at most four fresh points. Since the number of original four-point pairs is q⁴(q−1)²/6, at least a 29/1200−o(1) fraction of them must lose a shared original point and gain a shared fresh one.

# Exact checks and the open case

The table counts projective directions with at least four retained normal incidences. The two minima enumerate all 8,568 five-deletion and 31,824 seven-deletion choices in a row at q=9 for each displayed map. Monotonicity gives the minima for budgets of at most five or seven as well.

| Transformation on normal coordinates | Full at q=9 | Minimum at five deletions | Minimum at seven deletions | Full at q=27 |
| - | -: | -: | -: | -: |
| Identity | 12 | 8 | 4 | 117 |
| Replace X by X+Z | 3 | 2 | 1 | 36 |
| Replace Z by Z+X | 14 | 2 | 0 | 137 |
| Multiply Y by a nonsquare | 24 | 2 | 0 | 234 |

Direct enumeration matched the rational trisecant parametrization and its restriction to all three trace cosets at each of 72 finite external points for q=9 and 702 for q=27. The secant identity for a nonconstant projective denominator passed 3,240 checks in each field. The matching q²-row family passed all pair checks for q=9,27 and all 85,320 triple checks for q=9.

On all 729 rows at q=9 the complementary affine model had exactly 163,296 four-point sunflowers. The quadratic model had none. Its 69,984 four-sets shared by a pair had two owners each. For a fixed mask deleting 3,936 incidences in the quadratic example, every original singleton-core triple was checked by direct pair intersections. Of 209,952 triples, the counts with zero, one, two and three retentions were 8,844, 41,019, 80,478 and 79,611. Exactly 129,474 survived. A single incidence there met at most 43 original four-point pairs, within the proved bound of 44. These finite-field observations check identities used by the proof. The fractional thresholds are asymptotic.

The affine count can also be read off exactly for every q. Each chart has q(q−1)/6 trisecant directions and the other chart supplies precisely one point on each such direction. The two direction sets are disjoint. For each direction there are q² parallel coefficient lines with q owners apiece. Every four-core triple lies on its unique coefficient line. This gives q³(q−1)·binom(q,3)/3 four-point sunflowers, in agreement with the direct enumeration.

The earlier survival calculation left open whether O(q) fresh points could complete the quadratic example after mean deletion 3q/5. The latest intersection comparison above rules out that completion. The general exponential bound in Erdős problem 20 remains open. The deductions in this record have not been independently reviewed and their historical priority is unestablished.

The earlier record contains the singleton-fibre spectral estimate on numbered page 81, the clique construction on page 78 and the no-deletion width argument on page 79. The finite-field character estimates used above are the classical one-variable quadratic Weil bound and Bombieri’s estimate for additive characters on curves. [Earlier research record](./erdos20_research_record.pdf) · [Quadratic character bound, Theorem 1.2](https://doi.org/10.4230/LIPIcs.CCC.2026.35) · [Bombieri’s bound, Theorem 5](https://doi.org/10.4230/LIPIcs.ICALP.2026.68) · [Sunflower conjecture and problem status](https://mathworld.wolfram.com/SunflowerConjecture.html)

# Reproducing the finite checks

The following JavaScript needs no packages. The first function independently enumerates the four row geometries, deletion masks and trace cosets. The second constructs the quadratic family, computes pair intersections and checks the survival criterion on every original singleton-core triple. Both use polynomial-basis arithmetic in characteristic three.

```javascript
function checkNormals(q){
  const d={3:1,9:2,27:3}[q], mod={3:[0],9:[1,0],27:[1,2,0]}[q];
  const field=Array.from({length:q},(_,x)=>x);
  const digits=field.map(x=>Array.from({length:d},(_,j)=>Math.floor(x/3**j)%3));
  const num=a=>a.slice(0,d).reduce((s,t,j)=>s+((t%3+3)%3)*3**j,0);
  const add=field.map(a=>field.map(b=>num(digits[a].map((u,i)=>u+digits[b][i]))));
  const mul=field.map(a=>field.map(b=>{
    const out=Array(2*d-1).fill(0);
    for(let i=0;i<d;i++)for(let j=0;j<d;j++)out[i+j]+=digits[a][i]*digits[b][j];
    for(let i=out.length-1;i>=d;i--)for(let j=0;j<d;j++)out[i-d+j]-=out[i]*mod[j];
    return num(out);
  }));
  const neg=field.map(x=>add[x].indexOf(0)), cube=field.map(x=>mul[mul[x][x]][x]);
  const inv=field.map(x=>mul[x].indexOf(1)), sq=new Set(field.map(x=>mul[x][x]));
  const eta=field.find(x=>x&&!sq.has(x)), div=(x,y)=>mul[x][inv[y]], sub=(x,y)=>add[x][neg[y]];
  const dot=(a,b)=>add[add[mul[a[0]][b[0]]][mul[a[1]][b[1]]]][mul[a[2]][b[2]]];
  const vec=field.map(t=>[cube[t],t,1]), ls=[[0,0,1]];
  for(const a of field){ls.push([0,1,a]);for(const b of field)ls.push([1,a,b])}
  const forms=[v=>v,([x,y,z])=>[add[x][z],y,z],([x,y,z])=>[x,y,add[x][z]],([x,y,z])=>[x,mul[eta][y],z]];
  const first=ls.map(l=>field.filter(t=>dot(l,vec[t])===0));
  const count=x=>{let k=0;while(x){x&=x-1;k++}return k};
  const profiles=[];
  for(const [i,T] of forms.entries()){
    const second=ls.map(l=>field.filter(t=>dot(l,T(vec[t]))===0));
    const rich=first.map((a,k)=>[a,second[k]]).filter(([a,b])=>a.length+b.length>=4);
    if(i===3&&!first.every((a,k)=>(a.length!==3||second[k].length===1)&&(second[k].length!==3||a.length===1)))throw Error("opposite sign");
    const result=[rich.length];
    if(q===9){
      const masks=rich.map(([a,b])=>a.reduce((s,t)=>s+(1<<t),0)+b.reduce((s,t)=>s+(1<<(t+q)),0));
      for(const budget of [5,7]){
        let best=masks.length;
        for(let lost=0;lost<1<<(2*q);lost++)if(count(lost)===budget)
          best=Math.min(best,masks.reduce((s,m)=>s+(count(m&~lost)>=4),0));
        result.push(best);
      }
    }
    profiles.push(result);
  }
  const trace=field.map(t=>{let a=0,z=t;for(let i=0;i<d;i++){a=add[a][z];z=cube[z]}return a});
  let columns=0;
  for(const alpha of field)for(const beta of field)if(alpha!==beta){
    const pt=[cube[alpha],beta,1], actual=new Set(),expected=new Set(),check=Array(q).fill(0);
    for(let j=0;j<ls.length;j++)if(first[j].length===3&&dot(ls[j],pt)===0){
      actual.add(first[j].join(","));
      if(first[j].every(t=>trace[t]===trace[first[j][0]]))for(const t of first[j])check[t]+=2;
    }
    const counts=new Map();
    for(let w=3;w<q;w++){
      const u=div(sub(alpha,beta),sub(cube[w],w)),t=add[alpha][mul[w][u]];
      const tri=[t,add[t][u],sub(t,u)].sort((a,b)=>a-b).join(",");
      expected.add(tri);counts.set(tri,(counts.get(tri)||0)+1);
      if(trace[u]===0)check[t]--;
    }
    if(actual.size!==(q-3)/6||actual.size!==expected.size||[...actual].some(x=>counts.get(x)!==6)||check.some(x=>x!==0))throw Error("cosets");
    columns++;
  }
  return {q,profiles,externalColumns:columns,traceCosets:3*columns};
}
console.log([9, 27].map(checkNormals));
```

```javascript
function checkQuadratic(q){
  const add=(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3);
  const neg=a=>(3-a%3)%3+3*((3-Math.floor(a/3))%3);
  const mul=(a,b)=>{const x=a%3,y=a/3|0,z=b%3,w=b/3|0;return (x*z+2*y*w)%3+3*((x*w+y*z)%3)};
  const n=q**3, slots=2*q, ground=slots*q, words=Math.ceil(ground/32);
  const square=new Set(Array.from({length:q},(_,x)=>mul(x,x)));
  const eta=Array.from({length:q-1},(_,x)=>x+1).find(x=>!square.has(x));
  const N=n*slots, budget=Math.floor(3*q*n/5), perm=Array.from({length:N},(_,i)=>i);
  let seed=20;
  for(let i=N-1;i>0;i--){seed=(Math.imul(1664525,seed)+1013904223)>>>0;const j=seed%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
  const deleted=new Uint8Array(N);for(const i of perm.slice(0,budget))deleted[i]=1;
  const rows=Array.from({length:n},()=>new Uint32Array(words)),kept=rows.map(()=>new Uint32Array(words));
  const owners=Array.from({length:ground},()=>[]);
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){
    const i=(a*q+b)*q+c,h=add(c,add(mul(a,a),neg(mul(eta,mul(b,b)))));
    for(let t=0;t<q;t++){
      const common=mul(a,mul(t,mul(t,t)));
      const z=[add(common,add(mul(b,t),c)),add(common,add(mul(mul(eta,b),t),h))];
      for(let k=0;k<2;k++){const slot=k*q+t,pt=slot*q+z[k],w=pt>>>5,bit=1<<(pt%32);rows[i][w]|=bit;owners[pt].push(i);if(!deleted[i*slots+slot])kept[i][w]|=bit}
    }
  }
  const singleton=new Uint16Array(n*n),survivingPair=new Uint16Array(n*n),sat=new Uint16Array(N);
  let four=0;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const points=[];
    for(let w=0;w<words;w++){let bits=(rows[i][w]&rows[j][w])>>>0;while(bits){const low=bits&-bits;points.push(32*w+31-Math.clz32(low));bits=(bits^low)>>>0}}
    if(points.length>4)throw Error("cap");
    if(points.length===4){four++;for(const pt of points){const slot=Math.floor(pt/q);sat[i*slots+slot]++;sat[j*slots+slot]++}}
    if(points.length===1){const pt=points[0],w=pt>>>5,bit=1<<(pt&31);singleton[i*n+j]=singleton[j*n+i]=pt+1;
      if((kept[i][w]&kept[j][w]&bit)!==0)survivingPair[i*n+j]=survivingPair[j*n+i]=pt+1}
  }
  const hist=[0,0,0,0];let survivors=0;
  for(let pt=0;pt<ground;pt++){
    const os=owners[pt], slot=Math.floor(pt/q);
    for(let oi=0;oi<os.length;oi++)for(let oj=0;oj<oi;oj++){
      const i=os[oi],j=os[oj];if(singleton[i*n+j]!==pt+1)continue;
      for(let ok=0;ok<oj;ok++){
        const k=os[ok];if(singleton[i*n+k]!==pt+1||singleton[j*n+k]!==pt+1)continue;
        const s=3-deleted[i*slots+slot]-deleted[j*slots+slot]-deleted[k*slots+slot];hist[s]++;
        const a=survivingPair[i*n+j],b=survivingPair[i*n+k],c=survivingPair[j*n+k];
        if((a===b&&a===c)!==(s!==2))throw Error("deletion law");
        if(a===b&&a===c)survivors++;
      }
    }
  }
  const max=sat.reduce((a,b)=>Math.max(a,b),0),upper=(q-1)*(4*q-3)/6;
  if(max>upper||four!==q**4*(q-1)**2/6)throw Error("saturation");
  return {q,rows:n,deleted:budget,fourPairs:four,maximumPerEntry:max,bound:upper,countsByRetentions:hist,originalSingletons:hist.reduce((a,b)=>a+b,0),survivors};
}
console.log([3, 9].map(checkQuadratic));
```
