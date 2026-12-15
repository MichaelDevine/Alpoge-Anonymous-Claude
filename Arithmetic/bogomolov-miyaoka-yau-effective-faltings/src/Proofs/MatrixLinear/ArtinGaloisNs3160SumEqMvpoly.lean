module
public import Proofs.PolynomialRings.MatrixLinearNs172PolynomialRingsMvpoly
public import Proofs.ArtinGalois.ArtinGaloisNs3160Deriv6
public import Proofs.ArtinGalois.ArtinGaloisNs3160DerivEqZero
public import Proofs.PolynomialRings.ArtinGaloisNs3160DerivSumEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs3160
open MvPolynomial PolynomialRingsNs1216 MatrixLinearNs172 Arithmetic2.AmpleCotangent

private theorem sum_eq_of_mvpoly_poly_lem_86 {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (ArtinGaloisNs2720 : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (ArtinGaloisNs2720 u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let core_arithmetic_le_lem_3520 := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (core_arithmetic_le_lem_3520 u : L)
  have hl : LinearIndependent E l := core_arithmetic_le_lem_3520.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then core_arithmetic_le_lem_3520.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have h_step_hyp_40776 : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (core_arithmetic_le_lem_3520.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [h_step_hyp_40776 α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_22 {k L σ ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {ρ : ι → MvPolynomial σ k} {x : σ → L} (h : ∀ i, aeval x (ρ i) = 0) {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range ρ)) : aeval x p = 0 := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact RingHom.mem_ker.1 (hle hp)

private theorem mvpoly_poly_eq_lem_1168 {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (u : n → B) (z : m → A) (P : MvPolynomial (n ⊕ m) R) :
    aeval u (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim u fun s => algebraMap A B (z s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem deriv_sum_eq_of_mvpoly_poly_lem_100 {A L n : Type} [CommRing A] [CommRing L] [Algebra A L] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n A) (i : n) (u v : n → L) :
    ∑ l, aeval u (pderiv l (p * X i)) * v l = aeval u p * v i + u i * ∑ l, aeval u (pderiv l p) * v l := by
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

private theorem matrix_linear_prop_of_mvpoly_poly_lem_184 (S : MatrixLinearNs708) {L K₀ M : Type} [Field L] [Algebra S.E L] [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] [Field M] [Algebra S.E M]
    (i : L →ₐ[S.E] M) (i' : K₀ →ₐ[S.E] M) {o₁ : Fin (S.r + 1)} {W : S.G.CoreArithmeticNs62 K₀} {w : Fin (S.r + 1) → K₀}
    (hW : W.ConvexMeasureNs74 w) (hwo : w o₁ = 1) (G : MvPolynomial (Fin (S.r + 1)) L)
    (hG : ∀ (P : S.G.CoreArithmeticNs62 S.E) (z : Fin (S.r + 1) → S.E), P.ConvexMeasureNs74 z → z o₁ = 1 →
      eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z s)) G = 0) :
    eval₂ (i : L →+* M) (fun s => i' (w s)) G = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨h, l, ArtinGaloisNs2720, hl, matrix_linear_eq_lem_5150⟩ := sum_eq_of_mvpoly_poly_lem_86 (E := S.E) G
  rw [matrix_linear_eq_lem_5150 M (i : L →+* M) (fun a => i.commutes a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hQ : ∀ (P : S.G.CoreArithmeticNs62 S.E) (z : Fin (S.r + 1) → S.E), P.ConvexMeasureNs74 z → z o₁ = 1 → aeval z (ArtinGaloisNs2720 u) = 0 := by
    intro P z hP hz
    have h1 := matrix_linear_eq_lem_5150 L (RingHom.id L) (fun _ => rfl) (fun s => algebraMap S.E L (z s))
    rw [hG P z hP hz] at h1
    have h2 : ∑ u, aeval z (ArtinGaloisNs2720 u) • l u = 0 := by
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Algebra.ofId S.E L) z (ArtinGaloisNs2720 u)
      simp only [Algebra.ofId_apply] at hz
      rw [Algebra.smul_def, hz, RingHom.id_apply, mul_comm]
    exact (Fintype.linearIndependent_iff.1 hl) _ h2 u
  obtain ⟨q, hq, h_step_hyp_14030⟩ := mvpoly_poly_eq_lem_2184 (ArtinGaloisNs2720 u) o₁ _ le_rfl
  have core_arithmetic_eq_lem_15176 : ∀ p ∈ (Set.univ : Set (S.G.CoreArithmeticNs62 S.E)), aeval p.1.rep (X o₁ * q) = 0 := by
    intro p _
    by_cases h0 : p.1.rep o₁ = 0
    · simp [h0]
    · have hz : p.ConvexMeasureNs74 ((p.1.rep o₁)⁻¹ • p.1.rep) := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).smul (inv_ne_zero h0)
      have h_coeff_ne_hyp : ((p.1.rep o₁)⁻¹ • p.1.rep) o₁ = 1 := by simp [h0]
      have h1 := hQ p _ hz h_coeff_ne_hyp
      rw [← h_step_hyp_14030 S.E _ h_coeff_ne_hyp] at h1
      have h2 : p.1.rep = p.1.rep o₁ • ((p.1.rep o₁)⁻¹ • p.1.rep) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [map_mul, h2, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, h1, mul_zero, mul_zero]
  have h_prod_ne_zero_hyp_6 : aeval W.1.rep (X o₁ * q) = 0 :=
    (MatrixLinearNs708.matrix_linear_iff_lem_322 S W W).2 (fun _ _ _ h => h) _ _ ((isHomogeneous_X _ _).mul hq)
      fun p _ => core_arithmetic_eq_lem_15176 p (Set.mem_univ p)
  obtain ⟨a, ha, hwa⟩ := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 W).artin_galois_ne_zero_lem_280 hW
  have hw0 : aeval w (X o₁ * q) = 0 := by
    rw [hwa, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 ((isHomogeneous_X _ _).mul hq), h_prod_ne_zero_hyp_6, mul_zero]
  rw [map_mul, aeval_X, hwo, one_mul, h_step_hyp_14030 K₀ w hwo] at hw0
  rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 i' w, hw0, map_zero, mul_zero]

theorem matrix_linear_prop_of_mvpoly_poly_lem_452 (S : MatrixLinearNs708) (hC : ArtinGaloisNs1264) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.IsMvpolyPolyEqZeroPred o ζ) {ι : Type}
    {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k} (h_step_hyp_50860 : S.IsMvpolyPolyIdealIffPred12 ρ₁) {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅)
    (c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hc : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0)
    {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : Tangent2 ρ₁ x y) (hxb : x b = 1) (hyb : y b = 0) :
    ∑ l, aeval x (c l) * y l = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_step_hyp_63056 : ∀ i, aeval x (S.ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (h_step_hyp_50860 (S.ρ i) e he).1 (fun P => (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P).mvpoly_poly_iff_lem_6 S.homogeneous i) b
    have := matrix_linear_eq_zero_of_mvpoly_poly_lem_22 (fun j => (hxy.2 j).1) hN
    rwa [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul] at this
  have hx : S.ω.IsAbelianHeightsEqZeroPred8 b x := ⟨hb, hxb, h_step_hyp_63056⟩
  obtain ⟨polynomialRingsDef_206, hxP⟩ : ∃ P : S.G.CoreArithmeticNs62 L, P.ConvexMeasureNs74 x :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  have h_mem_hyp_2364 : ζ b ≠ 0 := by
    intro h_mem_hyp_2364
    have h0 := hgen.2.2 L polynomialRingsDef_206 (X b) 1 (isHomogeneous_X _ b) (by simp [h_mem_hyp_2364])
    obtain ⟨u, -, hxu⟩ := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 polynomialRingsDef_206).artin_galois_ne_zero_lem_280 hxP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact one_ne_zero this
  obtain ⟨K₀, _, _, _, _, Z, -, IsConvexMeasureExistsPred82⟩ := MatrixLinearNs708.ArtinGaloisStruct656 hC S hgen
  obtain ⟨o₁, e, he, h_ne_zero_hyp_652⟩ : ∃ o₁ e, S.ω.IsAbelianHeightsEqZeroPred8 o₁ e ∧ (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e :=
    CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous _
  have h_diff_hyp : Z.Specialises S.E (0 : S.G.CoreArithmeticNs62 S.E) := by
    have : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 Z := by rw [IsConvexMeasureExistsPred82]; trivial
    exact this
  have h_mem_hyp_336 : Z.1.rep o₁ ≠ 0 := h_diff_hyp.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z) h_ne_zero_hyp_652 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_step_hyp_24272⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_eq_hyp_1896 : Z.ConvexMeasureNs74 w := h_step_hyp_24272 ▸ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z).smul (inv_ne_zero h_mem_hyp_336)
  have hwo : w o₁ = 1 := by simp [h_step_hyp_24272, h_mem_hyp_336]
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_eq_hyp_1896 h_ne_zero_hyp_652 hwo he.2.1).1 h_diff_hyp
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) polynomialRingsDef_206).ConvexMeasureNs74 fun m => i₁ (x m) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).ConvexMeasureNs74 fun m => i₀ (w m) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_eq_hyp_1896
  generalize h_step_hyp_53260 : S.G.map S.homogeneous (i₁.restrictScalars S.k) polynomialRingsDef_206 = MatrixLinearNs612 at hX
  generalize h_eq_hyp_5796 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = MatrixLinearNs258 at hW
  have h_mem_hyp_1758 : S.abelianHeightsDef_224 (MatrixLinearNs612 - MatrixLinearNs258) = Set.univ := by
    obtain ⟨ex, hex⟩ := ArtinGaloisNs2158.artin_galois_eq_lem_2942 S polynomialRingsDef_206
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises S.E (ex - p) := by
      have : ex - p ∈ S.abelianHeightsDef_224 Z := by rw [IsConvexMeasureExistsPred82]; trivial
      exact this
    have := PolynomialRingsNs1216.PolynomialRingsNs1508.polynomial_rings_prop_of_inj_lem_60 S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [h_step_hyp_53260, h_eq_hyp_5796, sub_sub_cancel] at this
    exact this
  let h_eq_hyp_9634 := AlgebraicClosure K
  let h_step_hyp_32544 : S.E →ₐ[S.k] h_eq_hyp_9634 := IsAlgClosed.lift
  letI : Algebra S.E h_eq_hyp_9634 := h_step_hyp_32544.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E h_eq_hyp_9634 := IsScalarTower.of_algebraMap_eq fun c => (h_step_hyp_32544.commutes c).symm
  have h_step_hyp_52030 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K h_eq_hyp_9634 (ζ m)) q = algebraMap K h_eq_hyp_9634 (aeval ζ q) := fun q =>
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.k K h_eq_hyp_9634) ζ q
  have h_step_hyp_50690 : S.ω.IsAbelianHeightsEqZeroPred8 o fun m => algebraMap K h_eq_hyp_9634 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K h_eq_hyp_9634 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [h_step_hyp_52030, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, h_step_hyp_40950⟩ : ∃ P : S.G.CoreArithmeticNs62 h_eq_hyp_9634, P.ConvexMeasureNs74 fun m => algebraMap K h_eq_hyp_9634 (ζ m) :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_step_hyp_50690.2.2 ⟨o, h_step_hyp_50690.1, by simp [hgen.1.2.1]⟩
  have h_eq_hyp_1882 : (MatrixLinearNs612 - MatrixLinearNs258).Specialises S.E Z₁ := ArtinGaloisNs2158.polynomial_rings_prop_lem_248 S h_mem_hyp_1758 h_eq_hyp_9634 Z₁
  have h_step_hyp_23804 : (MatrixLinearNs612 - MatrixLinearNs258).1.rep o ≠ 0 :=
    h_eq_hyp_1882.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) h_step_hyp_40950 (by simp [hgen.1.2.1])
  obtain ⟨v, h_step_hyp_52626⟩ : ∃ v, v = ((MatrixLinearNs612 - MatrixLinearNs258).1.rep o)⁻¹ • (MatrixLinearNs612 - MatrixLinearNs258).1.rep := ⟨_, rfl⟩
  have h_step_hyp_5208 : (MatrixLinearNs612 - MatrixLinearNs258).ConvexMeasureNs74 v := h_step_hyp_52626 ▸ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _).smul (inv_ne_zero h_step_hyp_23804)
  have hvo : v o = 1 := by simp [h_step_hyp_52626, h_step_hyp_23804]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_5208 h_step_hyp_40950 hvo h_step_hyp_50690.2.1).1 h_eq_hyp_1882 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, h_step_hyp_52030] at h
    exact (map_eq_zero_iff _ (algebraMap K h_eq_hyp_9634).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval v q = 0 := by
    intro q hq
    obtain ⟨q', hq', matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_eq_lem_2184 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (MatrixLinearNs612 - MatrixLinearNs258) q' _ hq' h0
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12 M v hvo, h_step_hyp_52626, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := matrix_linear_eq_of_mvpoly_poly_lem_486 ζ hgen.2.1 v h1 h2
  have hvb : v b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_mem_hyp_2364
  have hvc : ∀ m, v m / v b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have h_mem_hyp_3320 : (0 : S.G.CoreArithmeticNs62 L).ConvexMeasureNs74 fun m => algebraMap S.E L (e m) := by
    have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) h_ne_zero_hyp_652
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L polynomialRingsDef_206 (0 : S.G.CoreArithmeticNs62 L) x _ hxP h_mem_hyp_3320
  have hu : polynomialRingsDef_206.ConvexMeasureNs74 fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L polynomialRingsDef_206 (0 : S.G.CoreArithmeticNs62 L) x _ hxP h_mem_hyp_3320 j l₀ hjl
    have h' : (polynomialRingsDef_206 - 0).ConvexMeasureNs74 _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨u₀, h_ne_zero_hyp_810, h_step_hyp_61118⟩ := hxP.artin_galois_ne_zero_lem_280 hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (y t) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  have h_eq_hyp_9734 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, polynomial_rings_eq_of_mvpoly_poly_lem_440 φ hφ, h_eq_hyp_9734]
  have matrix_eq_zero_lem_168 : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (J m) = ∑ t, φ (C (y t)) *
          aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (pderiv (Sum.inl t) (S.G.law j m)) := by
    intro A _ _ φ hφ m
    simp only [J, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_440 φ hφ, h_eq_hyp_9734]
  let N := Finset.univ.sup fun l => (c l).totalDegree
  choose ch hch using fun l => mvpoly_poly_eq_lem_2184 (c l) b N
    (Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l))
  let Q : MvPolynomial (Fin (S.r + 1)) L := ∑ l, aeval Λ (ch l) * (J l * Λ b - Λ l * J b)
  let h_mvpoly_poly_hyp_100 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_step_hyp_54546 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_step_hyp_42788 : ∀ c : S.k, h_mvpoly_poly_hyp_100 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_mvpoly_poly_hyp_100, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_mvpoly_poly_hyp_50 : ∀ c : S.k, h_step_hyp_54546 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_step_hyp_54546]
  have val_fld_5846 : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_mvpoly_poly_hyp_100 P = 0 → h_step_hyp_54546 P = 0 := fun P hP =>
    matrix_linear_eq_zero_of_mvpoly_poly_lem_102 i₁ i₀ hi w e hwe P hP
  have h_le_hyp_4608 : (Sum.elim (fun t => h_step_hyp_54546 (C (x t))) fun s => h_step_hyp_54546 (X s)) =
      Sum.elim x fun m => algebraMap S.E L (e m) := by
    funext s
    cases s <;> simp [h_step_hyp_54546]
  have h_step_hyp_21372 : ∀ m, h_step_hyp_54546 (Λ m) = u₀ * x m := by
    intro m
    rw [hΛ L h_step_hyp_54546 h_mvpoly_poly_hyp_50, h_le_hyp_4608]
    have := congrFun h_step_hyp_61118 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcb : h_step_hyp_54546 (Λ b) = u₀ := by rw [h_step_hyp_21372, hx.2.1, mul_one]
  have h_step_hyp_37398 : ∀ m, h_mvpoly_poly_hyp_100 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_mvpoly_poly_hyp_100 h_step_hyp_42788]
    have h_step_hyp_50078 : (Sum.elim (fun t => h_mvpoly_poly_hyp_100 (C (x t))) fun s => h_mvpoly_poly_hyp_100 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_mvpoly_poly_hyp_100]
    rw [h_step_hyp_50078]
  have hMb : h_mvpoly_poly_hyp_100 (Λ b) ≠ 0 := fun h0 => h_ne_zero_hyp_810 (hcb ▸ val_fld_5846 _ h0)
  have h_step_hyp_57236 : h_mvpoly_poly_hyp_100 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := val_fld_5846 _ h0
    rw [hΛ L h_step_hyp_54546 h_mvpoly_poly_hyp_50, h_le_hyp_4608] at this
    exact this
  have h_eq_hyp_98 : (MatrixLinearNs612 - MatrixLinearNs258).ConvexMeasureNs74 fun m => h_mvpoly_poly_hyp_100 (Λ m) := by
    have h := S.G.sound M MatrixLinearNs612 MatrixLinearNs258 _ _ hX hW j l₀ (by rw [← h_step_hyp_37398]; exact h_step_hyp_57236)
    have e' : (fun m => h_mvpoly_poly_hyp_100 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_step_hyp_37398
    rw [e']
    exact h
  obtain ⟨u₁, hu₁, h_le_hyp_3910⟩ := h_step_hyp_5208.artin_galois_ne_zero_lem_280 h_eq_hyp_98
  have h_step_hyp_3952 : ∀ m, h_mvpoly_poly_hyp_100 (Λ m) / h_mvpoly_poly_hyp_100 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hvc, congrFun h_le_hyp_3910 m, congrFun h_le_hyp_3910 b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hu₁]
  set U : Fin (S.r + 1) → M := fun m => κ (ζ m / ζ b) with h_step_hyp_7584
  have h_step_hyp_39754 : U b = 1 := by
    show κ (ζ b / ζ b) = 1
    rw [div_self h_mem_hyp_2364, map_one]
  have h_step_hyp_14336 : ∀ m, h_mvpoly_poly_hyp_100 (Λ m) = h_mvpoly_poly_hyp_100 (Λ b) * U m := fun m => by
    rw [show U m = κ (ζ m / ζ b) from rfl, ← h_step_hyp_3952 m, mul_div_cancel₀ _ hMb]
  set IsMatrixLinearExistsPred544 : Fin (S.r + 1) → M := fun m => h_mvpoly_poly_hyp_100 (J m) - U m * h_mvpoly_poly_hyp_100 (J b) with h_step_hyp_1362
  have h_step_hyp_50224 : IsMatrixLinearExistsPred544 b = 0 := by simp [h_step_hyp_1362, h_step_hyp_39754]
  have hξ : IntermediateField.adjoin S.k (Set.range fun m => ζ m / ζ b) = ⊤ := by
    apply top_le_iff.1
    rw [← hgen.2.1]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have e1 : ζ m = (ζ m / ζ b) / (ζ o / ζ b) := by rw [hgen.1.2.1]; field_simp
    rw [e1]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have hY : ∀ f : MvPolynomial (Fin (S.r + 1)) S.k, aeval (fun m => ζ m / ζ b) f = 0 →
      ∑ l, aeval U (pderiv l f) * IsMatrixLinearExistsPred544 l = 0 := by
    intro f hf
    obtain ⟨sum_exists_lem_330, hfh, hfe⟩ := mvpoly_poly_eq_lem_2184 f b f.totalDegree le_rfl
    have h_step_hyp_19946 : ζ = ζ b • fun m => ζ m / ζ b := funext fun m => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ h_mem_hyp_2364]
    have h_step_hyp_61302 : aeval ζ sum_exists_lem_330 = 0 := by
      rw [h_step_hyp_19946, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hfh, hfe K (fun m => ζ m / ζ b) (div_self h_mem_hyp_2364), hf,
        mul_zero]
    have h_step_hyp_18964 : ∀ (F : Type) [Field F] [Algebra S.k F] (P : S.G.CoreArithmeticNs62 F) (z : Fin (S.r + 1) → F), P.ConvexMeasureNs74 z →
        aeval z sum_exists_lem_330 = 0 := by
      intro F _ _ P z hz
      have h0 := hgen.2.2 F P sum_exists_lem_330 _ hfh h_step_hyp_61302
      obtain ⟨a, -, hza⟩ := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P).artin_galois_ne_zero_lem_280 hz
      rw [hza, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hfh, h0, mul_zero]
    have hcc : constantCoeff sum_exists_lem_330 = 0 := by
      have h0 : aeval ((0 : K) • ζ) sum_exists_lem_330 = 0 := by
        rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hfh, h_step_hyp_61302, mul_zero]
      rw [zero_smul, aeval_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap S.k K).injective).1 h0
    have core_arithmetic_eq_zero_lem_46 : ∀ (F : Type) [Field F] [Algebra S.k F], aeval (0 : Fin (S.r + 1) → F) sum_exists_lem_330 = 0 := fun F _ _ => by
      rw [aeval_zero, hcc, map_zero]
    let G : MvPolynomial (Fin (S.r + 1)) L := ∑ m, aeval Λ (pderiv m sum_exists_lem_330) * J m
    have h_step_hyp_30566 : ∀ (P' : S.G.CoreArithmeticNs62 S.E) (z' : Fin (S.r + 1) → S.E), P'.ConvexMeasureNs74 z' → z' o₁ = 1 →
        eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z' s)) G = 0 := by
      intro P' z' hP' _
      let h_mvpoly_poly_hyp_28 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (z' s)
      have h_step_hyp_53272 : ∀ c : S.k, h_mvpoly_poly_hyp_28 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_mvpoly_poly_hyp_28]
      have h_eq_hyp_7844 : (Sum.elim (fun t => h_mvpoly_poly_hyp_28 (C (x t))) fun s => h_mvpoly_poly_hyp_28 (X s)) =
          Sum.elim x fun s => algebraMap S.E L (z' s) := by
        funext s
        cases s <;> simp [h_mvpoly_poly_hyp_28]
      let h_step_hyp_46428 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun m =>
        aeval (Sum.elim X fun s => C (z' s)) (S.G.law j m)
      have h_step_hyp_10432 : ∀ (P : S.G.CoreArithmeticNs62 S.E) (z : Fin (S.r + 1) → S.E), P.ConvexMeasureNs74 z → z b = 1 → aeval z (aeval h_step_hyp_46428 sum_exists_lem_330) = 0 := by
        intro P z hP _
        have hc' := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 ((aeval z).restrictScalars S.k) h_step_hyp_46428 sum_exists_lem_330
        simp only [AlgHom.restrictScalars_apply] at hc'
        rw [← hc']
        have h_step_hyp_17798 : ∀ m, aeval z (h_step_hyp_46428 m) = aeval (Sum.elim z z') (S.G.law j m) := fun m => by
          simp only [h_step_hyp_46428, mvpoly_poly_eq_lem_1168 z z', Algebra.algebraMap_self_apply]
        simp only [h_step_hyp_17798]
        by_cases coeff_ne_zero_of_val_lem : ∃ m, aeval (Sum.elim z z') (S.G.law j m) ≠ 0
        · obtain ⟨m, hm⟩ := coeff_ne_zero_of_val_lem
          exact h_step_hyp_18964 S.E (P - P') _ (S.G.sound S.E P P' z z' hP hP' j m hm)
        · push_neg at coeff_ne_zero_of_val_lem
          rw [show (fun m => aeval (Sum.elim z z') (S.G.law j m)) = 0 from funext coeff_ne_zero_of_val_lem]
          exact core_arithmetic_eq_zero_lem_46 S.E
      have hD := deriv_sum_eq_zero_of_mvpoly_poly_lem_2 S h_step_hyp_50860 hxy hxb hyb _ h_step_hyp_10432
      rw [deriv_sum_eq_of_mvpoly_poly_lem_46 sum_exists_lem_330 h_step_hyp_46428 x y] at hD
      refine Eq.trans ?_ hD
      show h_mvpoly_poly_hyp_28 G = _
      simp only [G, map_sum, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_440 h_mvpoly_poly_hyp_28 h_step_hyp_53272, hΛ L h_mvpoly_poly_hyp_28 h_step_hyp_53272, matrix_eq_zero_lem_168 L h_mvpoly_poly_hyp_28 h_step_hyp_53272, h_eq_hyp_7844]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · simp only [h_step_hyp_46428, mvpoly_poly_eq_lem_1168]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [h_step_hyp_46428, mvpoly_poly_deriv_eq_lem_152, mvpoly_poly_eq_lem_1168]
        rw [mul_comm]
        simp [h_mvpoly_poly_hyp_28]
    have h_finrank_le_hyp_18 : h_mvpoly_poly_hyp_100 G = 0 := matrix_linear_prop_of_mvpoly_poly_lem_184 S i₁ i₀ h_eq_hyp_1896 hwo G h_step_hyp_30566
    simp only [G, map_sum, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_440 h_mvpoly_poly_hyp_100 h_step_hyp_42788] at h_finrank_le_hyp_18
    have hpd : ∀ m, aeval (fun i => h_mvpoly_poly_hyp_100 (Λ i)) (pderiv m sum_exists_lem_330) =
        h_mvpoly_poly_hyp_100 (Λ b) ^ (f.totalDegree - 1) * aeval U (pderiv m sum_exists_lem_330) := fun m => by
      rw [show (fun i => h_mvpoly_poly_hyp_100 (Λ i)) = h_mvpoly_poly_hyp_100 (Λ b) • U from funext fun i => by rw [h_step_hyp_14336]; rfl,
        MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hfh.pderiv (i := m))]
    simp only [hpd, mul_assoc] at h_finrank_le_hyp_18
    rw [← Finset.mul_sum] at h_finrank_le_hyp_18
    have hG' : ∑ m, aeval U (pderiv m sum_exists_lem_330) * h_mvpoly_poly_hyp_100 (J m) = 0 :=
      (mul_eq_zero.1 h_finrank_le_hyp_18).resolve_left (pow_ne_zero _ hMb)
    have hfU : aeval U f = 0 := by
      rw [h_step_hyp_7584, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 κ (fun m => ζ m / ζ b) f, hf, map_zero]
    have h_step_hyp_57612 : ∑ m, U m * aeval U (pderiv m sum_exists_lem_330) = 0 := by
      have := congrArg (aeval U) hfh.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul] at this
      rw [this, hfe M U h_step_hyp_39754, hfU, smul_zero]
    rw [deriv_sum_eq_of_mvpoly_poly_lem_20 f sum_exists_lem_330 b (fun A _ _ z hz => (hfe A z hz).symm) U IsMatrixLinearExistsPred544 h_step_hyp_39754 h_step_hyp_50224]
    simp only [h_step_hyp_1362, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    have matrix_linear_eq_lem_9940 : ∑ m, aeval U (pderiv m sum_exists_lem_330) * (U m * h_mvpoly_poly_hyp_100 (J b)) = h_mvpoly_poly_hyp_100 (J b) * ∑ m, U m * aeval U (pderiv m sum_exists_lem_330) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [matrix_linear_eq_lem_9940, h_step_hyp_57612, mul_zero, sub_zero]
  have h_le_hyp_2852 : h_mvpoly_poly_hyp_100 Q = 0 := by
    have h_step_hyp_41428 := sum_eq_zero_of_mvpoly_poly_lem_32 hξ κ c hc IsMatrixLinearExistsPred544 hY
    simp only [Q, map_sum, map_mul, map_sub, polynomial_rings_eq_of_mvpoly_poly_lem_440 h_mvpoly_poly_hyp_100 h_step_hyp_42788]
    have e1 : ∀ l, aeval (fun m => h_mvpoly_poly_hyp_100 (Λ m)) (ch l) = h_mvpoly_poly_hyp_100 (Λ b) ^ N * aeval U (c l) := fun l => by
      rw [show (fun m => h_mvpoly_poly_hyp_100 (Λ m)) = h_mvpoly_poly_hyp_100 (Λ b) • U from funext fun m => by rw [h_step_hyp_14336]; rfl,
        MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hch l).1, (hch l).2 M U h_step_hyp_39754]
    simp only [e1]
    rw [show (∑ l, h_mvpoly_poly_hyp_100 (Λ b) ^ N * aeval U (c l) * (h_mvpoly_poly_hyp_100 (J l) * h_mvpoly_poly_hyp_100 (Λ b) - h_mvpoly_poly_hyp_100 (Λ l) * h_mvpoly_poly_hyp_100 (J b))) =
        h_mvpoly_poly_hyp_100 (Λ b) ^ (N + 1) * ∑ l, aeval U (c l) * IsMatrixLinearExistsPred544 l by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_hyp_14336 l]
      simp only [h_step_hyp_1362]
      ring, h_step_hyp_41428, mul_zero]
  have artin_galois_exists_of_submodule_matrix_lem : ∀ m, h_step_hyp_54546 (J m) - x m * h_step_hyp_54546 (J b) = u₀ * y m := by
    intro m
    let A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
      aeval (Sum.elim X fun s => C (e s)) (S.G.law j l)
    have core_arithmetic_eq_lem_15176 : ∀ (P : S.G.CoreArithmeticNs62 S.E) (z : Fin (S.r + 1) → S.E), P.ConvexMeasureNs74 z → z b = 1 →
        aeval z (A m * X b - A b * X m) = 0 := by
      intro P z hP _
      have h_step_hyp_17798 : ∀ l, aeval z (A l) = aeval (Sum.elim z e) (S.G.law j l) := fun l => by
        simp only [A, mvpoly_poly_eq_lem_1168 z e, Algebra.algebraMap_self_apply]
      simp only [map_sub, map_mul, aeval_X, h_step_hyp_17798]
      by_cases coeff_ne_zero_of_val_lem : ∃ l, aeval (Sum.elim z e) (S.G.law j l) ≠ 0
      · obtain ⟨l, hl⟩ := coeff_ne_zero_of_val_lem
        have h := S.G.sound S.E P (0 : S.G.CoreArithmeticNs62 S.E) z e hP h_ne_zero_hyp_652 j l hl
        have h' : (P - 0).ConvexMeasureNs74 _ := h
        rw [sub_zero] at h'
        obtain ⟨a, -, hza⟩ := hP.artin_galois_ne_zero_lem_280 h'
        have h_norm_sum_le_hyp_2 := congrFun hza m
        have hzb := congrFun hza b
        simp only [Pi.smul_apply, smul_eq_mul] at h_norm_sum_le_hyp_2 hzb
        rw [h_norm_sum_le_hyp_2, hzb]
        ring
      · push_neg at coeff_ne_zero_of_val_lem
        rw [coeff_ne_zero_of_val_lem m, coeff_ne_zero_of_val_lem b]
        ring
    have hD := deriv_sum_eq_zero_of_mvpoly_poly_lem_2 S h_step_hyp_50860 hxy hxb hyb _ core_arithmetic_eq_lem_15176
    have hDA : ∀ l, ∑ t, aeval x (pderiv t (A l)) * y t = h_step_hyp_54546 (J l) := by
      intro l
      rw [matrix_eq_zero_lem_168 L h_step_hyp_54546 h_mvpoly_poly_hyp_50, h_le_hyp_4608]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [A, mvpoly_poly_deriv_eq_lem_152, mvpoly_poly_eq_lem_1168]
      rw [mul_comm]
      simp [h_step_hyp_54546]
    have hAx : ∀ l, aeval x (A l) = u₀ * x l := fun l => by
      have hl := congrFun h_step_hyp_61118 l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      simp only [A, mvpoly_poly_eq_lem_1168]
      exact hl
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, deriv_sum_eq_of_mvpoly_poly_lem_100, hDA, hAx, hxb, hyb] at hD
    linear_combination hD
  have h_eq_hyp_9128 := val_fld_5846 Q h_le_hyp_2852
  simp only [Q, map_sum, map_mul, map_sub, polynomial_rings_eq_of_mvpoly_poly_lem_440 h_step_hyp_54546 h_mvpoly_poly_hyp_50, h_step_hyp_21372] at h_eq_hyp_9128
  have e2 : ∀ l, aeval (fun t => u₀ * x t) (ch l) = u₀ ^ N * aeval x (c l) := fun l => by
    rw [show (fun t => u₀ * x t) = u₀ • x from rfl, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hch l).1,
      (hch l).2 L x hxb]
  simp only [e2, hxb, mul_one] at h_eq_hyp_9128
  rw [show (∑ l, u₀ ^ N * aeval x (c l) * (h_step_hyp_54546 (J l) * u₀ - u₀ * x l * h_step_hyp_54546 (J b))) =
      u₀ ^ (N + 2) * ∑ l, aeval x (c l) * y l by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := artin_galois_exists_of_submodule_matrix_lem l
    linear_combination (u₀ ^ (N + 1) * aeval x (c l)) * this] at h_eq_hyp_9128
  exact (mul_eq_zero.1 h_eq_hyp_9128).resolve_left (pow_ne_zero _ h_ne_zero_hyp_810)

end Corollaries.LogCotangent.ArtinGaloisNs3160
