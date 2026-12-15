module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyIdeal
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs406
open MvPolynomial Arithmetic2.AmpleCotangent TensorProduct

variable (S : MatrixLinearNs708) {m : ℕ} {ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem mvpoly_poly_ne_zero_lem_236 {r : ℕ} {L : Type} [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) :
    ∃ o, x o ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

private theorem polynomial_rings_prop_lem_810 {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {L : Type}
    [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) : Interior Λ x := by
  obtain ⟨o, ho⟩ := mvpoly_poly_ne_zero_lem_236 hx
  exact ⟨o, hΛ o, ho⟩

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 {τ κ : Type} [Finite τ] {σ : κ → MvPolynomial τ S.k}
    {q : MvPolynomial τ S.k} (hq : ∀ y : τ → S.E, (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {L : Type} [Field L] [Algebra S.k L] {x : τ → L} (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Nontrivial (L ⊗[S.k] S.E) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S.k L S.E
    (algebraMap S.k L).injective (algebraMap S.k S.E).injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (L ⊗[S.k] S.E)
  letI : Field (L ⊗[S.k] S.E ⧸ M) := Ideal.Quotient.field M
  let φ : L →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeLeft
  let ψ : S.E →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeRight
  letI : Algebra S.E (L ⊗[S.k] S.E ⧸ M) := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E (L ⊗[S.k] S.E ⧸ M) :=
    IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  have hφ : ∀ p : MvPolynomial τ S.k, aeval (fun t => φ (x t)) p = φ (aeval x p) := fun p => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let I : Ideal (MvPolynomial τ S.E) := Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : map (algebraMap S.k S.E) q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_map_algebraMap]
    exact hq y fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have det_exists_lem_30 : I ≤ RingHom.ker (aeval (fun t => φ (x t)) : MvPolynomial τ S.E →ₐ[S.E] L ⊗[S.k] S.E ⧸ M) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap, hφ, hx i, map_zero]
  have h := det_exists_lem_30 hN
  rw [RingHom.mem_ker, map_pow, aeval_map_algebraMap, hφ] at h
  exact (map_eq_zero_iff φ φ.toRingHom.injective).1 (pow_eq_zero_iff'.mp h).1

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_266 (hΛ : ∀ b, S.ω.Λ b = ∅) {f : MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ}
    (hf : f.IsHomogeneous e) (h : ∀ P : S.G.CoreArithmeticNs62 S.E, aeval P.1.rep f = 0) {y : Fin (S.r + 1) → S.E}
    (hy0 : y ≠ 0) (hy : ∀ i, aeval y (S.ρ i) = 0) : aeval y f = 0 := by
  obtain ⟨P, hP⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hy (polynomial_rings_prop_lem_810 hΛ hy0)
  obtain ⟨u, hu, hrep⟩ := hP.artin_galois_ne_zero_lem_280 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  have := h P
  rw [hrep, polynomial_rings_eq_of_mvpoly_poly_lem_662 hf, mul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ hu)

theorem polynomial_rings_iff_lem_34 (hΛ : ∀ b, S.ω.Λ b = ∅) (h_le_hyp_12318 : Homogeneous2 ρ₁) (h_step_hyp_50860 : S.IsMvpolyPolyIdealIffPred12 ρ₁) {L : Type} [Field L]
    [Algebra S.k L] {x : Fin (S.r + 1) → L} (hx : x ≠ 0) :
    (∀ i, aeval x (S.ρ i) = 0) ↔ ∀ i, aeval x (ρ₁ i) = 0 := by
  obtain ⟨o, ho⟩ := mvpoly_poly_ne_zero_lem_236 hx
  constructor
  · intro hρ i
    obtain ⟨e, he⟩ := h_le_hyp_12318 i
    have h_mem_hyp_2430 : ∀ P : S.G.CoreArithmeticNs62 S.E, aeval P.1.rep (ρ₁ i) = 0 :=
      (h_step_hyp_50860 (ρ₁ i) e he).2 fun j => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨i, rfl⟩⟩
    have h := polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 S (σ := S.ρ) (q := X o * ρ₁ i) (fun y hy => by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [map_mul, polynomial_rings_eq_zero_of_mvpoly_poly_lem_266 S hΛ he h_mem_hyp_2430 hy0 hy, mul_zero]) hρ
    rw [map_mul, aeval_X, mul_eq_zero] at h
    exact h.resolve_left ho
  · intro h_le_hyp_10960 i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (h_step_hyp_50860 (S.ρ i) e he).1 (fun P => P.2.1 i) o
    have det_exists_lem_30 : Ideal.span (Set.range ρ₁) ≤
        RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.k →ₐ[S.k] L) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      exact h_le_hyp_10960 j
    have h := RingHom.mem_ker.1 (det_exists_lem_30 hN)
    rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ ho)

private def mvpolyPolyDerivDef_20 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) : L :=
  ∑ l, y l * aeval x (pderiv l p)

private theorem sum_mem_of_mvpoly_poly_lem_98 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (S.r + 1)) S.k) :
    mvpolyPolyDerivDef_20 S x y (∑ j ∈ s, f j) = ∑ j ∈ s, mvpolyPolyDerivDef_20 S x y (f j) := by
  simp only [mvpolyPolyDerivDef_20, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1304 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p q : MvPolynomial (Fin (S.r + 1)) S.k) :
    mvpolyPolyDerivDef_20 S x y (p * q) = mvpolyPolyDerivDef_20 S x y p * aeval x q + aeval x p * mvpolyPolyDerivDef_20 S x y q := by
  simp only [mvpolyPolyDerivDef_20, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

theorem polynomial_rings_prop_lem_1914 (h_step_hyp_50860 : S.IsMvpolyPolyIdealIffPred12 ρ₁) {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L}
    (h : Tangent2 ρ₁ x y) : Tangent2 S.ρ x y := by
  obtain ⟨hx0, hx⟩ := h
  obtain ⟨o, ho⟩ := mvpoly_poly_ne_zero_lem_236 hx0
  refine ⟨hx0, fun i => ?_⟩
  obtain ⟨e, he⟩ := S.homogeneous i
  obtain ⟨N, hN⟩ := (h_step_hyp_50860 (S.ρ i) e he).1 (fun P => P.2.1 i) o
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hN
  have h0 : aeval x (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hx j).1, mul_zero]
  rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h0
  have h_lt_hyp_894 := h0.resolve_left (pow_ne_zero _ ho)
  refine ⟨h_lt_hyp_894, ?_⟩
  have h1 : mvpolyPolyDerivDef_20 S x y (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, sum_mem_of_mvpoly_poly_lem_98]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : mvpolyPolyDerivDef_20 S x y (ρ₁ j) = 0 := (hx j).2
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1304, (hx j).1, hd, mul_zero, mul_zero, add_zero]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1304, h_lt_hyp_894, mul_zero, zero_add, map_pow, aeval_X, mul_eq_zero] at h1
  exact h1.resolve_left (pow_ne_zero _ ho)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_192 {κ : Type} (σ : κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hF : ∀ u v : Fin (S.r + 1) → S.E, u ≠ 0 → v ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → (∀ i, aeval v (S.ρ i) = 0) →
      (∀ t, aeval (Sum.elim u v) (σ t) = 0) → aeval (Sum.elim u v) F = 0)
    {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (hy : ∀ i, aeval y (S.ρ i) = 0) (hσ : ∀ t, aeval (Sum.elim x y) (σ t) = 0) :
    aeval (Sum.elim x y) F = 0 := by
  obtain ⟨a, ha⟩ := mvpoly_poly_ne_zero_lem_236 hx0
  obtain ⟨b, hb⟩ := mvpoly_poly_ne_zero_lem_236 hy0
  let T : (S.ι ⊕ S.ι) ⊕ κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    Sum.elim (Sum.elim (fun i => rename Sum.inl (S.ρ i)) fun i => rename Sum.inr (S.ρ i)) σ
  have h := polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 S (σ := T) (q := X (Sum.inl a) * X (Sum.inr b) * F) (x := Sum.elim x y)
    (fun z hz => by
      obtain ⟨u, v, rfl⟩ : ∃ u v, z = Sum.elim u v :=
        ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
      have hu : ∀ i, aeval u (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inl i))
      have core_arithmetic_eq_lem_15176 : ∀ i, aeval v (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inr i))
      have hs : ∀ t, aeval (Sum.elim u v) (σ t) = 0 := fun t => by simpa [T] using hz (Sum.inr t)
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases abs_sum_le_lem_246 : v = 0
      · simp [abs_sum_le_lem_246]
      rw [map_mul, hF u v hu0 abs_sum_le_lem_246 hu core_arithmetic_eq_lem_15176 hs, mul_zero])
    (by
      rintro ((i | i) | t)
      · simpa [T, aeval_rename] using hx i
      · simpa [T, aeval_rename] using hy i
      · simpa [T] using hσ t)
  rw [map_mul, map_mul, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero ha hb)

private theorem polynomial_rings_eq_lem_4320 {r : ℕ} {L : Type} [Field L] {v w : Fin (r + 1) → L} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ a b, v a * w b = v b * w a) : Projectivization.mk L v core_arithmetic_eq_lem_15176 = Projectivization.mk L w hw := by
  obtain ⟨l, hl⟩ := mvpoly_poly_ne_zero_lem_236 hw
  refine (Projectivization.mk_eq_mk_iff' L v w core_arithmetic_eq_lem_15176 hw).2 ⟨v l / w l, funext fun c => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, h l c, mul_div_assoc, div_self hl, mul_one]

private def polynomialRingsDef_796 (hΛ : ∀ b, S.ω.Λ b = ∅) (h_le_hyp_12318 : Homogeneous2 ρ₁) (h_step_hyp_50860 : S.IsMvpolyPolyIdealIffPred12 ρ₁) (ω₁ : PolynomialRingsNs1216 ρ₁)
    (h_step_hyp_27026 : ∀ b, ω₁.Λ b = ∅) (L : Type) [Field L] [Algebra S.k L] : S.ω.CoreArithmeticNs62 L ≃ ω₁.CoreArithmeticNs62 L where
  toFun P := ⟨P.1, (polynomial_rings_iff_lem_34 S hΛ h_le_hyp_12318 h_step_hyp_50860 P.1.rep_nonzero).1 P.2.1, polynomial_rings_prop_lem_810 h_step_hyp_27026 P.1.rep_nonzero⟩
  invFun P := ⟨P.1, (polynomial_rings_iff_lem_34 S hΛ h_le_hyp_12318 h_step_hyp_50860 P.1.rep_nonzero).2 P.2.1, polynomial_rings_prop_lem_810 hΛ P.1.rep_nonzero⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_454 (hΛ : ∀ b, S.ω.Λ b = ∅) (h_le_hyp_12318 : Homogeneous2 ρ₁) (h_step_hyp_50860 : S.IsMvpolyPolyIdealIffPred12 ρ₁) {n : ℕ}
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (h_step_hyp_28838 : ∀ (P Q : S.G.CoreArithmeticNs62 S.E) x y, P.ConvexMeasureNs74 x → Q.ConvexMeasureNs74 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (law j l))
    (ω₁ : PolynomialRingsNs1216 ρ₁) (h_step_hyp_27026 : ∀ b, ω₁.Λ b = ∅) (κ : Fin ω₁.g → Fin S.ω.g → S.k)
    (hκ : ∀ (L : Type) [Field L] [Algebra S.k L] (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), ω₁.IsAbelianHeightsEqZeroPred8 o x →
      ∀ a (D : Derivation S.k L L), ω₁.value_2 a o x D = ∑ a', algebraMap S.k L (κ a a') * S.ω.value_2 a' o x D) :
    ∃ (G₁ : ω₁.PolynomialRingsNs1508) (e : S.G.CoreArithmeticNs62 S.E ≃+ G₁.CoreArithmeticNs62 S.E),
      (∀ p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k → Prop, (∀ j l, p (law j l)) → ∀ j l, p (G₁.law j l)) ∧
      ∀ P x, (e P).ConvexMeasureNs74 x ↔ P.ConvexMeasureNs74 x := by
  let combinatorics_graph_eq_lem_5482 := polynomialRingsDef_796 S hΛ h_le_hyp_12318 h_step_hyp_50860 ω₁ h_step_hyp_27026
  have witt_subspace_eq_zero_lem_174 : ∀ {L : Type} [Field L] [Algebra S.k L] {x : Fin (S.r + 1) → L}, x ≠ 0 →
      (∀ i, aeval x (ρ₁ i) = 0) → ∀ i, aeval x (S.ρ i) = 0 := fun hx h => (polynomial_rings_iff_lem_34 S hΛ h_le_hyp_12318 h_step_hyp_50860 hx).2 h
  have h_step_hyp_18460 : ∀ {u : Fin (S.r + 1) → S.E}, u ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → ∃ P : S.G.CoreArithmeticNs62 S.E, P.ConvexMeasureNs74 u :=
    fun hu0 hu => PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous hu (polynomial_rings_prop_lem_810 hΛ hu0)
  have h_step_hyp_22058 : ∀ {L : Type} [Field L] [Algebra S.k L] (P Q : S.G.CoreArithmeticNs62 L) (x y : Fin (S.r + 1) → L), P.ConvexMeasureNs74 x →
      Q.ConvexMeasureNs74 y → ∀ j j' a b, aeval (Sum.elim x y) (law j a * S.G.law j' b - law j b * S.G.law j' a) = 0 := by
    intro L _ _ P Q x y hx hy j j' a b
    refine polynomial_rings_prop_of_mvpoly_poly_lem_192 S (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) ?_
      hx.matrix_linear_ne_zero_lem_18 hy.matrix_linear_ne_zero_lem_18 (hx.mvpoly_poly_iff_lem_6 S.homogeneous) (hy.mvpoly_poly_iff_lem_6 S.homogeneous) (fun t => t.elim)
    intro u v hu0 abs_sum_le_lem_246 hu core_arithmetic_eq_lem_15176 _
    obtain ⟨P', hP'⟩ := h_step_hyp_18460 hu0 hu
    obtain ⟨Q', hQ'⟩ := h_step_hyp_18460 abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
    simp only [map_sub, map_mul]
    by_cases hV : ∀ l, aeval (Sum.elim u v) (law j l) = 0
    · rw [hV a, hV b]; ring
    by_cases hW : ∀ l, aeval (Sum.elim u v) (S.G.law j' l) = 0
    · rw [hW a, hW b]; ring
    push Not at hV hW
    obtain ⟨l, hl⟩ := hV
    obtain ⟨l', hl'⟩ := hW
    have h1 := (h_step_hyp_28838 P' Q' u v hP' hQ').2 j l hl
    have h2 := S.G.sound S.E P' Q' u v hP' hQ' j' l' hl'
    obtain ⟨c, -, hc⟩ := h1.artin_galois_ne_zero_lem_280 h2
    have hca := congrFun hc a
    have hcb := congrFun hc b
    simp only [Pi.smul_apply, smul_eq_mul] at hca hcb
    rw [hca, hcb]
    ring
  let grp : ∀ (L : Type) [Field L] [Algebra S.k L], AddCommGroup (ω₁.CoreArithmeticNs62 L) := fun L _ _ =>
    @Equiv.addCommGroup _ _ (combinatorics_graph_eq_lem_5482 L).symm (S.G.group L)
  refine ⟨{ group := grp, n := n, law := law, complete := ?_, sound := ?_, invariant := ?_ },
    { toEquiv := combinatorics_graph_eq_lem_5482 S.E, map_add' := fun _ _ => rfl }, fun p hp j l => hp j l, fun _ _ => Iff.rfl⟩
  · intro L _ _ P Q x y hx hy
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have h := polynomial_rings_prop_of_mvpoly_poly_lem_192 S (fun matrix_det_prod_ne_zero_lem : Fin n × Fin (S.r + 1) => law matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2) (F := 1)
      (fun u v hu0 abs_sum_le_lem_246 hu core_arithmetic_eq_lem_15176 hs => by
        obtain ⟨P', hP'⟩ := h_step_hyp_18460 hu0 hu
        obtain ⟨Q', hQ'⟩ := h_step_hyp_18460 abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
        obtain ⟨j, l, hjl⟩ := (h_step_hyp_28838 P' Q' u v hP' hQ').1
        exact absurd (hs (j, l)) hjl)
      hx.matrix_linear_ne_zero_lem_18 hy.matrix_linear_ne_zero_lem_18 (witt_subspace_eq_zero_lem_174 hx.matrix_linear_ne_zero_lem_18 (hx.mvpoly_poly_iff_lem_6 h_le_hyp_12318)) (witt_subspace_eq_zero_lem_174 hy.matrix_linear_ne_zero_lem_18 (hy.mvpoly_poly_iff_lem_6 h_le_hyp_12318))
      fun matrix_det_prod_ne_zero_lem => coeff_ne_zero_of_val_lem matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2
    simp at h
  · intro L _ _ P Q x y hx hy j l hjl
    have hx' : ((combinatorics_graph_eq_lem_5482 L).symm P).ConvexMeasureNs74 x := hx
    have hy' : ((combinatorics_graph_eq_lem_5482 L).symm Q).ConvexMeasureNs74 y := hy
    obtain ⟨j', l', h_le_hyp_9484⟩ := S.G.complete L ((combinatorics_graph_eq_lem_5482 L).symm P) ((combinatorics_graph_eq_lem_5482 L).symm Q) x y hx' hy'
    have hW := S.G.sound L ((combinatorics_graph_eq_lem_5482 L).symm P) ((combinatorics_graph_eq_lem_5482 L).symm Q) x y hx' hy' j' l' h_le_hyp_9484
    have abs_sum_le_lem_246 : (fun l => aeval (Sum.elim x y) (law j l)) ≠ 0 := fun h0 => hjl (congrFun h0 l)
    refine ⟨abs_sum_le_lem_246, (polynomial_rings_eq_lem_4320 abs_sum_le_lem_246 hW.matrix_linear_ne_zero_lem_18 fun a b => ?_).trans hW.2⟩
    have := h_step_hyp_22058 _ _ x y hx' hy' j j' a b
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  · intro L _ _ P Q x y z o o' h_step_hyp_44458 hx hy hz h_step_hyp_14278 h_le_hyp_8346 h_step_hyp_49348 a D
    have core_arithmetic_prop_lem_2620 : ∀ {o} {w : Fin (S.r + 1) → L}, ω₁.IsAbelianHeightsEqZeroPred8 o w → S.ω.IsAbelianHeightsEqZeroPred8 o w := fun {o w} h =>
      ⟨hΛ o, h.2.1, witt_subspace_eq_zero_lem_174 (fun h0 => zero_ne_one ((congrFun h0 o).symm.trans h.2.1)) h.2.2⟩
    have hx' : ((combinatorics_graph_eq_lem_5482 L).symm P).ConvexMeasureNs74 x := hx
    have hy' : ((combinatorics_graph_eq_lem_5482 L).symm Q).ConvexMeasureNs74 y := hy
    have hz' : ((S.G.group L).sub ((combinatorics_graph_eq_lem_5482 L).symm P) ((combinatorics_graph_eq_lem_5482 L).symm Q)).ConvexMeasureNs74 z := hz
    rw [hκ L h_step_hyp_44458 z h_step_hyp_49348, hκ L o x h_step_hyp_14278, hκ L o' y h_le_hyp_8346, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← mul_sub, S.G.invariant L _ _ x y z o o' h_step_hyp_44458 hx' hy' hz' (core_arithmetic_prop_lem_2620 h_step_hyp_14278) (core_arithmetic_prop_lem_2620 h_le_hyp_8346) (core_arithmetic_prop_lem_2620 h_step_hyp_49348) a' D]

end Corollaries.LogCotangent.PolynomialRingsNs406
