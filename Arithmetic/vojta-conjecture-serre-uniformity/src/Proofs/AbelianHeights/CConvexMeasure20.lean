module
public import Proofs.AbelianHeights.AbelianHeightsNs304FieldMatrixLinearNs2774
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEq
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart2
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
public import Proofs.PolynomialRings.CoreArithmeticNs144PolynomialRingsEq

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.C

theorem convex_measure_prop_lem_20 {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ f : AlgebraicClosure K →+* ℂ, f.comp (algebraMap K _) = ι := by
  let := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    RingHom.ext (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes⟩

theorem ext : Ext := fun K _ _ ι => ⟨polynomial_rings_eq_lem_702 ι, fun z h => by
  obtain ⟨f, rfl⟩ := convex_measure_prop_lem_20 ι
  obtain ⟨y, rfl⟩ := ZetaLSeriesNs34.CoreArithmeticNs144.polynomial_rings_mem_lem_226 f z {z} (Set.finite_singleton z)
    fun σ s => h σ fun x => s _
  obtain ⟨x, rfl⟩ := core_arithmetic_mem_lem_1140 (x := y) fun g => by
    obtain ⟨σ, s⟩ := ZetaLSeriesNs34.CoreArithmeticNs144.polynomial_rings_eq_lem_4264 f g
    exact f.injective ((s y).symm.trans (h σ fun x => by simp [s]))
  exact ⟨x, rfl⟩⟩

theorem abelian_heights_iff_lem_68 {L : PeriodPair} {z w : ℂ} (h : z - w ∈ L.lattice) : L.weierstrassP z = L.weierstrassP w := by
  simpa using L.weierstrassP_add_coe w ⟨_, h⟩

theorem abelian_heights_iff_lem_116 (σ : ℂ →+* ℂ) {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : IsAbelianHeightsEqPred336 W L)
    (hM : IsAbelianHeightsEqPred336 (W.map σ) M) {t u : ℂ}
    (h : matrixMatrixDef_236 (W.map σ) M u = schemesCurvesDef_512 σ (matrixMatrixDef_236 W L t)) :
    (t ∈ L.lattice ↔ u ∈ M.lattice) ∧ (t ∉ L.lattice → M.weierstrassP u = σ (L.weierstrassP t)) := by
  have hF := deriv_eq_lem_500
  have k : t ∈ L.lattice ↔ u ∈ M.lattice := by
    rw [← abelian_heights_iff_lem_158 hF hL, ← abelian_heights_iff_lem_158 hF hM, h]
    exact (map_eq_zero_iff (IsAbelianHeightsExistsPred162 σ rfl) (inj_eq_lem_336 σ rfl)).symm
  refine ⟨k, fun ht => ?_⟩
  obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_882 hF hL ht
  obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_882 hF hM (k.not.1 ht)
  rw [e₁, e₂] at h
  simp only [schemesCurvesDef_512] at h
  injection h with hx
  simp only [abelianHeightsDef_220, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem polynomial_rings_ne_zero_of_matrix_abs_lem (σ : ℂ →+* ℂ) {L₁ L₂ M₁ M₂ : PeriodPair} (a₂ : M₁.g₂ = σ L₁.g₂) (a₃ : M₁.g₃ = σ L₁.g₃)
    (b₂ : M₂.g₂ = σ L₂.g₂) (b₃ : M₂.g₃ = σ L₂.g₃) {β : ℂ} (h_ne_zero_hyp_1158 : β ≠ 0)
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) : (∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice) ∧
    ∀ z ∉ L₁.lattice, ∀ u ∉ M₁.lattice, M₁.weierstrassP u = σ (L₁.weierstrassP z) →
      (β * z ∈ L₂.lattice ↔ σ β * u ∈ M₂.lattice) ∧
      (β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * u) = σ (L₂.weierstrassP (β * z))) := by
  have hF := deriv_eq_lem_500
  let W : WeierstrassCurve ℂ := ⟨0, 0, 0, -L₁.g₂ / 4, -L₁.g₃ / 4⟩
  have hL : IsAbelianHeightsEqPred336 W L₁ := by
    constructor <;> simp [W, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  have hM : IsAbelianHeightsEqPred336 (W.map σ) M₁ :=
    ⟨by rw [a₂, hL.1, W.map_c₄, map_div₀, map_ofNat], by rw [a₃, hL.2, W.map_c₆, map_div₀, map_ofNat]⟩
  obtain ⟨L', hL', c₂, c₃, -⟩ := deriv_iff_lem_18 L₂ h_ne_zero_hyp_1158
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 (L := L₁) (L' := L') fun ω hω => (hL' ω).2 (hβ ω hω)
  obtain ⟨M', s', hs', e, he⟩ := abelian_heights_eq_lem_2564 hF σ hL hM hs
  have h_step_hyp_7516 := (map_ne_zero σ).2 h_ne_zero_hyp_1158
  obtain ⟨M₃, h_eq_hyp_1848, d₂, d₃, -⟩ := deriv_iff_lem_18 M₂ h_step_hyp_7516
  have hM' : ∀ z, z ∈ M'.lattice ↔ σ β * z ∈ M₂.lattice := fun z => by
    rw [← h_eq_hyp_1848, abelian_heights_eq_lem_48 (L := M') (L' := M₃)]
    · rw [d₂, b₂, ← map_pow, ← map_mul, ← c₂, sum_mem_lem_284 hs', sum_mem_lem_284 hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂]
    · rw [d₃, b₃, ← map_pow, ← map_mul, ← c₃, sum_mem_lem_354 hs', sum_mem_lem_354 hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂, a₃]
  have m : ∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice := fun ω h => (hM' ω).1 (hs'.1 h)
  refine ⟨m, fun z hz u hu h => ?_⟩
  obtain ⟨z', hz'⟩ := surj_prop_lem_78 hF hM (schemesCurvesDef_512 σ (matrixMatrixDef_236 W L₁ z))
  have P0 := abelian_heights_iff_lem_116 σ hL hM hz'
  have ArtinGaloisNs1088 := fun t : s => abelian_heights_iff_lem_116 σ hL hM (t := z - t) (u := z' - e t) (by
    refine (map_sub (abelianHeightsDef_606 hF hM) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (map_sub (abelianHeightsDef_606 hF hL) _ _)).symm
    refine Eq.trans ?_ (map_sub (abelianHeightsDef_570 σ) _ _).symm
    exact congrArg₂ _ hz' (he t).2)
  have ker : β * z ∈ L₂.lattice ↔ σ β * z' ∈ M₂.lattice := by
    rw [← hL', ← hM']
    constructor
    · intro k
      obtain ⟨t, ht, k⟩ := (hs.2.2.2 z k).resolve_left hz
      simpa using add_mem (hs'.1 ((ArtinGaloisNs1088 ⟨t, ht⟩).1.1 k)) (hs'.2.1 _ (e ⟨t, ht⟩).2).1
    · intro k
      obtain ⟨t', ht, k⟩ := (hs'.2.2.2 z' k).resolve_left (P0.1.not.1 hz)
      obtain ⟨t, r⟩ := e.surjective ⟨t', ht⟩
      simpa using add_mem (hs.1 ((ArtinGaloisNs1088 t).1.2 (by rwa [r]))) (hs.2.1 _ t.2).1
  have val : β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * z') = σ (L₂.weierstrassP (β * z)) := fun k => by
    have Q := fun t : s => (ArtinGaloisNs1088 t).2 fun h => k ((hL' z).1 (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1))
    rw [(deriv_sum_mem_lem_2 h_step_hyp_7516 hM' hs' z').1, (deriv_sum_mem_lem_2 h_ne_zero_hyp_1158 hL' hs z).1,
      ← Finset.sum_coe_sort s', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, P0.2 hz, Q, fun t => (he t).1]
  rcases (hF M₁).2 u hu z' (P0.1.not.1 hz) (h.trans (P0.2 hz).symm) with k | k <;> have k := m _ k
  · rw [mul_sub] at k
    exact ⟨ker.trans ⟨fun a => by simpa using add_mem k a, fun a => by simpa using sub_mem a k⟩,
      fun a => (abelian_heights_iff_lem_68 k).trans (val a)⟩
  · rw [mul_add] at k
    exact ⟨ker.trans ⟨fun a => by simpa using sub_mem k a, fun a => by simpa using sub_mem k a⟩,
      fun a => (abelian_heights_iff_lem_68 (w := -(σ β * z')) (by simpa using k)).trans ((M₂.weierstrassP_neg _).trans (val a))⟩

def IsConvexMeasureExistsPred2 (τ : ℍ) (w : Fin 2 → ℤ) : ℂ := w 0 - w 1 * τ
def AbelianHeightsNs14 (β : ℂ) (X : MatrixLinearNs2774) (τ τ' : ℍ) : Prop := ∀ w, β * IsConvexMeasureExistsPred2 τ w = IsConvexMeasureExistsPred2 τ' (X *ᵥ w)

variable {τ τ' : ℍ} {X : MatrixLinearNs2774} {β : ℂ}

theorem mvpoly_poly_weighted_homog_iff_lem {z : ℂ} : z ∈ (abelianHeightsDef_192 τ).lattice ↔ ∃ w, IsConvexMeasureExistsPred2 τ w = z :=
  PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨![m, -n], by simpa [IsConvexMeasureExistsPred2, abelianHeightsDef_192] using e⟩,
    fun ⟨w, e⟩ => ⟨w 0, -w 1, by simpa [IsConvexMeasureExistsPred2, abelianHeightsDef_192, sub_eq_add_neg] using e⟩⟩

theorem abelian_heights_eq_lem_3002 {w w' : Fin 2 → ℤ} (h : IsConvexMeasureExistsPred2 τ w = IsConvexMeasureExistsPred2 τ w') : w = w' := by
  have a : w 1 = w' 1 := by simpa [IsConvexMeasureExistsPred2, τ.im_ne_zero] using congrArg Complex.im h
  have b : w 0 = w' 0 := by simpa [IsConvexMeasureExistsPred2, a] using h
  exact funext (Fin.forall_fin_two.2 ⟨b, a⟩)

theorem AbelianHeightsNs14.convex_measure_mem_lem_12 (h : AbelianHeightsNs14 β X τ τ') : ∀ ω ∈ (abelianHeightsDef_192 τ).lattice, β * ω ∈ (abelianHeightsDef_192 τ').lattice := fun ω k => by
  obtain ⟨w, rfl⟩ := mvpoly_poly_weighted_homog_iff_lem.1 k
  exact mvpoly_poly_weighted_homog_iff_lem.2 ⟨_, (h w).symm⟩

theorem abelian_heights_exists_lem_56 (h : CoreArithmeticNs3616 X τ τ') : ∃ β ≠ 0, AbelianHeightsNs14 β X τ τ' := by
  refine ⟨IsConvexMeasureExistsPred2 τ' ![X 0 0, X 1 0], fun z => ?_, fun w => ?_⟩
  · have := abelian_heights_eq_lem_3002 (w' := 0) (z.trans (by simp [IsConvexMeasureExistsPred2]))
    have a : X 0 0 = 0 := congrFun this 0
    have b : X 1 0 = 0 := congrFun this 1
    simpa [det_fin_two, a, b] using h.1
  · simp [IsConvexMeasureExistsPred2, mulVec, dotProduct]
    linear_combination (-w 1 : ℂ) * h.2

theorem abelian_heights_exists_lem_38 (h_ne_zero_hyp_1158 : β ≠ 0) (h : ∀ ω ∈ (abelianHeightsDef_192 τ).lattice, β * ω ∈ (abelianHeightsDef_192 τ').lattice) :
    ∃ X, CoreArithmeticNs3616 X τ τ' ∧ AbelianHeightsNs14 β X τ τ' := by
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ := mvpoly_poly_weighted_homog_iff_lem.1 (h _ (mvpoly_poly_weighted_homog_iff_lem.2 ⟨![1, 0], rfl⟩))
  obtain ⟨b, artin_galois_le_lem_2990⟩ := mvpoly_poly_weighted_homog_iff_lem.1 (h _ (mvpoly_poly_weighted_homog_iff_lem.2 ⟨![0, 1], rfl⟩))
  simp [IsConvexMeasureExistsPred2] at matrix_linear_eq_lem_13958 artin_galois_le_lem_2990
  refine ⟨!![a 0, b 0; a 1, b 1], ⟨?_, ?_⟩, fun w => ?_⟩
  · have a1 := congrArg Complex.re matrix_linear_eq_lem_13958
    have a2 := congrArg Complex.im matrix_linear_eq_lem_13958
    have mvpoly_poly_eq_lem_1986 := congrArg Complex.re artin_galois_le_lem_2990
    have polynomial_rings_eq_lem_4406 := congrArg Complex.im artin_galois_le_lem_2990
    simp at a1 a2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    have k : ((a 0 : ℝ) * b 1 - b 0 * a 1) * τ'.im = Complex.normSq β * τ.im := by
      rw [Complex.normSq_apply]
      linear_combination (b 1 * τ'.im) * a1 - β.re * polynomial_rings_eq_lem_4406 - (a 1 * τ'.im) * mvpoly_poly_eq_lem_1986 + (β.re * τ.re - β.im * τ.im) * -a2
    have := (mul_pos_iff_of_pos_right τ'.im_pos).1 (k ▸ mul_pos (Complex.normSq_pos.2 h_ne_zero_hyp_1158) τ.im_pos)
    simpa [det_fin_two] using (by exact_mod_cast this : (0 : ℤ) < a 0 * b 1 - b 0 * a 1)
  · simp
    linear_combination (τ : ℂ) * matrix_linear_eq_lem_13958 + artin_galois_le_lem_2990
  · simp [IsConvexMeasureExistsPred2, mulVec, dotProduct]
    linear_combination (-w 0 : ℂ) * matrix_linear_eq_lem_13958 - w 1 * artin_galois_le_lem_2990

variable {N : ℕ} [NeZero N]

theorem core_arithmetic_mem_lem_34 {w : Fin 2 → ℤ} : IsConvexMeasureExistsPred2 τ w / N ∈ (abelianHeightsDef_192 τ).lattice ↔ ∀ i, (w i : ZMod N) = 0 := by
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  simp only [mvpoly_poly_weighted_homog_iff_lem, eq_div_iff this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨v, e⟩ i => ⟨v i, ?_⟩, fun h => ?_⟩
  · rw [← abelian_heights_eq_lem_3002 (τ := τ) (w := (N : ℤ) • v) (w' := w) (by rw [← e]; simp [IsConvexMeasureExistsPred2]; ring)]; simp
  · choose v core_arithmetic_eq_lem_15176 using h
    exact ⟨v, by simp [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_15176]; ring⟩

omit [NeZero N] in
theorem mvpoly_poly_eq_lem_1444 (a : Fin 2 → ZMod N) : polynomialRingsDef_88 N a τ = IsConvexMeasureExistsPred2 τ (fun i => (a i).val) / N := by
  simp only [polynomialRingsDef_88, IsConvexMeasureExistsPred2, Int.cast_natCast]

theorem submodule_mem_lem_158 {a : Fin 2 → ZMod N} : polynomialRingsDef_88 N a τ ∈ (abelianHeightsDef_192 τ).lattice ↔ a = 0 := by
  simp [mvpoly_poly_eq_lem_1444, core_arithmetic_mem_lem_34, funext_iff]

theorem AbelianHeightsNs14.submoduleDef_184 (h : AbelianHeightsNs14 β X τ τ') (a : Fin 2 → ZMod N) :
    (β * polynomialRingsDef_88 N a τ ∈ (abelianHeightsDef_192 τ').lattice ↔ zmodZmodDef N X *ᵥ a = 0) ∧
      (abelianHeightsDef_192 τ').weierstrassP (β * polynomialRingsDef_88 N a τ) = zmodZmodDef_50 N (zmodZmodDef N X *ᵥ a) τ' := by
  have k : β * polynomialRingsDef_88 N a τ - polynomialRingsDef_88 N (zmodZmodDef N X *ᵥ a) τ' ∈ (abelianHeightsDef_192 τ').lattice := by
    have s : ∀ v w, IsConvexMeasureExistsPred2 τ' v - IsConvexMeasureExistsPred2 τ' w = IsConvexMeasureExistsPred2 τ' (v - w) := fun v w => by simp [IsConvexMeasureExistsPred2]; ring
    rw [mvpoly_poly_eq_lem_1444, mvpoly_poly_eq_lem_1444, ← mul_div_assoc, h, ← sub_div, s, core_arithmetic_mem_lem_34]
    simp [mulVec, dotProduct]
  exact ⟨Iff.trans ⟨fun a => by simpa using sub_mem a k, fun a => by simpa using add_mem k a⟩ submodule_mem_lem_158, abelian_heights_iff_lem_68 k⟩

end AbelianHeightsNs304.C
