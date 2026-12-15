import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.AbelianHeights.AbelianHeightsNs458AbelianHeightsNe
set_option autoImplicit false

attribute [local irreducible] PolynomialRingsNs1172.absDef_436

namespace MatrixLinearNs2554.AbelianHeightsNs458
end MatrixLinearNs2554.AbelianHeightsNs458
namespace CoreArithmeticNs1970.AbelianHeightsNs458
open MatrixLinearNs2554 MatrixLinearNs2554.AbelianHeightsNs458
variable [MatrixLinearNs16]
open MvPolynomial Height Matrix
open PolynomialRingsNs (ArtinGaloisStruct462)
noncomputable section

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 : CoreArithmeticNs1970.M.SumStruct4 := by
  intro α ι V _ _ _ v φ u U hU core_arithmetic_eq_lem_15176 hu hφ
  classical
  have h_le_hyp_6554 : (0 : ℝ) ≤ U := by linarith
  let b := Module.Basis.ofVectorSpace PolynomialRingsStruct12 ArtinGaloisStruct462
  let polynomialRingsDef_892 : Module.Basis.ofVectorSpaceIndex PolynomialRingsStruct12 ArtinGaloisStruct462 → ι → PolynomialRingsStruct12 := fun j l => b.repr (u l) j
  let s := Finset.univ.biUnion fun l => (b.repr (u l)).support
  have hsub : ∀ l, (b.repr (u l)).support ⊆ s := fun l j hj => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hj⟩
  have h_exists_hyp_268 : u = ∑ j ∈ s, b j • (fun l => ((polynomialRingsDef_892 j l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) := by
    funext l
    rw [Finset.sum_apply]
    refine (b.linearCombination_repr (u l)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (hsub l) (fun i a => a • b i) (fun j _ => zero_smul PolynomialRingsStruct12 (b j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (finrank_lt_lem_64 _ _).trans (mul_comm _ _)
  obtain ⟨j, hj⟩ : ∃ j, φ (fun l => ((polynomialRingsDef_892 j l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    rw [h_exists_hyp_268, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h j, smul_zero]
  have hwe : ∀ a, ∑ l, polynomialRingsDef_892 j l * v a l = 0 := fun a => by
    have := congrArg (fun x => b.repr x j) (hu a)
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [show u l * ((v a l : PolynomialRingsStruct12) : ArtinGaloisStruct462) = v a l • u l by rw [finrank_lt_lem_64, mul_comm],
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [polynomialRingsDef_892]
    ring
  have hws : ∀ l, u l = 0 → polynomialRingsDef_892 j l = 0 := fun l hl => by
    simp only [polynomialRingsDef_892, hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hsplit : ∀ f : ι → PolynomialRingsStruct12, (∀ l, u l = 0 → f l = 0) → ∑ l : {l // u l ≠ 0}, f l.1 = ∑ l, f l :=
    fun f hf => by
      have h0 : ∑ l : {x // ¬ u x ≠ 0}, f l.1 = 0 := Finset.sum_eq_zero fun l _ => hf l.1 (not_not.1 l.2)
      have := Fintype.sum_subtype_add_sum_subtype (fun l => u l ≠ 0) f
      rw [h0, add_zero] at this
      exact this
  let N : Submodule PolynomialRingsStruct12 (ι → ArtinGaloisStruct462) := (LinearMap.ker φ).restrictScalars PolynomialRingsStruct12
  let E : ({l // u l ≠ 0} → PolynomialRingsStruct12) →ₗ[PolynomialRingsStruct12] (ι → ArtinGaloisStruct462) :=
    { toFun := fun x l => if h : u l ≠ 0 then ((x ⟨l, h⟩ : PolynomialRingsStruct12) : ArtinGaloisStruct462) else 0
      map_add' := fun x y => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h]
      map_smul' := fun c x => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h, finrank_lt_lem_64] }
  let φ' := N.mkQ ∘ₗ E
  have hφ' : ∀ x, φ' x ≠ 0 ↔ φ (E x) ≠ 0 := fun x => by
    simp only [φ', N, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, ne_eq,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, LinearMap.mem_ker]
  let R : α → {l // u l ≠ 0} → PolynomialRingsStruct12 := fun a l => v a l.1
  have hR : ∀ a, ArtinGaloisNs2890.logHeightFinrankDef_2 (R a) ≤ (Fintype.card ι : ℝ) * U := fun a => by
    refine (div_le_div_of_nonneg_right (log_height_sum_le_lem_24 _) convex_measure_eq_zero_lem_18.le).trans ?_
    rw [Finset.sum_div]
    calc ∑ l, logHeight₁ (R a l) / Module.finrank ℚ PolynomialRingsStruct12 ≤ ∑ _l : {l // u l ≠ 0}, U :=
          Finset.sum_le_sum fun l _ => by rw [← log_height_finrank_eq_lem_62]; exact core_arithmetic_eq_lem_15176 a l.1
      _ = Fintype.card {l // u l ≠ 0} * U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * U := mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) h_le_hyp_6554
  have hE : E (fun l => polynomialRingsDef_892 j l.1) = fun l => ((polynomialRingsDef_892 j l : PolynomialRingsStruct12) : ArtinGaloisStruct462) := by
    funext l
    change (if h : u l ≠ 0 then ((polynomialRingsDef_892 j l : PolynomialRingsStruct12) : ArtinGaloisStruct462) else 0) = _
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), hws l h, ZeroMemClass.coe_zero]
    · rw [dif_pos h]
  obtain ⟨y, hy0, hy1, hy2⟩ := ArtinGaloisNs2890.small R (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_6554) hR φ'
    ⟨fun l => polynomialRingsDef_892 j l.1, by rw [hφ', hE]; exact hj, fun a => by
      simp only [dotProduct, R]
      have hs := hsplit (fun l => v a l * polynomialRingsDef_892 j l) (fun l hl => by simp [hws l hl])
      try simp only at hs
      rw [hs, ← hwe a]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _⟩
  have h_ne_zero_hyp_1830 : y ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h_ne_zero_hyp_1830
  replace hm : y m ≠ 0 := by simpa using hm
  have hcs : (Fintype.card {l // u l ≠ 0} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le _
  have hT : ((2 * Fintype.card ι * Fintype.card ι : ℕ) : ℝ) ≤ (PolynomialRingsNs1172.T 10 (Fintype.card ι) : ℕ) := by
    exact_mod_cast abelian_heights_le_lem_38 _
  push_cast at hT
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ArtinGaloisNs2890.logHeightFinrankDef_2 y ≤ (PolynomialRingsNs1172.T 10 (Fintype.card ι) : ℕ) * U := by
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h_le_hyp_9928 : (0 : ℝ) ≤ Fintype.card {l // u l ≠ 0} := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcs (mul_nonneg core_arithmetic_le_lem_1142 h_le_hyp_6554)
    have e2 : (Fintype.card {l // u l ≠ 0} : ℝ) ^ 2 ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    have matrix_linear_eq_lem_9940 : (Fintype.card ι : ℝ) * Fintype.card ι ≤ Fintype.card ι * Fintype.card ι * U :=
      le_mul_of_one_le_right (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142) hU
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right hT h_le_hyp_6554
    nlinarith
  refine ⟨fun l => if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0, ?_, fun a => ?_, ?_, fun l hl => ?_⟩
  · intro l
    dsimp only
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), log_height_finrank_eq_lem_62, logHeight₁_zero, zero_div]
      exact mul_nonneg (Nat.cast_nonneg _) h_le_hyp_6554
    · rw [dif_pos h]
      exact (log_height_le_lem_26 y _ _).trans supp_coeff_le_of_mvpoly_poly_lem_80
  · have hs := hsplit (fun l => (if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0) * v a l)
      (fun l hl => by simp [hl])
    try simp only at hs
    dsimp only
    rw [← hs]
    have h1 := hy1 a
    simp only [dotProduct, R] at h1
    calc ∑ l : {l // u l ≠ 0}, (if h : u l.1 ≠ 0 then y ⟨l.1, h⟩ / y m else 0) * v a l.1
          = ∑ l : {l // u l ≠ 0}, (v a l.1 * y l) / y m :=
            Finset.sum_congr rfl fun l _ => by rw [dif_pos l.2, Subtype.coe_eta]; ring
      _ = (∑ l : {l // u l ≠ 0}, v a l.1 * y l) / y m := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [h1, zero_div]
  · have h_exp_le_hyp_114 : (fun l => (((if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0 : PolynomialRingsStruct12)) : ArtinGaloisStruct462)) =
        ((y m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ • E y := by
      funext l
      rcases eq_or_ne (u l) 0 with h | h
      · change _ = ((y m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : PolynomialRingsStruct12) : ArtinGaloisStruct462) else 0)
        rw [dif_neg (not_not.2 h), dif_neg (not_not.2 h), ZeroMemClass.coe_zero, mul_zero]
      · change _ = ((y m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : PolynomialRingsStruct12) : ArtinGaloisStruct462) else 0)
        rw [dif_pos h, dif_pos h, abelian_heights_ne_zero_lem_374, div_eq_inv_mul]
    rw [h_exp_le_hyp_114, map_smul]
    exact smul_ne_zero (inv_ne_zero (abelian_heights_ne_zero_lem_392 hm)) ((hφ' y).1 hy0)
  · simp [hl]

end
end CoreArithmeticNs1970.AbelianHeightsNs458

