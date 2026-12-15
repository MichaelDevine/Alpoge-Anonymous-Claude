import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

namespace MatrixLinearNs1440

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem matrix_linear_eq_lem_5902 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (P : Place k F) {p u : F} (hp : P.nat_deg_exists_lem p = 1)
    (hp0 : p ≠ 0) (h : P.suppSumProdDef 0 (u - p⁻¹)) : P.nat_deg_exists_lem u = -1 := by
  have hinv : P.nat_deg_exists_lem p⁻¹ = -1 := by rw [P.artin_galois_eq_lem_9850 hM hp0, hp]
  have matrix_linear_eq_zero_lem_1390 : p⁻¹ ≠ 0 := inv_ne_zero hp0
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact matrix_linear_eq_zero_lem_1390 (neg_eq_zero.mp h)
    · rw [P.artin_galois_eq_lem_102 hM, hinv] at h
      omega
  have h1 : P.suppSumProdDef (-1) u := by
    have := hA k F P (-1) _ _ (P.sum_mem_lem_1812 (by norm_num) h) (Or.inr hinv.ge : P.suppSumProdDef (-1) p⁻¹)
    rwa [sub_add_cancel] at this
  have h2 : ¬ P.suppSumProdDef 0 u := by
    intro hu0
    have := P.matrix_linear_eq_lem_4472 hM hA hu0 h
    rw [sub_sub_cancel] at this
    rcases this with h | h
    · exact matrix_linear_eq_zero_lem_1390 h
    · omega
  rcases h1 with h1 | h1
  · exact absurd h1 hu
  · have : ¬ 0 ≤ P.nat_deg_exists_lem u := fun h' => h2 (Or.inr h')
    omega

end MatrixLinearNs1440

theorem matrix_linear_eq_lem_10050 : IsMatrixLinearEqPred752 := by
  intro hL hC hA hS hK hD hM Ω F _ _ _ _ X
  obtain ⟨lift, -, -, -⟩ := hA Ω F X
  obtain ⟨θ, hθ⟩ := hK Ω F X
  refine ⟨lift, θ, hθ, fun d => ?_, fun hV y => ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := (lift d 0).exists
    constructor
    · intro h0
      by_cases hP : Nonempty (Place Ω F)
      · obtain ⟨y⟩ := hP
        obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 0 ha fun q hq => by
          rw [zero_mul]
          exact (hθ d a ha ⟨q, hq⟩).trans (by rw [h0]; rfl)
        refine ⟨a', ha', fun P => ?_⟩
        by_cases h_step_hyp_38010 : P = y
        · subst h_step_hyp_38010
          simpa using hy
        · exact hreg P h_step_hyp_38010
      · exact ⟨a, ha, fun P => (hP ⟨P⟩).elim⟩
    · rintro ⟨a', ha', hreg⟩
      refine LinearMap.ext fun q => ?_
      rw [← hθ d a' ha' q, hS Ω F X d a' ∅ (fun P => P.polynomial_rings_exists_lem_18) 0 ha' ⟨by simp, fun P _ => hreg P⟩ q q.2]
      simp
  · have hz := y.matrix_linear_exists_lem_1188 hL.val_fld_3306
    obtain ⟨matrix_linear_le_lem_250, supp_deg_mem_lem, -⟩ := hC Ω F X y y.polynomial_rings_exists_lem_18 hz
    let φ : X.R 2 0 →ₗ[Ω] Ω :=
      { toFun := fun q => coeff_eq_lem_6 X 2 y.polynomial_rings_exists_lem_18 y 0 q
        map_add' := fun q q' => by
          simp only [coeff_eq_lem_6, Submodule.coe_add, add_div]
          exact matrix_linear_le_lem_250 0 _ _
        map_smul' := fun c q => by
          simp only [coeff_eq_lem_6, Submodule.coe_smul, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
          exact supp_deg_mem_lem 0 c _ }
    have : FiniteDimensional Ω (X.R 2 0) := hL.val_fld_3990 Ω F _
    have matrix_linear_eq_lem_10524 : (LinearMap.range θ).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v core_arithmetic_eq_lem_15176 => Subtype.ext ?_
      rw [Submodule.mem_dualCoannihilator] at core_arithmetic_eq_lem_15176
      exact hV v.1 v.2 fun d a ha => (hθ d a ha v).trans (core_arithmetic_eq_lem_15176 (θ d) ⟨d, rfl⟩)
    have htop : LinearMap.range θ = ⊤ := by
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range θ)
      rwa [matrix_linear_eq_lem_10524, Submodule.dualAnnihilator_bot, eq_comm] at this
    obtain ⟨d, hd⟩ : φ ∈ LinearMap.range θ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 1 ha fun q hq => by
      rw [one_mul]
      exact (hθ d a ha ⟨q, hq⟩).trans (by rw [hd]; rfl)
    refine ⟨d, a', ha', MatrixLinearNs1440.matrix_linear_eq_lem_5902 hL.val_eq_lem_308 hL.artinGaloisDef_482 y hz (y.matrix_linear_ne_zero_lem_230 hL.val_fld_3306) ?_,
      hreg⟩
    simpa using hy
  · intro j σ hj d d' hd q q' hq'
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', matrix_linear_exists_of_surj_lem⟩ := hM Ω F X ⟨j, σ, hj⟩ d d' a hd ha
    rw [← hθ d' a' ha' q', ← hθ d a ha q, hq']
    exact matrix_linear_exists_of_surj_lem q.1 q.2 (hq' ▸ q'.2)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
