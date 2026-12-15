import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem matrix_linear_eq_lem_4046 : IsMatrixLinearEqPred80 := by
  intro T h_finrank_le_hyp_28 h_step_hyp_30772 h_eq_hyp_7338 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have MatrixLinearStruct158 := h_step_hyp_30772 L Ω F t hB X b S M hM 2
  have ArtinGaloisNs1654 := h_eq_hyp_7338 L Ω F t hB X b S M hM
  have hl : ∀ β : P, ∃ ξ : F →ₗ[Ω] Ω, ∀ a ∈ M.CoreArithmeticNs16 β.1, (IsMatrixLinearExistsPred226 M β.1 a ↔ b.1 (ξ a) ≤ 1) := by
    intro β
    obtain ⟨l, -, hl⟩ := ArtinGaloisNs1654 β.1 (hP β.2)
    obtain ⟨c, hc⟩ := hm.group (S.matrix_linear_eq_lem_3368 β.1).1 (M.par β.1)
    obtain ⟨c', h_poly_hyp_90, -, hc'⟩ := (hM.par β.1).2.2 (hP β.2)
    have coreArithmeticDef_1500 : M.par β.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact h_poly_hyp_90 ((algebraMap Ω F).injective (hc'.symm.trans (map_zero _).symm))
    have hbc : b.1 c ≠ 0 := by
      rw [← hc]
      exact (Valuation.ne_zero_iff _).mpr coreArithmeticDef_1500
    refine ⟨c⁻¹ • l, fun a ha => ?_⟩
    rw [(hl a ha).2, hc, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hbc), mul_one]
  choose ξ hξ using hl
  set η : P → F →ₗ[Ω] Ω := fun β => (ξ β).comp (LinearMap.mulRight Ω (M.gen X β.1 ^ 2)) with hη
  set ν : F → ℝ≥0 := IsAbsExistsPred188 X 2 b.1 ⊔ fun v => Finset.univ.sup fun a => b.1 (η a v) with hν
  have core_arithmetic_mem_lem_832 : AbelianHeightsNs22 b.1 (IsAbsExistsPred188 X 2 b.1) (X.R 2 0) := by exact_mod_cast MatrixLinearStruct158.2.1
  have h_step_hyp_31524 : AbelianHeightsNs22 b.1 ν (X.R 2 0) := h_finrank_le_hyp_28 Ω F P b.1 (IsAbsExistsPred188 X 2 b.1) (X.R 2 0) η core_arithmetic_mem_lem_832
  have key : ∀ q ∈ X.R 2 0, (q ∈ IsAbsExistsPred282 X b.1 M P ↔ ν q ≤ 1) := by
    intro q hq
    rw [matrix_linear_iff_lem_74, hν, Pi.sup_apply, sup_le_iff, Finset.sup_le_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hb : q ∈ core_arithmetic_mem_lem_4 X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨h1, fun a _ => ?_⟩
      exact (hξ a _ ((MatrixLinearStruct158.1 q).mp hb a.1)).mp (h2 a.1 a.2)
    · rintro ⟨h1, h2⟩
      have hb : q ∈ core_arithmetic_mem_lem_4 X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨hb, fun β hβ => ?_⟩
      exact (hξ ⟨β, hβ⟩ _ ((MatrixLinearStruct158.1 q).mp hb β)).mpr (h2 ⟨β, hβ⟩ (Finset.mem_univ _))
  obtain ⟨r, e, h_mem_hyp_2074, h_step_hyp_2712⟩ := h_step_hyp_31524
  have heR : ∀ i, e i ∈ X.R 2 0 := fun i => h_mem_hyp_2074 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_hyp_44916 : ∀ i, e i ∈ IsAbsExistsPred282 X b.1 M P := fun i => (key _ (heR i)).mpr (h_step_hyp_2712.apply i).le
  have hAint : ∀ q ∈ IsAbsExistsPred282 X b.1 M P, ∃ a : Fin r → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ q = ∑ i, a i • e i := by
    intro q h_mem_hyp_18
    have h_step_hyp_16228 : q ∈ X.R 2 0 := h_mem_hyp_18.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (h_mem_hyp_2074 ▸ h_step_hyp_16228)
    refine ⟨a, fun i => ?_, rfl⟩
    have h1 := (key _ h_step_hyp_16228).mp h_mem_hyp_18
    rw [h_step_hyp_2712 a] at h1
    exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans h1
  have hG : MatrixLinearNs1310 b.1 (expDef_2 b.1 (IsAbsExistsPred282 X b.1 M P)) e :=
    T.gauge Ω F b.1 _ r e h_step_hyp_2712.nat_deg_eq_of_lin_indep_deriv_lem h_step_hyp_44916 hAint
  refine ⟨⟨r, e, h_mem_hyp_2074, hG⟩, fun q hq => ?_⟩
  have heq : expDef_2 b.1 (IsAbsExistsPred282 X b.1 M P) q = ν q := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (h_mem_hyp_2074 ▸ hq)
    rw [hG a, h_step_hyp_2712 a]
  rw [heq]
  exact (key q hq).symm

end Arithmetic2.Parshin.Loc
