import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_9561 : auxDef_792 := by
  intro T h_step_8232 h_step_27164 h_step_41999 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have aux_sym_4553 := h_step_27164 L Ω F t hB X b S M hM 2
  have aux_sym_5746 := h_step_41999 L Ω F t hB X b S M hM
  have hl : ∀ β : P, ∃ ξ : F →ₗ[Ω] Ω, ∀ a ∈ M.AuxStruct4 β.1, (auxDef_5431 M β.1 a ↔ b.1 (ξ a) ≤ 1) := by
    intro β
    obtain ⟨l, -, hl⟩ := aux_sym_5746 β.1 (hP β.2)
    obtain ⟨c, hc⟩ := hm.group (S.aux_sym_2786 β.1).1 (M.par β.1)
    obtain ⟨c', h_step_51377, -, hc'⟩ := (hM.par β.1).2.2 (hP β.2)
    have aux_sym_5649 : M.par β.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact h_step_51377 ((algebraMap Ω F).injective (hc'.symm.trans (map_zero _).symm))
    have hbc : b.1 c ≠ 0 := by
      rw [← hc]
      exact (Valuation.ne_zero_iff _).mpr aux_sym_5649
    refine ⟨c⁻¹ • l, fun a ha => ?_⟩
    rw [(hl a ha).2, hc, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hbc), mul_one]
  choose ξ hξ using hl
  set η : P → F →ₗ[Ω] Ω := fun β => (ξ β).comp (LinearMap.mulRight Ω (M.gen X β.1 ^ 2)) with hη
  set ν : F → ℝ≥0 := aux_sym_5384 X 2 b.1 ⊔ fun v => Finset.univ.sup fun a => b.1 (η a v) with hν
  have aux_sym_7077 : AuxNs420 b.1 (aux_sym_5384 X 2 b.1) (X.R 2 0) := by exact_mod_cast aux_sym_4553.2.1
  have h_step_27805 : AuxNs420 b.1 ν (X.R 2 0) := h_step_8232 Ω F P b.1 (aux_sym_5384 X 2 b.1) (X.R 2 0) η aux_sym_7077
  have key : ∀ q ∈ X.R 2 0, (q ∈ auxDef_10379 X b.1 M P ↔ ν q ≤ 1) := by
    intro q hq
    rw [iff_of_finset_lem_3, hν, Pi.sup_apply, sup_le_iff, Finset.sup_le_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hb : q ∈ aux_decl_65 X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨h1, fun a _ => ?_⟩
      exact (hξ a _ ((aux_sym_4553.1 q).mp hb a.1)).mp (h2 a.1 a.2)
    · rintro ⟨h1, h2⟩
      have hb : q ∈ aux_decl_65 X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨hb, fun β hβ => ?_⟩
      exact (hξ ⟨β, hβ⟩ _ ((aux_sym_4553.1 q).mp hb β)).mpr (h2 ⟨β, hβ⟩ (Finset.mem_univ _))
  obtain ⟨r, e, h_step_26873, h_step_2341⟩ := h_step_27805
  have heR : ∀ i, e i ∈ X.R 2 0 := fun i => h_step_26873 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_39651 : ∀ i, e i ∈ auxDef_10379 X b.1 M P := fun i => (key _ (heR i)).mpr (h_step_2341.apply i).le
  have hAint : ∀ q ∈ auxDef_10379 X b.1 M P, ∃ a : Fin r → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ q = ∑ i, a i • e i := by
    intro q h_step_290
    have h_step_14299 : q ∈ X.R 2 0 := h_step_290.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (h_step_26873 ▸ h_step_14299)
    refine ⟨a, fun i => ?_, rfl⟩
    have h1 := (key _ h_step_14299).mp h_step_290
    rw [h_step_2341 a] at h1
    exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans h1
  have hG : AuxNs3290 b.1 (aux_sym_156 b.1 (auxDef_10379 X b.1 M P)) e :=
    T.gauge Ω F b.1 _ r e h_step_2341.lin_indep_lem h_step_39651 hAint
  refine ⟨⟨r, e, h_step_26873, hG⟩, fun q hq => ?_⟩
  have heq : aux_sym_156 b.1 (auxDef_10379 X b.1 M P) q = ν q := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (h_step_26873 ▸ hq)
    rw [hG a, h_step_2341 a]
  rw [heq]
  exact (key q hq).symm

end aux_sym_5167.AuxNs6225.Loc
