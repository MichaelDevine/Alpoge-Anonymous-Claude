module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157

theorem aux_lem_32790 {B C : ℕ} (hr : weierstrassNumberFieldAlgHomDef_10) (ho : weierstrassNumberFieldAlgHomDef_4)
    (he : weierstrassNumberFieldRingHomDef_3 B) (hc : numberFieldRingHomPrimeDef_3 B C) : weierstrassNumberFieldPrimeDef_6 C := by
  intro F _ _ W p T hΔ hp h3 hT hst
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hc F p _ ρ hp h3 h0 hw (he F W p T ρ hΔ hp h3 hT hρ)

theorem aux_lem_11422 {C : ℕ} (ho : weierstrassGaloisIntermediateFieldDef_10) (hc : numberFieldPrimeDef_4 C) :
    weierstrassGaloisIntermediateFieldDef_13 C := fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
  hc F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)

theorem aux_lem_5945 (hs : auxDef_5115) (hl : auxDef_13143)
    (hz : weierstrassNumberFieldFinrankDef_29) (hj : weierstrassNumberFieldLogDef_5) {A : ℕ → ℕ → ℕ} (hA : auxDef_289 A) (d : ℕ) :
    weierstrassNumberFieldFinrankDef_53 d (1 / 3600) (A d 3599) := by
  refine hs d _ _ (by norm_num) (by norm_num) ?_ hl hz hj
  have h := hA d 3599
  norm_num at h ⊢
  exact h

theorem aux_le_lem_4051 {K : ℕ → ℕ} (hK : auxDef_7895 K) (n : ℕ) : 1 ≤ K n := by
  by_contra h
  have h0 : K n = 0 := by omega
  have h2 := hK n 1 1 2 one_pos one_pos (by norm_num) rfl
  rw [h0] at h2
  norm_num at h2

theorem aux_lem_15453 (hi : auxDef_2113) (hh : auxDef_4039)
    (hm : weierstrassDef_67) (hg : auxDef_2401) {K : ℕ → ℕ} (hK : auxDef_7895 K) :
    weierstrassDef_56 (1 / 83) (K 82) := by
  have h1 : (1 : ℝ) ≤ K 82 := by exact_mod_cast aux_le_lem_4051 hK 82
  refine hg _ _ (by norm_num) (by norm_num) h1 hm
    (hh _ _ (by norm_num) (by norm_num) h1 (hi _ _ ?_))
  have h := hK 82
  norm_num at h ⊢
  exact h

theorem aux_lem_12400 (he : numberFieldFinrankDef_62) {H : ℕ → ℕ → ℕ}
    (hH : auxDef_9096 H) :
    numberFieldFinrankFinsetDef_13 fun d g => aux_sym_11029 d (H d g) := fun F _ _ S g hS j hj =>
  he F _ j (hH F S g hS j hj)

theorem aux_lem_21453 (hc : auxDef_6926) {c : ℕ → ℕ → ℕ}
    (he : numberFieldFinrankFinsetDef_13 c) : numberFieldFinrankFinsetDef_29 fun d g => aux_sym_6625 d (c d g) :=
  fun F _ _ S g hS => (Set.encard_le_encard fun j hj => he F S g hS j hj).trans (hc F _ _)

end AuxNs3019.AuxNs4284
