module
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_eq_lem_14334 (P : aux_sym_360 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.aux_sym_61 (f / g) = P.aux_sym_61 f - P.aux_sym_61 g := by
  have hinv := P.aux_eq_lem_11419 g (-1)
  rw [zpow_neg_one] at hinv
  rw [div_eq_mul_inv, P.aux_lem_136 hf (inv_ne_zero hg)]
  linarith

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem finrank_linear_map_eq_of_submodule_lem_3 {s : F} (hs : s ≠ 0) (V : Submodule k F) :
    Module.finrank k (V.map (LinearMap.mulLeft k s)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) V).finrank_eq.symm

private theorem aux_eq_zero_lem_1939 {A B : aux_sym_4569 k F} {f : F} (hAB : A ≤ B + aux_sym_3308 k f)
    (hB : aux_sym_284 B = 0) : aux_sym_284 A = 0 := by
  have hle : aux_sym_284 A ≤ aux_sym_284 (B + aux_sym_3308 k f) := Submodule.finrank_mono (aux_le_lem_9854 hAB)
  rw [aux_eq_lem_2015 (aux_mem_lem_2248 f)] at hle
  omega

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem linear_map_lem_9 {D D' : aux_sym_4569 k F} {s s' : F} (hs : s ∈ aux_sym_2217 D')
    (hs' : s' ∈ aux_sym_2217 D') (hs0 : s ≠ 0) (h_step_52723 : s' ≠ 0)
    (h_step_31574 : ∀ P : aux_sym_360 k F, P.aux_sym_61 s = -D' P ∨ P.aux_sym_61 s' = -D' P) :
    (aux_sym_2217 D).map (LinearMap.mulLeft k s) ⊓ (aux_sym_2217 D).map (LinearMap.mulLeft k s') =
      (aux_sym_2217 (D - D')).map (LinearMap.mulLeft k (s * s')) := by
  apply le_antisymm
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [LinearMap.mulLeft_apply] at hab ⊢
    refine ⟨a / s', ?_, by simp only [LinearMap.mulLeft_apply]; field_simp⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have aux_sym_989 : b ≠ 0 := by
      rintro rfl
      simp [hs0, ha0] at hab
    have hba : a / s' = b / s := by
      rw [div_eq_div_iff h_step_52723 hs0]
      linear_combination -hab
    show a / s' ∈ aux_sym_2217 (D - D')
    rw [aux_iff_lem_1910 (div_ne_zero ha0 h_step_52723)]
    intro P
    rcases h_step_31574 P with h | h
    · rw [hba, aux_eq_lem_14334 P aux_sym_989 hs0, h, Finsupp.sub_apply]
      have := (aux_iff_lem_1910 aux_sym_989).1 hb P
      linarith
    · rw [aux_eq_lem_14334 P ha0 h_step_52723, h, Finsupp.sub_apply]
      have := (aux_iff_lem_1910 ha0).1 ha P
      linarith
  · rintro x ⟨c, hc, rfl⟩
    have hD : D' + (D - D') = D := add_sub_cancel D' D
    refine ⟨⟨s' * c, hD ▸ aux_mem_lem_1376 hs' hc, ?_⟩, ⟨s * c, hD ▸ aux_mem_lem_1376 hs hc, ?_⟩⟩ <;>
      simp only [LinearMap.mulLeft_apply] <;> ring

theorem linear_map_eq_lem_22 {W D D' : aux_sym_4569 k F} (hW : AuxNs171 W) {s s' : F} (hs : s ∈ aux_sym_2217 D') (hs' : s' ∈ aux_sym_2217 D')
    (hs0 : s ≠ 0) (h_step_52723 : s' ≠ 0) (h_step_31574 : ∀ P : aux_sym_360 k F, P.aux_sym_61 s = -D' P ∨ P.aux_sym_61 s' = -D' P)
    (h_step_17180 : aux_sym_284 (W - D + D') = 0) :
    aux_sym_2217 (D + D') = (aux_sym_2217 D).map (LinearMap.mulLeft k s) ⊔ (aux_sym_2217 D).map (LinearMap.mulLeft k s') := by
  have hE : 0 ≤ aux_sym_3308 k s + D' := (aux_iff_lem_1617 hs0).1 hs
  have h_step_15989 : aux_sym_284 (W - D) = 0 := aux_eq_zero_lem_1939 (f := s) (B := W - D + D') (by
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_step_17180
  have h_step_2749 : aux_sym_284 (W - (D + D')) = 0 := aux_eq_zero_lem_1939 (f := s * s) (B := W - D + D') (by
    rw [aux_lem_28156 hs0 hs0]
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_step_17180
  have r1 := hW (D + D')
  have r2 := hW D
  have aux_sym_1252 := hW (D - D')
  rw [show W - (D - D') = W - D + D' by abel, h_step_17180] at aux_sym_1252
  rw [h_step_2749] at r1
  rw [h_step_15989] at r2
  rw [map_add] at r1
  rw [map_sub] at aux_sym_1252
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq ((aux_sym_2217 D).map (LinearMap.mulLeft k s))
    ((aux_sym_2217 D).map (LinearMap.mulLeft k s'))
  rw [linear_map_lem_9 hs hs' hs0 h_step_52723 h_step_31574, finrank_linear_map_eq_of_submodule_lem_3 (mul_ne_zero hs0 h_step_52723),
    finrank_linear_map_eq_of_submodule_lem_3 hs0, finrank_linear_map_eq_of_submodule_lem_3 h_step_52723] at hinf
  have hle : (aux_sym_2217 D).map (LinearMap.mulLeft k s) ⊔ (aux_sym_2217 D).map (LinearMap.mulLeft k s') ≤
      aux_sym_2217 (D + D') := by
    refine sup_le (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
      (Submodule.map_le_iff_le_comap.2 fun a ha => ?_) <;>
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, add_comm]
      exact aux_mem_lem_1376 (by assumption) ha
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change _ = aux_sym_284 (D + D')
  change _ + aux_sym_284 (D - D') = aux_sym_284 D + aux_sym_284 D at hinf
  omega
end AuxNs4718
