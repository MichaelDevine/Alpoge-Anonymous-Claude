module
public import Proofs.NumberField.NumberFieldMvpoly6

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

variable {F : Type} [Field F]

private theorem aux_eq_lem_16367 {x y : Fin 2 → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : aux_decl_39 x y = 0) : Projectivization.mk F x hx = Projectivization.mk F y hy := by
  unfold aux_decl_39 at h
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨x 1 / y 1, funext fun i => ?_⟩
    fin_cases i
    · have : x 0 = 0 := by
        rw [h0, mul_zero, sub_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨x 0 / y 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination h

private theorem aux_ne_zero_lem_595 {P Q : Projectivization F (Fin 2 → F)} (hPQ : P ≠ Q) :
    aux_decl_39 P.rep Q.rep ≠ 0 := fun h => hPQ <| by
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact aux_eq_lem_16367 _ _ h

theorem aux_lem_26240 : auxDef_9104 := by
  intro h_step_25701 h_step_37330 h_step_11660 F _ _ δ f hf
  have hlt : (2 : ℕ∞) < {P : Projectivization F (Fin 2 → F) | f.auxDef_7416 P.rep}.encard :=
    lt_of_not_ge hf
  obtain ⟨t, aux_sym_1270, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Set.encard_eq_three.mp ht
  have hP : f.auxDef_7416 P.rep := aux_sym_1270 (by simp)
  have hQ : f.auxDef_7416 Q.rep := aux_sym_1270 (by simp)
  have hR : f.auxDef_7416 R.rep := aux_sym_1270 (by simp)
  obtain ⟨g₀, M₀, hg₀, h_step_54688⟩ := h_step_37330 F δ f P.rep Q.rep R.rep hP hQ hR
    (aux_ne_zero_lem_595 hPQ) (aux_ne_zero_lem_595 hPR) (aux_ne_zero_lem_595 hQR)
  set V : Set ℝ := {s | s ≤ g₀.size ∧ ∃ (g : AuxNs2124 F δ) (M : GL (Fin 2) F), f.AuxNs39 g M ∧ g.AuxNs3507 ∧ g.size = s}
  have hV : V.Finite := (h_step_25701 F δ g₀.size).subset fun s ⟨hs, g, _, _, _, hgs⟩ => ⟨hs, g, hgs⟩
  have aux_sym_8036 : V.Nonempty := ⟨g₀.size, le_rfl, g₀, M₀, hg₀, h_step_54688, rfl⟩
  obtain ⟨s, ⟨hs, g, M, hg, hgf, rfl⟩, aux_sym_2099⟩ := Set.exists_min_image V id hV aux_sym_8036
  refine ⟨g, M, hg, hgf, fun g' N hN h_step_25232 => ?_⟩
  by_cases hle : g'.size ≤ g₀.size
  · exact aux_sym_2099 _ ⟨hle, g', N * M, h_step_11660 F δ f g g' M N hg hN, h_step_25232, rfl⟩
  · exact hs.trans (le_of_not_ge hle)

end aux_sym_5167.AuxNs1607
