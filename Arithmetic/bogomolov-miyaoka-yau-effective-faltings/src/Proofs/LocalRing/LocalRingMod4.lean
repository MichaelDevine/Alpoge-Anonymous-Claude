import Proofs.Polynomial.PolyLocalRingRingHomMem

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing PolyLocalRingNs

theorem aux_lem_30550 (h : AuxStruct231) : algHomDef_13 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, ci, -, -, -, -, cl, -⟩ := h.closure K L W hW f hf
  refine ⟨?_, aux_lem_27802, aux_lem_1651 hU, fun _ => aux_mem_lem_2436, fun _ => aux_lem_14958, fun m => ?_, fun m x hx => ?_,
    fun U' hU' => aux_iff_lem_1757 hU hU', fun f' _ h' => ?_⟩
  · rintro φ (rfl | rfl) hφ x
    · exact (aux_lem_30767 hφ).trans (exists_congr fun _ => and_assoc)
    · rw [← aux_lem_27802]
      exact (aux_lem_30767 hφ).trans (exists_congr fun _ => and_assoc)
  · refine le_antisymm (aux_lem_1651 hU) fun x hx => (aux_lem_30767 m.1).2 ?_
    exact (cl ⟨U, hU, f, m⟩ m x hx).imp fun _ => and_assoc.2
  · refine aux_lem_14106 hU (aux_lem_1651 hU hx) fun aux_sym_4537 => ?_
    obtain ⟨V, rfl⟩ : ∃ V : AuxNs5 L W, V.V = U := ⟨⟨U, hU, x, aux_sym_4537⟩, rfl⟩
    obtain ⟨_, -, mt, -⟩ := hV V
    obtain ⟨φ, hφ, e', e⟩ := aux_sym_357 W V.V f
    have h_step_8143 : ¬ AuxNs3684 K V.V φ := by
      rcases e' with rfl | rfl
      · exact m
      · exact fun c => m (show V ∈ aux_decl_481 W f from ci ▸ c)
    obtain ⟨a, ha⟩ := not_not.1 (alg_hom_iff_lem_7.not.1 ((mt φ).not.1 h_step_8143))
    have alg : ∀ y ∈ aux_sym_2147 W.toSubring φ, IsAlgebraic (ResidueField W) (V.aux_sym_27 y) := fun y hy => by
      by_contra c
      obtain ⟨P, hP⟩ := aux_lem_24872 c
      obtain ⟨aux_sym_1303, hr⟩ := hb ⟨V, P⟩
      exact hP ((hr y).2.1.1 (aux_lem_18066 aux_sym_1303 ((hr φ).2.1.2 ⟨hφ, ha ▸ alg_hom_le_lem_19 P a⟩) hy)).2
    obtain ⟨s, hs, hs'⟩ := (aux_lem_30767 hφ).1 (e _ ▸ hx)
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    refine (mt x).1 aux_sym_4537 ?_
    rw [← mul_div_cancel_left₀ x s0, V.aux_eq_lem_15086 (aux_lem_18066 hU hφ hs') hs.2, div_eq_mul_inv]
    exact (alg _ hs').mul (alg _ hs.1).inv
  · have le : aux_decl_367 W f' U ≤ aux_decl_367 W f U := h'.elim (aux_le_lem_6777 hU) fun c => aux_lem_27802.ge.trans (aux_le_lem_6777 hU c)
    exact ⟨le, fun U' hU' e => (aux_iff_lem_1757 hU hU').2 fun x hx => (aux_iff_lem_1757 hU hU').1 e x (le hx)⟩

end aux_sym_5167.AuxNs99
