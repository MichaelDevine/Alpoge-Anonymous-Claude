import Proofs.Polynomial.PolyIdealLocalRingLe

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing PolyLocalRingNs PolyIdealNs4 PolyIdealNs2

theorem aux_lem_12948 (h : AuxStruct252) : auxDef_2020 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m x
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, h_step_29133, h_step_8143, aux_sym_4538, el⟩ := aux_lem_25660 hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [AuxNs364.aux_decl_367, aux_sym_4538, el]
  intro hb hQ
  obtain ⟨fin, -, -, top, cl, -, -, fr, -⟩ := h.closure K L W hW φ h_step_29133
  obtain ⟨-, -, aux_sym_838, aux_sym_2364⟩ := h.fld_1107 K L W hW φ h_step_29133 U hU h_step_8143
  obtain ⟨s, aux_sym_8567, hs⟩ := clear (W := W) (x := x) hφ top fun Q le => hQ Q (aux_sym_2364 Q le)
  have hB : ∀ V ∈ aux_decl_481 W φ, aux_sym_2147 W.toSubring φ ≤ V.V.toSubring := fun V aux_sym_6617 => aux_lem_18066 V.above aux_sym_6617.1
  obtain ⟨t, aux_sym_569, ht⟩ := aux_decl_428 (den W U φ) fin.toFinset (fun V => V.V.toSubring) (fun _ => x)
    (fun V aux_sym_6617 s hs => hB V (fin.mem_toFinset.1 aux_sym_6617) hs.1) fun V aux_sym_6617 => by
      have aux_sym_6617 := fin.mem_toFinset.1 aux_sym_6617
      obtain ⟨T, aux_sym_4469, le, hT⟩ := aux_lem_16945 h.fld_2861 hU hφ V aux_sym_6617
        (aux_sym_3533 V aux_sym_6617.1 h_step_29133 (hV V).2.1 fun p => (((hV V).2.2.2 φ aux_sym_6617).2 p).1)
      obtain ⟨P, hP⟩ := aux_sym_838 T aux_sym_4469 le
      obtain ⟨t, a, b, c⟩ := fr T aux_sym_4469 x (hb ⟨T, P⟩ aux_sym_4469 hP)
      obtain ⟨r, aux_sym_9080, hr⟩ := hT t ⟨a, b⟩
      refine ⟨r, aux_sym_9080, (V.V.valuation_le_one_iff _).1 (le_trans ?_ ((V.V.valuation_le_one_iff _).2 (hB V aux_sym_6617 c)))⟩
      rw [map_mul, map_mul]
      exact mul_le_mul_left hr _
  refine (aux_lem_30767 hφ).2 ⟨s * t, mul_mem aux_sym_8567 aux_sym_569, (cl _).2 ⟨?_, fun V aux_sym_6617 => ?_⟩⟩
  · rw [mul_right_comm]; exact mul_mem hs (le_of_subring_lem le_top aux_sym_569.1)
  · rw [mul_assoc]; exact mul_mem (hB V aux_sym_6617 aux_sym_8567.1) (ht V (fin.mem_toFinset.2 aux_sym_6617))

end aux_sym_5167.AuxNs99
