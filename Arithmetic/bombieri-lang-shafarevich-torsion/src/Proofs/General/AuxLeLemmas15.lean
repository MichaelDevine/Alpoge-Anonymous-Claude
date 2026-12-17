import Proofs.NumberField.NumberFieldFinrankLog12

namespace aux_sym_5167.AuxNs1036

namespace AuxNs5530

theorem aux_le_lem_8808 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    auxDef_11820 d n L ≤ auxDef_11820 d n L' := by
  unfold auxDef_11820 auxDef_4299
  gcongr

end AuxNs5530

theorem aux_decl_993 : AuxNs5530 := by
  intro d n s
  induction s with
  | zero => intro L; simp [aux_sym_8960]
  | succ s ih =>
    intro L
    have hL : L + auxDef_10055 d + s * auxDef_10055 d = L + (s + 1) * auxDef_10055 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (AuxNs5530.aux_le_lem_8808 d n (by omega))
    · simpa [hL] using ih (L + auxDef_10055 d)

end aux_sym_5167.AuxNs1036
