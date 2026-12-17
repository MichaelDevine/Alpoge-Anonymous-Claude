import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Submodule.FinrankSubmoduleComplexIff
set_option autoImplicit false

theorem aux_sym_3085.P.fin (hul : aux_sym_3085.auxDef_7185) : aux_sym_3085.auxDef_5734 := by
  intro g I G _ _ e Λ u H ϑ y f
  obtain ⟨c, aux_sym_4494⟩ := aux_sym_3085.P.aux_sym_6047.both f.base.aux_sym_5846.1 f.base.aux_sym_5846.2 f.base.aux_sym_1139 f.base.ker f.base.tor
  refine ⟨fun R hR => ⟨fun K aux_sym_1123 two => ?_, fun l aux_sym_7933 => ?_⟩, ?_⟩
  · obtain ⟨U, N, aux_sym_3759, hU, h⟩ := hul g G e Λ u f.base I H y K ⟨ϑ, f.aux_sym_6746, f.ne, f.val⟩
    exact aux_sym_4494 K U N aux_sym_3759 hU (fun z a m => ⟨fun p => aux_sym_1123 ((h z a m).1 p), (h z a m).2⟩) two
  · rw [c l aux_sym_7933.ne']
    exact Nat.cast_le.2 (Nat.pow_le_pow_right aux_sym_7933 hR)
  · rw [c 2 two_ne_zero, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
