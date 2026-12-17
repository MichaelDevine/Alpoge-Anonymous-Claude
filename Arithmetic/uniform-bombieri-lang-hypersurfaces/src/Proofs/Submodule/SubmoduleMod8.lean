import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationFinrank
set_option autoImplicit false

namespace AuxNs2186.AuxNs3213.W
open aux_sym_9017 AuxNs2186.W Submodule
theorem aux_sym_3231 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8814 : aux_sym_9017.auxDef_11301) (aux_sym_10741 : aux_sym_9017.finrankSubmoduleFrequentlyDef) (aux_sym_10406 : aux_sym_9017.aux_sym_10207) (ord : aux_sym_9017.auxDef_6686) (aux_sym_10411 : aux_sym_9017.auxDef_3883) (aux_sym_3273 : aux_sym_9017.auxDef_11856) (cn : aux_sym_9017.eventuallyDef_6) (sub : aux_sym_9017.auxDef_6731) (aux_sym_1193 : aux_sym_9017.auxDef_3595) (aux_sym_8551 : aux_sym_9017.auxDef_13503)
    (tow : aux_sym_9017.auxDef_1890) : AuxNs2186.W.finrankCardDef_2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * AuxNs5970.aux_sym_5702 n))) := ⟨_, fun _ => rfl⟩
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), fun n m => ?_, ?_⟩
  · have k : aux_sym_5701 7 10 (n + m) (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n) :=
      .mul (.mul (.aux_sym_111 .aux_decl_256) (.mul .aux_sym_373 (.pow .aux_sym_373 .aux_decl_256))) (.pow (.aux_decl_289 (.mul (.mul .aux_sym_373 (.pow .aux_sym_373 .aux_decl_256)) .aux_sym_373)) .aux_decl_256)
    have b : aux_sym_5701 7 20 (n + m) (a n) := by
      rw [ha, AuxNs5970.aux_sym_5702]
      exact .add .aux_sym_373 (.mul .aux_sym_373 (.mul (.pow .aux_sym_373 .aux_decl_256) (.mul (.mul .aux_sym_373 .aux_decl_256) (.mul .aux_sym_373 k.mono))))
    exact aux_sym_5701.mono (j := 30) (.pow (.add (.aux_decl_289 (.mul .aux_sym_373 b.mono)) (.add (.aux_decl_289 (.mul (.mul (.aux_decl_289 (.mul .aux_sym_373 b.mono)) .aux_decl_256) .aux_decl_256)) b.mono)) (.aux_decl_289 .aux_decl_256))
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ aux_sym_8633 g gt cd μ aux_sym_3731 w b aux_sym_3389 l r
  obtain ⟨i, i0, ne, -⟩ := (aux_sym_8551 k K fg σ z D f 0).2.2.2.2.2 gt
  exact aux_lem_10864 sub aux_sym_1193 aux_sym_8551 tow (aux_sym_3409 aux_sym_7649 aux_sym_8814 aux_sym_10741 aux_sym_10406 ord aux_sym_10411 aux_sym_3273 cn n) (ha n) m0 h (n + 1) k k K σ z D aux_sym_8633 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ aux_sym_3731 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ aux_sym_3731, (aux_sym_1193 k k K _ i).1 ne⟩
    ⟨w, b, aux_sym_3389, l, by rwa [aux_sym_332, span_eq]⟩
end AuxNs2186.AuxNs3213.W
