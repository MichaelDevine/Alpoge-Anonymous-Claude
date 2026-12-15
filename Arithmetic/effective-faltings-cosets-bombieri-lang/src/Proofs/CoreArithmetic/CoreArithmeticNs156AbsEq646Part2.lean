module
public import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmeticNs1556

@[expose] public section

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

namespace CoreArithmeticNs3688

theorem abs_eq_lem_646 (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem core_arithmetic_eq_lem_5632 (q : ℕ) : Primrec (wittSubspaceDef_748 q) := by
  have matrix_linear_eq_lem_5150 : Primrec fun l : ℕ => (l + wittSubspaceDef_62 q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate matrix_linear_eq_lem_5150 (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [wittSubspaceDef_748, abs_eq_lem_646]

theorem core_arithmetic_eq_lem_19962 (q : ℕ) :
    Primrec fun l => 2 * (8 * (wittSubspaceDef_748 q l + 1) ^ 2 * (l + (wittSubspaceDef_688 q + 2))) := by
  have hsucc : Primrec fun l => wittSubspaceDef_748 q l + 1 :=
    Primrec.nat_add.comp (core_arithmetic_eq_lem_5632 q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (wittSubspaceDef_688 q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem core_arithmetic_eq_lem_13026 (q : ℕ) : Primrec (mvpolyPolyDef_960 q) := by
  have h_eq_hyp_126 : Primrec fun l => 2 * wittSubspaceDef_748 q l :=
    Primrec.nat_mul.comp (.const 2) (core_arithmetic_eq_lem_5632 q)
  have core_arithmetic_exists_lem_630 : Primrec₂ fun (_ : ℕ) (N : ℕ) => (N + 1) * N :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.right (Primrec₂.const 1)) Primrec₂.right
  exact (Primrec.nat_iterate h_eq_hyp_126 (core_arithmetic_eq_lem_19962 q) core_arithmetic_exists_lem_630).of_eq fun l => rfl

end CoreArithmeticNs3688

open CoreArithmeticNs3688 in
theorem core_arithmetic_eq_lem_7252 : CoreArithmeticNs3688 :=
  fun q => ⟨(core_arithmetic_eq_lem_5632 q).to_comp, (core_arithmetic_eq_lem_13026 q).to_comp⟩

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
