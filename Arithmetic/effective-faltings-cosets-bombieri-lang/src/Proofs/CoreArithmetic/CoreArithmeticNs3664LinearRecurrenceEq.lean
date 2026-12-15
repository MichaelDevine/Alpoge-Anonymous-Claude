module
public import Proofs.CoreArithmetic.CoreArithmeticNs3664CoreArithmetic1174

@[expose] public section

namespace Corollaries.CoreArithmeticNs3664

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem core_arithmetic_le_lem_2866 (n : ℕ) :
    Nat.findGreatest (fun k => 2 ^ k ≤ n) n = Nat.log 2 n := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 ?_, fun k hk _ matrix_linear_eq_lem_14132 => ?_⟩
  · rintro rfl
    simp at h
  · exact hk.not_ge (Nat.le_log_of_pow_le one_lt_two matrix_linear_eq_lem_14132)

theorem core_arithmetic_eq_lem_14626 : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp (linear_recurrence_eq_lem_46.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).of_eq
    core_arithmetic_le_lem_2866

theorem core_arithmetic_eq_lem_7294 : Primrec₂ coreArithmeticDef_1174 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))

theorem core_arithmetic_eq_lem_7858 :
    Primrec fun t : ℕ × ℕ × ℕ => coreArithmeticDef_1060 t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun t : ℕ × ℕ × ℕ => coreArithmeticDef_1174 t.2.1 t.2.2 :=
    core_arithmetic_eq_lem_7294.comp hd (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hL
      (Primrec.nat_mul.comp (Primrec.const 3) (linear_recurrence_eq_lem_46.comp (Primrec.const 256) hd)))
    (core_arithmetic_eq_lem_14626.comp (linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp
      (linear_recurrence_eq_lem_46.comp Primrec.fst (Primrec.const 2)) (linear_recurrence_eq_lem_46.comp hL (Primrec.const 9))) hd))

theorem core_arithmetic_eq_lem_14000 : Primrec₂ coreArithmeticDef_682 := by
  have hk : Primrec fun t : ℕ × ℕ => 6 * (t.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 13)
      (Primrec.nat_mul.comp (Primrec.const 6) (core_arithmetic_eq_lem_14626.comp Primrec.fst)))
    (linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (linear_recurrence_eq_lem_46.comp hk (Primrec.succ.comp (linear_recurrence_eq_lem_46.comp (Primrec.const 2) hk)))) hk)

theorem core_arithmetic_eq_of_computable_lem_100 {K : ℕ → ℕ} (hK : Computable K) :
    Computable₂ fun e M : ℕ => coreArithmeticDef_1060 (K (2 * e + 3)) (e + 2) M := by
  have he : Primrec fun t : ℕ × ℕ => 2 * t.1 + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun t : ℕ × ℕ => t.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have ht : Computable fun t : ℕ × ℕ => (K (2 * t.1 + 3), t.1 + 2, t.2) :=
    (hK.comp he.to_comp).pair (hd.to_comp.pair Computable.snd)
  exact (core_arithmetic_eq_lem_7858.to_comp.comp ht).of_eq fun _ => rfl

theorem computable_eq_lem_798 (K : ℕ) : Computable (coreArithmeticDef_682 K) :=
  (core_arithmetic_eq_lem_14000.comp (Primrec.const K) Primrec.id).to_comp

end Corollaries.CoreArithmeticNs3664
