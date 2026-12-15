module
public import Proofs.PolynomialRings.ExplicitInequalitiesMvpolyPolyCoeffPart2

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

def IsCoreArithmeticLePred74 (N : ℕ) : ℕ := (N + 1) * N

theorem core_arithmetic_le_lem_4562 (N : ℕ) : N ≤ IsCoreArithmeticLePred74 N := by
  unfold IsCoreArithmeticLePred74
  nlinarith

theorem abs_le_lem_752 (S N : ℕ) : N ≤ IsCoreArithmeticLePred74^[S] N := by
  induction S generalizing N with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    exact (core_arithmetic_le_lem_4562 N).trans (ih _)

theorem abs_eq_lem_1170 (S N : ℕ) : absDef_42 S N = IsCoreArithmeticLePred74^[S] N := by
  induction S generalizing N with
  | zero => rfl
  | succ S ih =>
    rw [absDef_42, ih, Function.iterate_succ_apply]
    exact max_eq_right ((core_arithmetic_le_lem_4562 N).trans (abs_le_lem_752 S _))

theorem abs_eq_lem_1008 (a n : ℕ) : (fun x => a * x)^[n] 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem linear_recurrence_eq_lem_46 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p => abs_eq_lem_1008 p.1 p.2

def coreArithmeticDef_2842 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, (p.1 + 1) * p.2)

theorem abs_eq_lem_842 (n : ℕ) : coreArithmeticDef_2842^[n] (0, 1) = (n, n.factorial) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, coreArithmeticDef_2842, Nat.factorial_succ]

theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  have core_arithmetic_exists_lem_630 : Primrec coreArithmeticDef_2842 :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun n : ℕ => (coreArithmeticDef_2842^[n] (0, 1)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, 1)) (core_arithmetic_exists_lem_630.comp Primrec.snd).to₂)
  exact h.of_eq fun n => by rw [abs_eq_lem_842]

theorem core_arithmetic_eq_lem_7252 : CoreArithmeticNs3688 := by
  refine ⟨?_, ?_, ?_⟩
  · have core_arithmetic_exists_lem_630 : Primrec IsCoreArithmeticLePred74 := Primrec.nat_mul.comp Primrec.succ Primrec.id
    have h : Primrec fun p : ℕ × ℕ => IsCoreArithmeticLePred74^[p.1] p.2 :=
      Primrec.nat_iterate Primrec.fst Primrec.snd (core_arithmetic_exists_lem_630.comp Primrec.snd).to₂
    exact (h.of_eq fun p => (abs_eq_lem_1170 p.1 p.2).symm).to₂.to_comp
  · have h : Primrec fun p : ℕ × ℕ => IsMatrixLinearLePred68 p.1 p.2 :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (linear_recurrence_eq_lem_46.comp (Primrec.const 2) Primrec.fst) (Primrec.succ.comp Primrec.fst))
        Primrec.snd
    exact h.to₂.to_comp
  · have hsum : Primrec fun a : ℕ × ℕ × ℕ => a.1 + a.2.1 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h : Primrec fun a : ℕ × ℕ × ℕ => mvpolyPolyDef_106 a.1 a.2.1 a.2.2 :=
      Primrec.nat_mul.comp (computable_abs_eq_lem_10.comp hsum) (linear_recurrence_eq_lem_46.comp (Primrec.snd.comp Primrec.snd) hsum)
    exact h.to_comp

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
