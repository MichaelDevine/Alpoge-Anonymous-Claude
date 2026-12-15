module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart2
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart5

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs2098

variable {α : Type*} [Primcodable α]

theorem computable_eq_lem_1218 : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp

theorem computable_eq_lem_818 : Computable₂ fun a b : ℕ => a + b := Primrec.nat_add.to_comp

theorem computable_eq_lem_1184 : Computable₂ fun a n : ℕ => a ^ n := Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.linear_recurrence_eq_lem_46.to_comp

theorem computable_eq_lem_900 : Computable Nat.factorial := Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.computable_abs_eq_lem_10.to_comp

theorem computable_eq_lem_332 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) {d H j : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hj : Computable j) :
    Computable fun a => coreArithmeticDef_736 T (d a) (H a) (j a) := by
  have hT' : Computable fun a => T (d a + 1) (j a) :=
    hT.comp (computable_eq_lem_818.comp hd (Computable.const 1)) hj
  have h : Computable fun a => 3 ^ (d a * T (d a + 1) (j a) * (1 + H a)) :=
    computable_eq_lem_1184.comp (Computable.const 3)
      (computable_eq_lem_1218.comp (computable_eq_lem_1218.comp hd hT') (computable_eq_lem_818.comp (Computable.const 1) hH))
  exact h.of_eq fun _ => rfl

theorem computable_prop_lem_86 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (coreArithmeticDef_2654 T) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have h : Computable fun p : ℕ × ℕ =>
      coreArithmeticDef_736 T p.1 (Nat.factorial (p.1 + 1)) p.2 + 1 :=
    computable_eq_lem_818.comp
      (computable_eq_lem_332 hT hk
        (computable_eq_lem_900.comp (computable_eq_lem_818.comp hk (Computable.const 1))) Computable.snd)
      (Computable.const 1)
  exact h.of_eq fun _ => rfl

end CoreArithmeticNs2098

open CoreArithmeticNs2098 in
theorem computable_eq_lem_734 : CoreArithmeticNs2098 := by
  intro T hT
  have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := computable_eq_lem_332 hT hd hH hj
  have hshift := computable_prop_lem_86 hT
  refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, hshift, ?_, ?_⟩
  · have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have h : Computable fun p : ℕ × ℕ =>
        coreArithmeticDef_2654 T p.1 (2 * p.2 + 1) ^ 2 * (p.1 + 1) ^ (2 * p.1) :=
      computable_eq_lem_1218.comp
        (computable_eq_lem_1184.comp
          (hshift.comp hk
            (computable_eq_lem_818.comp (computable_eq_lem_1218.comp (Computable.const 2) Computable.snd)
              (Computable.const 1)))
          (Computable.const 2))
        (computable_eq_lem_1184.comp (computable_eq_lem_818.comp hk (Computable.const 1))
          (computable_eq_lem_1218.comp (Computable.const 2) hk))
    exact h.of_eq fun _ => rfl
  · have h : Computable fun x : ℕ × ℕ × ℕ =>
        (x.1 + 1) * x.2.1 * coreArithmeticDef_736 T x.1 x.2.1 x.2.2 :=
      computable_eq_lem_1218.comp
        (computable_eq_lem_1218.comp (computable_eq_lem_818.comp hd (Computable.const 1)) hH) matrix_linear_eq_of_mvpoly_poly_lem_444
    exact h.of_eq fun _ => rfl

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
