module
public import Proofs.CoreArithmetic.Subspace2ComputableEqPred96
public import Proofs.CombinatoricsGraph.Subspace2CalculusComputableEq16

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem core_arithmetic_eq_lem_20542 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : absDef_328 A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [absDef_328] : absDef_328 A 1 d t = d)
  | succ m ih => rw [absDef_328, ih]

theorem computable_eq_lem_390 : IsComputableEqPred96 := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have core_arithmetic_exists_lem_630 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have core_arithmetic_eq_lem_15176 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((mvpoly_poly_deriv_exists_lem_52 k (computable_eq_lem_58 2)).pair ((mvpoly_poly_deriv_exists_lem_52 k (computable_eq_lem_58 3)).pair ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (matrix_det_eq_zero_lem_2 (hd.comp f1) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 k (computable_eq_lem_58 3)) core_arithmetic_eq_lem_15176))
      (matrix_det_eq_zero_lem_2 e (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 2) core_arithmetic_eq_lem_15176))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) core_arithmetic_exists_lem_630.to₂
  refine (Computable.nat_casesOn hm (computable_eq_lem_58 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [absDef_328] : absDef_328 (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (core_arithmetic_eq_lem_20542 (fun n R d t => A (n, R, d, t)) d t m).symm

end Arithmetic2.Roth.Subspace2
