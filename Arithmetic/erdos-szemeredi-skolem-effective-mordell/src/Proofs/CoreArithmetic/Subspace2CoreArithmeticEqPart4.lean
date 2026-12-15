module
public import Proofs.CoreArithmetic.Subspace2ComputableEqPred96
public import Proofs.CombinatoricsGraph.Subspace2CalculusComputableEq16

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem core_arithmetic_eq_lem_23534 (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem core_arithmetic_eq_of_computable_lem_70 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => wittSubspaceDef_238 (fun n d t => A (n, d, t)) p.1 p.2 := by
  have core_arithmetic_exists_lem_630 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (computable_eq_lem_58 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (computable_eq_lem_58 0) core_arithmetic_exists_lem_630.to₂).of_eq fun p =>
    (core_arithmetic_eq_lem_23534 (fun n => A (n, p.2, 0)) p.1).symm

theorem computable_eq_lem_144 : IsComputableEqPred38 := by
  intro A artinGaloisDef_1328 hA prop_fld_2202
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => artinGaloisDef_1328 p.2.2 := prop_fld_2202.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => wittSubspaceDef_238 (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((core_arithmetic_eq_of_computable_lem_70 hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem hn (computable_eq_lem_58 2)) (computable_eq_lem_58 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * artinGaloisDef_1328 p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + wittSubspaceDef_238 (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (artinGaloisDef_1328 p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hc) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hq (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 1)) (matrix_det_eq_zero_lem_2 hn he))) hM))
      (computable_eq_lem (matrix_det_eq_zero_lem_2 hc (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hq hn) he)) (computable_eq_lem_58 2))
  exact hE.of_eq fun p => by rw [coreArithmeticDef_2168]

end Arithmetic2.Roth.Subspace2
