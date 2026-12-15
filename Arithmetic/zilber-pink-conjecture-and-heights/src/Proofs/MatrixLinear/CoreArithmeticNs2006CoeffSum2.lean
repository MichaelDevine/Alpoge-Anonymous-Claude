import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.RCoreArithmeticCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs2236.CoreArithmeticNs2006
open PureShimura Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT PureShimura.PolynomialRingsNs606.R
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (lin : MatrixLinearNs1292.SumStruct4 F)
include g lin

theorem coeffSumDef_2 {σ : Type} [Fintype σ] {n R : ℕ} (b : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) (l : n ≤ R) {M : Matrix σ (Fin n) ℚ} (a : MatrixLinearNs1292.CoreArithmeticNs3798 R M)
    {W : MatrixLinearNs1520 n} (w : MatrixLinearNs1292.WittSubspaceNs628 R W) (i : ∀ x ∈ W, M *ᵥ x = 0 → x = 0) :
    ∃ B : Matrix (Fin n) σ ℚ, MatrixLinearNs1292.CoreArithmeticNs3798 (F (F R)) B ∧ ∀ x ∈ W, B *ᵥ M *ᵥ x = x := by
  classical
  obtain ⟨f, hf⟩ := (M.mulVecLin.comp W.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x u => Subtype.ext (i x x.2 u))
  have k : ∀ (y : σ → ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) (r : ℚ), ((fun p => ((M *ᵥ x) p : ℂ)) ⬝ᵥ fun p => (y p : ℂ)) = r ↔ y ⬝ᵥ M *ᵥ x = r := fun y x r => by
    rw [dotProduct_comm y]
    simp only [dotProduct]
    norm_cast
  choose y e s using fun j => (lin (F R) σ {x // x ∈ W ∧ MatrixLinearNs1292.LinearRecurrenceNs128 R x} (of fun x p => ((M *ᵥ x.1) p : ℂ)) (fun x => (x.1 j : ℂ)) ⊥ (MatrixLinearNs1292.abs_lt_lem_418 g b)
    (c.trans (MatrixLinearNs1292.witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (fun x p => MatrixLinearNs1292.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (MatrixLinearNs1292.matrix_card_le_lem_38 g b ((Fintype.card_fin n).trans_le l) a x.2.2 p))
    fun x => MatrixLinearNs1292.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (x.2.2.mono (MatrixLinearNs1292.witt_subspace_le_of_fin_place_ideal_lem_2 g R) j)).2 (LinearMap.toMatrix' (W.subtype.comp f) j) (funext fun x =>
      (k _ _ _).2 (congrFun ((LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun hf ⟨x.1, x.2.1⟩))) j))
  exact ⟨of y, s, fun x m => LinearMap.eqOn_span (f := (of y).mulVecLin.comp M.mulVecLin) (g := .id)
    (fun x u => funext fun j => (k _ _ _).1 (congrFun (e j) ⟨x, u⟩)) (w m)⟩

theorem IsCoreArithmeticEqPred10 (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (val_fld_3436 : PureShimura.F.MatrixLinearNs2856) (val_fld_3346 : PureShimura.F.PolynomialRingsNs1912) (sp : IsMvpolyPolyExistsPred266) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (dec : MatrixLinearNs1292.IsMatrixSumExistsPred8 F) (matrix_linear_prop_lem_1024 : MatrixLinearNs1292.IsMatrixExistsPred58 F) (matrixLinearDef_1370 : MatrixLinearNs1292.CoreArithmeticNs3092 F) :
    IsCardSumExistsPred10 (IsCombinatoricsGraphLePred60 F) := fun D R s => by
  classical
  obtain ⟨m, mvpolyPolySumDef_62, H, π, _, d1, -, d2⟩ := dec D R s
  let p := fun j => ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 (H j).L (H j).y₀ g m)
  choose E ι _ _ e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 using fun j : {j // ¬ p j} => matrix_linear_prop_lem_1024 (H j) _ (d1 j).1 (d1 j).2.1 j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  have hm := fun j => (d1 j).2.2.2.2.1
  have c : Fintype.card {j // ¬ p j} ≤ R := (Fintype.card_subtype_le _).trans ((Fintype.card_fin m).trans_le (mvpolyPolySumDef_62.trans s.2.1.1))
  have a : ∀ j, MatrixLinearNs1292.CoreArithmeticNs3798 (F^[3] R) (ι j * π j) := fun j => MatrixLinearNs1292.coeff_exists_lem_14 g (MatrixLinearNs1292.artin_galois_le_lem_900 g s.1 2) ((Fintype.card_fin _).trans_le
    ((d1 j).1.2.1.1.trans (MatrixLinearNs1292.up g R 1 2))) (matrix_linear_eq_lem_662 j) (MatrixLinearNs1292.CoreArithmeticNs3798.mono (MatrixLinearNs1292.up g R 1 2) (d1 j).2.2.1)
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := coeffSumDef_2 g lin (σ := Σ j, Fin (E j).n) (MatrixLinearNs1292.artin_galois_le_lem_900 g s.1 3) (Fintype.card_sigma.trans_le ((Finset.sum_le_card_nsmul _ _
    (F^[2] R) fun j _ => (Fintype.card_fin _).trans_le ((e1 j).2.2.elim fun _ h => h.1.1.2.1.1)).trans ((PolynomialRingsNs274.tensor_liouville_le_lem_8 (c.trans (MatrixLinearNs1292.up g R 0 2))
      le_rfl).trans (MatrixLinearNs1292.artin_galois_le_lem_2222 g (MatrixLinearNs1292.artin_galois_le_lem_900 g s.1 2) (k := 1))))) (s.2.1.1.trans (MatrixLinearNs1292.up g R 0 3)) (M := of fun q => (ι q.1 * π q.1) q.2) (fun q => a q.1 q.2)
    (W := V ⊓ ⨅ j : {j // p j}, LinearMap.ker (π j).mulVecLin) (MatrixLinearNs1292.WittSubspaceNs628.mono (MatrixLinearNs1292.up g R 1 3) ((matrixLinearDef_1370 D R _ ⊥ ⟨s.1, s.2.1⟩).2.1 fun x y u => ⟨by
      obtain ⟨v, h, w, k, rfl⟩ := Submodule.mem_sup.1 (v1.sup_eq_top.ge (Submodule.mem_top (x := x)))
      rw [matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 w, matrix_linear_iff_lem_1120.1 k y u.1, neg_zero, add_zero]
      exact (v3 _ (mem_connectedComponentIn D.mem)).1.1.2.1 v h y u.1, (Submodule.mem_iInf _).2 fun j => show π j *ᵥ _ = 0 by
        rw [mulVec_mulVec, (hm j).1, ← mulVec_mulVec, show π j *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 j, mulVec_zero]⟩))
    fun a h u => v1.disjoint.le_bot ⟨h.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 h.2 ⟨j, c⟩) fun c =>
      (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
        ((finrank_fin_fun ℚ).trans (matrix_linear_eq_lem_9940 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a (ι ⟨j, c⟩) (π j)).trans
          (funext fun i => congrFun u ⟨⟨j, c⟩, i⟩)))⟩
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => of fun i l => B i ⟨j, l⟩, c.trans (MatrixLinearNs1292.up g R 0 99), fun j =>
    ⟨sum_mem_lem_286 (hm j) ⟨(matrix_linear_eq_lem_9940 j).2.2.1, (matrix_linear_eq_lem_9940 j).2.2.2.1⟩, (e2 j).mono (MatrixLinearNs1292.up g R 2 99), (a j).mono (MatrixLinearNs1292.up g R 3 99), fun i l => mvpoly_poly_eq_lem_1986.mono (MatrixLinearNs1292.up g R 5 99) i ⟨j, l⟩, _,
      (e1 j).mono (MatrixLinearNs1292.up g R 2 99), fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex mvpolyPolySumDef_62 a u => Eq.trans (funext fun i =>
        (Finset.sum_apply _ _ _).trans (Fintype.sum_sigma fun q : Σ j, Fin (E j).n => B i q * ((ι q.1 * π q.1) *ᵥ a) q.2).symm)
      (polynomial_rings_eq_lem_4406 a ⟨(v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j => (polynomial_rings_ne_of_card_lem core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 sp (hm j) mvpolyPolySumDef_62).resolve_left (fun i => ?_) a u⟩)⟩
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := matrix_linear_eq_lem_2702 (U := U) (hm j) ex.1.1.1
  exact (polynomial_rings_iff_of_ideal_lem.1 ex).2.2 U le_rfl mvpolyPolySumDef_62.1.2 ex.1 (w.IsConvexMeasureIffPred (U' := ⊤) i (fun _ _ => trivial) (matrix_linear_eq_lem_13694 on c w.1))

end PureShimuraBounds.MatrixLinearNs2236.CoreArithmeticNs2006
