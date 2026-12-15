import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.MatrixLinear.MMvpolyPolySuppPart2
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2610
open PureShimura Matrix PureShimuraBounds.PolynomialRingsNs274
open PureShimuraBounds.K (coreArithmeticDef_1832 CoreArithmeticNs1070 LinearRecurrenceNs138 polynomial_rings_mem_lem_620 absDef)
open PureShimura.LT.M (CoreArithmeticNs42 MatrixLinearNs2500 matrix_linear_iff_of_card_lem artin_galois_eq_lem_2758 sum_eq_lem_570)
variable {F G : Sc} {R n r : ℕ} {L : MatrixMatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coeff_nat_deg_sum_iff_lem (g : PolynomialRingsNs712 F) {β : Type} [MatrixLinearNs44 ℂ β] {S : Unit × β → Prop} (b : ContainsSpecialLinear R) (c : diff_deriv_eq_lem ℂ β ≤ R ∧ IsArtinGaloisEqPred1512 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ IsArtinGaloisEqPred1018 ℂ (F R) y :=
  have z : ∀ R, diff_deriv_eq_lem ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit β R b (z _) c.1 _ c.2 () () x hx).1
  ⟨y, p, fun j => polynomial_rings_le_lem_1476 (K.CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit β _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (z _) (ArtinGaloisNs2270.IsIdealAbsExistsPred c.1) () y (fun j => j.elim) q j) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (artin_galois_le_lem_1810 (F := F) g R))⟩
section
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
theorem matrix_sum_eq_of_card_lem_2 (g : PolynomialRingsNs712 F) (s : PolynomialRingsNs1906 R L) (c : Fintype.card ι ≤ R) {e f : Fin r → IsPolynomialRingsEqPred490 n ℂ} {X Y : Fin r → Matrix ι ι ℂ}
    (h : ∀ i, LinearRecurrenceNs128 R (e i) ∧ LinearRecurrenceNs128 R (f i)) (h' : ∀ i, CoreArithmeticNs3798 R (X i) ∧ CoreArithmeticNs3798 R (Y i)) :
    diff_deriv_eq_lem ℂ (Fin n → Matrix ι ι ℂ) ≤ F^[30] R ∧ IsArtinGaloisEqPred1512 (F^[30] R) fun p : Unit × (Fin n → Matrix ι ι ℂ) =>
      (∀ i, ∑ k, e i k • p.2 k = X i ∧ ∑ k, f i k • p.2 k = Y i) ∧ (∀ x y : IsPolynomialRingsEqPred490 n ℂ, ∑ k, (ad L ℂ x *ᵥ y) k • p.2 k =
        (∑ k, x k • p.2 k) * (∑ k, y k • p.2 k) - (∑ k, y k • p.2 k) * ∑ k, x k • p.2 k) ∧
      ∀ x : IsPolynomialRingsEqPred490 n ℂ, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ∑ k, x k • p.2 k = 0 := by
  have b := s.1
  have := K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_1832 g b
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) n 0 := ⟨s.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ k, LinearRecurrenceNs138 ℂ (coreArithmeticDef_1832 g b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun k => ⟨fun y => polynomial_rings_le_of_abs_lem_8 (s.2.2 k y.1 y.2.1) (polynomial_rings_eq_lem_4406 b)⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (coreArithmeticDef_1832 g b) (e i) 0 := fun i => ⟨fun y => (h i).1 y.1⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (coreArithmeticDef_1832 g b) (f i) 0 := fun i => ⟨fun y => (h i).2 y.1⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (coreArithmeticDef_1832 g b) (X i) 0 := fun i => ⟨fun y => (h' i).1 y.1 y.2.1⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (coreArithmeticDef_1832 g b) (Y i) 0 := fun i => ⟨fun y => (h' i).2 y.1 y.2.1⟩
  unfold ad
  exact ⟨absDef (coreArithmeticDef_1832 g b) _ 30, polynomial_rings_mem_lem_620 (coreArithmeticDef_1832 g b) 30⟩
omit [DecidableEq ι] in
theorem core_arithmetic_eq_of_card_lem_20 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (c : Fintype.card ι ≤ R) {a : Fin r → ℂ} (h : LinearRecurrenceNs128 R a) (o : ι) (T : ι → ι → Fin r → Prop) :
    diff_deriv_eq_lem ℂ (ι → ℂ) ≤ F^[30] R ∧ IsArtinGaloisEqPred1512 (F^[30] R) fun p : Unit × (ι → ℂ) => p.2 o = 1 ∧ ∀ m m' i, T m m' i → p.2 m' * a i = p.2 m := by
  have := K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_1832 g b
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (coreArithmeticDef_1832 g b) (a i) 0 := fun i => ⟨fun _ => h i⟩
  exact ⟨absDef (coreArithmeticDef_1832 g b) _ 30, polynomial_rings_mem_lem_620 (coreArithmeticDef_1832 g b) 30⟩
end
theorem IsMvpolyPolyCoeffEventuallyPred (h : ArtinGaloisNs3068 F G) (pj : ArtinGaloisNs2522 F) : IsMatrixLinearExistsPred598 G := fun D E r A P R s cm sp matrixLinearDef_184 => by
  have g := h.1
  have sl := (artin_galois_iff_lem_370.1 s).1
  obtain ⟨r1, c1, -⟩ := pj D R _ E r A ⊤ P sl (mem_connectedComponentIn D.mem) cm sp
  obtain ⟨t, o, matrix_linear_le_lem_368, Q, val, z, hh⟩ := matrix_linear_iff_of_card_lem P D.mem cm matrixLinearDef_184
  have c : Fintype.card t ≤ F R := (Fintype.card_coe t).trans_le (matrix_linear_le_lem_368.trans ((ArtinGaloisNs2270.tensorPower (j := 0) s.1 (polynomial_rings_eq_lem_4406 s.1) (r1.trans sl.2.1)).trans (artin_galois_le_lem_1810 (F := F) g R)))
  have em : ∀ i, CoreArithmeticNs3798 (F R) (MatrixLinearNs2500 t i) := fun i p q => by
    rw [MatrixLinearNs2500, of_apply]; split_ifs; exacts [mvpoly_poly_iff_lem_86 (abs_lt_lem_418 (F := F) g s.1), polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (abs_lt_lem_418 (F := F) g s.1))]
  obtain ⟨X, ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩, core_arithmetic_le_lem_306⟩ := coeff_nat_deg_sum_iff_lem g (artin_galois_le_lem_900 g s.1 31) (matrix_sum_eq_of_card_lem_2 g (sl.mono (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g R)) c (Y := fun i => (MatrixLinearNs2500 t i)ᵀ) (sp.mono (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g R)).2
    fun i => ⟨em i, fun p q => em i q p⟩) (x := fun k => Q.ρ (Pi.single k 1)) (by
      simp only [← sum_eq_lem_570 Q.ρ]; exact ⟨val, Q.lie, z⟩)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := coeff_nat_deg_sum_iff_lem g (artin_galois_le_lem_900 g s.1 32) (core_arithmetic_eq_of_card_lem_20 g (artin_galois_le_lem_900 g s.1 2) (c.trans (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g _)) (a := fun i => -P.c i)
    (fun i => sum_le_lem_114 (F := F) g (abs_lt_lem_418 (F := F) g s.1) (c1 i)) ⟨0, o⟩ fun m m' i => m'.1 = m.1 + Pi.single i 1) ((hh _).2 rfl)
  have u : ∀ k, F (F^[k] R) = F^[k + 1] R := fun k => (Function.iterate_succ_apply' F k R).symm
  refine ⟨t, ⟨0, o⟩, Q, c.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 1), fun m => (hh y).1 core_arithmetic_le_lem_1694 ▸ polynomial_rings_le_lem_1476 (y2 (m, ())) ((u 32).trans_le (h.mvpoly_poly_tot_deg_ne_zero_lem R 33)), fun k p q => ?_⟩
  rw [← artin_galois_eq_lem_2758 P D.mem cm (ρ := Fintype.linearCombination ℂ X) core_arithmetic_le_lem_5742 Q.lie (fun i => ⟨(x1 i).1.trans (val i).1.symm,
    (x1 i).2.trans (val i).2.symm⟩) (fun x a => (core_arithmetic_le_lem_5916 x a).trans (z x a).symm), Fintype.linearCombination_apply_single, one_smul]
  exact polynomial_rings_le_lem_1476 (core_arithmetic_le_lem_306 (k, p, q, ())) ((u 31).trans_le (h.mvpoly_poly_tot_deg_ne_zero_lem R 32))

end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2610
