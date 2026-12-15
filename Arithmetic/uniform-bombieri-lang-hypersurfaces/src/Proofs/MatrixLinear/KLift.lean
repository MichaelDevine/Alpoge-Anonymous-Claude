import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.PolynomialRings.CoreArithmeticNs2716ArtinGaloisEq
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial hiding funext
open ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964
open Fintype (card)
open scoped Classical
noncomputable section
namespace MatrixLinearNs2212.K

namespace CoreArithmeticNs2716
variable {K ι : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {g : ℕ}
theorem lift {f : MvPolynomial ι K} (d : f.totalDegree ≤ g) (h : ∀ m, ∃ c, MatrixLinearNs1586 g c ∧ algebraMap ArtinGaloisStruct462 K c = f.coeff m) :
    ∃ P, PolynomialRingsNs8 g P ∧ map (algebraMap ArtinGaloisStruct462 K) P = f := by
  choose c c1 c2 using h
  obtain ⟨P, rfl⟩ : ∃ P, map (algebraMap ArtinGaloisStruct462 K) P = f := ⟨∑ m ∈ f.support, monomial m (c m), by
    simp only [map_sum, map_monomial, c2]
    exact f.as_sum.symm⟩
  refine ⟨P, ⟨le_of_eq_of_le ?_ d, fun m => ?_⟩, rfl⟩
  · rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap ArtinGaloisStruct462 K).injective]
  · rw [← (algebraMap ArtinGaloisStruct462 K).injective ((c2 m).trans (coeff_map _ _ _))]
    exact c1 m
theorem matrix_linear_exists_of_poly_lem (artinGaloisDef_1474 : PolynomialRingsNs2020) (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (hK : IsAlgClosed K) {x : K} (h : PureShimuraBounds.K.PolynomialRingsNs1070.CoreArithmeticNs2716.ArtinGaloisNs912 g x) : ∃ c, MatrixLinearNs1586 (U (1 + 1) g) c ∧ algebraMap ArtinGaloisStruct462 K c = x := by
  obtain ⟨P, p, z, t, n⟩ := h
  have b := core_arithmetic_le_lem_4548 0 g
  obtain ⟨P, q, rfl⟩ := lift (ι := Empty ⊕ Unit) (g := U 1 g) (f := P) (p.1.trans (core_arithmetic_le_lem_1462 1 g)) fun m =>
    ((artinGaloisDef_1474 K Empty Empty g (Nat.zero_le g) hK).2.2.2.1 _ (p.2 m)).imp fun _ u => ⟨u.1.mono (le_trans (by omega) b), u.2⟩
  have e : ∀ y : K, PureShimuraBounds.ev ((), y) (map (algebraMap ArtinGaloisStruct462 K) P) = aeval (fun _ : Unit => y) (rename (fun _ => ()) P) := fun y =>
    ((eval_map _ _ _).trans (congrArg (aeval · P) (funext (Sum.rec (fun e => e.elim) fun _ => rfl)))).trans (aeval_rename _ _ _).symm
  rw [e] at z n
  have o : rename (fun _ => ()) P ≠ 0 := fun u => n (by rw [u, map_zero])
  have a : IsAlgebraic ArtinGaloisStruct462 x := by_contra fun u => o (algebraicIndependent_iff.1
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 u) _ z)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one ArtinGaloisStruct462 x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [← core_arithmetic_le_lem_4544 1 1 g]
  refine ⟨c, (matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 Unit Empty (U 1 g) (le_trans (show 1 + 0 ≤ _ by omega) b)).2.2.2.2.2.1 (fun _ => c)
    ⟨_, o, q.core_arithmetic_eq_lem_22754 (le_trans (by omega) b) ?_, ?_⟩, rfl⟩
  · rintro (e | _) (e' | _) -
    exacts [e.elim, e.elim, e'.elim, rfl]
  · exact (map_eq_zero (algebraMap ArtinGaloisStruct462 K)).1 ((aeval_algebraMap_apply K (fun _ : Unit => c) _).symm.trans z)
end CoreArithmeticNs2716
open CoreArithmeticNs2716
theorem matrix_linear_eq_lem_418 (artinGaloisDef_1474 : PolynomialRingsNs2020) (matrixMatrixDef_114 : MatrixLinearNs502) (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) : IsIdealSubmodulePrimeExistsPred := fun K σ κ _ _ _ _ g hc hK => by
  have b := core_arithmetic_le_lem_4548 0 g
  refine ⟨fun S a un polynomial_rings_prop_lem_664 => ?_, fun V polynomial_rings_prop_lem_664 => le_antisymm ((PureShimuraBounds.K.PolynomialRingsNs1070.matrixDef_12 V).trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 fun _ => And.left)⟩
  swap
  · rintro c ⟨i, Z, e, u⟩
    obtain ⟨c', n, matrix_linear_le_lem_2338⟩ := (matrixMatrixDef_114 ArtinGaloisStruct462 σ Empty (U 1 g) (le_trans (show card σ + 0 ≤ _ by omega) b) inferInstance).2.1 c
    have m : c' ∈ V := polynomial_rings_prop_lem_664 c c' (matrix_linear_le_lem_2338.norm_sum_le_lem (core_arithmetic_le_lem_1462 1 g)) e.1
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by simpa only [aeval_X] using matrix_linear_le_lem_2338 (X j) (mvpoly_poly_eq_lem_2430 (le_trans (by omega) b) j)
    rw [← u ((c' i)⁻¹ • c') ⟨V.smul_mem _ m, inv_mul_cancel₀ fun y => one_ne_zero (e.2.1.symm.trans ((z i).2 y)),
      fun j y => mul_eq_zero_of_right _ ((z j).1 (e.2.2 j y))⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, fun j => (n j).mono (MatrixLinearNs192 le_rfl)⟩)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  have hc' : card (κ ⊕ σ) + card Empty ≤ g := show card (κ ⊕ σ) + 0 ≤ g by rw [Fintype.card_sum]; omega
  have n := (matrix_linear_eq_of_mvpoly_poly_lem_274 K (κ ⊕ σ) Empty g hc').2.2.2.1
  have artin_galois_mem_lem_526 := Set.finite_of_encard_le_coe n
  rw [artin_galois_mem_lem_526.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  obtain ⟨x1, -, core_arithmetic_le_lem_5742, -, -, core_arithmetic_le_lem_5916⟩ := artinGaloisDef_1474 K (κ ⊕ σ) Empty g hc' hK
  obtain ⟨φ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ φ : MvPolynomial (κ ⊕ σ) ArtinGaloisStruct462 → MvPolynomial σ K, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ (x : σ → K) P, aeval x (φ P) = aeval (Sum.elim a x) P :=
    ⟨fun P => aeval (Sum.elim (fun i => C (a i)) X) (map (algebraMap ArtinGaloisStruct462 K) P), fun P => (PureShimuraBounds.K.PolynomialRingsNs1070.tot_deg_le_of_mvpoly_poly_lem_108 (Sum.rec
      (fun _ => (totalDegree_C _).trans_le zero_le_one) fun _ => (totalDegree_X _).le) _).trans (Finset.sup_mono (support_map_subset _ _)),
      fun x P => (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap K _ P).trans
        (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun _ => aeval_X _ _))))⟩
  have l : g ≤ U 2 g := core_arithmetic_le_lem_1462 2 g
  have polynomial_rings_eq_lem_4406 : 65536 ≤ U 2 g := le_add_self.trans (core_arithmetic_le_lem_4548 1 g)
  obtain ⟨c1, c2⟩ := PureShimuraBounds.K.PolynomialRingsNs1070.CoreArithmeticNs2716.matrix_linear_prop_of_matrix_lem (R := U 2 g) (S := {x | Sum.elim a x ∈ S}) (𝓕 := artin_galois_mem_lem_526.toFinset.image φ) polynomial_rings_eq_lem_4406 ((le_self_add.trans hc).trans l)
    (fun x u x' v => polynomial_rings_prop_lem_664 _ _ (fun P p => by simpa only [core_arithmetic_exists_lem_182] using v _ (Finset.mem_image_of_mem _ (artin_galois_mem_lem_526.mem_toFinset.2 p))) u)
    (Finset.forall_mem_image.2 fun P p => (witt_subspace_eq_lem_336 P).trans ((artin_galois_mem_lem_526.mem_toFinset.1 p).1.trans l)) (Finset.card_image_le.trans (n.trans core_arithmetic_le_lem_1444))
  have matrix_linear_lt_lem_352 : PureShimuraBounds.A 4 (U 2 g) ≤ U 9 g := (core_arithmetic_le_lem_3202 (k := 4) (c := 2) le_rfl).trans core_arithmetic_le_lem_1444
  have t8 : PureShimuraBounds.A 8 (U 2 g) ≤ U 10 g := core_arithmetic_le_lem_3202 (k := 8) (c := 2) le_rfl
  refine ⟨c1.trans matrix_linear_lt_lem_352, fun q u => ⟨ArtinGaloisNs120.mono (c2 q u).1 matrix_linear_lt_lem_352, fun em => le_antisymm (((c2 q u).2 x1 (core_arithmetic_le_lem_5742 un) ?_).trans
    (Ideal.span_mono fun f m => ⟨m.1, lift (m.2.1.trans (t8.trans core_arithmetic_le_lem_1444)) fun i => (m.2.2 i).elim
      (fun z => ⟨0, artin_galois_eq_zero_lem_864 (le_trans (by omega) (core_arithmetic_le_lem_4548 14 g)), (map_zero _).trans z.symm⟩) fun z =>
        (matrix_linear_exists_of_poly_lem artinGaloisDef_1474 matrix_linear_eq_of_mvpoly_poly_lem_274 hK z).imp fun _ y => ⟨y.1.mono (MatrixLinearNs192 t8), y.2⟩⟩)) (Ideal.span_le.2 fun _ => And.left)⟩⟩
  refine PureShimuraBounds.K.PolynomialRingsNs1070.CoreArithmeticNs2716.polynomial_rings_eq_of_inj_lem_30 (S := fun z : κ ⊕ σ → K => z ∈ S) (by omega) ((core_arithmetic_le_lem_5916 S).1 polynomial_rings_prop_lem_664) (fun t : Unit × (σ → K) => Sum.elim a t.2)
    (j := fun p : (κ ⊕ σ) × Unit => (p.1.elim em.elim' fun i => .inr (i, ()) : Empty ⊕ σ × Unit)) ?_ fun _ => funext ?_
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩ e
    exacts [em.elim i, em.elim i, em.elim j, congrArg (fun y => (Sum.inr y, ())) (Prod.mk.inj (Sum.inr.inj e)).1]
  · rintro ⟨i | i, _⟩
    exacts [em.elim i, rfl]
end MatrixLinearNs2212.K
