import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.MatrixLinear.ArtinGaloisNs164PolynomialRingsEq
set_option autoImplicit false

open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open Fintype (card)
open scoped Classical
noncomputable section
namespace MatrixLinearNs2212.K
namespace ArtinGaloisNs164
variable {σ τ : Type} {g : ℕ}
theorem mvpoly_poly_eq_lem_1844 {P : MvPolynomial σ ArtinGaloisStruct462} (h : PolynomialRingsNs8 g P) (o : 1 ≤ g) (i : σ) : PolynomialRingsNs8 (g + 1) (X i * P) :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := h.1; omega), fun m => by
    rw [coeff_X_mul']
    split_ifs
    exacts [(h.2 _).mono g.le_succ, artin_galois_eq_zero_lem_864 (by omega)]⟩
theorem abelian_heights_le_lem_14 (g : ℕ) : (g + 1) * (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ {j}, PolynomialRingsNs1172.Le j (PolynomialRingsNs1172.T 0 (U 0 g)) g := .coreArithmeticDef_56 ((core_arithmetic_le_lem_1462 0 g).trans (PolynomialRingsNs1172.core_arithmetic_le_lem_3080 0 _))
  core_arithmetic_le_lem_5758 0 5 (.add (.mul (.add x .abelian_heights_le_lem_14) (.pow (.add x .abelian_heights_le_lem_14) x)) (.add (.add x x) .abelian_heights_le_lem_14))

theorem ideal_mem_of_mvpoly_poly_lem_26 (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (h_step_hyp_17284 : IsIdealSubmodulePrimeExistsPred) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) [Fintype σ] [Fintype τ] (a : card σ ≤ g) (b : card τ ≤ g) (H : σ → MvPolynomial τ ArtinGaloisStruct462)
    (d : ∀ l, (H l).totalDegree ≤ g) (p : Ideal (MvPolynomial τ ArtinGaloisStruct462)) [p.IsPrime] (hH : ∀ l, H l ∈ p)
    (polynomial_rings_eq_lem : ∀ p' : Ideal (MvPolynomial τ ArtinGaloisStruct462), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') : ArtinGaloisNs120 (U 11 g) p := by
  obtain ⟨K, _, _, cl, -, -, un, -⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisStruct462 ArtinGaloisStruct462
  obtain ⟨q, hq, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := lift K H p hH polynomial_rings_eq_lem
  have n := abelian_heights_le_lem_14 g
  have s : ∀ l, card (H l).support ≤ (g + 1) ^ g := fun l =>
    (Fintype.card_coe _).trans_le ((card_supp_le_of_tot_deg_lem_6 (d l)).trans (Nat.pow_le_pow_right g.succ_pos b))
  have c : card (Σ l, (H l).support) ≤ g * (g + 1) ^ g := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => s l).trans (Nat.mul_le_mul_right _ a))
  rw [add_one_mul] at n
  have u : U 1 g ≤ U 1 (U 1 g) := core_arithmetic_le_lem_1462 _ _
  have mvpolyPolyIdealDef_138 : ∀ l, PolynomialRingsNs8 (U 1 (U 1 g)) (gen H l) := fun l =>
    ((matrix_linear_eq_of_mvpoly_poly_lem_274 K ((Σ l, (H l).support) ⊕ τ) (H l).support (U 1 g) (by have := s l; rw [Fintype.card_sum]; omega)).2.1 _ fun m =>
      (mvpoly_poly_eq_lem_1844 ((mvpoly_poly_le_of_deg_lem (g := g + 2) (by omega) (deg_le_lem_48 (by omega)) (((le_totalDegree m.2).trans (d l)).trans (by omega))).core_arithmetic_eq_lem_22754 (by omega)
        Sum.inr_injective) (by omega) _).mono (by omega)).1
  have k := (h_step_hyp_17284 K τ (Σ l, (H l).support) (U 1 (U 1 g)) (by omega) cl).1 {w | ∀ l, aeval w (gen H l) = 0}
    (fun u => algebraMap ArtinGaloisStruct462 K ((H u.1).coeff u.2)) un fun z z' e h l => (e _ (mvpolyPolyIdealDef_138 l)).1 (h l)
  simp only [Set.mem_setOf_eq, supp_coeff_eq_of_mvpoly_poly_lem_2] at k
  have e := (k.2 q (.inr hq)).1
  refine le_antisymm (fun P m => ideal_prime_eq_zero_lem (Ideal.span {P ∈ p | P.totalDegree ≤ U 11 g}) (fun f h μ => Ideal.subset_span ⟨core_arithmetic_exists_lem_182 f h.1 μ, ?_⟩)
    (e.le (witt_subspace_eq_lem_336 P m))) (Ideal.span_le.2 fun _ h => h.1)
  exact ((mvpoly_poly_lin_indep_iff_lem μ f).trans h.2).trans (MatrixLinearNs192 (MatrixLinearNs192 (c := 2) le_rfl))
end ArtinGaloisNs164
open ArtinGaloisNs164
theorem artin_galois_eq_lem_8982 (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (cmp : IsMatrixLinearEqPred1446) (h_step_hyp_17284 : IsIdealSubmodulePrimeExistsPred) (h_step_hyp_45510 : IsMvpolyPolyIdealExistsPred58) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) : IsArtinGaloisMemPred30 := fun K σ κ _ _ _ _ g c a y i => by
  have n := (Nat.le_add_left _ _).trans (abelian_heights_le_lem_14 g)
  have c' : card (κ ⊕ σ) ≤ g := by rw [Fintype.card_sum]; omega
  have : (polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim y a)).IsPrime := RingHom.ker_isPrime _
  refine ⟨fun h => ?_, fun h => ?_, fun h r l m => ?_⟩
  · choose H H0 CoreArithmeticNs2000 MatrixLinearNs2648 using fun l => (h l).2
    obtain ⟨L, _, _, -, _, _, -, gp⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisStruct462 K
    have ev : ∀ f, aeval (algebraMap K L ∘ Sum.elim y a) f = 0 ↔ aeval (Sum.elim y a) f = (0 : K) := fun f : MvPolynomial (κ ⊕ σ) ArtinGaloisStruct462 => by
      rw [show aeval (algebraMap K L ∘ Sum.elim y a) f = algebraMap K L (aeval (Sum.elim y a) f) from aeval_algebraMap_apply L _ f, map_eq_zero]
    have mvpolyPolyIdealDef_138 : ∀ l, PolynomialRingsNs8 (U 1 g) (rename (IsCoreArithmeticEqPred l) (map (algebraMap ℤ ArtinGaloisStruct462) (H l))) := fun l =>
      (((matrix_linear_eq_of_mvpoly_poly_lem_274 K (Option κ) Empty (g + 1) (by simp; omega)).2.2.1 _ (artin_galois_le_lem_50 g.le_succ (CoreArithmeticNs2000 l))).mono (by omega)).core_arithmetic_eq_lem_22754 (by omega) (mvpoly_poly_inj_lt_lem_4 l)
    obtain ⟨p, pp, s, le, hp⟩ := cmp L (κ ⊕ σ) Empty (U 1 g) (by rw [Fintype.card_empty]; omega)
      {w | ∀ l, aeval w (rename (IsCoreArithmeticEqPred l) (map (algebraMap ℤ ArtinGaloisStruct462) (H l))) = 0} (algebraMap K L ∘ Sum.elim y a)
      (fun z z' e h l => (e _ (mvpolyPolyIdealDef_138 l)).1 (h l)) fun l => (ev _).2 ((matrix_linear_eq_of_mvpoly_poly_lem_276 _ l _).trans ((aeval_map_algebraMap ArtinGaloisStruct462 _ _).trans (MatrixLinearNs2648 l)))
    obtain ⟨z, rfl⟩ := (gp _).1 p pp
    have e : polyIdealPrimeDef ArtinGaloisStruct462 z = polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim y a) := le_antisymm (fun f m => (ev f).1 (le m)) (ArtinGaloisNs164.min (z := Sum.elim y a) i
      (H := fun l => map (algebraMap ℤ ArtinGaloisStruct462) (H l))
      (fun l e => H0 l (map_injective _ (algebraMap ℤ ArtinGaloisStruct462).injective_int (e.trans (map_zero _).symm))) (polyIdealPrimeDef ArtinGaloisStruct462 z) (hp z (CoreArithmeticNs4008.self z))
      fun f m => (ev f).1 (le m))
    have u : U 1 g ≤ U 20 (U 1 g) := core_arithmetic_le_lem_1462 _ _
    exact ((h_step_hyp_45510 K (κ ⊕ σ) σ (U 20 (U 1 g)) (by omega)).1 (Sum.elim y a) a ⟨by omega, e ▸ s⟩
      fun l => artin_galois_eq_lem_7196 (Sum.elim y a) (by omega) (.inr l)).mono (MatrixLinearNs192 (MatrixLinearNs192 (c := 21) le_rfl))
  · choose H H0 CoreArithmeticNs3214 MatrixLinearNs2648 using h
    have u : U 1 g ≤ U 11 g := core_arithmetic_le_lem_1444
    exact ((h_step_hyp_45510 K (κ ⊕ σ) σ (U 11 g) (by omega)).2.2.2.1 (Sum.elim y a) .inr (ideal_mem_of_mvpoly_poly_lem_26 matrix_linear_eq_of_mvpoly_poly_lem_274 h_step_hyp_17284 matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) c' (fun l => rename (IsCoreArithmeticEqPred l) (H l))
      (fun l => (totalDegree_rename_le _ _).trans (CoreArithmeticNs3214 l)) _ (fun l => (matrix_linear_eq_of_mvpoly_poly_lem_276 _ l _).trans (MatrixLinearNs2648 l))
        fun p _ hH le => ArtinGaloisNs164.min (z := Sum.elim y a) i H0 p hH le)).mono (MatrixLinearNs192 le_rfl)
  · have s := (h_step_hyp_45510 K σ (Option κ) (U 1 g) (by rw [Fintype.card_option]; omega)).1 a (fun o => o.elim (a l) y) (h.mono (by omega)) (by
      rintro (_ | t)
      · exact artin_galois_eq_lem_7196 a (by omega) l
      · obtain ⟨j, e⟩ := r ⟨t, rfl⟩
        have := artin_galois_eq_lem_7196 a (g := U 1 g) (by omega) j
        rw [e] at this
        exact this)
    refine ⟨(by omega : card κ ≤ U 1 g).trans core_arithmetic_le_lem_1444, artin_galois_le_lem_988 (g := U 1 (U 35 (U 1 g))) (MatrixLinearNs192 (MatrixLinearNs192 (c := 36) le_rfl))
      ((matrix_linear_eq_of_mvpoly_poly_lem_274 K (Option κ) Empty (U 35 (U 1 g)) (by simpa using s.1)).2.2.2.2.2.1 _ (by_contra fun z => ?_))⟩
    refine (i.option_iff_transcendental (a l)).1 (algebraicIndependent_iff.2 fun P e => ?_) (isAlgebraic_adjoin_iff.1 (artin_galois_iff_lem_194.1 m))
    exact s.2.le (J := ⊥) (fun P e mvpolyPolyIdealDef_138 => by_contra fun n => z ⟨P, n, mvpolyPolyIdealDef_138, e⟩) e

end MatrixLinearNs2212.K
