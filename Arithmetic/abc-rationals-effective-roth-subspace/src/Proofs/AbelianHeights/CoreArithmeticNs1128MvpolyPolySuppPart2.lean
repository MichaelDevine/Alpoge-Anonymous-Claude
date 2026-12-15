import Proofs.CoreArithmetic.CoreArithmeticNs1128CoreArithmeticEqPart5
import Proofs.PolynomialRings.PolynomialRingsIntegerNsIntegerAbsLe2418
import Proofs.AbelianHeights.HeightsProdEq206

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.PolynomialRingsIntegerNs _root_.AbcStatement
  NumberField Height MvPolynomial Module

private def mvpolyPolySuppDef_64 {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : mvpolyPolySuppDef_64 P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  set S := P.support ∪ Q.support
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (P + Q) (support_add), coeff_sum_mem_of_mvpoly_poly_lem_74 P Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_74 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem sum_le_of_mvpoly_poly_lem_10 {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ s ∈ S, f s) ≤ ∑ s ∈ S, mvpolyPolySuppDef_64 (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_64]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (by linarith)

private theorem mvpoly_poly_supp_eq_zero_lem_20 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    mvpolyPolySuppDef_64 (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [mvpolyPolySuppDef_64, hc]
  · simp [mvpolyPolySuppDef_64, support_monomial, hc, coeff_monomial]

private theorem abelian_heights_le_of_mvpoly_poly_lem_32 {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (PolynomialRingsIntegerNs.IsMvpolyPolySuppLePred20 D b) ≤ mvpolyPolySuppDef_64 b := by
  classical
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, mvpoly_poly_supp_eq_zero_lem_20]

private theorem log_height_sum_le_lem_36 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (AbelianHeightsNs312.Heights.log_height_sum_le_lem_16 (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem log_height_finrank_le_lem_36 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) (polynomial_rings_eq_lem_1442 : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => PolynomialRingsIntegerNs.IsMvpolyPolySuppLePred20 g (![p, q] j)
  have hb : ∀ j, Bounded2 g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (PolynomialRingsIntegerNs.witt_subspace_prop_of_mvpoly_poly_lem_220 fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have zmodDef_48 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, PolynomialRingsIntegerNs.witt_subspace_eq_of_mvpoly_poly_lem_488]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (abelian_heights_le_of_mvpoly_poly_lem_32 g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold mvpolyPolySuppDef_64
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := PolynomialRingsIntegerNs.finrank_le_of_mvpoly_poly_lem_10 (F := F) h (one_le_pow₀
      (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have h_log_le_hyp_1030 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (log_height_sum_le_lem_36 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff polynomial_rings_eq_lem_1442, mul_comm, hx]
  rw [zmodDef_48] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem core_arithmetic_le_lem_4888 (a b : ℕ) : b ≤ coreArithmeticDef_1626 a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem abelian_heights_le_lem_134 : IsCoreArithmeticEqPred1036 := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, polynomial_rings_eq_lem_1442, hx⟩
  have coreArithmeticDef_2274 : ∀ b, id b ≤ G b := fun b => (core_arithmetic_le_lem_4888 a b).trans (hs.1.2 b)
  have h_le_hyp_13138 : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_finrank_le_lem_36 w hp hq polynomial_rings_eq_lem_1442 hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg h_log_eq_hyp_6) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right h_le_hyp_13138 (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
