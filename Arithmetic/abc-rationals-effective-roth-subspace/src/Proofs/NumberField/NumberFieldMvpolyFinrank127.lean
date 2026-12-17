import Proofs.General.AuxLemmas1345
import Proofs.NumberField.NumberFieldPlaceMvpolyLe71
import Proofs.Finset.FinsetSumProdEq5

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896 aux_sym_9190.AuxNs3432 _root_.aux_sym_4157
  NumberField Height MvPolynomial Module

private def coeffSumDef_11 {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem coeff_sum_eq_of_finset_lem_12 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : coeffSumDef_11 P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem aux_le_lem_4107 {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_11 (P + Q) ≤ coeffSumDef_11 P + coeffSumDef_11 Q := by
  classical
  set S := P.support ∪ Q.support
  rw [coeff_sum_eq_of_finset_lem_12 (P + Q) (support_add), coeff_sum_eq_of_finset_lem_12 P Finset.subset_union_left,
    coeff_sum_eq_of_finset_lem_12 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem sum_le_of_finset_lem_17 {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    coeffSumDef_11 (∑ s ∈ S, f s) ≤ ∑ s ∈ S, coeffSumDef_11 (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeffSumDef_11]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (aux_le_lem_4107 _ _).trans (by linarith)

private theorem aux_lem_20747 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffSumDef_11 (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [coeffSumDef_11, hc]
  · simp [coeffSumDef_11, support_monomial, hc, coeff_monomial]

private theorem le_of_mvpoly_lem_162 {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    coeffSumDef_11 (AuxNs3432.mvpolyCoeffFinsuppDef_8 D b) ≤ coeffSumDef_11 b := by
  classical
  refine (sum_le_of_finset_lem_17 _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, aux_lem_20747]

private theorem sum_le_lem_437 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (AuxNs3654.AuxNs1028.sum_le_lem_110 (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem aux_le_lem_4823 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : aux_sym_388 g p) (hq : aux_sym_388 g q) (aux_sym_2439 : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => AuxNs3432.mvpolyCoeffFinsuppDef_8 g (![p, q] j)
  have hb : ∀ j, aux_sym_388 g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (AuxNs3432.of_mvpoly_lem_277 fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have aux_sym_1515 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, AuxNs3432.option_eval_of_mvpoly_lem_2]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (le_of_mvpoly_lem_162 g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold coeffSumDef_11
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := AuxNs3432.finrank_le_of_mvpoly_coeff_lem (F := F) h (one_le_pow₀
      (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have h_step_47213 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (sum_le_lem_437 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff aux_sym_2439, mul_comm, hx]
  rw [aux_sym_1515] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem aux_le_lem_7571 (a b : ℕ) : b ≤ aux_sym_6031 a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem aux_lem_3496 : auxDef_4906 := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, aux_sym_2439, hx⟩
  have aux_sym_8526 : ∀ b, id b ≤ G b := fun b => (aux_le_lem_7571 a b).trans (hs.1.2 b)
  have h_step_47354 : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le aux_sym_8526 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := aux_le_lem_4823 w hp hq aux_sym_2439 hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg h_step_11388) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right h_step_47354 (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end aux_sym_4781.aux_sym_9190.aux_sym_2892
