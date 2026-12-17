import Proofs.MvPolynomial.MvpolyPrimeLog8

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 MvPolynomial

def mvpolyDef_183 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def mvpolyDef_207 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def mvpolyDef_79 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def mvpolyDef_137 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem aeval_eq_of_mvpoly_lem_47 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    mvpolyDef_183 a b c e F = aeval (mvpolyDef_207 a b c e) F := rfl

private theorem aeval_eval_eq_of_mvpoly_lem_59 (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eq_of_mvpoly_lem_96 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    aux_sym_2598 (mvpolyDef_183 a b c e F) x y = aux_sym_2598 F (a * x + b * y) (c * x + e * y) := by
  unfold aux_sym_2598
  have aux_sym_6589 : (fun l => eval ![x, y] (mvpolyDef_207 a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [mvpolyDef_207]
  rw [aeval_eq_of_mvpoly_lem_47, aeval_eval_eq_of_mvpoly_lem_59, aux_sym_6589]

private theorem aux_lem_32820 {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem aeval_eq_of_mvpoly_lem_150 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (mvpolyDef_183 a b c e F) = aeval (mvpolyDef_79 a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (mvpolyDef_207 a b c e i) = mvpolyDef_79 a b c e i := by
    intro i
    fin_cases i <;> simp [mvpolyDef_207, mvpolyDef_79]
  rw [aeval_eq_of_mvpoly_lem_47]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem of_mvpoly_lem_177 {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (aux_sym_6395 : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : AuxNs477 d F) : AuxNs477 d (mvpolyDef_183 a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have aux_sym_6589 : ∀ i, (mvpolyDef_207 a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (mvpolyDef_207 a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) aux_sym_6589
    rw [one_mul] at h
    rw [aeval_eq_of_mvpoly_lem_47, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases aux_sym_6395 with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (mvpolyDef_79 a b c e) (aeval (mvpolyDef_137 a b c e) p) = p := by
      have h : (aeval (mvpolyDef_79 a b c e)).comp (aeval (mvpolyDef_137 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mvpolyDef_79 a b c e) (aeval (mvpolyDef_137 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvpolyDef_79, mvpolyDef_137, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mvpolyDef_79 a b c e) (aeval (mvpolyDef_137 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvpolyDef_79, mvpolyDef_137, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (mvpolyDef_137 a b c e) (aeval (mvpolyDef_79 a b c e) p) = p := by
      have h : (aeval (mvpolyDef_137 a b c e)).comp (aeval (mvpolyDef_79 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mvpolyDef_137 a b c e) (aeval (mvpolyDef_79 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvpolyDef_79, mvpolyDef_137, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mvpolyDef_137 a b c e) (aeval (mvpolyDef_79 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvpolyDef_79, mvpolyDef_137, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [aeval_eq_of_mvpoly_lem_150]
    exact aux_lem_32820 (aeval (mvpolyDef_79 a b c e)) (aeval (mvpolyDef_137 a b c e))
      e1 e2 hF.2

private theorem le_of_mvpoly_lem_34 (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ aux_sym_9593 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem coeff_sum_eq_of_mvpoly_lem_7 {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : aux_sym_9593 p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold aux_sym_9593
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem le_of_mvpoly_lem_83 (p q : MvPolynomial (Fin 2) ℤ) : aux_sym_9593 (p + q) ≤ aux_sym_9593 p + aux_sym_9593 q := by
  rw [coeff_sum_eq_of_mvpoly_lem_7 (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_sum_eq_of_mvpoly_lem_7 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_sum_eq_of_mvpoly_lem_7 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem sum_le_of_mvpoly_finset_lem_3 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    aux_sym_9593 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_9593 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_9593]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_83 _ _).trans (add_le_add le_rfl ih)

private theorem aux_le_lem_7315 (s : Fin 2 →₀ ℕ) (c : ℤ) : aux_sym_9593 (monomial s c) ≤ |(c : ℝ)| := by
  rw [coeff_sum_eq_of_mvpoly_lem_7 MvPolynomial.support_monomial_subset]
  simp

private theorem le_of_mvpoly_lem_109 (p q : MvPolynomial (Fin 2) ℤ) : aux_sym_9593 (p * q) ≤ aux_sym_9593 p * aux_sym_9593 q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc aux_sym_9593 (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, aux_sym_9593 (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (sum_le_of_mvpoly_finset_lem_3 _ _).trans (Finset.sum_le_sum fun i _ => sum_le_of_mvpoly_finset_lem_3 _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (aux_le_lem_7315 _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = aux_sym_9593 p * aux_sym_9593 q := by simp only [aux_sym_9593, Finset.sum_mul_sum]

private theorem mvpoly_le_lem_100 : aux_sym_9593 (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (aux_le_lem_7315 _ _).trans (by simp)

private theorem le_of_mvpoly_lem_149 (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : aux_sym_9593 (p ^ k) ≤ aux_sym_9593 p ^ k := by
  induction k with
  | zero => simpa using mvpoly_le_lem_100
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_109 _ _).trans (mul_le_mul_of_nonneg_right ih (le_of_mvpoly_lem_34 _))

private theorem prod_le_of_mvpoly_finset_lem_9 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    aux_sym_9593 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, aux_sym_9593 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_le_lem_100
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (le_of_mvpoly_lem_109 _ _).trans (mul_le_mul_of_nonneg_left ih (le_of_mvpoly_lem_34 _))

private theorem le_of_mvpoly_lem_71 (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : aux_sym_9593 (C c * p) ≤ |(c : ℝ)| * aux_sym_9593 p
    :=
  (le_of_mvpoly_lem_109 _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact aux_le_lem_7315 _ _)
      (le_of_mvpoly_lem_34 _))

private theorem mvpoly_le_lem_45 (a b : ℤ) :
    aux_sym_9593 (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (le_of_mvpoly_lem_83 _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact aux_le_lem_7315 _ _

theorem le_of_mvpoly_lem_45 {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    aux_sym_9593 (mvpolyDef_183 a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * aux_sym_9593 F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have aux_sym_6589 : ∀ i, aux_sym_9593 (mvpolyDef_207 a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (mvpoly_le_lem_45 a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (mvpoly_le_lem_45 c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : mvpolyDef_183 a b c e F =
      ∑ m ∈ F.support, aeval (mvpolyDef_207 a b c e) (monomial m (F.coeff m)) := by
    rw [aeval_eq_of_mvpoly_lem_47]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (sum_le_of_mvpoly_finset_lem_3 _ _).trans ?_
  rw [aux_sym_9593, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have aux_sym_8921 : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have aux_sym_8200 : aux_sym_9593 (m.prod fun i k => mvpolyDef_207 a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (prod_le_of_mvpoly_finset_lem_9 _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => le_of_mvpoly_lem_34 _)
      (fun i _ => (le_of_mvpoly_lem_149 _ _).trans (pow_le_pow_left₀ (le_of_mvpoly_lem_34 _) (aux_sym_6589 i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (le_of_mvpoly_lem_71 _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left aux_sym_8200 (abs_nonneg _)

end aux_sym_4781.AuxNs6450
