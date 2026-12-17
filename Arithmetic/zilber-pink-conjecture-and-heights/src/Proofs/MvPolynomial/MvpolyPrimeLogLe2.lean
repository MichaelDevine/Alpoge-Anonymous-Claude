import Proofs.MvPolynomial.MvpolyPrimeLog2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial

section Height

theorem aux_le_lem_8631 (a : ℤ) : 0 ≤ aux_sym_17 a := Real.log_nonneg (le_max_left _ _)

theorem aux_eq_zero_lem_1788 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : aux_sym_17 a = 0 := by
  unfold aux_sym_17
  rw [max_eq_left h, Real.log_one]

theorem aux_eq_lem_8884 (a : ℤ) : aux_sym_17 (-a) = aux_sym_17 a := by
  unfold aux_sym_17
  rw [Int.cast_neg, abs_neg]

theorem log_le_lem_56 (a b : ℤ) : aux_sym_17 (a + b) ≤ aux_sym_17 a + aux_sym_17 b + Real.log 2 := by
  unfold aux_sym_17
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem log_le_lem_287 (a b : ℤ) : aux_sym_17 (a - b) ≤ aux_sym_17 a + aux_sym_17 b + Real.log 2 := by
  rw [sub_eq_add_neg, ← aux_eq_lem_8884 b]
  exact log_le_lem_56 a (-b)

theorem mvpoly_coeff_eq_zero_lem_8 {σ : Type} (i j : σ) (m : σ →₀ ℕ) : aux_sym_17 ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply aux_eq_zero_lem_1788
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem mvpoly_coeff_eq_zero_lem_9 {σ : Type} (m : σ →₀ ℕ) : aux_sym_17 ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply aux_eq_zero_lem_1788
  rw [coeff_one]
  split_ifs <;> simp

theorem log_coeff_le_of_mvpoly_lem_5 {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    aux_sym_17 ((F - X i * X j).coeff m) ≤ aux_sym_17 (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := log_le_lem_287 (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [mvpoly_coeff_eq_zero_lem_8] at h
  linarith

theorem mvpoly_log_le_lem_3 {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    aux_sym_17 ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := log_le_lem_287 ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := log_le_lem_56 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [mvpoly_coeff_eq_zero_lem_8, mvpoly_coeff_eq_zero_lem_8] at h2
  rw [mvpoly_coeff_eq_zero_lem_9] at h1
  linarith

theorem mvpoly_le_lem_98 {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem coeff_finsupp_eq_of_mvpoly_lem_33 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (aux_sym_6521 : auxDef_1121 ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem eq_of_finsupp_lem_2 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (aux_sym_6521 : auxDef_1121 ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, aux_sym_6521, Finsupp.single_apply] using this

theorem aux_sym_4342 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : auxDef_1121 ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (eq_of_finsupp_lem_2 w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem coeff_le_of_mvpoly_lem_16 {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (aux_sym_5952 : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * aux_sym_17 (U.coeff a) ≤ J) (m : auxDef_1121 ι φ s →₀ ℕ) :
    (Q : ℝ) * aux_sym_17 ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases aux_sym_4342 w E U m with h | ⟨a, h⟩
  · rw [h, aux_eq_zero_lem_1788 (by simp), mul_zero]
    exact aux_sym_5952
  · rw [h]
    exact hU a

theorem mvpoly_le_lem_284 {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [coeff_finsupp_eq_of_mvpoly_lem_33]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem finsupp_sum_le_lem {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem finsupp_le_of_mvpoly_lem_3 (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ aux_sym_1547 w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem le_of_mvpoly_lem_126 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    aux_sym_1547 w U ≤ B * d := by
  unfold aux_sym_1547
  refine Finset.sup_le fun a ha => (finsupp_sum_le_lem w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem finsupp_aeval_lem_4 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem aeval_eq_of_mvpoly_lem_179 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : auxDef_1121 ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x aux_sym_6521 ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x aux_sym_6521 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aux_sym_6521 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [coeff_finsupp_eq_of_mvpoly_lem_33, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, finsupp_aeval_lem_4, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem aux_sym_5101 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section AuxNs4519

theorem aux_sym_420 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold aux_sym_10288
  rw [Nat.ceil_le]
  unfold aux_sym_6686
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem aux_le_lem_5000 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ aux_sym_1369 k := by
  unfold aux_sym_1369
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem aux_le_lem_3944 {k : ℕ} (hk : 1 ≤ k) : 2 ≤ aux_sym_1369 k := by
  unfold aux_sym_1369
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end AuxNs4519

section Values

theorem aux_eq_zero_lem_1923 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (aux_sym_10895 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (aux_sym_10895 : ℚ) -
      (aux_sym_10895 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (aux_sym_10895 : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem aux_eq_zero_lem_1054 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (aux_sym_10895 : ℤ) (hu : aux_sym_10895 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % aux_sym_10895 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % aux_sym_10895) / aux_sym_10895 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((aux_sym_10895 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have h_step_37499 : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / aux_sym_10895 = B
  push_cast
  rw [h_step_37499]
  field_simp
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem of_mvpoly_lem_166 {n s k aux_sym_10966 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (h_step_38694 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ aux_sym_10966)
    (hC : aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) (i : auxDef_12142 κ φ s) :
    AuxNs296 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (mvpolyDef_326 n k τ ρ u i) := by
  have h_step_17208 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h_step_35628 : 0 ≤ J := h_step_17208.trans h_step_38694
  have aux_sym_5417 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_step_46413 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_43526 : 3 * J ≤ (auxDef_12700 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold auxDef_12700
    push_cast
    nlinarith
  have h_step_42729 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left aux_sym_5417 h_step_17208).trans (by linarith)
  have h_step_29808 : ∀ l, aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2 := aux_sym_420 n k τ (fun l => (hC.1 l).2)
  have aux_sym_8921 := aux_le_lem_5000 hk hnk
  have h2 := aux_le_lem_3944 hk
  have h_step_36023 : ∀ P : MvPolynomial ι ℤ, AuxNs296 k aux_sym_10966 J P → ∀ a, (Q' : ℝ) * aux_sym_17 (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (aux_le_lem_8631 _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, AuxNs296 k aux_sym_10966 J P →
      (hom (φ := φ) (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) P) P).totalDegree ≤ aux_sym_1369 k ∧
      ∀ m, (Q' : ℝ) * aux_sym_17 ((hom (φ := φ) (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(mvpoly_le_lem_284 _ _ _ hP.1).trans ((Nat.add_le_add_left (le_of_mvpoly_lem_126 _ h_step_29808 _ hP.1) k).trans aux_sym_8921),
      coeff_le_of_mvpoly_lem_16 _ _ _ h_step_35628 (h_step_36023 P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show AuxNs296 (aux_sym_1369 k) Q' (auxDef_12700 k * J)
        (hom (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f)) (u j f) - X (aux_sym_1981 j f 0) * X (aux_sym_1981 j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvpoly_le_lem_98 _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (log_coeff_le_of_mvpoly_lem_5
        (hom (φ := φ) (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f)) (u j f)) (aux_sym_1981 j f 0) (aux_sym_1981 j f 1) m) h_step_17208
      have h4 := hc m
      nlinarith
    · show AuxNs296 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvpoly_le_lem_98 _ _).trans h2) ((mvpoly_le_lem_98 _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (mvpoly_log_le_lem_3
          (aux_sym_1981 j f 2 : auxDef_1121 ι φ s) aux_sym_6521 (aux_sym_1981 j f 3) (aux_sym_1981 j f 0) m) h_step_17208
        nlinarith

theorem aeval_eq_zero_of_mvpoly_prime_lem_2 {n s k aux_sym_10966 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) (i : auxDef_12142 κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvpolyDef_326 n k τ ρ u i) = 0 := by
  have aux_sym_2439 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : auxDef_1121 ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x aux_sym_6521 ^ aux_sym_10288 n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (aux_sym_6111 n k q J * aux_sym_10288 n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ aux_sym_6111 n k q J) ^ aux_sym_10288 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i)) = 0
    rw [aeval_eq_of_mvpoly_lem_179 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => finsupp_le_of_mvpoly_lem_3 _ _ ha), aux_sym_5101,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f)) (u j f) - X (aux_sym_1981 j f 0) * X (aux_sym_1981 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        aeval_eq_of_mvpoly_lem_179 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => finsupp_le_of_mvpoly_lem_3 _ _ ha), aux_sym_5101]
      exact aux_eq_zero_lem_1923 q (aux_sym_6111 n k q J) (aux_sym_9412 q z u j f) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f)) aux_sym_2439 _
    · show aeval x (X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact aux_eq_zero_lem_1054 q (aux_sym_6111 n k q J) (aux_sym_9412 q z u j f) aux_sym_2439 _ hu.ne'

theorem eval_eq_of_mvpoly_lem_17 {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (aux_sym_671 s j f) = eval z (u j f) := by
  rw [aux_sym_671, dif_pos hj]
  rfl

end Main

theorem aux_lem_23704 : mvpolyPrimeCardDef_2 := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ aux_sym_10966 Q' J z ρ u g τ γ q aux_sym_5952 aux_sym_9943 hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have h_step_38694 : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) aux_sym_5952
  exact ⟨fun i => ⟨of_mvpoly_lem_166 hk hnk h_step_38694 (by omega) hC i, aeval_eq_zero_of_mvpoly_prime_lem_2 q hq hC i⟩,
    fun j hj f => eval_eq_of_mvpoly_lem_17 z u hj f⟩

end aux_sym_5167.E.AuxNs5223
