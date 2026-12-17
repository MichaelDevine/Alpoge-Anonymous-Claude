import Proofs.MvPolynomial.MvpolyLogNnreal2

noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 MvPolynomial

section Height

private theorem aux_eq_zero_lem_1788 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : aux_sym_5167.aux_sym_17 a = 0 := by
  rw [aux_sym_5167.aux_sym_17, max_eq_left h, Real.log_one]

private theorem log_le_lem_56 (a b : ℤ) : aux_sym_5167.aux_sym_17 (a + b) ≤ aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem log_le_lem_287 (a b : ℤ) : aux_sym_5167.aux_sym_17 (a - b) ≤ aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b + Real.log 2 := by
  have h : aux_sym_5167.aux_sym_17 (-b) = aux_sym_5167.aux_sym_17 b := by rw [aux_sym_5167.aux_sym_17, aux_sym_5167.aux_sym_17, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact log_le_lem_56 a (-b)

variable {σ : Type}

private theorem mvpoly_coeff_eq_zero_lem_8 (i j : σ) (m : σ →₀ ℕ) :
    aux_sym_5167.aux_sym_17 ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply aux_eq_zero_lem_1788
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem mvpoly_coeff_eq_zero_lem_9 (m : σ →₀ ℕ) : aux_sym_5167.aux_sym_17 ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply aux_eq_zero_lem_1788
  rw [coeff_one]
  split_ifs <;> simp

private theorem log_coeff_le_of_mvpoly_lem_5 (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    aux_sym_5167.aux_sym_17 ((F - X i * X j).coeff m) ≤ aux_sym_5167.aux_sym_17 (F.coeff m) + Real.log 2 := by
  have h := log_le_lem_287 (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [mvpoly_coeff_eq_zero_lem_8, add_zero] at h
  rwa [coeff_sub]

private theorem mvpoly_log_le_lem_3 (a b c d : σ) (m : σ →₀ ℕ) :
    aux_sym_5167.aux_sym_17 ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := log_le_lem_287 ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := log_le_lem_56 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [mvpoly_coeff_eq_zero_lem_8, mvpoly_coeff_eq_zero_lem_8] at h2
  rw [mvpoly_coeff_eq_zero_lem_9] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem mvpoly_le_lem_98 (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem coeff_finsupp_eq_of_mvpoly_lem_28 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    aux_sym_45 (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X auxDef_3010 ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem aux_sym_481 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : auxDef_6520 ι φ s →₀ ℕ) :
    (aux_sym_45 w E U).coeff m = 0 ∨ ∃ a, (aux_sym_45 w E U).coeff m = U.coeff a := by
  classical
  unfold aux_sym_45
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (auxDef_3010 : auxDef_6520 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, auxDef_3010, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem mvpoly_le_lem_86 {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (aux_sym_45 (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [coeff_finsupp_eq_of_mvpoly_lem_28]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem le_of_mvpoly_lem_40 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : aux_sym_10427 w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem finsupp_aeval_lem_4 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem aeval_eq_lem_106 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : auxDef_6520 ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x auxDef_3010 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (aux_sym_45 (φ := φ) (s := s) w E U) = x auxDef_3010 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x auxDef_3010 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [coeff_finsupp_eq_of_mvpoly_lem_28, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, finsupp_aeval_lem_4, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem aux_sym_5101 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem aux_le_lem_5846 {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    aux_sym_5226 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [aux_sym_5226, Nat.ceil_le, auxDef_4315]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem aux_eq_zero_lem_1577 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (aux_sym_10895 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (aux_sym_10895 : ℚ) -
      (aux_sym_10895 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (aux_sym_10895 : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem aux_eq_zero_lem_1581 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (aux_sym_10895 : ℤ) (hu : aux_sym_10895 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % aux_sym_10895 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % aux_sym_10895) / aux_sym_10895 : ℤ) : ℚ) /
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
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem of_mvpoly_lem_56 {aux_sym_10966 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (h_step_38694 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ aux_sym_10966)
    (hC : aux_sym_5167.aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) (i : auxDef_12439 κ φ s) :
    aux_sym_5167.AuxNs296 (auxDef_12524 k) Q' (auxDef_4985 k * J) (mvpolyDef_103 n k τ ρ u i) := by
  have h_step_17208 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have aux_sym_5417 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_43526 : 3 * J ≤ (auxDef_4985 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [auxDef_4985]
    push_cast
    nlinarith
  have h_step_42729 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left aux_sym_5417 h_step_17208).trans (by linarith)
  have h_step_21241 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have aux_sym_8921 : k + (n + 1) * k ^ 2 * k ≤ auxDef_12524 k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [auxDef_12524]
    omega
  have h2 : 2 ≤ auxDef_12524 k := by
    rw [auxDef_12524]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, aux_sym_5167.AuxNs296 k aux_sym_10966 J P →
      aux_sym_5167.AuxNs296 (auxDef_12524 k) Q' J (aux_sym_45 (φ := φ) (s := s) (aux_sym_5226 n k τ)
        (aux_sym_10427 (aux_sym_5226 n k τ) P) P) := fun P hP =>
    ⟨(mvpoly_le_lem_86 _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (le_of_mvpoly_lem_40 _ (aux_le_lem_5846 fun l => (hC.1 l).2) _ hP.1) k).trans aux_sym_8921,
      fun m => by
        rcases aux_sym_481 (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, aux_eq_zero_lem_1788 (by simp), mul_zero]
          exact h_step_17208.trans h_step_38694
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change aux_sym_5167.AuxNs296 _ _ _ (aux_sym_45 _ _ (u j f) - X (auxDef_11943 j f 0) * X (auxDef_11943
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvpoly_le_lem_98 _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (log_coeff_le_of_mvpoly_lem_5 (aux_sym_45 (φ := φ) (s := s)
        (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) (u j f)) (u j f))
        (auxDef_11943 j f 0) (auxDef_11943 j f 1) m) h_step_17208
      have := hc m
      nlinarith
    · change aux_sym_5167.AuxNs296 _ _ _ (X (auxDef_11943 j f 2) * X auxDef_3010 +
        X (auxDef_11943 j f 3) * X (auxDef_11943 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvpoly_le_lem_98 _ _).trans h2) ((mvpoly_le_lem_98 _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (mvpoly_log_le_lem_3
        (auxDef_11943 j f 2 : auxDef_6520 ι φ s) auxDef_3010 (auxDef_11943 j f 3) (auxDef_11943 j f 0) m)
        h_step_17208
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem aeval_eq_zero_of_mvpoly_lem_40 {aux_sym_10966 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : aux_sym_5167.aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ)
    (i : auxDef_12439 κ φ s) :
    aeval (fun l => (mvpolyEvalDef_49 n k q J z u l : ℚ) / (q : ℚ) ^ mvpolyDef_246 n k q J τ z u l)
      (mvpolyDef_103 n k τ ρ u i) = 0 := by
  have aux_sym_2439 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : auxDef_6520 ι φ s → ℚ :=
    fun l => (mvpolyEvalDef_49 n k q J z u l : ℚ) / (q : ℚ) ^ mvpolyDef_246 n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x auxDef_3010 ^ aux_sym_5226 n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (aux_sym_454 n k q J * aux_sym_5226 n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ aux_sym_454 n k q J) ^ aux_sym_5226 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => aeval_eq_lem_106 (φ := φ) (s := s) (aux_sym_5226 n k τ)
    (aux_sym_10427 (aux_sym_5226 n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (aux_sym_45 _ _ (ρ i)) = 0
    rw [hU, aux_sym_5101, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (aux_sym_45 _ _ (u j f) - X (auxDef_11943 j f 0) * X (auxDef_11943 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, aux_sym_5101]
      exact aux_eq_zero_lem_1577 q _ _ _ aux_sym_2439 _
    · change aeval x (X (auxDef_11943 j f 2) * X auxDef_3010 +
        X (auxDef_11943 j f 3) * X (auxDef_11943 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact aux_eq_zero_lem_1581 q _ _ aux_sym_2439 _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem aeval_eq_zero_of_mvpoly_prime_lem (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {aux_sym_10966 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (aux_sym_5952 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ aux_sym_10966) (hC : aux_sym_5167.aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) (hq : q.Prime)
    (h_step_43330 : (q : ℝ) ≤ 2 * (auxDef_4985 k * J) ^ 10) (i : auxDef_12439 κ φ s) :
    aux_sym_5167.AuxNs296 (auxDef_12524 k) Q' (auxDef_4985 k * J) (mvpolyDef_103 n k τ ρ u i) ∧
      aeval (fun l => (mvpolyEvalDef_49 n k q J z u l : ℚ) / (q : ℚ) ^ mvpolyDef_246 n k q J τ z u l)
        (mvpolyDef_103 n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨of_mvpoly_lem_56 hk hnk (le_trans (by exact_mod_cast hN) aux_sym_5952) (by omega) hC i,
    aeval_eq_zero_of_mvpoly_lem_40 hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem eval_eq_of_mvpoly_lem_12 {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    mvpolyEvalDef_49 n k q J z u (auxDef_7279 s j f) = eval z (u j f) := by
  simp only [auxDef_7279, hj, ↓reduceDIte]
  rfl

end aux_sym_4781.AuxNs1107
