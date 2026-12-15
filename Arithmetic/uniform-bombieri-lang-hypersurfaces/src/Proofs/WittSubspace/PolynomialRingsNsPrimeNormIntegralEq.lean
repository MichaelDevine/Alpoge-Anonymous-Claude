import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs2040
import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs1772

namespace PolynomialRingsNs
open MvPolynomial NumberField Height
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def norm_integral_eq_of_measurable_lem (w : FinitePlace K) : ℝ := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
def mass_2 (T : Finset (FinitePlace K)) : ℝ := ∑ w ∈ T, Real.log (norm_integral_eq_of_measurable_lem w)

theorem prime_spectrum_ideal_eq_of_fin_place_lem_4 (w : FinitePlace K) (x : K) : w x = (WithZeroMulInt.toNNReal
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal) (w.maximalIdeal.valuation K x) : ℝ) :=
  (w.norm_embedding_eq x).symm.trans (FinitePlace.norm_embedding' _ x)
theorem prime_spectrum_fin_place_ideal_iff_lem_2 (w : FinitePlace K) {x y : K} : w x ≤ w y ↔ w.maximalIdeal.valuation K x ≤ w.maximalIdeal.valuation K y := by
  rw [prime_spectrum_ideal_eq_of_fin_place_lem_4, prime_spectrum_ideal_eq_of_fin_place_lem_4, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).le_iff_le

theorem prime_spectrum_fin_place_ideal_le_lem_2 (w : FinitePlace K) : 1 < norm_integral_eq_of_measurable_lem w := by
  unfold norm_integral_eq_of_measurable_lem; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
theorem witt_subspace_le_of_fin_place_lem_28 (w : FinitePlace K) {x : K} (h : w x < 1) : w x ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ := by
  have n1 := prime_spectrum_fin_place_ideal_le_lem_2 w
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w x = norm_integral_eq_of_measurable_lem w ^ k := ⟨_, (prime_spectrum_ideal_eq_of_fin_place_lem_4 w x).trans
    ((congrArg _ (WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hx))).trans (NNReal.coe_zpow _ _))⟩
  rw [hk] at h ⊢
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ n1.le (by have := (zpow_lt_one_iff_right₀ n1).1 h; omega)
theorem core_arithmetic_le_lem_6222 (w : FinitePlace K) {x y : K} (h : w x < w y) : w x ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ 1 * w y := by
  have sumDef_200 := (apply_nonneg w x).trans_lt h
  rw [pow_one, ← div_le_iff₀ sumDef_200, ← map_div₀]
  exact witt_subspace_le_of_fin_place_lem_28 w (by rwa [map_div₀, div_lt_one sumDef_200])
theorem fin_place_log_le_lem (T : Finset (FinitePlace K)) : 0 ≤ mass_2 T := Finset.sum_nonneg fun w _ => Real.log_nonneg (prime_spectrum_fin_place_ideal_le_lem_2 w).le
theorem fin_place_log_sum_exists_lem_2 {T T' : Finset (FinitePlace K)} (h : T ⊆ T') : mass_2 T ≤ mass_2 T' := 
  Finset.sum_le_sum_of_subset_of_nonneg h fun w _ _ => Real.log_nonneg (prime_spectrum_fin_place_ideal_le_lem_2 w).le
theorem sum_le_of_fin_place_lem_22 {ι : Type} (s : Finset ι) (T : Finset (FinitePlace K)) (p : ι → FinitePlace K → Prop)
    (b : ι → ℝ) (h : ∀ w ∈ T, ∃ i ∈ s, p i w) (hb : ∀ i ∈ s, ∀ T' ⊆ T, (∀ w ∈ T', p i w) → mass_2 T' ≤ b i) :
    mass_2 T ≤ ∑ i ∈ s, b i := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Finset.eq_empty_of_forall_notMem fun w hw => (h w hw).elim fun i _ => isEmptyElim i, Finset.eq_empty_of_isEmpty s]; simp [mass_2]
  choose! f f1 f2 using h
  rw [mass_2, ← Finset.sum_fiberwise_of_maps_to f1]
  exact Finset.sum_le_sum fun i hi => hb i hi _ (Finset.filter_subset _ _) fun w hw =>
    (Finset.mem_filter.1 hw).2 ▸ f2 w (Finset.mem_filter.1 hw).1
theorem fin_place_log_height_abs_exists_lem {x : K} (hx : x ≠ 0) : {w : FinitePlace K | w x ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport hx

theorem log_height_le_of_fin_place_lem_2 {ι : Type} [Fintype ι] (z : ι → K) (i : ι) (hi : z i ≠ 0) (M : ℕ) (T : Finset (FinitePlace K))
    (h : ∀ w ∈ T, ∃ j, w (z i) ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ M * w (z j)) : M * mass_2 T ≤ logHeight z := by
  classical
  rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hi)]
  have core_arithmetic_le_lem_1694 : ((z i)⁻¹ • z) i = 1 := inv_mul_cancel₀ hi
  replace h : ∀ w ∈ T, ∃ j, norm_integral_eq_of_measurable_lem w ^ M ≤ w (((z i)⁻¹ • z) j) := fun w hw => (h w hw).imp fun j h => by
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos (one_pos.trans (prime_spectrum_fin_place_ideal_le_lem_2 w)) M)] at h
    rwa [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, le_inv_mul_iff₀ (FinitePlace.pos_iff.2 hi), mul_comm]
  generalize (z i)⁻¹ • z = y at *
  have : Nonempty ι := ⟨i⟩
  have g1 : ∀ w : FinitePlace K, 1 ≤ ⨆ j, w (y j) := fun w => Finite.le_ciSup_of_le i (by rw [core_arithmetic_le_lem_1694, map_one])
  have g2 : 1 ≤ ∏ v : InfinitePlace K, (⨆ j, v (y j)) ^ v.mult := Finset.prod_induction _ (1 ≤ ·)
    (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ => one_le_pow₀ (Finite.le_ciSup_of_le i (by rw [core_arithmetic_le_lem_1694, map_one]))
  have fin : (Function.mulSupport fun w : FinitePlace K => ⨆ j, w (y j)).Finite :=
    (Set.finite_iUnion fun j : {j // y j ≠ 0} => fin_place_log_height_abs_exists_lem j.2).subset fun w hw => not_not.1 fun e =>
      hw (le_antisymm (ciSup_le fun j => by
        by_cases sumDef_200 : y j = 0
        · rw [sumDef_200, map_zero]; exact zero_le_one
        · exact (not_not.1 fun e' => e (Set.mem_iUnion.2 ⟨⟨j, sumDef_200⟩, e'⟩) : w (y j) = 1).le) (g1 w))
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq fun e => one_ne_zero (core_arithmetic_le_lem_1694.symm.trans (congrFun e i)),
    finprod_eq_prod_of_mulSupport_subset _ (s := T ∪ fin.toFinset) fun w hw => Finset.mem_union_right _ (fin.mem_toFinset.2 hw),
    Real.log_mul (one_pos.trans_le g2).ne' (Finset.prod_ne_zero_iff.2 fun w _ => (one_pos.trans_le (g1 w)).ne'),
    Real.log_prod fun w _ => (one_pos.trans_le (g1 w)).ne', mass_2, Finset.mul_sum]
  refine le_add_of_nonneg_of_le (Real.log_nonneg g2) ((Finset.sum_le_sum fun w hw => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => Real.log_nonneg (g1 w)))
  rw [← Real.log_pow]
  exact (h w hw).elim fun j h => Real.log_le_log (pow_pos (one_pos.trans (prime_spectrum_fin_place_ideal_le_lem_2 w)) M) (Finite.le_ciSup_of_le j h)
theorem log_height_le_of_fin_place_lem {x : K} (hx : x ≠ 0) (M : ℕ) (T : Finset (FinitePlace K))
    (h : ∀ w ∈ T, w x ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ M) : M * mass_2 T ≤ logHeight₁ x := 
  logHeight₁_eq_logHeight x ▸ log_height_le_of_fin_place_lem_2 ![x, 1] 0 hx M T fun w hw => ⟨1, by simpa using h w hw⟩
theorem mvpoly_poly_fin_place_exists_lem (x : K) (T : Finset (FinitePlace K)) (h : ∀ w ∈ T, 1 < w x) : mass_2 T ≤ logHeight₁ x := by
  simpa [logHeight₁_eq_logHeight] using log_height_le_of_fin_place_lem_2 ![x, 1] 1 one_ne_zero 1 T fun w hw =>
    ⟨0, core_arithmetic_le_lem_6222 w (show w 1 < w x by rw [map_one]; exact h w hw)⟩
theorem fin_place_log_height_exists_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {A : MvPolynomial ι K} {m : ℕ} (hA : A.IsHomogeneous m) : ∃ C : ℝ,
    ∀ x : ι → K, eval x A ≠ 0 → ∀ T : Finset (FinitePlace K), (∀ w ∈ T, ∃ j, w (eval x A) < w (x j) ^ m) →
      mass_2 T ≤ m * logHeight x + C := by
  obtain ⟨C, hC⟩ := logHeight_eval_le' (K := K) (p := fun o : Option ι => o.elim A fun j => X j ^ m)
    (Option.rec hA fun j => isHomogeneous_X_pow j m)
  refine ⟨C, fun x hx T h => ?_⟩
  have := (log_height_le_of_fin_place_lem_2 _ none hx 1 T fun w hw => (h w hw).elim fun j h => ⟨some j, core_arithmetic_le_lem_6222 w (by simpa using h)⟩).trans (hC x)
  rwa [Nat.cast_one, one_mul, add_comm] at this
theorem log_height_sum_ne_zero_lem_2 {n : ℕ} : ∃ C : ℝ, ∀ (a : Fin (n + 1) → K) (u : K), a ≠ 0 → ∑ i, a i * u ^ (i : ℕ) = 0 →
    logHeight₁ u ≤ logHeight a + C := by
  induction n with
  | zero => exact ⟨0, fun a u h e => (h (_root_.funext (Fin.forall_fin_one.2 (by simpa using e)))).elim⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C1, h1⟩ := logHeight_eval_le' (K := K) (N := 1) (p := (![-∑ i : Fin (n + 1), X (i.castSucc, i), X (Fin.last _, 0)] :
      Fin 2 → MvPolynomial (Fin (n + 2) × Fin (n + 1)) K)) (Fin.forall_fin_two.2
        ⟨(IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ _).neg, isHomogeneous_X _ _⟩)
    obtain ⟨ArtinGaloisNs674, h2⟩ := logHeight_eval_le' (K := K) (N := n) (p := fun j : Fin (n + 1) =>
      (X 0 ^ (j : ℕ) * X 1 ^ (n - j) : MvPolynomial (Fin 2) K)) fun j => by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) j).mul (isHomogeneous_X_pow 1 (n - j))
        rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2)] at this
    refine ⟨max C (C1 + ArtinGaloisNs674), fun a u a0 e => ?_⟩
    rw [Fin.sum_univ_castSucc] at e
    simp only [Fin.val_castSucc, Fin.val_last] at e
    by_cases h : a (Fin.last _) = 0
    · exact (hC (a ∘ Fin.castSucc) u (fun e => a0 (funext (Fin.lastCases h (congrFun e)))) (by simpa [h] using e)).trans
        (add_le_add (logHeight_comp_le _ _) (le_max_left _ _))
    have linear_recurrence_eq_lem_486 := h1 fun q => a q.1 * u ^ (q.2 : ℕ)
    have linear_recurrence_eq_lem_500 := h2 ![u, 1]
    rw [logHeight_fun_mul_eq a0 (y := fun j : Fin (n + 1) => u ^ (j : ℕ)) fun e => one_ne_zero ((pow_zero u).symm.trans (congrFun e 0))] at linear_recurrence_eq_lem_486
    replace linear_recurrence_eq_lem_486 := (congrArg logHeight (show a (Fin.last _) • ![u ^ (n + 1), 1] = _ from funext
      (Fin.forall_fin_two.2 ⟨by simpa using eq_neg_of_add_eq_zero_right e, by simp⟩))).trans_le linear_recurrence_eq_lem_486
    rw [logHeight_smul_eq_logHeight _ h, ← logHeight₁_eq_logHeight, logHeight₁_pow] at linear_recurrence_eq_lem_486
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
      ← logHeight₁_eq_logHeight] at linear_recurrence_eq_lem_500
    push_cast at linear_recurrence_eq_lem_486
    linarith [le_max_right C (C1 + ArtinGaloisNs674)]
theorem log_height_nat_deg_le_of_poly_lem (p : Polynomial K) : ∃ C : ℝ, ∀ x : K, logHeight₁ (p.eval x) ≤ p.natDegree * logHeight₁ x + C := by
  obtain ⟨C, h⟩ := logHeight_eval_le' (K := K) (p := ![p.homogenize p.natDegree, X 1 ^ p.natDegree])
    (Fin.forall_fin_two.2 ⟨p.isHomogeneous_homogenize, isHomogeneous_X_pow _ _⟩)
  refine ⟨C, fun x => ?_⟩
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, add_comm]
  refine le_of_eq_of_le (congrArg logHeight (funext (Fin.forall_fin_two.2 ⟨?_, by simp⟩))) (h ![x, 1])
  simpa using (Polynomial.eval_homogenize le_rfl ![x, 1] one_ne_zero).symm
theorem log_height_sum_le_lem_6 {ι : Type} [Fintype ι] (x : ι → K) {j : ι} (hj : x j ≠ 0) :
    logHeight x ≤ ∑ i, logHeight₁ (x i / x j) := by
  classical
  simp only [logHeight₁_eq_logHeight]
  rw [← logHeight_fun_prod_eq (x := fun a => ![x a / x j, 1]) fun a e => one_ne_zero (congrFun e 1),
    ← logHeight_smul_eq_logHeight x (inv_ne_zero hj)]
  refine le_of_eq_of_le (congrArg logHeight (funext fun i => ?_)) (logHeight_comp_le (fun i a => if a = i then 0 else 1) _)
  rw [Function.comp_apply, Finset.prod_eq_single i (fun a _ h => by simp [h]) (by simp)]
  simp [div_eq_inv_mul]
theorem mvpoly_poly_log_height_exists_lem_10 {ι : Type} [Fintype ι] (x : ι → K) (i j : ι) : logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [logHeight₁_div_eq_logHeight, show ![x i, x j] = x ∘ ![i, j] from _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  exact logHeight_comp_le _ _

theorem log_height_abs_le_of_mvpoly_poly_lem {k σ ι : Type} [Field k] [IsAlgClosed k] [Algebra K k] [Fintype σ] [Fintype ι]
    (G : ι → MvPolynomial σ K) (e : ℕ) (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : σ → k, (∀ i, aeval y (G i) = 0) → y = 0) :
    ∃ C : ℝ, ∀ x : σ → K, |logHeight (fun i => eval x (G i)) - e * logHeight x| ≤ C := by
  obtain ⟨M, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_sum_exists_lem (fun i => map (algebraMap K k) (G i)) e (fun i => (hG i).map _)
    fun y hy => h y fun i => by rw [aeval_def, ← eval_map]; exact hy i
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K k).injective)
  have h_step_hyp_35446 : ∀ a b, π (a * algebraMap K k b) = π a * b := fun a b => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨C1, h1⟩ := logHeight_eval_le' hG
  obtain ⟨ArtinGaloisNs674, h2⟩ := logHeight_eval_ge' (N := e) (q := fun a : σ × ι => ∑ α ∈ (q a.1 a.2).support, monomial α (π ((q a.1 a.2).coeff α)))
    fun a => IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _
      (not_not.1 fun e => mem_support_iff.1 hα ((witt_subspace_eq_lem_336 a.1 a.2).coeff_eq_zero e))
  refine ⟨max C1 (-ArtinGaloisNs674), fun x => abs_le.2 ⟨?_, by linarith [h1 x, le_max_left C1 (-ArtinGaloisNs674)]⟩⟩
  suffices ArtinGaloisNs674 + e * logHeight x ≤ logHeight fun i => eval x (G i) by linarith [le_max_right C1 (-ArtinGaloisNs674)]
  refine h2 G fun s => ?_
  have := congrArg (fun P => π (eval (algebraMap K k ∘ x) P)) (core_arithmetic_exists_lem_182 s)
  simp only [map_sum, map_mul, ← map_eval, h_step_hyp_35446, eval_pow, eval_X, Function.comp_apply, ← map_pow (algebraMap K k)] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_) (this.trans (LinearMap.congr_fun hπ _))
  rw [eval_eq' (algebraMap K k ∘ x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← h_step_hyp_35446, map_prod]
  simp only [map_pow, Function.comp_apply]

theorem log_height_eventually_of_abs_lem {σ : Type} [Fintype σ] (x : ℕ → σ → K) (d : ℕ) (hd : 2 ≤ d) (C : ℝ)
    (h : ∀ n, |logHeight (x (n + 1)) - d * logHeight (x n)| ≤ C)
    (hx : ∀ m n, m ≠ n → ∀ c : K, x m ≠ c • x n) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (x n) ≤ b * d ^ n) ∧ ∀ᶠ n in Filter.atTop, a * d ^ n ≤ logHeight (x n) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨m, hm⟩ : ∃ m, C < logHeight (x m) := not_forall_not.1 fun e => by
    choose j hj using fun n => Function.ne_iff.1 (hx n (n + 1) (by omega) 0)
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at hj
    refine Set.infinite_of_injective_forall_mem (f := fun n i => x n i / x n (j n)) (s := {f | ∀ i, f i ∈ {a | logHeight₁ a ≤ C}}) (fun a b e => not_not.1 fun ne =>
      hx a b ne (x a (j a) / x b (j b)) (funext fun i => ?_)) (fun n i => (mvpoly_poly_log_height_exists_lem_10 (x n) i (j n)).trans (not_lt.1 (e n)))
        (Set.Finite.pi' fun _ => Northcott.finite_le (h := logHeight₁ (K := K)) C)
    rw [(div_eq_iff (hj a)).1 (congrFun e i), Pi.smul_apply, smul_eq_mul]; ring
  have up : ∀ n, logHeight (x n) + C ≤ (logHeight (x 0) + C) * d ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc]; nlinarith [(abs_le.1 (h n)).2]
  have lo : ∀ n, (logHeight (x m) - C) * d ^ n ≤ logHeight (x (m + n)) - C := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ← add_assoc]; nlinarith [(abs_le.1 (h (m + n))).1]
  refine ⟨(logHeight (x m) - C) / d ^ m, _, div_pos (sub_pos.2 hm) (by positivity), fun n => (le_add_of_nonneg_right C0).trans (up n),
    Filter.eventually_atTop.2 ⟨m, fun n hn => ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  linarith [lo n]

section Prime
variable {σ R S : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]

theorem matrix_det_eq_of_mvpoly_poly_lem_22 {F : σ → MvPolynomial σ R} {d : ℕ} (hF : ∀ i, (F i).IsHomogeneous d) :
    (Matrix.of fun i j => pderiv j (F i)).det.IsHomogeneous (Fintype.card σ * (d - 1)) := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  simpa using (IsHomogeneous.prod Finset.univ (fun i => pderiv i (F (s i))) (fun _ => d - 1) fun i _ => (hF _).pderiv).C_mul
    ((Equiv.Perm.sign s : ℤ) : R)

theorem matrix_det_eq_of_mvpoly_poly_lem_14 (f : R →+* S) (F : σ → MvPolynomial σ R) (y : σ → R) : f (eval y (Matrix.of fun i j => pderiv j (F i)).det) =
    eval (f ∘ y) (Matrix.of fun i j => pderiv j (map f (F i))).det := by
  rw [map_eval, RingHom.map_det (map f)]
  exact congrArg (fun M : Matrix σ σ (MvPolynomial σ S) => eval (f ∘ y) M.det) (Matrix.ext fun i j => pderiv_map.symm)

theorem matrix_det_ne_zero_of_mvpoly_poly_lem_2 {κ : Type} [Field κ] {F : σ → MvPolynomial σ κ} {d π : ℕ} (hF : ∀ i, (F i).IsHomogeneous d) (y : ℕ → σ → κ)
    (hy : ∀ n i, y (n + 1) i = eval (y n) (F i)) (h_eq_hyp_8246 : 0 < π) (sumDef_200 : y 0 ≠ 0)
    (matrix_eq_zero_lem_168 : ∀ j < π, y j ≠ 0 → eval (y j) (Matrix.of fun i j => pderiv j (F i)).det ≠ 0) (c : κ) (hc : y π = c • y 0) (n : ℕ) :
    eval (y n) (Matrix.of fun i j => pderiv j (F i)).det ≠ 0 := by
  have nz : ∀ j ≤ π, y j ≠ 0 := fun j => by
    induction j with
    | zero => exact fun _ => sumDef_200
    | succ j ih =>
      intro h e
      have a := ih (Nat.le_of_succ_le h)
      have b := matrix_eq_zero_lem_168 j h a
      rw [RingHom.map_det] at b
      refine a (Matrix.eq_zero_of_mulVec_eq_zero b (funext fun i => ?_))
      have := congrArg (eval (y j)) (hF i).sum_X_mul_pderiv
      rw [map_nsmul, ← hy, e, Pi.zero_apply, smul_zero, map_sum] at this
      exact Eq.trans (Finset.sum_congr rfl fun k _ => by rw [map_mul, eval_X, mul_comm]; rfl) this
  have c0 : c ≠ 0 := fun e => nz π le_rfl (by rw [hc, e, zero_smul])
  have sh : ∀ n, y (π + n) = c ^ d ^ n • y n := fun n => by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      funext i
      rw [← add_assoc, hy, ih, Pi.smul_apply, hy, pow_succ, pow_mul]
      exact matrix_linear_eq_lem_5798 (hF i) _ _
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases lt_or_ge n π with h | h
  · exact matrix_eq_zero_lem_168 n h (nz n h.le)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sh]
    exact (matrix_linear_eq_lem_5798 (matrix_det_eq_of_mvpoly_poly_lem_22 hF) _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ c0)) (ih n (by omega)))

variable {w : FinitePlace K} [Algebra R K] (core_arithmetic_eq_lem_15176 : (w.maximalIdeal.valuation K).Integers R)
include core_arithmetic_eq_lem_15176

theorem witt_subspace_iff_lem_114 {a b : R} : a ∣ b ↔ w (algebraMap R K b) ≤ w (algebraMap R K a) := core_arithmetic_eq_lem_15176.dvd_iff_le.trans (prime_spectrum_fin_place_ideal_iff_lem_2 w).symm
theorem witt_subspace_iff_lem_56 {a : R} : IsUnit a ↔ 1 ≤ w (algebraMap R K a) := by rw [isUnit_iff_dvd_one, witt_subspace_iff_lem_114 core_arithmetic_eq_lem_15176, map_one, map_one]
theorem mvpoly_poly_coeff_exists_lem_60 {x : K} (h : w x ≤ 1) : ∃ a, algebraMap R K a = x :=
  core_arithmetic_eq_lem_15176.exists_of_le_one (((prime_spectrum_fin_place_ideal_iff_lem_2 w).1 (h.trans_eq (map_one w).symm)).trans_eq (map_one _))
theorem ideal_coeff_exists_of_mvpoly_poly_lem {τ : Type} {A : MvPolynomial τ K} (h : ∀ α, w (A.coeff α) ≤ 1) : ∃ A', map (algebraMap R K) A' = A :=
  mem_range_map_iff_coeffs_subset.2 fun _ hc => (mem_coeffs_iff.1 hc).elim fun α e => mvpoly_poly_coeff_exists_lem_60 core_arithmetic_eq_lem_15176 (e.2 ▸ h α)

theorem ideal_eq_lem_226 {m : ℕ} (hm : m ≠ 0) : Finite (R ⧸ Ideal.span {(m : R)}) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simpa using hm)
  choose f hf using fun a : 𝓞 K => core_arithmetic_eq_lem_15176.exists_of_le_one (r := algebraMap (𝓞 K) K a) (w.maximalIdeal.valuation_le_one (K := K) a)
  refine Finite.of_surjective (fun q : 𝓞 K ⧸ Ideal.span {(m : 𝓞 K)} => Ideal.Quotient.mk _ (f q.out)) fun y => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := w.maximalIdeal.exists_valuation_sub_lt_of_integer (core_arithmetic_eq_lem_15176.map_le_one y)
    (Units.mk0 _ ((w.maximalIdeal.valuation K).ne_zero_iff.2 (Nat.cast_ne_zero.2 hm)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 K)}) a)))
  refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (core_arithmetic_eq_lem_15176.dvd_iff_le.2 ?_))⟩
  rw [map_sub, hf, eq_add_of_sub_eq hc, map_add, map_mul, add_sub_assoc, map_natCast, map_natCast]
  exact Valuation.map_add_le _ ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' (w.maximalIdeal.valuation_le_one c))) ha.le

theorem abs_eq_zero_of_mvpoly_poly_lem_22 [IsLocalRing R] (F : σ → MvPolynomial σ R) (x : ℕ → σ → R) (hx : ∀ n i, x (n + 1) i = eval (x n) (F i))
    (matrix_eq_zero_lem_168 : ∀ n, IsUnit (eval (x n) (Matrix.of fun i j => pderiv j (F i)).det)) (H : MvPolynomial σ R) : MatrixLinearNs1772 {n | eval (x n) H = 0} := by
  have := core_arithmetic_eq_lem_15176.hom_inj.isDomain
  have := (algebraMap R K).charZero
  obtain ⟨p, _⟩ := CharP.exists (IsLocalRing.ResidueField R)
  have u : ∀ n : ℕ, IsUnit (n : R) ↔ ¬ p ∣ n := fun n => by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
  have hp : p.Prime := (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R) p).resolve_right fun e => by
    have a := (FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal _).2 (Ideal.absNorm_mem _)
    have b := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have c := (witt_subspace_iff_lem_56 core_arithmetic_eq_lem_15176).1 ((u (Ideal.absNorm w.maximalIdeal.asIdeal)).2 (by rw [e, zero_dvd_iff]; omega))
    rw [w.norm_embedding_eq, map_natCast] at a
    rw [map_natCast] at c
    exact a.not_ge c
  refine abs_eq_zero_of_mvpoly_poly_lem_24 p hp (fun n => (u n).2) (Nat.cast_pow (α := R) p 4 ▸ ideal_eq_lem_226 core_arithmetic_eq_lem_15176 (pow_ne_zero 4 hp.ne_zero))
    (fun a h => not_not.1 fun a0 => ?_) F x hx matrix_eq_zero_lem_168 H
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (FinitePlace.pos_iff (w := w).2 ((map_ne_zero_iff _ core_arithmetic_eq_lem_15176.hom_inj).2 a0))
    (not_le.1 (mt (witt_subspace_iff_lem_56 core_arithmetic_eq_lem_15176).2 fun e => (u p).1 e dvd_rfl))
  exact hj.not_ge (((witt_subspace_iff_lem_114 core_arithmetic_eq_lem_15176).1 (h j)).trans_eq (by rw [map_pow, map_pow]))
end Prime

theorem witt_subspace_prop_of_mvpoly_poly_lem_254 {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → MvPolynomial σ K) (d : ℕ) (hd : 0 < d)
    (hF : ∀ i, (F i).IsHomogeneous d) (x : ℕ → σ → K) (hx : ∀ n i, x (n + 1) i = eval (x n) (F i))
    (w : FinitePlace K) (hw : w (d : K) = 1) (hc : ∀ i α, w ((F i).coeff α) ≤ 1) {m n : ℕ} (hmn : m < n) (b : σ)
    (hm : x m b ≠ 0) (hn : x n b ≠ 0) (hint : ∀ i, w (x m i / x m b) ≤ 1)
    (hcong : ∀ i, w (x n i / x n b - x m i / x m b) < 1)
    (matrix_eq_zero_lem_168 : ∀ j, m ≤ j → j < n → ∀ i, w (x j i) ^ (Fintype.card σ * (d - 1)) ≤
      w (eval (x j) (Matrix.of fun i j => pderiv j (F i)).det))
    {A : MvPolynomial σ K} {r : ℕ} (hA : A.IsHomogeneous r) : MatrixLinearNs1772 {n | eval (x n) A = 0} := by
  obtain ⟨R, _, _, _, core_arithmetic_eq_lem_15176⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra R K), (w.maximalIdeal.valuation K).Integers R :=
    ⟨_, _, inferInstance, _, Valuation.valuationSubring.integers _⟩
  choose F' hF' using fun i => ideal_coeff_exists_of_mvpoly_poly_lem core_arithmetic_eq_lem_15176 (hc i)
  obtain rfl : F = fun i => map (algebraMap R K) (F' i) := funext fun i => (hF' i).symm
  choose Y hY using fun i => mvpoly_poly_coeff_exists_lem_60 core_arithmetic_eq_lem_15176 (hint i)
  choose e he using fun i => mvpoly_poly_coeff_exists_lem_60 core_arithmetic_eq_lem_15176 (hcong i).le
  obtain ⟨y, sumDef_200, artinGaloisDef_1116⟩ : ∃ y : ℕ → σ → R, y 0 = Y ∧ ∀ j i, y (j + 1) i = eval (y j) (F' i) :=
    ⟨fun j => Nat.rec Y (fun _ z i => eval z (F' i)) j, rfl, fun _ _ => rfl⟩
  have sc : ∀ j, ∃ c ≠ (0 : K), algebraMap R K ∘ y j = c • x (m + j) := fun j => by
    induction j with
    | zero => exact ⟨_, inv_ne_zero hm, funext fun i => by rw [sumDef_200]; exact (hY i).trans (div_eq_inv_mul _ _)⟩
    | succ j ih =>
      obtain ⟨c, c0, h⟩ := ih
      refine ⟨c ^ d, pow_ne_zero _ c0, funext fun i => ?_⟩
      rw [Function.comp_apply, artinGaloisDef_1116, map_eval, h, Pi.smul_apply, ← add_assoc, hx]
      exact matrix_linear_eq_lem_5798 (hF i) _ _
  choose c c0 sc using sc
  obtain ⟨a, a0, ha⟩ : ∃ a ≠ (0 : K), ∀ α, w ((C a * A).coeff α) ≤ 1 := by
    rcases eq_or_ne A 0 with rfl | PolynomialRingsNs498
    · exact ⟨1, one_ne_zero, by simp⟩
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := A.support.exists_max_image (fun α => w (A.coeff α)) (support_nonempty.2 PolynomialRingsNs498)
    refine ⟨_, inv_ne_zero (mem_support_iff.1 mvpoly_poly_eq_lem_1986), fun α => ?_⟩
    rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ (FinitePlace.pos_iff.2 (mem_support_iff.1 mvpoly_poly_eq_lem_1986))]
    by_cases h : α ∈ A.support
    · exact polynomial_rings_eq_lem_4406 α h
    · rw [notMem_support_iff.1 h, map_zero]; exact apply_nonneg _ _
  obtain ⟨A', hA'⟩ := ideal_coeff_exists_of_mvpoly_poly_lem core_arithmetic_eq_lem_15176 ha
  obtain ⟨π, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  have ideal_norm_ideal_iff_lem : ∀ i, y π i = y π b * (Y i + e i) := fun i => core_arithmetic_eq_lem_15176.hom_inj (by
    rw [map_mul, map_add, hY, he, add_sub_cancel, show algebraMap R K (y π i) = c π * _ from congrFun (sc π) i,
      show algebraMap R K (y π b) = c π * _ from congrFun (sc π) b, mul_assoc, mul_div_cancel₀ _ hn])
  refine MatrixLinearNs1772.matrix_linear_eq_of_abs_lem_8 m ((congrArg MatrixLinearNs1772 (Set.ext fun j => ?_)).mp (abs_eq_zero_of_mvpoly_poly_lem_22 core_arithmetic_eq_lem_15176 F' y artinGaloisDef_1116 (fun j =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ((matrix_det_eq_of_mvpoly_poly_lem_14 _ _ _).trans_ne (matrix_det_ne_zero_of_mvpoly_poly_lem_2 (π := π)
      (fun i => ((hF i).of_map core_arithmetic_eq_lem_15176.hom_inj).map _) (fun j => IsLocalRing.residue R ∘ y j) (fun j i => ?_) (by omega) (fun h => ?_)
        (fun j hj h => ?_) (IsLocalRing.residue R (y π b)) (funext fun i => ?_) j))) A'))
  · change eval (y j) A' = 0 ↔ eval (x (m + j)) A = 0
    rw [← map_eq_zero_iff _ core_arithmetic_eq_lem_15176.hom_inj, map_eval, hA', sc, map_mul, eval_C, mul_eq_zero_iff_left a0,
      show eval (c j • x (m + j)) A = c j ^ r * eval (x (m + j)) A from matrix_linear_eq_lem_5798 hA _ _, mul_eq_zero_iff_left (pow_ne_zero _ (c0 j))]
  · rw [Function.comp_apply, artinGaloisDef_1116, map_eval]
  · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((witt_subspace_iff_lem_56 core_arithmetic_eq_lem_15176).2 (by rw [sumDef_200, hY, div_self hm, map_one])) (congrFun h b)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have u := (witt_subspace_iff_lem_56 core_arithmetic_eq_lem_15176).1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hi)
    rw [show algebraMap R K (y j i) = c j * _ from congrFun (sc j) i, map_mul] at u
    rw [← matrix_det_eq_of_mvpoly_poly_lem_14, IsLocalRing.residue_ne_zero_iff_isUnit, witt_subspace_iff_lem_56 core_arithmetic_eq_lem_15176, matrix_det_eq_of_mvpoly_poly_lem_14, sc]
    refine le_of_le_of_eq ?_ (congrArg w (matrix_linear_eq_lem_5798 (matrix_det_eq_of_mvpoly_poly_lem_22 hF) _ _).symm)
    rw [map_mul, map_pow]
    exact (one_le_pow₀ u).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left (matrix_eq_zero_lem_168 _ (by omega) (by omega) i)
      (pow_nonneg (apply_nonneg _ _) _)))
  · have z : IsLocalRing.residue R (e i) = 0 := not_not.1 fun h =>
      (hcong i).not_ge (he i ▸ (witt_subspace_iff_lem_56 core_arithmetic_eq_lem_15176).1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h))
    rw [Function.comp_apply, ideal_norm_ideal_iff_lem, map_mul, map_add, z, add_zero, sumDef_200]; rfl

def FinPlaceLogHeightCardStruct : Prop := ∀ (K : Type) [Field K] [NumberField K] (C : Finset K), ∀ ε > (0 : ℝ), ∃ c : ℝ, ∀ x : K, x ∉ C →
  ∃ T : Finset (FinitePlace K), ((C.card : ℝ) - 2 - ε) * logHeight₁ x ≤ mass_2 T + c ∧ ∀ w ∈ T, ∃ a ∈ C, w (x - a) < 1

def IsFinPlaceLogHeightExistsPred : Prop := ∀ H : MatrixLinearNs2040 ℚ 2, PolynomialRingsNs232 H → Squarefree H → ∃ G : MatrixLinearNs2040 ℚ 2, PolynomialRingsNs232 G ∧
  ∀ (K : Type) [Field K] [NumberField K], ∃ c : ℝ, ∀ x : Fin 3 → K, x 0 = 1 → aeval x G ≠ 0 →
    ∀ T : Finset (FinitePlace K), (∀ w ∈ T, w (aeval x H) ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ 2) → mass_2 T ≤ 9 * logHeight x + c

end
end PolynomialRingsNs
