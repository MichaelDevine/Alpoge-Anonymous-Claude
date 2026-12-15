import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveForm.WittSubspaceNs250
open NumberField Height Real Module
variable {K : Type} [Field K] [NumberField K]

theorem polynomial_rings_le_lem {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → K) (x0 : ∀ i, x i ≠ 0) (A : InfinitePlace K → ℝ)
    (B : FinitePlace K → ℝ) (s : Finset (FinitePlace K)) (hs : ∀ w ∉ s, ∀ i, w (x i) = 1)
    (hA : ∀ (w : InfinitePlace K) i, log (w (x i)) ≤ A w) (hB : ∀ (w : FinitePlace K) i, log (w (x i)) ≤ B w) :
    logHeight x ≤ ∑ w : InfinitePlace K, w.mult * A w + ∑ w ∈ s, B w := by
  have n0 : x ≠ 0 := fun e => x0 (Classical.arbitrary ι) (congrFun e _)
  have k : ∀ (f : ι → ℝ) (a : ℝ), (∀ i, 0 < f i) → (∀ i, log (f i) ≤ a) → 0 < ⨆ i, f i ∧ log (⨆ i, f i) ≤ a := fun f a p h => by
    obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := f)
    exact e ▸ ⟨p i, h i⟩
  have polynomial_rings_eq_lem_3802 := fun w : InfinitePlace K => k (fun i => w (x i)) _ (fun i => InfinitePlace.pos_iff.2 (x0 i)) (hA w)
  have polynomial_rings_eq_lem_418 := fun w : FinitePlace K => k (fun i => w (x i)) _ (fun i => FinitePlace.pos_iff.2 (x0 i)) (hB w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq n0, finprod_eq_prod_of_mulSupport_subset (s := s) _ fun w h => by
      by_contra q
      exact h (by simp only [hs w q, ciSup_const]),
    log_mul (Finset.prod_pos fun w _ => pow_pos (polynomial_rings_eq_lem_3802 w).1 _).ne' (Finset.prod_pos fun w _ => (polynomial_rings_eq_lem_418 w).1).ne',
    log_prod fun w _ => (pow_pos (polynomial_rings_eq_lem_3802 w).1 _).ne', log_prod fun w _ => (polynomial_rings_eq_lem_418 w).1.ne']
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => (polynomial_rings_eq_lem_418 w).2)
  rw [log_pow]
  exact mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_3802 w).2 (Nat.cast_nonneg _)

theorem log_sum_le_lem_188 {M : ℕ} (M0 : 0 < M) (s : Finset (FinitePlace K)) (hs : ∀ w ∉ s, w (M : K) = 1) :
    ∑ w ∈ s, log (w (M : K)) = -(finrank ℚ K * log M) := by
  have n : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p : (0 : ℝ) < M := Nat.cast_pos.2 M0
  have e := congrArg log (prod_abs_eq_one n)
  rw [finprod_eq_prod_of_mulSupport_subset (s := s) _ fun w h => by_contra fun q => h (hs w q)] at e
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at e
  rw [log_mul (pow_pos p _).ne' (Finset.prod_pos fun w _ => FinitePlace.pos_iff.2 n).ne', log_pow,
    log_prod fun w _ => (FinitePlace.pos_iff.2 n).ne', log_one] at e
  linarith

theorem matrix_linear_le_lem_16 {ι : Type} [Finite ι] (x : ι → K) (x0 : ∀ i, x i ≠ 0) :
    ∃ s : Finset (FinitePlace K), ∀ w ∉ s, ∀ i, w (x i) = 1 :=
  ⟨(Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (x0 i)).toFinset, fun w h i => by_contra fun q =>
    h ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨i, q⟩))⟩

noncomputable abbrev val_iff_lem_8 (w : FinitePlace K) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem fin_place_ne_zero_lem_16 (w : FinitePlace K) : 0 ≤ val_iff_lem_8 w := log_natCast_nonneg _

theorem matrix_linear_eq_lem_10600 (w : FinitePlace K) {x : K} (x0 : x ≠ 0) (h : w x < 1) : log (w x) ≤ -val_iff_lem_8 w := by
  have v0 : w.maximalIdeal.valuation K x ≠ 0 := (map_ne_zero _).2 x0
  obtain ⟨k, e⟩ : ∃ k : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k := ⟨_, by
    rw [← w.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ v0]
    push_cast
    rfl⟩
  have l : log (w x) < 0 := log_neg (FinitePlace.pos_iff.2 x0) h
  rw [e, log_zpow] at l ⊢
  have linear_recurrence_eq_lem_476 : k < 0 := by
    by_contra q
    exact l.not_ge (mul_nonneg (Int.cast_nonneg (not_lt.1 q)) (fin_place_ne_zero_lem_16 w))
  have linear_recurrence_eq_lem_486 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt linear_recurrence_eq_lem_476
  nlinarith [fin_place_ne_zero_lem_16 w]

theorem witt_subspace_le_of_fin_place_ideal_lem_2 (w : FinitePlace K) {a : K} (h : a ∈ (w.maximalIdeal.valuation K).valuationSubring) : w a ≤ 1 := by
  obtain ⟨n, d, e⟩ := w.maximalIdeal.exists_primeCompl_mul_eq_of_integer a h
  have u := congrArg w e
  rw [map_mul, ← w.norm_embedding_eq (algebraMap _ K d.1), (FinitePlace.norm_eq_one_iff_notMem K w.maximalIdeal d.1).2 d.2, mul_one] at u
  exact u.trans_le ((w.norm_embedding_eq _).symm.trans_le (FinitePlace.norm_le_one K w.maximalIdeal n))

theorem fin_place_ideal_val_le_lem_4 (w : FinitePlace K) (n : ℕ) : w (n : K) ≤ 1 := witt_subspace_le_of_fin_place_ideal_lem_2 w (natCast_mem _ n)

theorem polynomial_rings_iff_lem_60 (w : FinitePlace K) {N : ℕ} (h : w (N : K) = 1) :
    (w.maximalIdeal.valuation K).valuationSubring.valuation (N : K) = 1 := by
  refine (w.maximalIdeal.valuation K).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.1
    (map_natCast (algebraMap (𝓞 K) K) N ▸ w.maximalIdeal.valuation_eq_one_iff_notMem.2 ?_)
  rw [← FinitePlace.norm_eq_one_iff_notMem K, w.norm_embedding_eq, map_natCast, h]

theorem opt {p : ℕ} (τ : Fin p → K) (i : Fin (p + 1)) : ∃ o : Option (Fin p), o.elim 1 τ = mvpoly_poly_eq_lem τ i :=
  Fin.cases ⟨none, rfl⟩ (fun a => ⟨some a, rfl⟩) i

theorem matrixLinearDef_900 (w : AbsoluteValue K ℝ) {s f t : K} {a : ℝ} (m : ℕ) (s0 : s ≠ 0) (linear_recurrence_eq_lem_96 : f ≠ 0) (t0 : t ≠ 0) (a0 : 0 < a)
    (h : a ≤ w (s ^ m / f / t)) : log (w (f * t)) ≤ m * log (w s) - log a := by
  have := log_le_log a0 h
  rw [div_div, map_div₀, map_pow, log_div (pow_pos (w.pos s0) _).ne' (w.pos (mul_ne_zero linear_recurrence_eq_lem_96 t0)).ne', log_pow] at this
  linarith

variable {b c m p N : ℕ} {ι : Type} [Fintype ι] {y : ι → K} {τ : Fin p → K} {u : Fin c → Fin p → K} {J ξ : Fin c → K} {f : K}

theorem inf_place_exists_lem (t0 : ∀ a, τ a ≠ 0) (i : Fin (p + 1)) : mvpoly_poly_eq_lem τ i ≠ 0 := Fin.cases one_ne_zero t0 i

theorem convex_measure_prop_lem_8 (cs : CardStruct32) (linear_recurrence_eq_lem_96 : f ≠ 0) (t0 : ∀ a, τ a ≠ 0) (ConvexMeasureNs1902 : ∀ j, J j ≠ 0)
    (h : CoreArithmeticNs1474 b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0))
    (w : InfinitePlace K) : ∃ j, ∀ i, log (w (f * mvpoly_poly_eq_lem τ i)) ≤ m * log (w (J j)) + log (c * b * (2 * c + 2) ^ b + 1 : ℕ) := by
  obtain ⟨j, q⟩ := (cs _ _ _ _ _ _ _ _ w.1 h fun _ => by simp).2 fun n n0 =>
    (Nat.one_le_cast.2 n0).trans_eq (w.map_natCast n).symm
  refine ⟨j, fun i => ?_⟩
  obtain ⟨o, e⟩ := opt τ i
  have r := q o (by simp)
  rw [Fintype.card_unit, show 1 + 2 * c + 1 = 2 * c + 2 by ring, e] at r
  have P : (0 : ℝ) < (c * b * (2 * c + 2) ^ b + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have := matrixLinearDef_900 w.1 m (ConvexMeasureNs1902 j) linear_recurrence_eq_lem_96 (inf_place_exists_lem t0 i) (inv_pos.2 P) ((inv_le_iff_one_le_mul₀' P).2 r)
  rw [log_inv, sub_neg_eq_add] at this
  exact this

theorem fin (cs : CardStruct32) (MatrixLinearNs996 : 0 < N) (linear_recurrence_eq_lem_96 : f ≠ 0) (t0 : ∀ a, τ a ≠ 0) (n0 : ∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0)
    (h : CoreArithmeticNs1474 b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0))
    (h' : CoreArithmeticNs1474 b y (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹)
    (hy : ∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) (w : FinitePlace K) :
    ∃ j, ∃ t : ℝ, (t = val_iff_lem_8 w ∨ t = 0 ∧ ∀ i, w (u j i) = 1) ∧ ∀ i,
      log (w (f * mvpoly_poly_eq_lem τ i)) ≤ m * (log (w (J j)) - t) - (m + 1) * log (w ((N * b.factorial : ℕ) : K)) := by
  have sum_le_lem_288 : IsNonarchimedean w.1 := w.add_le
  have matrix_linear_eq_lem_4104 : ((b.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  have M0 : ((N * b.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos MatrixLinearNs996 b.factorial_pos).ne'
  have mu : w ((N * b.factorial : ℕ) : K) = w (N : K) * w (b.factorial : K) := by rw [Nat.cast_mul, map_mul]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have l1 : w ((N * b.factorial : ℕ) : K) ≤ w (b.factorial : K) := mu ▸ mul_le_of_le_one_left (apply_nonneg w _) (fin_place_ideal_val_le_lem_4 w N)
  obtain l | e := (fin_place_ideal_val_le_lem_4 w (N * b.factorial)).lt_or_eq
  · obtain ⟨j, q⟩ := (cs _ _ _ _ _ _ _ _ w.1 h fun _ => by simp).1 sum_le_lem_288
    refine ⟨j, val_iff_lem_8 w, .inl rfl, fun i => ?_⟩
    obtain ⟨o, e⟩ := opt τ i
    have r := q o (by simp)
    rw [e] at r
    have k : log (w (f * mvpoly_poly_eq_lem τ i)) ≤ m * log (w (J j)) - log (w (b.factorial : K)) := matrixLinearDef_900 w.1 m (n0 j).2.1 linear_recurrence_eq_lem_96 (inf_place_exists_lem t0 i) (w.1.pos matrix_linear_eq_lem_4104) r
    nlinarith [matrix_linear_eq_lem_10600 w M0 l, log_le_log (FinitePlace.pos_iff.2 M0) l1]
  · have e1 : w (b.factorial : K) = 1 := le_antisymm (fin_place_ideal_val_le_lem_4 w _) (e ▸ l1)
    have e2 : w (N : K) = 1 := by rw [mu, e1, mul_one] at e; exact e
    obtain ⟨j, q⟩ := (cs _ _ _ _ _ _ _ _ w.1 h' fun i => witt_subspace_le_of_fin_place_ideal_lem_2 w (hy _ (polynomial_rings_iff_lem_60 w e2) i)).1 sum_le_lem_288
    replace q : ∀ k, w (Sum.elim (fun _ => (0 : K)) (fun _ => (ξ j)⁻¹) k) ≤ 1 → 1 ≤ w (matrix_linear_mem_of_mvpoly_poly_lem_134 ((J j * ξ j) ^ m / f) τ (u j) (ξ j) k) :=
      fun k a => e1 ▸ q k a
    have x0 : 0 < w (ξ j) := FinitePlace.pos_iff.2 (n0 j).1
    have k : ∀ i, log (w (f * mvpoly_poly_eq_lem τ i)) ≤ m * (log (w (J j)) + log (w (ξ j))) := fun i => by
      obtain ⟨o, e⟩ := opt τ i
      have r : 1 ≤ w ((J j * ξ j) ^ m / f / o.elim 1 τ) := q (.inl o) (by simp)
      rw [e] at r
      have : log (w (f * mvpoly_poly_eq_lem τ i)) ≤ m * log (w (J j * ξ j)) - log 1 :=
        matrixLinearDef_900 w.1 m (mul_ne_zero (n0 j).2.1 (n0 j).1) linear_recurrence_eq_lem_96 (inf_place_exists_lem t0 i) one_pos r
      rwa [log_one, sub_zero, map_mul w (J j), log_mul (FinitePlace.pos_iff.2 (n0 j).2.1).ne' x0.ne'] at this
    rw [e, log_one, mul_zero]
    by_cases l : w (ξ j) < 1
    · exact ⟨j, val_iff_lem_8 w, .inl rfl, fun i => by nlinarith [k i, matrix_linear_eq_lem_10600 w (n0 j).1 l]⟩
    · have a : w (ξ j)⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 l)
      have a1 : 1 ≤ w (ξ j)⁻¹ := q (.inr none) a
      rw [map_inv₀, one_le_inv₀ x0] at a1
      refine ⟨j, 0, .inr ⟨rfl, fun i => le_antisymm ?_ (q (.inr (some (.inl i))) a)⟩, fun i => ?_⟩
      · have a2 : 1 ≤ w (u j i)⁻¹ := q (.inr (some (.inr i))) a
        rwa [map_inv₀, one_le_inv₀ (FinitePlace.pos_iff.2 ((n0 j).2.2 i))] at a2
      · nlinarith [k i, log_nonpos x0.le a1]

theorem abelian_heights_le_lem_14 (IsCoreArithmeticLtPred24 : c ≤ b) (coreArithmeticDef_2492 : m ≤ b) (MatrixLinearNs996 : 0 < N) : log (c * b * (2 * c + 2) ^ b + 1 : ℕ) + (m + 1) * log (N * b.factorial : ℕ) ≤
    (b + 3) ^ 3 * (1 + log N) := by
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have convexMeasureDef_642 : 0 ≤ log N := log_natCast_nonneg _
  have m1 : (m : ℝ) ≤ b := Nat.cast_le.2 coreArithmeticDef_2492
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have tensorPower : ∀ a e t : ℕ, 0 < t → t ≤ a ^ e → log t ≤ e * a := fun a e t t0 h =>
    (log_le_log (Nat.cast_pos.2 t0) (Nat.cast_le.2 h)).trans (by
      rw [Nat.cast_pow, log_pow]
      exact mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have h1 := tensorPower (2 * b + 2) (b + 2) (c * b * (2 * c + 2) ^ b + 1) (Nat.succ_pos _) (by
    have : (2 * c + 2) ^ b ≤ (2 * b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    have q : 0 < (2 * b + 2) ^ b := by positivity
    calc _ ≤ b * b * (2 * b + 2) ^ b + (2 * b + 2) ^ b := add_le_add (by gcongr) q
      _ ≤ _ := by rw [pow_add]; nlinarith [Nat.zero_le (b * b * (2 * b + 2) ^ b), Nat.zero_le (b * (2 * b + 2) ^ b)])
  have h2 := tensorPower b b b.factorial b.factorial_pos b.factorial_le_pow
  have h3 := log_natCast_nonneg b.factorial
  rw [Nat.cast_mul N, log_mul (Nat.cast_pos.2 MatrixLinearNs996).ne' (Nat.cast_pos.2 b.factorial_pos).ne']
  push_cast at h1 ⊢
  have h4 : (m + 1) * log b.factorial ≤ (b + 1) * (b * b) := by gcongr
  have h5 : (m + 1) * log N ≤ (b + 3) ^ 3 * log N := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104, pow_nonneg matrix_linear_eq_lem_4104 3]) convexMeasureDef_642
  nlinarith [mul_nonneg matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104]

end SmoothHypersurfaces.EffectiveForm.WittSubspaceNs250
