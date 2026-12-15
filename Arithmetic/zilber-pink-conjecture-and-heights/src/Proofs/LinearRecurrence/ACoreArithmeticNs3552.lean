import Proofs.WittSubspace.APolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.A
open Matrix Filter Topology IsUltrametricDist PureShimura.L PureShimura.E.MatrixLinearNs1720 Module
open PolynomialRingsNs606 (CoreArithmeticNs2466 ArtinGaloisNs2372 IsAbsIffPred30)

section
variable {K M M' M'' : Type} [NormedField K] [NormedAddCommGroup M] [NormedSpace K M] [IsUltrametricDist M]
  [NormedAddCommGroup M'] [NormedSpace K M'] [NormedAddCommGroup M''] [NormedSpace K M''] {f g : End K M} {x y : M}
def CoreArithmeticNs3552 (f : End K M') : Prop := ∀ x, ‖f x‖ ≤ ‖x‖
def ConvexMeasureGenNs (f : End K M') (x : M') : Prop := Tendsto (fun k : ℕ => (f ^ k) x) atTop (𝓝 0)
section
omit [IsUltrametricDist M]
theorem CoreArithmeticNs3552.mul (a : CoreArithmeticNs3552 f) (b : CoreArithmeticNs3552 g) : CoreArithmeticNs3552 (f * g) := fun x => (a _).trans (b x)
theorem CoreArithmeticNs3552.pow (a : CoreArithmeticNs3552 f) (k : ℕ) : CoreArithmeticNs3552 (f ^ k) := by
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih => rw [pow_succ]; exact ih.mul a
theorem ConvexMeasureGenNs.ev (h : ConvexMeasureGenNs f x) {ε : ℝ} (e : 0 < ε) : ∃ N, ∀ k ≥ N, ‖(f ^ k) x‖ ≤ ε :=
  (eventually_atTop.1 (NormedAddGroup.tendsto_nhds_zero.1 h ε e)).imp fun _ h k l => (h k l).le
theorem mvpoly_poly_mem_lem_44 (h : ∀ ε > 0, ∃ N, ∀ k ≥ N, ‖(f ^ k) x‖ ≤ ε) : ConvexMeasureGenNs f x := NormedAddGroup.tendsto_nhds_zero.2 fun ε e =>
  eventually_atTop.2 ((h _ (half_pos e)).imp fun _ h k l => (h k l).trans_lt (half_lt_self e))
theorem witt_subspace_eq_lem_2496 (a : CoreArithmeticNs3552 f) {m : ℕ} (h : ConvexMeasureGenNs (f ^ m) x) : ConvexMeasureGenNs f x := mvpoly_poly_mem_lem_44 fun ε e => by
  obtain ⟨N, hN⟩ := h.ev e
  refine ⟨m * N, fun k l => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [pow_add, pow_mul]
  exact (a.pow j _).trans (hN N le_rfl)
theorem ConvexMeasureGenNs.mul (h : ConvexMeasureGenNs f x) (c : Commute g f) (a : CoreArithmeticNs3552 g) : ConvexMeasureGenNs (g * f) x := mvpoly_poly_mem_lem_44 fun ε e => (h.ev e).imp fun N h k l => by
  rw [c.mul_pow]; exact (a.pow k _).trans (h k l)
theorem ConvexMeasureGenNs.map (h : ConvexMeasureGenNs f x) (c : Commute f g) (a : CoreArithmeticNs3552 g) : ConvexMeasureGenNs f (g x) := mvpoly_poly_mem_lem_44 fun ε e => (h.ev e).imp fun N h k l => by
  rw [← End.mul_apply, (c.pow_left k).eq]; exact (a _).trans (h k l)
theorem ConvexMeasureGenNs.norm_le_of_matrix_abs_lem_2 (h : ConvexMeasureGenNs f x) {c : K} (e : f x = c • x) (x0 : x ≠ 0) : ‖c‖ < 1 := by
  by_contra n
  obtain ⟨N, hN⟩ := h.ev (half_pos (norm_pos_iff.2 x0))
  have := hN N le_rfl
  rw [(End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 e, x0⟩ N), norm_smul, norm_pow] at this
  nlinarith [one_le_pow₀ (n := N) (not_lt.1 n), norm_pos_iff.2 x0]
variable (f) in
def IsSubmoduleIffPred : Submodule K M where
  carrier := {x | ConvexMeasureGenNs f x}
  add_mem' a b := by simpa only [ConvexMeasureGenNs, map_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
  zero_mem' := by simpa only [ConvexMeasureGenNs, map_zero, Set.mem_setOf_eq] using tendsto_const_nhds
  smul_mem' c _ a := by simpa only [ConvexMeasureGenNs, map_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c
end
theorem witt_subspace_iff_lem_130 : x ∈ IsSubmoduleIffPred f ↔ ConvexMeasureGenNs f x := Iff.rfl
theorem CoreArithmeticNs3552.core_arithmetic_prop_lem_12 (a : CoreArithmeticNs3552 f) {c : K} (h : ‖c‖ ≤ 1) : CoreArithmeticNs3552 (f - c • 1) := fun x =>
  matrix_le_lem_102 (a x) ((norm_smul_le c x).trans (mul_le_of_le_one_left (norm_nonneg _) h))
theorem det_eq_lem_342 (T : ℕ → ℕ → M) (h : ∀ i j, f (T i j) = T (i + 1) j + T i (j + 1))
    (s : ∀ ε > 0, ∃ N, ∀ i j, N ≤ i ∨ N ≤ j → ‖T i j‖ ≤ ε) : ConvexMeasureGenNs f (T 0 0) := mvpoly_poly_mem_lem_44 fun ε e => by
  obtain ⟨N, hN⟩ := s ε e
  have k : ∀ k i j, N + N ≤ i + j + k → ‖(f ^ k) (T i j)‖ ≤ ε := fun k => by
    induction k with
    | zero => exact fun i j l => hN i j (by omega)
    | succ k ih => intro i j l; rw [pow_succ, End.mul_apply, h, map_add]; exact norm_le_lem_690 (ih _ _ (by omega)) (ih _ _ (by omega))
  exact ⟨N + N, fun j l => k j 0 0 (by omega)⟩
theorem ConvexMeasureGenNs.add (h : ConvexMeasureGenNs f x) (h' : ConvexMeasureGenNs g x) (c : Commute f g) (a : CoreArithmeticNs3552 f) (b : CoreArithmeticNs3552 g) : ConvexMeasureGenNs (f + g) x :=
  det_eq_lem_342 (fun i j => (f ^ i * g ^ j) x) (fun i j => by
    rw [← End.mul_apply, add_mul, ← mul_assoc, ← pow_succ', ← mul_assoc, ← (c.pow_left i).eq, mul_assoc, ← pow_succ']; rfl) fun ε e => by
    obtain ⟨N, hN⟩ := h.ev e
    obtain ⟨N', hN'⟩ := h'.ev e
    refine ⟨N + N', fun i j l => l.elim (fun l => ?_) fun l => (a.pow i _).trans (hN' j (by omega))⟩
    rw [(c.pow_pow i j).eq]
    exact (b.pow j _).trans (hN i (by omega))
theorem ConvexMeasureGenNs.matrix_linear_eq_lem_10708 {f' : End K M'} {f'' : End K M''} {x : M'} {y : M''} (β : M' → M'' → M) (n : ∀ x y, ‖β x y‖ ≤ ‖x‖ * ‖y‖)
    (d : ∀ x y, f (β x y) = β (f' x) y + β x (f'' y)) (a : CoreArithmeticNs3552 f') (b : CoreArithmeticNs3552 f'') (h : ConvexMeasureGenNs f' x) (h' : ConvexMeasureGenNs f'' y) : ConvexMeasureGenNs f (β x y) :=
  det_eq_lem_342 (fun i j => β ((f' ^ i) x) ((f'' ^ j) y)) (fun i j => by rw [d, pow_succ', pow_succ']; rfl) fun ε e => by
    have p : 0 < ‖x‖ + ‖y‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := h.ev (div_pos e p)
    obtain ⟨N', hN'⟩ := h'.ev (div_pos e p)
    refine ⟨N + N', fun i j l => (n _ _).trans (le_of_le_of_eq (l.elim (fun l => ?_) fun l => ?_) (div_mul_cancel₀ ε p.ne'))⟩
    · exact mul_le_mul (hN i (by omega)) ((b.pow j y).trans (by linarith [norm_nonneg x])) (norm_nonneg _) (div_pos e p).le
    · rw [mul_comm]
      exact mul_le_mul (hN' j (by omega)) ((a.pow i x).trans (by linarith [norm_nonneg y])) (norm_nonneg _) (div_pos e p).le
theorem sum_eq_zero_of_norm_lem (a : CoreArithmeticNs3552 f) (c : ℕ → K) (c1 : ∀ i, ‖c i‖ ≤ 1) (m k : ℕ) : (∀ i < k, ‖c m - c i‖ = 1) → ∀ w : ℕ → M,
    (∀ i, ConvexMeasureGenNs (f - c i • 1) (w i)) → ConvexMeasureGenNs (f - c m • 1) (∑ i ∈ Finset.range k, w i) → ∑ i ∈ Finset.range k, w i = 0 := by
  have cm : ∀ i j, Commute (f - c i • 1) (f - c j • 1) := fun i j => ((Commute.refl f).sub_right ((Commute.one_right _).smul_right _)).sub_left
    ((Commute.one_left _).smul_left _)
  suffices ∀ k, (∀ i < k, ‖c m - c i‖ = 1) → ∃ g : End K M, CoreArithmeticNs3552 g ∧ (∀ j, Commute g (f - c j • 1)) ∧
      (∀ i < k, ∀ x, ConvexMeasureGenNs (f - c i • 1) x → ConvexMeasureGenNs g x) ∧ ∃ (d : K) (q : End K M), ‖d‖ = 1 ∧ CoreArithmeticNs3552 q ∧ (∀ j, Commute q (f - c j • 1)) ∧
        g + q * (f - c m • 1) = d • 1 from fun h w hw s => by
    obtain ⟨g, g1, g2, coreArithmeticDef_2204, d, q, d1, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, e⟩ := this k h
    have := ConvexMeasureGenNs.add (sum_mem (S := IsSubmoduleIffPred g) fun i m => coreArithmeticDef_2204 i (Finset.mem_range.1 m) _ (hw i)) (s.mul (core_arithmetic_exists_lem_182 m) witt_subspace_eq_lem_336)
      (eq_sub_of_add_eq e ▸ ((Commute.one_left _).smul_left _).sub_left (Commute.refl _)) g1 (witt_subspace_eq_lem_336.mul (a.core_arithmetic_prop_lem_12 (c1 m)))
    exact by_contra fun z => (this.norm_le_of_matrix_abs_lem_2 (c := d) (by rw [e]; rfl) z).ne d1
  intro k
  induction k with
  | zero => exact fun _ => ⟨1, fun _ => le_rfl, fun _ => Commute.one_left _, fun _ l => absurd l (Nat.not_lt_zero _), 1, 0, norm_one,
      fun x => by simp, fun _ => Commute.zero_left _, by simp⟩
  | succ k ih =>
    intro h
    obtain ⟨g, g1, g2, coreArithmeticDef_2204, d, q, d1, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, e⟩ := ih fun i l => h i (by omega)
    refine ⟨g * (f - c k • 1), g1.mul (a.core_arithmetic_prop_lem_12 (c1 k)), fun j => (g2 j).mul_left (cm k j), fun i l x hx => ?_, d * (c m - c k),
      q * (f - c k • 1) - d • 1, by rw [norm_mul, d1, h k k.lt_succ_self, one_mul], (witt_subspace_eq_lem_336.mul (a.core_arithmetic_prop_lem_12 (c1 k))).core_arithmetic_prop_lem_12 d1.le,
      fun j => ((core_arithmetic_exists_lem_182 j).mul_left (cm k j)).sub_left ((Commute.one_left _).smul_left _), ?_⟩
    · rcases (Nat.lt_succ_iff.1 l).eq_or_lt with rfl | l
      · exact hx.mul (g2 i) g1
      · rw [(g2 k).eq]; exact (coreArithmeticDef_2204 i l x hx).mul (g2 k).symm (a.core_arithmetic_prop_lem_12 (c1 k))
    · rw [sub_mul, mul_assoc, (cm k m).eq, ← mul_assoc, ← add_sub_assoc, ← add_mul, e, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
      module
end

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [NormedField K] [IsUltrametricDist K]
theorem complex_analytic_eq_lem_318 {A : CoreArithmeticNs1920 n K} {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (h : ArtinGaloisNs2372 r A) (x : IsPolynomialRingsEqPred490 n K) : ‖A *ᵥ x‖ ≤ r * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ j, A i j * x j‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
      (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) abelianHeightsDef_526)
theorem matrix_linear_eq_zero_lem_640 (x y : IsPolynomialRingsEqPred490 n K) : ‖ad L K x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := complex_analytic_eq_lem_318 (norm_nonneg x) (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul_le _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (norm_intCast_le_one K _)).trans (norm_le_pi_norm x k))) y
theorem norm_le_lem_510 {x : IsPolynomialRingsEqPred490 n K} (h : ‖x‖ ≤ 1) : CoreArithmeticNs3552 (toLin' (ad L K x)) := fun y =>
  (matrix_linear_eq_zero_lem_640 x y).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem linear_recurrence_prop_of_norm_lem_4 {h x y : IsPolynomialRingsEqPred490 n K} (n1 : ‖h‖ ≤ 1) {c : K} (c1 : ‖c‖ ≤ 1) (a : ConvexMeasureGenNs (toLin' (ad L K h)) x)
    (b : ConvexMeasureGenNs (toLin' (ad L K h) - c • 1) y) : ConvexMeasureGenNs (toLin' (ad L K h) - c • 1) (ad L K x *ᵥ y) :=
  ConvexMeasureGenNs.matrix_linear_eq_lem_10708 (fun x y => ad L K x *ᵥ y) matrix_linear_eq_zero_lem_640 (fun x y => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, toLin'_apply, mulVec_sub, mulVec_smul]
    rw [matrix_linear_eq_lem_128, add_sub_assoc]) (norm_le_lem_510 n1) ((norm_le_lem_510 n1).core_arithmetic_prop_lem_12 c1) a b
end

variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n}
theorem fin_place_ideal_val_le_lem_4 {m : ℕ} (h : ¬ l ∣ m) : ‖(m : ℚ_[l])‖ = 1 := le_antisymm (norm_natCast_le_one _ m) (not_lt.1 fun d =>
  h (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by rwa [Int.cast_natCast]))))

theorem matrix_linear_eq_lem_6384 (ln : n < l) {h z : IsPolynomialRingsEqPred490 n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : ConvexMeasureGenNs (toLin' (ad L ℚ_[l] h) - (1 : ℚ_[l]) • 1) z) :
    ad L ℚ_[l] z ^ n = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : End ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l]), ∀ X, d X = ad L ℚ_[l] h * X - X * ad L ℚ_[l] h :=
    ⟨LinearMap.mulLeft _ _ - LinearMap.mulRight _ _, fun _ => rfl⟩
  have matrix_linear_le_lem_368 : CoreArithmeticNs3552 d := fun X => hd X ▸ matrix_le_lem_102 (matrixLinearDef_216 ((polynomial_rings_eq_lem_2428 h).trans n1) X) (norm_sum_eq_lem_28 ((polynomial_rings_eq_lem_2428 h).trans n1) X)
  have k : ∀ i : ℕ, ConvexMeasureGenNs (d - (i : ℚ_[l]) • 1) (ad L ℚ_[l] z ^ i) := fun i => by
    induction i with
    | zero => exact mvpoly_poly_mem_lem_44 fun ε e => ⟨1, fun k m => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' m
        simpa [pow_succ, hd] using e.le⟩
    | succ i ih =>
      rw [pow_succ']
      exact ConvexMeasureGenNs.matrix_linear_eq_lem_10708 (fun x X => ad L ℚ_[l] x * X) (fun x X => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_2428 x) (norm_nonneg _)))
        (fun x X => by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, toLin'_apply, hd, matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_4996, Nat.cast_succ,
            sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
          module) ((norm_le_lem_510 n1).core_arithmetic_prop_lem_12 norm_one.le) (matrix_linear_le_lem_368.core_arithmetic_prop_lem_12 (norm_natCast_le_one _ i)) a ih
  have e := (ad L ℚ_[l] z).aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (charpoly_monic _).coeff_natDegree, one_smul, charpoly_natDegree_eq_dim,
    Fintype.card_fin] at e
  rwa [sum_eq_zero_of_norm_lem matrix_linear_le_lem_368 Nat.cast (norm_natCast_le_one _) n n (fun i m => by
    rw [← Nat.cast_sub m.le]; exact fin_place_ideal_val_le_lem_4 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) _
    (fun i => (IsSubmoduleIffPred _).smul_mem _ (k i)) (eq_neg_of_add_eq_zero_left e ▸ (IsSubmoduleIffPred _).neg_mem (k n)), zero_add] at e

theorem norm_abs_le_lem_60 {A u : CoreArithmeticNs1920 n ℚ_[l]} (a : ‖A‖ ≤ 1) (b : ‖u‖ ≤ 1) (j : ℕ) : ‖A ^ j - u ^ j‖ ≤ ‖A - u‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show A ^ (j + 1) - u ^ (j + 1) = (A ^ j - u ^ j) * A + u ^ j * (A - u) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact norm_le_lem_690 ((norm_sum_eq_lem_28 a _).trans ih) (matrixLinearDef_216 (pow_mem (S := core_arithmetic_mem_lem_4 n l) b j) _)

theorem submoduleDef_50 {A : CoreArithmeticNs1920 n ℚ_[l]} (a : ‖A‖ ≤ 1) : ∃ Q, ‖Q‖ ≤ 1 ∧ (∀ S : Submodule ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l]), (∀ k : ℕ, A ^ k ∈ S) → Q ∈ S) ∧
    A * Q = Q * A ∧ A * Q * (A * Q) = A * Q ∧ (∃ k, ‖A ^ (k + 1) - A * Q‖ < 1) ∧ ∀ x, (A * Q) *ᵥ x = 0 ↔ ConvexMeasureGenNs (toLin' A) x := by
  have le : ∀ S : Set (CoreArithmeticNs1920 n ℚ_[l]), IsClosed S → (∀ k : ℕ, A ^ k ∈ S) → ∀ Q ∈ (Submonoid.powers A).topologicalClosure, Q ∈ S :=
    fun S c h Q m => closure_minimal (by rintro _ ⟨k, rfl⟩; exact h k) c m
  have matrixLinearDef_486 := le _ Metric.isClosed_closedBall fun k => mem_closedBall_zero_iff.2 (pow_mem (S := core_arithmetic_mem_lem_4 n l) a k)
  obtain ⟨_, ⟨Q, m, rfl⟩, e⟩ := exists_idempotent_in_compact_subsemigroup (fun r : CoreArithmeticNs1920 n ℚ_[l] => continuous_id.mul continuous_const)
    ((A * ·) '' (Submonoid.powers A).topologicalClosure) ⟨_, 1, one_mem _, rfl⟩
    (((isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure matrixLinearDef_486).image (continuous_const.mul continuous_id)) (by
      rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
      exact ⟨_, mul_mem p (mul_mem (subset_closure (Submonoid.mem_powers A)) q), (mul_assoc _ _ _).symm⟩)
  have h_eq_hyp_8096 := mem_closedBall_zero_iff.1 (matrixLinearDef_486 Q m)
  have ap : ∀ δ > 0, ∃ k, ‖A ^ (k + 1) - A * Q‖ < δ := fun δ d => by
    obtain ⟨_, ⟨k, rfl⟩, h⟩ := Metric.mem_closure_iff.1 m δ d
    rw [dist_comm, dist_eq_norm] at h
    exact ⟨k, by rw [pow_succ', ← mul_sub]; exact (matrixLinearDef_216 a _).trans_lt h⟩
  refine ⟨Q, h_eq_hyp_8096, fun S h => le S S.closed_of_finiteDimensional h Q m, le {Q | A * Q = Q * A} (isClosed_eq
    (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) (fun k => (Commute.self_pow A k).eq) Q m, e,
    ap 1 one_pos, fun x => ⟨fun h => mvpoly_poly_mem_lem_44 fun ε e => ?_, fun h => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e' => ?_)⟩⟩
  all_goals
    have p : 0 < ‖x‖ + 1 := by positivity
    obtain ⟨k, hk⟩ := ap _ (div_pos ‹0 < ε› p)
    have w : ∀ B : CoreArithmeticNs1920 n ℚ_[l], ‖B‖ ≤ ‖A ^ (k + 1) - A * Q‖ → ‖B *ᵥ x‖ ≤ ε := fun B b => (norm_sum_le_lem_100 B x).trans ((mul_le_mul (b.trans hk.le)
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (div_pos ‹0 < ε› p).le).trans_eq (div_mul_cancel₀ ε p.ne'))
  · refine ⟨k + 1, fun j m => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' m
    have := w _ le_rfl
    rw [sub_mulVec, h, sub_zero] at this
    rw [← toLin'_pow, toLin'_apply, pow_add, ← mulVec_mulVec]
    exact (norm_le_lem_68 (pow_mem (S := core_arithmetic_mem_lem_4 n l) a j) _).trans this
  · obtain ⟨N, hN⟩ := h.ev e'
    have h1 := hN ((k + 1) * (N + 1)) (by nlinarith)
    have h2 := w _ (norm_abs_le_lem_60 (pow_mem (S := core_arithmetic_mem_lem_4 n l) a (k + 1)) ((matrixLinearDef_216 a Q).trans h_eq_hyp_8096) (N + 1))
    rw [← toLin'_pow, toLin'_apply] at h1
    rw [IsIdempotentElem.pow_succ_eq N e, ← pow_mul, sub_mulVec] at h2
    simpa using matrix_le_lem_102 h1 h2

theorem polynomial_rings_mem_of_separable_val_lem {K : Type} [Field K] (ι : ℚ_[l] →+* K) {V : CoreArithmeticNs2466 n ℚ_[l]} {W : CoreArithmeticNs2466 n K}
    (st : ∀ a ∈ V, ∀ w ∈ W, ι.mapMatrix (ad L ℚ_[l] a) *ᵥ w ∈ W) {y : IsPolynomialRingsEqPred490 n ℚ_[l]}
    (m : y ∈ Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b}) :
    ∃ f : End K W, LinearMap.trace K W f = 0 ∧ ∀ w, (f w).1 = ι.mapMatrix (ad L ℚ_[l] y) *ᵥ w.1 := by
  have ex : ∀ a ∈ V, ∃ f : End K W, ∀ w, (f w).1 = ι.mapMatrix (ad L ℚ_[l] a) *ᵥ w.1 := fun a m =>
    ⟨(ι.mapMatrix (ad L ℚ_[l] a)).mulVecLin.restrict (st a m), fun _ => rfl⟩
  induction m using Submodule.span_induction with
  | mem y m =>
    obtain ⟨a, matrix_eq_lem_2602, b, coreArithmeticDef_2492, rfl⟩ := m
    obtain ⟨f, hf⟩ := ex a matrix_eq_lem_2602
    obtain ⟨g, hg⟩ := ex b coreArithmeticDef_2492
    exact ⟨f * g - g * f, by rw [map_sub, LinearMap.trace_mul_comm, sub_self], fun w => by
      simp only [LinearMap.sub_apply, Submodule.coe_sub, End.mul_apply, hf, hg, matrix_linear_eq_lem_4996, map_sub, map_mul, sub_mulVec, mulVec_mulVec]⟩
  | zero => exact ⟨0, map_zero _, fun w => by rw [sum_eq_zero_lem_176, map_zero, zero_mulVec]; rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := a
    obtain ⟨g, matrixLinearDef_936, hg⟩ := b
    exact ⟨f + g, by rw [map_add, linear_recurrence_eq_lem_96, matrixLinearDef_936, add_zero], fun w => by
      rw [LinearMap.add_apply, Submodule.coe_add, hf, hg, matrix_linear_eq_lem_7480, map_add, add_mulVec]⟩
  | smul d y _ a =>
    obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := a
    exact ⟨ι d • f, by rw [map_smul, linear_recurrence_eq_lem_96, smul_zero], fun w => by
      rw [LinearMap.smul_apply, Submodule.coe_smul, hf, matrix_linear_eq_zero_lem_1314, ← smul_mulVec]
      exact congrArg (· *ᵥ w.1) (Matrix.ext fun i j => (map_mul ι d _).symm)⟩

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {ι : ℚ_[l] →+* K}
theorem card_le_of_mvpoly_poly_lem_46 {W : CoreArithmeticNs2466 n K} {F : End K (IsPolynomialRingsEqPred490 n K)} (hW : ∀ w ∈ W, ConvexMeasureGenNs F w) {f : End K W} (hf : ∀ w, (f w).1 = F w.1) :
    ‖LinearMap.trace K W f‖ < 1 := by
  rw [LinearMap.trace_eq_matrix_trace K (finBasis K W), trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  refine Multiset.sum_induction (fun z : K => ‖z‖ < 1) _ (fun _ _ a b => (norm_add_le_max _ _).trans_lt (max_lt a b)) (by simp) fun μ r => ?_
  obtain ⟨w, e, polynomial_rings_lt_lem_158⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly f μ).2 (Polynomial.isRoot_of_mem_roots r)).exists_hasEigenvector
  exact (hW _ w.2).norm_le_of_matrix_abs_lem_2 ((hf w).symm.trans (congrArg Subtype.val (End.mem_eigenspace_iff.1 e))) fun z => polynomial_rings_lt_lem_158 (Subtype.ext z)
variable (core_arithmetic_eq_lem_18448 : ∀ a, ‖ι a‖ = ‖a‖)
include core_arithmetic_eq_lem_18448
theorem norm_lt_of_submodule_matrix_lem (ln : n < l) {V : CoreArithmeticNs2466 n ℚ_[l]} {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (n1 : ‖y‖ ≤ 1)
    (m : y ∈ Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b}) (h : ∀ x ∈ V, ConvexMeasureGenNs (toLin' (ad L ℚ_[l] y)) x)
    (c : K) (x : IsPolynomialRingsEqPred490 n K) (x0 : x ≠ 0) (e : ι.mapMatrix (ad L ℚ_[l] y) *ᵥ x = c • x) : ‖c‖ < 1 := by
  have matrixDef_726 : ∀ x : IsPolynomialRingsEqPred490 n ℚ_[l], ‖fun i => ι (x i)‖ ≤ ‖x‖ := fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (core_arithmetic_eq_lem_18448 _).trans_le (norm_le_pi_norm x i)
  have up : ∀ a ∈ V, ConvexMeasureGenNs (toLin' (ι.mapMatrix (ad L ℚ_[l] y))) fun i => ι (a i) := fun a matrix_eq_lem_2602 => mvpoly_poly_mem_lem_44 fun ε e => by
    obtain ⟨N, hN⟩ := (h a matrix_eq_lem_2602).ev e
    refine ⟨N, fun k l' => ?_⟩
    have := hN k l'
    rw [← toLin'_pow, toLin'_apply] at this ⊢
    rw [← map_pow, sum_eq_lem_322 ι _ a]
    exact (matrixDef_726 _).trans this
  obtain ⟨y', ny, mvpolyPolyMvpolyDef_202⟩ : ∃ y' : IsPolynomialRingsEqPred490 n K, ‖y'‖ ≤ 1 ∧ ι.mapMatrix (ad L ℚ_[l] y) = ad L K y' := ⟨_, (matrixDef_726 y).trans n1, matrix_sum_eq_lem_132 ι y⟩
  rw [mvpolyPolyMvpolyDef_202] at up e
  have c1 : ‖c‖ ≤ 1 := by
    have := norm_le_lem_510 (L := L) ny x
    rw [toLin'_apply, e, norm_smul] at this
    exact le_of_mul_le_mul_right (this.trans_eq (one_mul _).symm) (norm_pos_iff.2 x0)
  obtain ⟨W, hW⟩ : ∃ W : CoreArithmeticNs2466 n K, ∀ w, w ∈ W ↔ ConvexMeasureGenNs (toLin' (ad L K y') - c • 1) w :=
    ⟨IsSubmoduleIffPred (toLin' (ad L K y') - c • 1), fun _ => witt_subspace_iff_lem_130⟩
  obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := polynomial_rings_mem_of_separable_val_lem ι (W := W) (fun a matrix_eq_lem_2602 w submodule_eq_lem_196 => by
    rw [matrix_sum_eq_lem_132 ι a]; exact (hW _).2 (linear_recurrence_prop_of_norm_lem_4 ny c1 (up a matrix_eq_lem_2602) ((hW w).1 submodule_eq_lem_196))) m
  have t := card_le_of_mvpoly_poly_lem_46 (fun w => (hW w).1) (f := f - c • 1) fun w => by
    simp only [LinearMap.sub_apply, Submodule.coe_sub, hf, mvpolyPolyMvpolyDef_202, toLin'_apply, LinearMap.smul_apply, End.one_apply, Submodule.coe_smul]
  have IsMatrixLinearLePred76 : x ∈ W := (hW x).2 (mvpoly_poly_mem_lem_44 fun ε e' => ⟨1, fun k m => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' m
    rw [pow_succ, End.mul_apply, LinearMap.sub_apply, toLin'_apply, e, LinearMap.smul_apply, End.one_apply, sub_self, map_zero, norm_zero]
    exact e'.le⟩)
  have p : 0 < finrank K W := finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, IsMatrixLinearLePred76⟩, fun z => x0 (congrArg Subtype.val z)⟩
  rwa [map_sub, linear_recurrence_eq_lem_96, zero_sub, norm_neg, map_smul, LinearMap.trace_one, norm_smul, ← map_natCast ι, core_arithmetic_eq_lem_18448, fin_place_ideal_val_le_lem_4 (Nat.not_dvd_of_pos_of_lt p
    (W.finrank_le.trans_lt ((finrank_fin_fun K).trans_lt ln))), mul_one] at t

theorem norm_exists_of_matrix_lem_6 {Y : CoreArithmeticNs1920 n ℚ_[l]} (n1 : ‖Y‖ ≤ 1) (norm_le_of_matrix_abs_lem_2 : ∀ (c : K) x, x ≠ 0 → ι.mapMatrix Y *ᵥ x = c • x → ‖c‖ < 1) :
    ∃ k, ‖Y ^ (k + 1)‖ < 1 := by
  obtain ⟨Q, -, -, c, id, ⟨k, hk⟩, -⟩ := submoduleDef_50 n1
  refine ⟨k, by_contra fun matrix_eq_lem_630 => ?_⟩
  have matrix_linear_eq_lem_2250 : Y * Q * Y = Y * (Y * Q) := by rw [mul_assoc, ← c]
  generalize Y * Q = u at id hk matrix_linear_eq_lem_2250
  obtain ⟨x, hx⟩ : ∃ x, ι.mapMatrix u *ᵥ x ≠ 0 := by
    by_contra! z
    rw [show u = 0 from Matrix.map_injective ι.injective ((ext_iff_mulVec.2 fun x => (z x).trans (zero_mulVec x).symm).trans
      (map_zero ι.mapMatrix).symm), sub_zero] at hk
    exact matrix_eq_lem_630 hk
  obtain ⟨W, hW⟩ : ∃ W : CoreArithmeticNs2466 n K, ∀ w, w ∈ W ↔ ι.mapMatrix u *ᵥ w = w :=
    ⟨LinearMap.eqLocus (ι.mapMatrix u).mulVecLin LinearMap.id, fun _ => Iff.rfl⟩
  haveI : Nontrivial W := ⟨⟨⟨ι.mapMatrix u *ᵥ x, (hW _).2 (by rw [mulVec_mulVec, ← map_mul, id])⟩, 0,
    fun z => hx (congrArg Subtype.val z)⟩⟩
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue ((toLin' (ι.mapMatrix Y)).restrict (p := W) (q := W) fun w m => (hW _).2 (by
    rw [toLin'_apply, mulVec_mulVec, ← map_mul, matrix_linear_eq_lem_2250, map_mul, ← mulVec_mulVec, (hW w).1 m]))
  obtain ⟨⟨w, submodule_eq_lem_196⟩, e, polynomial_rings_lt_lem_158⟩ := hμ.exists_hasEigenvector
  replace polynomial_rings_lt_lem_158 : w ≠ 0 := fun z => polynomial_rings_lt_lem_158 (Subtype.ext z)
  replace e : toLin' (ι.mapMatrix Y) w = μ • w := congrArg Subtype.val (End.mem_eigenspace_iff.1 e)
  have h1 := pow_lt_one₀ (norm_nonneg _) (norm_le_of_matrix_abs_lem_2 μ w polynomial_rings_lt_lem_158 e) k.succ_ne_zero
  have h2 := complex_analytic_eq_lem_318 (A := ι.mapMatrix (Y ^ (k + 1) - u)) (norm_nonneg (Y ^ (k + 1) - u))
    (fun i j => (core_arithmetic_eq_lem_18448 _).trans_le ((norm_le_lem_1184 (norm_nonneg _)).1 le_rfl i j)) w
  rw [map_sub, sub_mulVec, (hW w).1 submodule_eq_lem_196, map_pow, ← toLin'_apply, toLin'_pow,
    End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 e, polynomial_rings_lt_lem_158⟩] at h2
  have h0 : ‖μ ^ (k + 1) • w‖ = ‖μ‖ ^ (k + 1) * ‖w‖ := by rw [norm_smul, norm_pow]
  have h3 := matrix_le_lem_102 (h0.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)))
    (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)))
  rw [sub_sub_cancel] at h3
  exact polynomial_rings_lt_lem_158 (witt_subspace_iff_of_norm_lem h3 (max_lt h1 hk))
end

theorem norm_exists_of_submodule_lem_8 (ln : n < l) {V : CoreArithmeticNs2466 n ℚ_[l]} {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (n1 : ‖y‖ ≤ 1)
    (m : y ∈ Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b}) (h : ∀ x ∈ V, ConvexMeasureGenNs (toLin' (ad L ℚ_[l] y)) x) :
    ∃ k, ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1 :=
  norm_exists_of_matrix_lem_6 (norm_algebraMap' (IsAbsIffPred30 l)) ((polynomial_rings_eq_lem_2428 y).trans n1) (norm_lt_of_submodule_matrix_lem (norm_algebraMap' (IsAbsIffPred30 l)) ln n1 m h)

end PureShimura.ArtinGaloisNs896.A
