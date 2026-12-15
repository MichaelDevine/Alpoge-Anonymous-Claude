import Proofs.LinearRecurrence.CoreArithmeticNs1734LinearRecurrenceMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : CoreArithmeticNs1920 n F}
def MatrixLinearNs1248 (r : ℝ) (A : CoreArithmeticNs1920 n F) : Prop := ∀ i j, ‖A i j‖ ≤ r
theorem MatrixLinearNs1248.mul (h : MatrixLinearNs1248 r A) (h' : MatrixLinearNs1248 s B) (hr : 0 ≤ r) (hs : 0 ≤ s) : MatrixLinearNs1248 (r * s) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem MatrixLinearNs1248.suppCoeffDef (h : MatrixLinearNs1248 r A) (hr : 0 ≤ r) (v : IsPolynomialRingsEqPred490 n F) : ‖A *ᵥ v‖ ≤ r * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun k _ => (norm_mul _ _).trans_le (mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hr)
theorem matrix_le_lem_102 (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
theorem MatrixLinearNs1248.prime_spectrum_ideal_norm_ideal_le_lem_2 (h : MatrixLinearNs1248 1 A) (h' : MatrixLinearNs1248 1 B) (e : B * A = 1) (v : IsPolynomialRingsEqPred490 n F) : ‖A *ᵥ v‖ = ‖v‖ :=
  ((h.suppCoeffDef one_pos.le v).trans_eq (one_mul _)).antisymm (by
    have := h'.suppCoeffDef one_pos.le (A *ᵥ v)
    rwa [mulVec_mulVec, e, one_mulVec, one_mul] at this)
omit [IsUltrametricDist F] in
theorem MatrixLinearNs1248.smul (h : MatrixLinearNs1248 r A) (c : F) : MatrixLinearNs1248 (‖c‖ * r) (c • A) := fun i j =>
  (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg c))
omit [IsUltrametricDist F] in
theorem norm_sum_exists_lem_8 (A : CoreArithmeticNs1920 n F) : ∃ r, 0 < r ∧ MatrixLinearNs1248 r A := ⟨∑ i, ∑ j, ‖A i j‖ + 1, by positivity, fun i j =>
  ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
    (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans (le_add_of_nonneg_right one_pos.le)⟩
theorem exp_le_lem_506 [CharZero F] (h : IsNilpotent A) : ∃ r, 0 ≤ r ∧ ∀ t : F, ‖t‖ ≤ 1 → MatrixLinearNs1248 r (exp (t • A)) := by
  obtain ⟨m, hm⟩ := h
  choose r abelianHeightsDef_526 hr using fun i : ℕ => norm_sum_exists_lem_8 ((i.factorial : ℚ)⁻¹ • A ^ i)
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) => (abelianHeightsDef_526 i).le
  refine ⟨_, h0, fun t ht a b => ?_⟩
  rw [IsNilpotent.exp_eq_sum (k := m) (by rw [smul_pow, hm, smul_zero]), Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [smul_pow, smul_comm]
  exact ((hr i).smul _ a b).trans ((mul_le_of_le_one_left (abelianHeightsDef_526 i).le ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ht))).trans
    (Finset.single_le_sum (fun i _ => (abelianHeightsDef_526 i).le) hi))
end
theorem small (l : ℕ) [Fact l.Prime] (r : ℝ) : ∃ m : ℕ, ‖((l ^ m : ℕ) : ℚ_[l])‖ * r ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  refine ⟨m, ?_⟩
  rw [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
  exact inv_mul_le_one_of_le₀ hm.le (by positivity)
section
variable {p n : ℕ}
def polynomial_rings_prop_lem_284 (q : primeDef_186 p) : CoreArithmeticNs1920 n (PolynomialRingsNs402 p) →+* CoreArithmeticNs1920 n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) q).mapMatrix
theorem core_arithmetic_iff_lem_1024 {q : primeDef_186 p} {r : ℝ} {a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} : CoreArithmeticNs816 q r a ↔ MatrixLinearNs1248 r (polynomial_rings_prop_lem_284 q a) := Iff.rfl
theorem polynomial_rings_eq_of_mvpoly_poly_lem_898 {a b : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (h : ∀ q, polynomial_rings_prop_lem_284 q a = polynomial_rings_prop_lem_284 q b) : a = b :=
  Matrix.ext fun i j => funext fun q => congrFun (congrFun (h q) i) j
theorem core_arithmetic_prop_lem_1744 {N : ℕ} {a a' : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (h0 : 0 < N) (e : a * a' = 1)
    (h : ∀ q : primeDef_186 p, MatrixLinearNs1248 1 ((N : ℚ_[q.1.1]) • polynomial_rings_prop_lem_284 q a) ∧ MatrixLinearNs1248 1 ((N : ℚ_[q.1.1]) • polynomial_rings_prop_lem_284 q a')) : CoreArithmeticNs2324 N a :=
  ⟨h0, .of_mul_eq_one _ e, matrix_linear_iff_lem_100.2 fun q => (h q).1, matrix_linear_iff_lem_100.2 fun q => by rw [inv_eq_right_inv e]; exact (h q).2⟩
theorem core_arithmetic_eq_lem_16864 {Lt : MatrixMatrixSumStruct n} {a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (h : Lie.MatrixLinearNs34 Lt a) (q : primeDef_186 p) : Lie.MatrixLinearNs34 Lt (polynomial_rings_prop_lem_284 q a) :=
  ⟨h.1.map _, artin_galois_eq_lem_9362 h.2 _⟩
theorem prime_mem_lem_4 {q : primeDef_186 p} {A : CoreArithmeticNs1920 n ℚ_[q.1.1]} (h : MatrixLinearNs1248 1 A) (N : ℕ) : MatrixLinearNs1248 1 ((N : ℚ_[q.1.1]) • A) := fun i j =>
  (h.smul _ i j).trans ((mul_one _).trans_le (norm_le_lem_1184 q N))
variable {D : PolynomialRingsNs280} [Fact p.Prime]
theorem abs_exists_lem_514 {a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (h : a ∈ MatrixLinearNs806 D p) (k : ℕ) : a ^ k ∈ MatrixLinearNs806 D p :=
  Nat.rec (pow_zero a ▸ K.core_arithmetic_mem_lem_922 K.matrix_linear_exists_lem_464) (fun k ih => pow_succ a k ▸ K.core_arithmetic_mem_lem_1212 ih h) k
theorem core_arithmetic_exists_lem_1052 {k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (h3 : 3 < p) (h : k ∈ matrix_linear_exists_lem_1216 D p 3) : CoreArithmeticNs2324 1 k :=
  core_arithmetic_prop_lem_1744 one_pos (K.core_arithmetic_mem_lem_406 h3 h.1) fun q => ⟨prime_mem_lem_4 (core_arithmetic_mem_lem_518 h q).1 1, prime_mem_lem_4 (core_arithmetic_mem_lem_518 h q).2 1⟩
theorem ComplexAnalyticNs18.IsAnalyticLtPred {C : D.LinearRecurrenceNs6} {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e} {b γ} (h : ComplexAnalyticNs18 P b γ) : P.ConvexMeasureSitesNs2 :=
  let ⟨_, _, _, _, _, _, _, a, _⟩ := h.2.1
  a.2.1
end

theorem core_arithmetic_eq_lem_9378 (grp : IsMatrixLinearExistsPred648) (sum_eq_lem_2258 : IsCoprimeMemPred4) (red : IsArtinGaloisExistsPred504) (rat : MvpolyPolyAnalyticStruct4) (sum_le_of_card_lem_18 : IsCardExistsPred14) : IsArtinGaloisEqPred930 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, h1, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun deriv_norm_integral_le_lem => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace sum_eq_lem_2258 := fun a h => core_arithmetic_eq_lem_16864 ((sum_eq_lem_2258 p e eg (by omega)).2 a h).1 q
  have core_arithmetic_ne_zero_lem_70 : 3 < p := by omega
  have h_zmod_eq_hyp_30 := bs.2.2.2.1
  have u : (matrix_linear_mem_lem_2370 D.L ℚ).det ≠ 0 := L.det_ne_zero_lem_14 D.mem
  obtain ⟨s, z, h, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, matrixLinearDef_216, e1, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, prop_fld_68, prop_fld_1064, -⟩ := prod_exists_of_det_lem u (sum_eq_lem_2258 γ h_zmod_eq_hyp_30.1)
  obtain ⟨τ, h_le_hyp_8912, h_le_hyp_5996, h_eq_hyp_1000⟩ := tau q h mvpolyPolyDef_950
  obtain ⟨core_arithmetic_le_lem_4728, h_step_hyp_38372⟩ := K.core_arithmetic_mem_lem_938 core_arithmetic_ne_zero_lem_70 (sub h_le_hyp_8912)
  have core_arithmetic_le_lem_2850 : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from core_arithmetic_le_lem_4728.trans (mul_eq_one_comm.1 core_arithmetic_le_lem_4728).symm).mul_pow, core_arithmetic_le_lem_4728, one_pow]
  have core_arithmetic_le_lem_3670 : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 h_zmod_eq_hyp_30.1).trans (K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 h_zmod_eq_hyp_30.1).symm).mul_pow, K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 h_zmod_eq_hyp_30.1, one_pow]
  obtain ⟨l, convexMeasureDef_642, l1, h_step_hyp_61248⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ polynomial_rings_prop_lem_284 q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      h_eq_hyp_1000 z 2 (by exact_mod_cast core_arithmetic_eq_lem_9840)⟩
  have h_step_hyp_29112 : ∀ j : ℕ, polynomial_rings_prop_lem_284 q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, h_step_hyp_61248, mulVec_smul, ih, smul_smul, pow_succ']
  have h_step_hyp_4176 : Commute (polynomial_rings_prop_lem_284 q τ) s := matrix_linear_eq_of_matrix_abs_lem_2 mvpolyPolyDef_950 fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← linear_recurrence_eq_lem_486.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show polynomial_rings_prop_lem_284 q τ *ᵥ x = _ from h_eq_hyp_1000 x i a, show polynomial_rings_prop_lem_284 q τ *ᵥ s *ᵥ x = _ from h_eq_hyp_1000 _ i this,
      mulVec_smul]
  have PolynomialRingsNs1846 : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (matrixLinearDef_216.smul t) (matrixLinearDef_216.smul t')]
  have PolynomialRingsNs1210 : ∀ k : ℕ, polynomial_rings_prop_lem_284 q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (MatrixLinearNs1452.MatrixLinearNs1444.matrix_linear_exists_lem_704 linear_recurrence_eq_lem_500).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← PolynomialRingsNs1846, one_smul]
  have PolynomialRingsNs1130 : ∀ j k : ℕ, polynomial_rings_prop_lem_284 q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = polynomial_rings_prop_lem_284 q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : polynomial_rings_prop_lem_284 q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * polynomial_rings_prop_lem_284 q (τ ^ j) :=
      CombinatoricsGraphNs408.mvpoly_poly_eq_lem_416 (by rw [Matrix.mul_smul, (sum_eq_lem_2258 _ (abs_exists_lem_514 (sub h_le_hyp_8912) j)).2, h_step_hyp_29112, L.matrix_linear_eq_zero_lem_1314, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (matrixLinearDef_216.smul _) (matrixLinearDef_216.smul _)
    rw [map_mul, map_mul, PolynomialRingsNs1210, ← Matrix.mul_assoc, show polynomial_rings_prop_lem_284 q (τ ^ j) * s ^ k = s ^ k * polynomial_rings_prop_lem_284 q (τ ^ j) from
      map_pow (polynomial_rings_prop_lem_284 q) τ j ▸ (h_step_hyp_4176.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, core_arithmetic_le_lem_2850,
      map_one, Matrix.mul_one, Matrix.mul_assoc, PolynomialRingsNs1846, add_sub_cancel]
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := exp_le_lem_506 matrixLinearDef_216
  obtain ⟨m, hm⟩ := small q.1.1 r
  have deriv_norm_integral_le_lem_2 : ∀ j k : ℕ, CoreArithmeticNs2324 (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (val_lt_lem_128 (core_arithmetic_le_lem_2850 j) (mul_eq_one_comm.1 (core_arithmetic_le_lem_2850 j))) _ _).symm.trans (by rw [core_arithmetic_le_lem_3670, map_one])
    refine core_arithmetic_prop_lem_1744 (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have mvpoly_poly_eq_lem_1986 := core_arithmetic_iff_lem_1024.1 ((core_arithmetic_mem_lem_518 h_zmod_eq_hyp_30 q').1.pow k)
    have polynomial_rings_eq_lem_4406 := core_arithmetic_iff_lem_1024.1 ((core_arithmetic_mem_lem_518 h_zmod_eq_hyp_30 q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (matrix_le_lem_102 _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (norm_le_lem_1184 _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (norm_le_lem_1184 _ k))
      have matrix_linear_eq_lem_9940 := congrArg (polynomial_rings_prop_lem_284 q') e2
      rw [map_mul, map_one, PolynomialRingsNs1130] at matrix_linear_eq_lem_9940
      rw [PolynomialRingsNs1130, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * polynomial_rings_prop_lem_284 q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (polynomial_rings_prop_lem_284 q' _), ← map_mul, mul_eq_one_comm.1 (core_arithmetic_le_lem_3670 k), map_one, Matrix.one_mul, PolynomialRingsNs1846,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) matrix_linear_eq_lem_9940]
      exact ⟨fun a b => ((mvpoly_poly_eq_lem_1986.mul (hr _ t1) one_pos.le abelianHeightsDef_526).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul polynomial_rings_eq_lem_4406 abelianHeightsDef_526 one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : polynomial_rings_prop_lem_284 q' τ = 1 := h_le_hyp_5996 q' a
      have t2 : polynomial_rings_prop_lem_284 q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (polynomial_rings_prop_lem_284 q' _), ← t1, ← map_mul, core_arithmetic_le_lem_4728, map_one, t1]
      simp only [map_mul, map_pow (polynomial_rings_prop_lem_284 q') τ, map_pow (polynomial_rings_prop_lem_284 q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨prime_mem_lem_4 mvpoly_poly_eq_lem_1986 _, prime_mem_lem_4 polynomial_rings_eq_lem_4406 _⟩
  obtain ⟨B, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, h_mem_hyp_2270, h_norm_le_hyp_56, h_norm_le_hyp_86, -⟩ := sum_le_of_card_lem_18 γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.matrix_linear_eq_lem_12938 core_arithmetic_ne_zero_lem_70⟩ (by simp) (K.core_arithmetic_mem_lem_922 K.matrix_linear_exists_lem_464) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [core_arithmetic_eq_lem_14808]; exact ((red p e eg (by omega)).1 P bs.IsAnalyticLtPred).1, abs_exists_lem_514 h_step_hyp_38372 i, fun k => by rw [inv_eq_left_inv (core_arithmetic_le_lem_2850 i)]; exact deriv_norm_integral_le_lem_2 i k,
      by rw [inv_eq_left_inv (core_arithmetic_le_lem_2850 i), Matrix.mul_one, core_arithmetic_le_lem_2850]; exact core_arithmetic_exists_lem_1052 core_arithmetic_ne_zero_lem_70 K.core_arithmetic_mem_lem_1244⟩
  have f := congrArg (fun x => ‖polynomial_rings_prop_lem_284 q (τ ^ i) *ᵥ x‖) (artin_galois_prop_lem_1174 u (sum_eq_lem_2258 _ (sub h_norm_le_hyp_56)) (prop_fld_1064 _ (Commute.map h_norm_le_hyp_86 (polynomial_rings_prop_lem_284 q))))
  simp only [inv_eq_left_inv (core_arithmetic_le_lem_2850 j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, core_arithmetic_le_lem_2850, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    MatrixLinearNs1248.prime_spectrum_ideal_norm_ideal_le_lem_2 (core_arithmetic_iff_lem_1024.1 (core_arithmetic_mem_lem_518 h_mem_hyp_2270 q).1) (core_arithmetic_iff_lem_1024.1 (core_arithmetic_mem_lem_518 h_mem_hyp_2270 q).2) (by rw [← map_mul, K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 h_mem_hyp_2270.1, map_one]), h_step_hyp_29112, h_step_hyp_29112, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 convexMeasureDef_642) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt prop_fld_68 deriv_norm_integral_le_lem)) f)).symm

section
variable {p : ℕ} {e : Loc p} {b h : CoreArithmeticNs1920 e.s.N e.K}
theorem matrix_eq_lem_2504 (σb : b.map e.σ = b) (N : ℕ) : (b ^ N).map e.σ = b ^ N := (map_pow e.σ.mapMatrix b N).trans (congrArg (· ^ N) σb)
theorem core_arithmetic_eq_lem_17716 (u : IsUnit b) (σb : b.map e.σ = b) : b⁻¹.map e.σ = b⁻¹ := (map_inv' u e.σ.toRingHom).trans (congrArg _ σb)
theorem matrix_abs_eq_lem_16 (σb : b.map e.σ = b) (h_step_hyp_42346 : h.map e.σ = h) (N : ℕ) : e.mvpolyPolyMvpolyDef_246 b N h = b ^ N * h := by
  induction N with
  | zero => rw [pow_zero, Matrix.one_mul]; rfl
  | succ N ih => rw [Loc.mvpolyPolyMvpolyDef_246, ih, Matrix.map_mul, matrix_eq_lem_2504 σb, h_step_hyp_42346, pow_succ', Matrix.mul_assoc]
theorem Loc.CoreArithmeticNs2776.left {h'} (x : e.CoreArithmeticNs2776 h h') (g) : e.CoreArithmeticNs2776 (g * h) (g * h') := let ⟨k, a, b⟩ := x
  ⟨k, a, by rw [b, Matrix.mul_assoc]⟩
theorem core_arithmetic_exists_of_prime_lem_4 [hp : Fact p.Prime] (h : CoreArithmeticNs1920 e.s.N e.K) : ∃ N, e.MatrixLinearNs466 N h := by
  obtain ⟨N, hN⟩ := convex_measure_eq_lem_7126 (p := p) e.v.ν (e.C h)
  refine ⟨N, fun i j => (e.matrixDetDef_36 _).2 (show e.v.ν ((p : ℂ) ^ N * e.C h i j) ≤ 1 from ?_)⟩
  rw [map_mul, map_pow, e.v.hp.2, inv_pow]
  exact inv_mul_le_one_of_le₀ (hN i j) (by positivity)
end
theorem matrix_eq_lem_2070 {n : ℕ} {R : Type} [CommRing R] {g x : CoreArithmeticNs1920 n R} (u : IsUnit g) (h : Commute g x) : Commute g⁻¹ x := by
  obtain ⟨g, rfl⟩ := u
  rw [← Matrix.coe_units_inv]
  exact h.units_inv_left

theorem core_arithmetic_eq_lem_19560 (para : IsLinearRecurrenceExistsPred14) (core_arithmetic_prop_lem_288 : IsArtinGaloisExistsPred140) (grp : IsMatrixLinearExistsPred648) (red : IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred52) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred470) (rat : MvpolyPolyAnalyticStruct4) (sum_le_of_card_lem_18 : IsCardNcardAbsExistsPred) : IsArtinGaloisEqPred1918 :=
    fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c0, -, para⟩ := para g.toPolynomialRingsNs1658
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, core_arithmetic_eq_lem_1400⟩ := core_arithmetic_eq_lem_1400 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1382, -, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 D C g IsCoreArithmeticExistsPred526
  refine ⟨c0 + c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, deriv_norm_integral_le_lem_2, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_eq_lem_1400 p e eg (by omega)
  obtain ⟨Y, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace core_arithmetic_eq_lem_4600 := core_arithmetic_eq_lem_4600 p e eg (by omega) 1
  rw [pow_one, pow_one] at core_arithmetic_eq_lem_4600
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, h_zmod_eq_hyp_30, val_lt_lem_128, wn⟩ := bs
  have core_arithmetic_ne_zero_lem_70 : 3 < p := by omega
  have σ := e.hH.1
  have hγ := matrix_mem_lem_252 (e := e) h_zmod_eq_hyp_30
  have IsMatrixSumEqPred2 : ∀ {P Q : ArtinGaloisNs1088 e}, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : ArtinGaloisNs1088 e}, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q T → ArtinGaloisNs2082 P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : ArtinGaloisNs1088 e} {η}, η ∈ e.IsAbsExistsPred234 → ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : ArtinGaloisNs1088 e} g, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, AbelianHeightsNs16 P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → CoreArithmeticNs3092 x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [core_arithmetic_eq_lem_14808, matrix_eq_lem_2520]; exact (polynomial_rings_not_lem_24 _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨injDef_42, h_step_hyp_16934, matrix_linear_eq_lem_8048, -⟩ := (rat η j s).2 k
  have artinGaloisDef_132 : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have artin_galois_eq_lem_2998 := artinGaloisDef_132 b (.refl b) matrix_linear_eq_lem_8048.symm
  by_contra deriv_norm_integral_le_lem
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 eg) (by omega) x b j (hx.elim (· ▸ (artin_galois_mem_lem_520 wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ h_step_hyp_16934)) σb h_step_hyp_16934 artin_galois_eq_lem_2998 (artinGaloisDef_132 j matrix_linear_eq_lem_8048 (.refl j)) (artin_galois_mem_lem_520 wn).2 injDef_42 deriv_norm_integral_le_lem
  choose N hN using fun i => core_arithmetic_exists_of_prime_lem_4 (h₀⁻¹ * h i)
  choose Q y using fun i => core_arithmetic_prop_lem_288.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' mvpolyPolyMvpolyDef_106 s1 using fun i => core_arithmetic_prop_lem_288.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' matrix_linear_prop_of_prime_lem_26 using fun i => (mvpolyPolyMvpolyDef_106 i).2.elim fun _ a => a.elim fun _ a => (core_arithmetic_eq_lem_4600 (Q i)).1 _ _ _ a.1
  have fx : ∀ i, ArtinGaloisNs2082 (Q' i) ((Q i).core_arithmetic_eq_lem_134 γ) := fun i => core_arithmetic_prop_lem_288.uniq _ _ _ _ _ _ _ (core_arithmetic_prop_lem_288.val_lt_lem_128 _ _ _ _ _ _ (y i) val_lt_lem_128 (matrix_linear_prop_of_prime_lem_26 i))
    (core_arithmetic_prop_lem_288.hk _ _ _ _ γ hγ (y i)) (hk hγ (polynomial_rings_not_lem_24 _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, ArtinGaloisNs2082 ((Q i).core_arithmetic_eq_lem_134 η) ((Q i).matrix_linear_exists_lem j) := fun i => core_arithmetic_prop_lem_288.uniq _ _ _ _ _ _ _ (core_arithmetic_prop_lem_288.hk _ _ _ _ η s.1 (y i))
    (core_arithmetic_prop_lem_288.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have abelianHeightsDef_16 : ∀ i, IsCoreArithmeticExistsPred90 (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := matrix_linear_prop_of_prime_lem_26 i
    exact ⟨h_zmod_eq_hyp_30.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (deriv_norm_integral_le_lem_2 η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, h_mem_hyp_2270, h_le_hyp_9606, h_le_hyp_266, h_step_hyp_45436⟩ := sum_le_of_card_lem_18 p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ polynomial_rings_prop_lem_1164 + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.matrix_linear_eq_lem_12938 core_arithmetic_ne_zero_lem_70⟩ (by simp) (sub s.1) fun i _ => ⟨abelianHeightsDef_16 i, ((r2 _ _).2 ((st i).1.matrixDef_10 (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact core_arithmetic_exists_lem_1052 core_arithmetic_ne_zero_lem_70 h_zmod_eq_hyp_30,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p))⁻¹ = κ at h_mem_hyp_2270 h_le_hyp_9606 h_le_hyp_266 h_step_hyp_45436
  have ex : ∀ a ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 ((Q i).core_arithmetic_eq_lem_134 a) (Q i') → ∃! g, g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ ArtinGaloisNs2082 ((Q i).core_arithmetic_eq_lem_134 a) ((Q i').matrix_linear_exists_lem g) := fun a m r =>
    let ⟨_, m', _⟩ := (polynomial_rings_not_lem_24 _ _ _ (mvpolyPolyMvpolyDef_106 i)).2.2.1 a m
    ((polynomial_rings_not_lem_24 _ _ _ m').2.2.2.2.1 _ _ _ (mvpolyPolyMvpolyDef_106 i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, coreArithmeticDef_2204⟩ := ex κ h_mem_hyp_2270 h_step_hyp_45436
  obtain ⟨h3, abelian_heights_eq_lem_2914, witt_subspace_eq_lem_2272⟩ := (polynomial_rings_not_lem_24 _ _ _ (mvpolyPolyMvpolyDef_106 i)).2.2.1 κ h_mem_hyp_2270
  obtain ⟨e1, witt_subspace_eq_lem_3180⟩ := ((polynomial_rings_not_lem_24 _ _ _ abelian_heights_eq_lem_2914).2.2.2.2.1 _ _ _ ((polynomial_rings_not_lem_24 _ _ _ (mvpolyPolyMvpolyDef_106 i')).2.2.2.1 g g1)).1 g2
  have abs_mem_lem_262 : g.map e.σ = g := by
    have a := (((core_arithmetic_eq_lem_4600 _).2 _ (((core_arithmetic_eq_lem_4600 _).2 _ (matrix_linear_prop_of_prime_lem_26 i)).2.1 κ h_mem_hyp_2270)).1 _ _ (((core_arithmetic_eq_lem_4600 _).2 _ (matrix_linear_prop_of_prime_lem_26 i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (IsMatrixSumEqPred2 (hk h_mem_hyp_2270 (fx i))) a) (fr _ (fx i')))
    rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, ← Matrix.mul_assoc, ← h_le_hyp_9606, Matrix.mul_assoc, K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 h_zmod_eq_hyp_30.1, Matrix.mul_one,
      show (((Q i').core_arithmetic_eq_lem_134 γ).matrix_linear_exists_lem _).core_arithmetic_eq_lem_134 γ⁻¹ = (((Q i').core_arithmetic_eq_lem_134 γ).core_arithmetic_eq_lem_134 γ⁻¹).matrix_linear_exists_lem _ from rfl, core_arithmetic_eq_lem_19172, K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 h_zmod_eq_hyp_30.1, core_arithmetic_eq_lem_14808] at a'
    exact coreArithmeticDef_2204 _ ⟨core_arithmetic_mem_lem_442 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk h_mem_hyp_2270 (st i)) (fr j g2)
    rw [core_arithmetic_eq_lem_19172, matrix_eq_lem_2874] at a a'
    rw [← h_le_hyp_266] at a'
    exact (ex _ ((gi.2 _ h_mem_hyp_2270).2.2 _ s.1) (a.1.matrixDef_10 (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have convexMeasureDef_464 := artinGaloisDef_132 g (((congrArg (· * g) e1).trans (by rw [abs_mem_lem_262, Matrix.mul_assoc, (polynomial_rings_mem_lem_516 σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (artin_galois_mem_lem_520 wn).1 N
  have witt_subspace_le_lem_560 := ((((s1 i).trans witt_subspace_eq_lem_2272).trans witt_subspace_eq_lem_3180).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [matrix_abs_eq_lem_16 σb (hh i).1, matrix_abs_eq_lem_16 σb (hh i').1, ← Matrix.mul_assoc, (polynomial_rings_mem_lem_516 σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at witt_subspace_le_lem_560
  have t1 := mul_mem (polynomial_rings_mem_lem_516 σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, abs_mem_lem_262, matrix_eq_lem_2504 σb, core_arithmetic_eq_lem_17716 (core_arithmetic_mem_lem_664 σ (bN _)) (matrix_eq_lem_2504 σb _)]
  have matrix_linear_le_lem_2088 := (matrix_eq_lem_2070 (core_arithmetic_mem_lem_664 σ (bN (N i))) (artin_galois_eq_lem_2998.pow_left _)).mul_left (convexMeasureDef_464.mul_left (artin_galois_eq_lem_2998.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 matrix_linear_le_lem_2088 witt_subspace_le_lem_560
  · have := (witt_subspace_le_lem_560.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (polynomial_rings_mem_lem_516 σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (polynomial_rings_mem_lem_516 σ t1).1 (core_arithmetic_eq_lem_17716 (core_arithmetic_mem_lem_664 σ t1) t2) (matrix_eq_lem_2070 (core_arithmetic_mem_lem_664 σ t1) matrix_linear_le_lem_2088) this

end PureShimura.CoreArithmeticNs1734
