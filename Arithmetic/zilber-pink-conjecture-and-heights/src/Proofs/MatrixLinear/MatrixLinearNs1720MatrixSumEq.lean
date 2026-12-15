import Proofs.MatrixLinear.MatrixLinearNs1720ArtinGaloisNs846
import Proofs.MatrixLinear.MatrixLinearNs1604Ideal4
import Proofs.MatrixLinear.LMatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.MatrixLinearNs1720
open Matrix Filter Topology IsUltrametricDist PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 Eqv)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ}

theorem matrix_sum_eq_lem_132 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : IsPolynomialRingsEqPred490 n R) :
    f.mapMatrix (ad L R x) = ad L R' fun i => f (x i) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem ideal_matrix_prime_exists_lem {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : f.mapMatrix (matrix_linear_mem_lem_2370 L R) = matrix_linear_mem_lem_2370 L R' := by
  ext p q; simp [matrix_linear_mem_lem_2370]
theorem sum_eq_lem_322 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : CoreArithmeticNs1920 n R) (x : IsPolynomialRingsEqPred490 n R) :
    (f.mapMatrix A *ᵥ fun i => f (x i)) = fun i => f ((A *ᵥ x) i) := by
  ext p; simp [mulVec, dotProduct]

theorem cont_eventually_lem_22 {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) : ∀ᶠ t in 𝓝 y, (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L t)).PosDef := by
  have c0 : Continuous (ad L ℝ) := (matrixDef_478 L ℝ).continuous_on_pi
  have c1 : Continuous fun z : IsPolynomialRingsEqPred490 n ℝ × IsPolynomialRingsEqPred490 n ℝ => z.2 ⬝ᵥ (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L z.1)) *ᵥ z.2 :=
    continuous_snd.dotProduct ((continuous_const.mul (continuous_const.add
      (((c0.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg.matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : IsPolynomialRingsEqPred490 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L t)) *ᵥ x) fun x hx => (c1.tendsto (y, x)).eventually (lt_mem_nhds (by
      simpa [matrixDef_210] using h.2.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))] with t ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x x0 => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, matrix_eq_zero_lem_248, matrixDef_210, transpose_add,
      transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, matrix_linear_eq_lem_290,
      mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, mul_assoc, one_mul, mul_one]
  · have p := norm_pos_iff.2 x0
    have := ht (‖x‖⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    simpa using h_step_hyp_39534 (h_step_hyp_39534 this (inv_pos.2 p)) (inv_pos.2 p)
where h_step_hyp_39534 {a b : ℝ} (h : 0 < a * b) (h' : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left h').1 h

theorem matrix_linear_exists_lem_934 {A B : CoreArithmeticNs1920 n ℚ} (h : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) : ∃ C, B = C * A := by
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨B * LinearMap.toMatrix' G, mvpoly_poly_coeff_eq_lem_76 fun u x => ?_⟩
  have e1 : G (A *ᵥ x) = g ⟨_, x, rfl⟩ := LinearMap.congr_fun hG ⟨_, x, rfl⟩
  have e2 : A *ᵥ g ⟨_, x, rfl⟩ = A *ᵥ x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  have matrix_linear_eq_lem_9940 := h (x - g ⟨_, x, rfl⟩) (by rw [mulVec_sub, e2, sub_self])
  rw [mulVec_sub, sub_eq_zero] at matrix_linear_eq_lem_9940
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e1, matrix_linear_eq_lem_9940]

theorem abs_eventually_lem_20 {R : Type} [CommRing R] {S : Subring R} {A : CoreArithmeticNs1920 n R} (h : ArtinGaloisNs846 S A) (k : ℕ) : ArtinGaloisNs846 S (A ^ k) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem matrix_linear_eventually_lem_66 {τ : CoreArithmeticNs1920 n ℚ} (h : ArtinGaloisNs846 (PolynomialRingsNs1146 l) τ) : ∀ᶠ j : ℕ in atTop, ∃ A, IsAbsPropPred2 ℚ A = ((l ^ j : ℕ) : ℚ) • τ := by
  have k : ∀ᶠ j : ℕ in atTop, ∀ a b, ∃ z : ℤ, (z : ℚ) = (l : ℚ) ^ j * τ a b := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨j, z, e⟩ := h a b
    refine eventually_atTop.2 ⟨j, fun j' hj => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨l ^ d * z, by push_cast; rw [← e]; ring⟩
  filter_upwards [k] with j hj
  choose A hA using hj
  exact ⟨of A, Matrix.ext fun a b => by simpa using hA a b⟩

theorem matrix_prop_of_submodule_lem_4 (convexMeasureDef_642 : 0 < l) {τ τ' : CoreArithmeticNs1920 n ℚ} (i : τ * τ' = 1) (h : ArtinGaloisNs846 (PolynomialRingsNs1146 l) τ) (h' : ArtinGaloisNs846 (PolynomialRingsNs1146 l) τ') : ∃ j, CoreArithmeticNs3878 (l ^ j) τ := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((matrix_linear_eventually_lem_66 h).and (matrix_linear_eventually_lem_66 h')).exists
  exact ⟨j, by positivity, det_ne_zero_of_right_inverse i, A, B, a, by rw [inv_eq_right_inv i]; exact b⟩

theorem matrix_linear_exists_of_coprime_lem {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {τ τ' : CoreArithmeticNs1920 n ℚ} (i : τ * τ' = 1) (h : ArtinGaloisNs846 (PolynomialRingsNs1146 l) τ) (h' : ArtinGaloisNs846 (PolynomialRingsNs1146 l) τ') :
    ∃ m, 0 < m ∧ Eqv l M (τ ^ m) 1 := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((matrix_linear_eventually_lem_66 h).and (matrix_linear_eventually_lem_66 h')).exists
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E : CoreArithmeticNs1920 n ℤ, E = ((l ^ j : ℕ) : ℤ) • 1 := ⟨_, rfl⟩
  have e0 : ∀ (R : Type) [CommRing R], IsAbsPropPred2 R E = ((l ^ j : ℕ) : R) • 1 := fun R _ => by rw [hE, matrix_eq_lem_2082, map_one, Int.cast_natCast]
  have e1 : A * B = E * E := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show IsAbsPropPred2 ℚ _ = IsAbsPropPred2 ℚ _ by
    rw [map_mul, map_mul, a, b, e0, smul_mul_smul_comm, smul_mul_smul_comm, i, one_mul])
  have submoduleDef_44 : IsUnit (IsAbsPropPred2 (ZMod M) E) := by
    rw [e0, ← Algebra.algebraMap_eq_smul_one]
    exact ((ZMod.isUnit_iff_coprime _ M).2 (c.symm.pow_left j)).map _
  have core_arithmetic_mem_lem_1174 : IsUnit (IsAbsPropPred2 (ZMod M) A) := by
    have := submoduleDef_44.mul submoduleDef_44
    rw [← map_mul, ← e1, map_mul, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have tensorPower : ∀ X : CoreArithmeticNs1920 n (ZMod M), IsUnit X → X ^ Nat.card (CoreArithmeticNs1920 n (ZMod M))ˣ = 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  refine ⟨Nat.card (CoreArithmeticNs1920 n (ZMod M))ˣ, Nat.card_pos, ?_⟩
  generalize Nat.card (CoreArithmeticNs1920 n (ZMod M))ˣ = m at tensorPower
  have e2 : IsAbsPropPred2 (ZMod M) (A ^ m - E ^ m) = 0 := by rw [map_sub, map_pow, map_pow, tensorPower _ core_arithmetic_mem_lem_1174, tensorPower _ submoduleDef_44, sub_self]
  choose C hC using fun p q => (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ m - E ^ m) p q) M).1 (congrFun (congrFun e2 p) q)
  have matrix_linear_eq_lem_9940 := congrArg (IsAbsPropPred2 ℚ) (show A ^ m - E ^ m = (M : ℤ) • (of C : CoreArithmeticNs1920 n ℤ) from Matrix.ext hC)
  rw [map_sub, map_pow, map_pow, a, e0, matrix_eq_lem_2082, smul_pow, smul_pow, one_pow, ← smul_sub, Nat.cast_pow, ← pow_mul,
    Int.cast_natCast] at matrix_linear_eq_lem_9940
  exact ⟨_, _, matrix_linear_eq_lem_9940⟩

variable [Fact l.Prime]

theorem core_arithmetic_eq_lem_20546 {y : IsPolynomialRingsEqPred490 n ℝ} {a : IsPolynomialRingsEqPred490 n ℚ_[l]} {U : Set (IsPolynomialRingsEqPred490 n ℝ)} {V : Set (IsPolynomialRingsEqPred490 n ℚ_[l])} (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 a) :
    ∃ t : IsPolynomialRingsEqPred490 n ℚ, (fun i => (t i : ℝ)) ∈ U ∧ (fun i => (t i : ℚ_[l])) ∈ V := by
  have d1 : DenseRange fun (t : IsPolynomialRingsEqPred490 n ℚ) i => (t i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange fun (t : IsPolynomialRingsEqPred490 n ℚ) i => (t i : ℚ_[l]) := DenseRange.piMap fun _ => Padic.denseRange_ratCast l
  obtain ⟨t₁, m₁⟩ := d1.mem_nhds (interior_mem_nhds.2 hU)
  obtain ⟨t₂, m₂⟩ := d2.mem_nhds (interior_mem_nhds.2 hV)
  have r : Tendsto (fun k : ℕ => (1 + (l : ℝ) ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : l.Prime).one_lt)))
  have r' : Tendsto (fun k : ℕ => (1 + (l : ℚ_[l]) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using ((core_arithmetic_ne_zero_lem_778 (l := l)).const_add 1).inv₀ (by simp)
  have linear_recurrence_eq_lem_486 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℝ)) atTop (𝓝 fun i => (t₁ i : ℝ)) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r.mul_const ((t₂ i : ℝ) - t₁ i)).const_add (t₁ i : ℝ)
  have linear_recurrence_eq_lem_500 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℚ_[l])) atTop
      (𝓝 fun i => (t₂ i : ℚ_[l])) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r'.mul_const ((t₂ i : ℚ_[l]) - t₁ i)).const_add (t₁ i : ℚ_[l])
  obtain ⟨k, h1, h2⟩ := ((linear_recurrence_eq_lem_486.eventually (mem_interior_iff_mem_nhds.1 m₁)).and (linear_recurrence_eq_lem_500.eventually (mem_interior_iff_mem_nhds.1 m₂))).exists
  exact ⟨_, h1, h2⟩

theorem tor {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {w : CoreArithmeticNs1920 n ℚ_[l]} {t : IsPolynomialRingsEqPred490 n ℚ_[l]} (a : MatrixLinearNs2814 L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (f : w *ᵥ t = t) : ∃ y, ad L ℚ_[l] t *ᵥ y = 0 ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, MatrixLinearNs2814 L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := matrixLinearDef_900 (l := l) d
  obtain ⟨y, rfl⟩ := MatrixLinearNs1604.deriv_sum_eq_of_coeff_lem matrix_eq_zero_lem_168 X _ b (fun k => ⟨pow_ne_zero k convexMeasureDef_642, by rw [a1]; exact abs_eq_lem_54 a _⟩) core_arithmetic_ne_zero_lem_778 a2
  refine ⟨y, ?_, fun z hz => ?_, fun s hs e => log_le_lem_130 d a1 a2 (by rw [hs y, e])⟩
  · have k : ∀ k, b k * (of fun i _ => t i : CoreArithmeticNs1920 n ℚ_[l]) = 0 := fun k => by
      have := ideal_abs_le_lem_4 f (l ^ k)
      rw [← a1, add_mulVec, one_mulVec, add_eq_left, smul_mulVec, smul_eq_zero_iff_right (pow_ne_zero k convexMeasureDef_642)] at this
      exact Matrix.ext fun i _ => congrFun this i
    have := tendsto_nhds_unique (a2.mul_const (of fun i _ => t i)) (tendsto_const_nhds.congr fun i => (k i).symm)
    rw [matrix_eq_lem_1910, neg_eq_zero]
    exact funext fun i => congrFun (congrFun this i) i
  · have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
    have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem IsPrimeSumPrimeLePred (D : PolynomialRingsNs280) (mk : PolynomialRingsNs526 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : IsPolynomialRingsEqPred490 D.n ℚ} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X)
    (core_arithmetic_eq_lem_9912 : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : CoreArithmeticNs1920 D.n ℚ_[l]} (i : s * s' = 1) (a : MatrixLinearNs2814 D.L s) (h : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ CoreArithmeticNs1252 D l M, ∃ (j : ℕ) (w : CoreArithmeticNs1920 D.n ℚ_[l]), 0 < j ∧ W.coreArithmeticDef_224 τ x = x ∧ MatrixLinearNs2814 D.L w ∧ ‖w - 1‖ < ε ∧ core_arithmetic_eq_lem_218 τ = s ^ j * w ∧
      s * w = w * s := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  have coreArithmeticDef_1746 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_le_hyp_13644 : ∀ (K : Type) [Field K] [CharZero K], IsAbsPropPred2 K (-(matrix_linear_mem_lem_2370 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(matrix_linear_mem_lem_2370 D.L K * matrixDef_210 D.L fun i => (t i : K)) := fun K _ _ => by
    have := matrix_sum_eq_lem_132 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, matrix_eq_lem_2082, matrix_eq_lem_2082, map_one, map_pow, ideal_matrix_prime_exists_lem, this, coreArithmeticDef_1746, matrix_linear_eq_zero_lem_1314, matrixDef_210, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have st := (h _ (matrix_linear_eq_zero_lem_986 _)).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos abelianHeightsDef_526 2
  obtain ⟨τ, τ', k, j, w, ideal_zmod_eventually_lem, core_arithmetic_iff_lem_206, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, h_step_hyp_44574, h_le_hyp_8212, abs_lt_lem_58, primeSpectrumIdealPrimeSpectrumDef_10⟩ := matrix_linear_prop_of_matrix_lem (l := l) mk
    (Q := -(matrix_linear_mem_lem_2370 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_le_hyp_13644]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) T i' a (by rw [coreArithmeticDef_1746, mulVec_smul, st]) (by
      have e1 := MatrixLinearNs2814.matrixDef_210 (y := fun i => (t i : ℚ_[l])) a i
      rw [st] at e1
      rw [h_le_hyp_13644, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.matrix_linear_mem_lem_2370 i]) (lt_min e p2)
  have h_eq_hyp_4818 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_step_hyp_52790 : τ *ᵥ t = t := by
    rw [coreArithmeticDef_1746, mulVec_smul] at h_le_hyp_8212
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_le_hyp_8212
  have h_eq_hyp_1936 : (coeff_deg_sum_mem_lem ℚ_[l] τ *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    have := sum_eq_lem_322 (Rat.castHom ℚ_[l]) τ t
    rwa [h_step_hyp_52790] at this
  have matrix_linear_iff_lem_906 : MatrixLinearNs2814 D.L w := primeSpectrumIdealPrimeSpectrumDef_10 ▸ ((abs_eq_lem_54 (a.core_arithmetic_eq_lem_90 i) _).mul (matrix_eq_lem_1494 _ h_step_hyp_44574)).mul (abs_eq_lem_54 a _)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := tor D.mem matrix_linear_iff_lem_906 (abs_lt_lem_58.trans_le (min_le_right _ _)).le (t := fun i => (t i : ℚ_[l])) (by
    rw [primeSpectrumIdealPrimeSpectrumDef_10, ← mulVec_mulVec, ← mulVec_mulVec, ideal_abs_le_lem_4 st, h_eq_hyp_1936, ideal_abs_le_lem_4 h_eq_hyp_4818])
  have cm : Commute s w := (h_val_hyp_172 s a (h y core_arithmetic_le_lem_1694).1).symm
  have h_step_hyp_22512 : coeff_deg_sum_mem_lem ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = coeff_deg_sum_mem_lem ℚ_[l] τ := by
      rw [primeSpectrumIdealPrimeSpectrumDef_10, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := matrix_linear_exists_lem_934 (A := ad D.L ℚ t) (B := τ - 1) fun z hz => by
    have linear_recurrence_eq_lem_486 := sum_eq_lem_322 (Rat.castHom ℚ_[l]) (ad D.L ℚ t) z
    rw [hz, matrix_sum_eq_lem_132] at linear_recurrence_eq_lem_486
    replace linear_recurrence_eq_lem_486 : ((ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ fun i => (z i : ℚ_[l])) = 0 := linear_recurrence_eq_lem_486.trans (funext fun _ => map_zero _)
    have linear_recurrence_eq_lem_500 : (coeff_deg_sum_mem_lem ℚ_[l] τ *ᵥ fun i => (z i : ℚ_[l])) = _ := sum_eq_lem_322 (Rat.castHom ℚ_[l]) τ z
    rw [h_step_hyp_22512, ← mulVec_mulVec, y2 _ ((h y core_arithmetic_le_lem_1694).2 _ linear_recurrence_eq_lem_486), ideal_abs_le_lem_4 (h _ linear_recurrence_eq_lem_486).1] at linear_recurrence_eq_lem_500
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => (Rat.castHom ℚ_[l]).injective (congrFun linear_recurrence_eq_lem_500 i).symm
  have h_step_hyp_50668 : coeff_deg_sum_mem_lem ℝ τ *ᵥ x = x := by
    have := congrArg (fun A => coeff_deg_sum_mem_lem ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, matrix_sum_eq_lem_132, ← mulVec_mulVec, sub_mulVec, one_mulVec, eq_ratCast, core_arithmetic_eq_lem_9912, mulVec_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, m0, hm⟩ := matrix_linear_exists_of_coprime_lem M0 c core_arithmetic_iff_lem_206 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have im := pow_mul_pow_eq_one m core_arithmetic_iff_lem_206
  have fx : coeff_deg_sum_mem_lem ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact ideal_abs_le_lem_4 h_step_hyp_50668 m
  refine ⟨τ ^ m, ⟨⟨abs_eq_lem_54 h_step_hyp_44574 m, fun z hz => ?_⟩, matrix_prop_of_submodule_lem_4 (Fact.out : l.Prime).pos im (abs_eventually_lem_20 matrix_linear_mem_lem_1776 m) (abs_eventually_lem_20 matrix_linear_ne_zero_lem_38 m), hm⟩, j * m, w ^ m,
    mul_pos ideal_zmod_eventually_lem m0, fx, abs_eq_lem_54 matrix_linear_iff_lem_906 m, (norm_le_lem_1170 ((abs_lt_lem_58.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ abelianHeightsDef_526.le matrixDef_4.le)) m).trans_lt
      (abs_lt_lem_58.trans_le (min_le_left _ _)), ?_, (cm.pow_right m).eq⟩
  · exact R.core_arithmetic_mem_lem_570 (matrix_eq_lem_1494 (Rat.castHom ℝ) (abs_eq_lem_54 h_step_hyp_44574 m)) (g' := coeff_deg_sum_mem_lem ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
      (connectedComponentIn_subset _ _ hx) (fx.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)
  · show coeff_deg_sum_mem_lem ℚ_[l] (τ ^ m) = _
    rw [map_pow, h_step_hyp_22512, (cm.pow_left j).mul_pow, ← pow_mul]

def IsPrimeCoprimeExistsPred2 : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : CoreArithmeticNs1920 D.n ℚ_[l]) (a : IsPolynomialRingsEqPred490 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.MatrixLinearNs34 D.L s → (∀ x, ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ x = 0 → ad D.L ℚ_[l] a *ᵥ x = 0) →
  (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ CoreArithmeticNs1252 D l M, ∃ (j : ℕ) (v v' : CoreArithmeticNs1920 D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, W.coreArithmeticDef_224 τ x = x) ∧ Lie.MatrixLinearNs34 D.L v ∧ Lie.MatrixLinearNs34 D.L v' ∧ ArtinGaloisNs2082 ε v 1 ∧ ArtinGaloisNs2082 ε v' 1 ∧ core_arithmetic_eq_lem_218 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s

omit [Fact l.Prime] in
theorem mvpolyPolyDef_390 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) : IsPrimeCoprimeExistsPred2 := by
  intro D l _ M s a M0 c as sp h ε e
  have e1 : 0 < min ε 1 := lt_min e one_pos
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have linear_recurrence_eq_lem_476 : Continuous fun t : IsPolynomialRingsEqPred490 D.n ℝ => (⟨t, trivial⟩ : (⊤ : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ))) := continuous_id.subtype_mk _
  obtain ⟨t, ⟨⟨x, -, hx, -, core_arithmetic_eq_lem_9912⟩, pd⟩, v, a', IsIntegralExistsPred, val_iff_lem_160, ta, tensorKronecker⟩ := core_arithmetic_eq_lem_20546
    (((linear_recurrence_eq_lem_476.tendsto D.y₀).eventually (matrix_linear_exists_of_submodule_lem_38 (V := ⊤) sumDef_200 (fun _ _ _ _ => trivial) trivial univ_mem)).and (cont_eventually_lem_22 D.mem))
    (val_exists_lem_92 sp (fun b b' m m' => (h b m).2 b' m') e1)
  obtain ⟨v', core_arithmetic_iff_lem_206, matrixDef_726, h_le_hyp_2418⟩ := core_arithmetic_prop_lem_1014 (val_iff_lem_160.trans_le (min_le_right _ _))
  obtain ⟨s', is⟩ := as.1.exists_right_inv
  have convexMeasureDef_82 := mul_eq_one_comm.1 core_arithmetic_iff_lem_206
  have IsNormLePred22 : ∀ X : CoreArithmeticNs1920 D.n ℚ_[l], v' * (v * X) = X := fun X => by rw [← mul_assoc, convexMeasureDef_82, one_mul]
  have h_eq_hyp_5924 : ∀ X : CoreArithmeticNs1920 D.n ℚ_[l], v * (v' * X) = X := fun X => by rw [← mul_assoc, core_arithmetic_iff_lem_206, one_mul]
  have matrix_le_lem_204 : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → ad D.L ℚ_[l] a *ᵥ v' *ᵥ z = 0 := fun z hz => tensorKronecker _ (by
    have := (IsIntegralExistsPred.core_arithmetic_eq_lem_90 core_arithmetic_iff_lem_206).matrix_linear_le_of_matrix_lem_2 (v *ᵥ a') z
    rwa [mulVec_mulVec a', convexMeasureDef_82, one_mulVec, ← ta, hz, mulVec_zero, eq_comm] at this)
  obtain ⟨τ, h_mem_hyp_4218, j, w, ideal_zmod_eventually_lem, fx, matrix_linear_iff_lem_906, abs_lt_lem_58, h_step_hyp_22512, cm⟩ := IsPrimeSumPrimeLePred D (R.core_arithmetic_exists_lem_600 matrix_linear_exists_lem_470 sqrtNormIntegralDef _) M0 c hx core_arithmetic_eq_lem_9912 pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', IsNormLePred22, mul_assoc, ← mul_assoc s, is, one_mul, core_arithmetic_iff_lem_206]) ((IsIntegralExistsPred.mul as.2).mul (IsIntegralExistsPred.core_arithmetic_eq_lem_90 core_arithmetic_iff_lem_206))
    (fun z hz => ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, (h _ (matrix_le_lem_204 z hz)).1, mulVec_mulVec, core_arithmetic_iff_lem_206, one_mulVec], fun z' hz' => by
      have := IsIntegralExistsPred.matrix_linear_le_of_matrix_lem_2 (v' *ᵥ z) (v' *ᵥ z')
      rwa [(h _ (matrix_le_lem_204 z hz)).2 _ (matrix_le_lem_204 z' hz'), mulVec_zero, mulVec_mulVec z, mulVec_mulVec z', core_arithmetic_iff_lem_206, one_mulVec, one_mulVec,
        eq_comm] at this⟩) e1
  have d' : ‖v' * w * v - 1‖ < min ε 1 := by
    rw [show v' * w * v - 1 = v' * (w - 1) * v by rw [mul_sub, sub_mul, mul_one, convexMeasureDef_82]]
    exact ((norm_sum_eq_lem_28 matrixDef_726 _).trans (matrixLinearDef_216 h_le_hyp_2418 _)).trans_lt abs_lt_lem_58
  obtain ⟨u, val_eq_of_prime_lem_22, -⟩ := core_arithmetic_prop_lem_1014 (d'.trans_le (min_le_right _ _))
  have pj : ∀ j : ℕ, (v * s * v') ^ j = v * s ^ j * v' := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, core_arithmetic_iff_lem_206]
    | succ j ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, IsNormLePred22]
  refine ⟨τ, h_mem_hyp_4218, j, v, v' * w * v, ideal_zmod_eventually_lem, ⟨x, hx, fx⟩, ⟨IsUnit.of_mul_eq_one _ core_arithmetic_iff_lem_206, IsIntegralExistsPred⟩,
    ⟨IsUnit.of_mul_eq_one _ val_eq_of_prime_lem_22, ((IsIntegralExistsPred.core_arithmetic_eq_lem_90 core_arithmetic_iff_lem_206).mul matrix_linear_iff_lem_906).mul IsIntegralExistsPred⟩, (matrix_norm_iff_lem e).1 (val_iff_lem_160.trans_le (min_le_left _ _)),
    (matrix_norm_iff_lem e).1 (d'.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rw [h_step_hyp_22512, pj]; simp only [mul_assoc]
  · have := congrArg (fun X => v' * (X * v)) cm
    simpa only [mul_assoc, IsNormLePred22, convexMeasureDef_82, mul_one] using this

omit [Fact l.Prime] in
theorem tau_2 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) : MvpolyPolyContStruct4 := fun D l _ M s a M0 c as sp =>
  mvpolyPolyDef_390 matrix_linear_exists_lem_470 sqrtNormIntegralDef D l M s a M0 c as fun _ => witt_subspace_eq_zero_of_separable_lem sp

end PureShimura.E.MatrixLinearNs1720
