import Proofs.IntermediateField.IntermediateFieldPolyMatrix37
import Proofs.Matrix.MatrixLinearMapRingHom12
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixSubmoduleLinearMap13

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex Filter Topology
open NormedSpace (exp)
variable {n r : ℕ} {L : MatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

open scoped Matrix.Norms.Operator in
theorem exp_eq_lem_94 {M : aux_sym_5046 n ℝ} {v : aux_sym_3583 n ℝ} {a : ℝ} (h : M *ᵥ v = a • v) : exp M *ᵥ v = Real.exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Real.exp_eq_exp_ℝ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

theorem aux_sym_10407 {y u k w : aux_sym_3583 n ℝ} {c μ : ℝ} (h : y ∈ aux_sym_8060 L) (a1 : ad L ℝ y *ᵥ k = 0) (a2 : ad L ℝ u *ᵥ k = w)
    (a3 : ad L ℝ u *ᵥ w = (4 * c) • k) (aux_sym_6438 : ad L ℝ u *ᵥ y = μ • w) (aux_sym_6135 : ad L ℝ y *ᵥ ad L ℝ y *ᵥ w = -w) (aux_sym_5270 : k ≠ 0)
    (c0 : c ≠ 0) : 0 < c ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * c * q ^ 2 = 1 → y + μ • ((p - 1) • k + q • w) ∈ aux_sym_94 L y := by
  have c1 : 0 < c := by
    have aux_sym_8407 := (aux_lem_13689 h).dotProduct_mulVec_pos aux_sym_5270
    have aux_sym_6691 := (aux_lem_13689 h).posSemidef.dotProduct_mulVec_nonneg w
    have aux_sym_5404 := aux_eq_lem_8861 (L := L) u k w
    rw [star_trivial, aux_sym_6671.L.aux_sym_9137, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at aux_sym_8407 aux_sym_6691
    rw [show aux_sym_2332 L y *ᵥ w = -w from aux_iff_lem_1984.2 aux_sym_6135, mulVec_neg, dotProduct_neg, neg_neg] at aux_sym_6691
    rw [aux_sym_2332, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, one_mulVec] at aux_sym_8407
    rw [a2, a3, mulVec_smul, dotProduct_smul, smul_eq_mul] at aux_sym_5404
    exact c0.symm.lt_of_le (by_contra fun z => by nlinarith [not_le.1 z])
  refine ⟨c1, fun p q p0 e => ?_⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a ≠ 0 ∧ 4 * c = a * a :=
    ⟨_, (Real.sqrt_pos.2 (by positivity)).ne', (Real.mul_self_sqrt (by positivity)).symm⟩
  rw [ha] at a3 e
  have ρ : 0 < p + a * q := by_contra fun z => by nlinarith [not_lt.1 z]
  have d := exp_mem_lem_9 ((Real.log (p + a * q) / a) • u) (mem_connectedComponentIn h : y ∈ aux_sym_94 L y)
  have f : ∀ (b : ℝ) v, ad L ℝ u *ᵥ v = (b * a) • v →
      exp (ad L ℝ ((Real.log (p + a * q) / a) • u)) *ᵥ v = Real.exp (b * Real.log (p + a * q)) • v := fun b v s =>
    exp_eq_lem_94 (by rw [aux_sym_8511, smul_mulVec, s, smul_smul]; congr 1; field_simp)
  have aux_sym_1305 := f 0 (y - μ • k) (by rw [mulVec_sub, mulVec_smul, a2, aux_sym_6438]; simp)
  have f1 := f 1 (a • k + w) (by rw [mulVec_add, mulVec_smul, a2, a3]; module)
  have f2 := f (-1) (a • k - w) (by rw [mulVec_sub, mulVec_smul, a2, a3]; module)
  rw [zero_mul, Real.exp_zero, mulVec_sub, mulVec_smul] at aux_sym_1305
  rw [one_mul, Real.exp_log ρ, mulVec_add, mulVec_smul] at f1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log ρ, mulVec_sub, mulVec_smul,
    inv_eq_of_mul_eq_one_right (show (p + a * q) * (p - a * q) = 1 by linear_combination e)] at f2
  convert d using 1
  refine smul_right_injective _ a0 ?_
  beta_reduce
  linear_combination (norm := module) -(a • aux_sym_1305) - (μ / 2) • f1 - (μ / 2) • f2

theorem aux_eq_lem_9622 (x y : aux_sym_3583 n ℝ) : aux_sym_135 (x + y) = aux_sym_135 x + aux_sym_135 y := funext fun _ => ofReal_add _ _
theorem aux_eq_lem_11338 (x : aux_sym_3583 n ℝ) : aux_sym_135 (-x) = -aux_sym_135 x := funext fun _ => ofReal_neg _
theorem complex_eq_lem_524 (a : ℝ) (x : aux_sym_3583 n ℝ) : aux_sym_135 (a • x) = (a : ℂ) • aux_sym_135 x := funext fun _ => ofReal_mul _ _
theorem aux_sym_6716 {y : aux_sym_3583 n ℝ} {e f h : aux_sym_3583 n ℂ} {c : ℝ} {μ : ℤ} (hy : y ∈ aux_sym_8060 L) (aux_sym_2110 : B L e f = h) (he : B L h e = (2 : ℂ) • e)
    (hf : B L h f = -(2 : ℂ) • f) (aux_sym_3644 : S aux_sym_4629 e = (c : ℂ) • f) (sh : S aux_sym_4629 h = -h) (ye : B L (aux_sym_135 y) e = (I * μ) • e)
    (aux_sym_886 : B L (aux_sym_135 y) f = -(I * μ) • f) (h0 : h ≠ 0) (c0 : c ≠ 0) (m0 : μ ≠ 0) : (μ : ℂ) ^ 2 = 1 ∧ 0 < c ∧ ∀ p q : ℝ, 0 < p →
      p ^ 2 - 4 * c * q ^ 2 = 1 → ∃ y' ∈ aux_sym_94 L y, aux_sym_135 y' = aux_sym_135 y + (μ * I / 2) • ((p - 1 : ℂ) • h - (2 * q : ℂ) • (e - (c : ℂ) • f)) := by
  have sf : S aux_sym_4629 ((c : ℂ) • f) = e := by rw [← aux_sym_3644, aux_eq_lem_9623]
  have m1 : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (· *ᵥ e) (complex_eq_lem_155 hy)
    simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ← complex_eq_lem_416, ye, map_smul, smul_smul, ← neg_smul] at this
    have := smul_left_injective ℂ (fun z : e = 0 => h0 (by rw [← aux_sym_2110, z]; simp)) this
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0)) (by linear_combination -this + I * μ ^ 3 * I_sq)
  obtain ⟨u, hu⟩ := aux_lem_29 (x := e + (c : ℂ) • f) (by rw [map_add, aux_sym_3644, sf, add_comm])
  obtain ⟨k, hk⟩ := aux_lem_29 (x := I • h) (by rw [eq_of_complex_lem_864, sh, aux_lem_18036]; simp)
  obtain ⟨w, hw⟩ := aux_lem_29 (x := (-2 * I) • (e - (c : ℂ) • f)) (by rw [eq_of_complex_lem_864, map_sub, aux_sym_3644, sf, aux_lem_18036]; simp; module)
  have aux_sym_7073 : B L f e = -h := by rw [aux_sym_144, aux_sym_2110]
  have aux_sym_8600 := (aux_sym_144 e h).trans (congrArg _ he)
  have aux_sym_10434 := (aux_sym_144 f h).trans (congrArg _ hf)
  have aux_sym_5223 := (aux_sym_144 e _).trans (congrArg _ ye)
  have aux_sym_10730 := (aux_sym_144 f _).trans (congrArg _ aux_sym_886)
  have yh : B L (aux_sym_135 y) h = 0 := by rw [← aux_sym_2110, aux_sym_7980, ye, aux_sym_886]; simp
  have := aux_sym_10407 (u := u) (k := k) (w := w) (c := c) (μ := μ / 2) hy (aux_injective_lem_170 ?_) (aux_injective_lem_170 ?_) (aux_injective_lem_170 ?_) (aux_injective_lem_170 ?_) (aux_injective_lem_170 ?_)
    (fun z => smul_ne_zero I_ne_zero h0 (by rw [← hk, z]; rfl)) c0
  · refine ⟨m1, this.1, fun p q a b => ⟨_, this.2 p q a b, ?_⟩⟩
    simp only [aux_eq_lem_9622, complex_eq_lem_524, hk, hw]
    push_cast; module
  all_goals simp only [aux_eq_lem_7569, complex_eq_lem_524, aux_eq_lem_11338, hu, hk, hw, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, aux_sym_2110, aux_sym_7073,
    aux_sym_8600, aux_sym_10434, aux_sym_5223, aux_sym_10730, ye, aux_sym_886, yh, aux_lem_12035]
  · rw [smul_zero]; rfl
  · module
  · push_cast; module
  · push_cast; module
  · have : (I * μ) ^ 2 = -1 := by rw [mul_pow, m1, I_sq, mul_one]
    linear_combination (norm := module) this • ((-2 * I) • (e - (c : ℂ) • f))

variable (L) in
def X (w : aux_sym_3583 n ℂ) : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ := LinearMap.id + B L w + (2 : ℂ)⁻¹ • B L w ∘ₗ B L w
variable (L) in
def aux_sym_7762 (w : aux_sym_3583 n ℂ) : Prop := ∀ v, B L w (B L w (B L w v)) = 0
section
variable {w z v : aux_sym_3583 n ℂ}
theorem aux_eq_lem_251 (w v : aux_sym_3583 n ℂ) : X L w v = v + B L w v + (2 : ℂ)⁻¹ • B L w (B L w v) := rfl
theorem eq_of_complex_lem_1079 (N : aux_sym_7762 L w) (u v : aux_sym_3583 n ℂ) : X L w (B L u v) = B L (X L w u) (X L w v) := by
  have d := aux_sym_7980 (L := L) w
  simp only [aux_eq_lem_251]
  unfold aux_sym_7762 at N
  generalize B L w = D at *
  have a := N (B L u v)
  simp only [d, map_add] at a
  simp only [N, map_zero, LinearMap.zero_apply] at a
  have b := congrArg D a
  simp only [d, map_add, N, map_zero, LinearMap.zero_apply] at b
  simp only [d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -((6 : ℂ)⁻¹ • a) - (24 : ℂ)⁻¹ • b
theorem eq_of_complex_lem (N : aux_sym_7762 L w) (v : aux_sym_3583 n ℂ) : X L w (X L (-w) v) = v := by
  simp only [aux_eq_lem_251, map_add, map_neg, map_smul, LinearMap.neg_apply, N v, N (B L w v), map_zero]
  module
theorem eq_of_complex_lem_433 (σ : aux_sym_5908) (w v : aux_sym_3583 n ℂ) : S σ (X L w v) = X L (S σ w) (S σ v) := by
  simp only [aux_eq_lem_251, map_add, eq_of_complex_lem_864, aux_eq_lem_8101, map_inv₀, map_ofNat]
theorem eq_of_complex_lem_438 (h : B L z w = 0) (v : aux_sym_3583 n ℂ) : B L z (X L w v) = X L w (B L z v) := by
  have : ∀ v, B L z (B L w v) = B L w (B L z v) := fun v => by rw [aux_sym_7980, h]; simp
  simp only [aux_eq_lem_251, map_add, map_smul, this]
theorem aux_mem_lem_1690 {W : Submodule ℂ (aux_sym_3583 n ℂ)} (s : Lie.Sub L W) (a : w ∈ W) (b : v ∈ W) : X L w v ∈ W :=
  add_mem (add_mem b (s _ a _ b)) (W.smul_mem _ (s _ a _ (s _ a _ b)))
theorem aux_lem_27194 (a : AuxStruct101 E w) (b : AuxStruct101 E v) : AuxStruct101 E (X L w v) :=
  (b.add (a.aux_sym_1028 b)).add ((a.aux_sym_1028 (a.aux_sym_1028 b)).smul (inv_mem (ofNat_mem E 2)))
theorem aux_sym_7762.smul (N : aux_sym_7762 L w) (c : ℂ) : aux_sym_7762 L (c • w) := fun v => by simp only [map_smul, LinearMap.smul_apply, N v, smul_zero]
theorem aux_sym_7762.aux_sym_4629 (N : aux_sym_7762 L w) (σ : aux_sym_5908) : aux_sym_7762 L (S σ w) := fun v => by rw [← aux_eq_lem_4214 σ v, ← aux_eq_lem_8101, ← aux_eq_lem_8101, ← aux_eq_lem_8101, N, map_zero]
theorem aux_lem_14463 {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) (e : B L (aux_sym_135 y) w = -I • w) : aux_sym_7762 L w := fun v => by
  have k := complex_eq_lem_507 (L := L) (aux_sym_135 y) w
  rw [show aux_decl_427 L (aux_sym_135 y) *ᵥ w = w by rw [aux_decl_427, smul_mulVec, ← complex_eq_lem_416, e, smul_smul]; simp] at k
  have c := aux_lem_30361 h
  unfold AuxNs307 at c
  have := (aux_decl_171 (H := -aux_decl_427 L (aux_sym_135 y)) (W := ad L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  rw [complex_eq_lem_416, complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, mulVec_mulVec, ← pow_three', this, zero_mulVec]
end

section
variable {e f h v : aux_sym_3583 n ℂ} {c x l : ℂ} (aux_sym_2110 : B L e f = h) (hf : B L h f = -(2 : ℂ) • f) (hl : l * (1 - c * x ^ 2) = 1)
include aux_sym_2110 hf hl
theorem aux_sym_6793 (N : aux_sym_7762 L f) {m : ℂ} (ev : B L e v = 0) (aux_sym_6589 : B L h v = m • v) :
    ∃ t : ℂ, X L (x • e) (X L ((x * l * c) • f) v) = t • X L ((c * x) • f) (X L ((x * l) • e) v) := by
  have w : ∀ (a : ℂ) u, B L h u = a • u → B L h (B L f u) = (a - 2) • B L f u := fun a u k => by
    rw [aux_sym_7980, hf, k, map_smul, map_smul, LinearMap.smul_apply]; module
  have s1 : B L e (B L f v) = m • v := by rw [aux_sym_7980, aux_sym_2110, aux_sym_6589, ev, map_zero, add_zero]
  have s2 : B L e (B L f (B L f v)) = (2 * m - 2) • B L f v := by rw [aux_sym_7980, aux_sym_2110, w _ _ aux_sym_6589, s1, map_smul]; module
  have aux_sym_7098 : (3 * (m - 2)) • B L f (B L f v) = 0 := by
    rw [← map_zero (B L e), ← N v, aux_sym_7980 e, aux_sym_2110, w _ _ (w _ _ aux_sym_6589), s2, map_smul]; module
  simp only [aux_eq_lem_251, map_add, map_smul, LinearMap.smul_apply, ev, s1, s2, map_zero, smul_zero, add_zero]
  by_cases a : m = 2
  · exact ⟨l ^ 2, by subst a; match_scalars <;> grind⟩
  have aux_sym_619 := (smul_eq_zero.1 aux_sym_7098).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 a))
  rw [aux_sym_619, map_zero] at s2
  by_cases b : m = 1
  · exact ⟨l, by subst b; rw [aux_sym_619]; match_scalars <;> grind⟩
  have aux_sym_7014 := (smul_eq_zero.1 s2.symm).resolve_left fun k => b (by linear_combination k / 2)
  rw [aux_sym_7014, map_zero] at s1
  exact ⟨1, by simp only [aux_sym_7014, ← s1, map_zero, smul_zero, add_zero, one_smul]⟩
theorem aux_sym_4295 (he : B L h e = (2 : ℂ) • e) :
    X L (x • e) (X L ((x * l * c) • f) f) = (1 - c * x ^ 2) ^ 2 • X L ((c * x) • f) (X L ((x * l) • e) f) ∧
    X L ((c * x) • f) (X L ((x * l) • e) h) = (2 * l - 1) • h - (2 * (x * l)) • (e - c • f) := by
  have aux_sym_7073 : B L f e = -h := by rw [aux_sym_144, aux_sym_2110]
  have aux_sym_8600 := (aux_sym_144 e h).trans (congrArg _ he)
  have aux_sym_10434 := (aux_sym_144 f h).trans (congrArg _ hf)
  simp only [aux_eq_lem_251, map_add, map_neg, map_smul, LinearMap.smul_apply, aux_sym_2110, aux_sym_7073, aux_sym_8600, aux_sym_10434, aux_lem_12035, map_zero, smul_zero, add_zero, neg_zero]
  constructor <;> match_scalars <;> grind
end

theorem aux_lem_7609 {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, p x) : ∃ q : ℚ, (q : ℝ) ≠ t ∧ p q := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := exists_rat_btwn d
  exact ⟨q, aux_sym_1323.ne', e ⟨c.trans aux_sym_1323, aux_sym_1492⟩⟩
theorem aux_sym_7138 {ι : Type} (T : Finset ι) (t κ : ι → ℝ) {t₀ aux_sym_6518 : ℝ} (k : 0 < aux_sym_6518) : ∃ s q : ℚ, 1 < aux_sym_6518 * (s / (t₀ - q)) ^ 2 ∧
    ∀ σ ∈ T, t σ ≠ t₀ → |κ σ * (s / (t σ - q)) ^ 2| < 1 := by
  obtain ⟨s, s0, hs⟩ := aux_lem_7609 (t := 0) (p := fun s => ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - t₀) ^ 2)
    ((eventually_all_finset T).2 fun σ _ => eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.2 d)))
  have a : ∀ᶠ q in 𝓝 t₀, (t₀ - q) ^ 2 < aux_sym_6518 * s ^ 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    (by simpa using mul_pos k (sq_pos_of_ne_zero s0))
  have b : ∀ᶠ q in 𝓝 t₀, ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - q) ^ 2 := (eventually_all_finset T).2 fun σ m =>
    eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hs σ m d)
  obtain ⟨q, q0, h1, h2⟩ := aux_lem_7609 (a.and b)
  refine ⟨s, q, ?_, fun σ m d => ?_⟩
  · rwa [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.2 q0.symm))]
  · rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) (h2 σ m d))).2 (h2 σ m d)

end aux_sym_6671.LT.A
