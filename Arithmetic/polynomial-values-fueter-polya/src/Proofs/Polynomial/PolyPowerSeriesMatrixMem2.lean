module
public import Proofs.MvPolynomial.MvpolyPolyMatrix132

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real PowerSeries Function.Periodic Filter Topology

section h_step_54705

theorem finset_coeff_mem_of_power_series_lem (f g : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    coeff n (f * g) * z ^ n =
      ∑ k ∈ Finset.range (n + 1), coeff k f * z ^ k * (coeff (n - k) g * z ^ (n - k)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]
  ring

noncomputable def powerSeriesSubringComplexDef_3 (z : ℂ) : Subring (PowerSeries ℂ) where
  carrier := {f | Summable fun n => ‖coeff n f * z ^ n‖}
  mul_mem' {f g} hf hg := by
    refine (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun n => ?_
    rw [finset_coeff_mem_of_power_series_lem]
  one_mem' := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [coeff_one, hn]
  add_mem' {f g} hf hg := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hf.add hg)
    rw [map_add, add_mul]
    exact norm_add_le _ _
  zero_mem' := by simp
  neg_mem' {f} hf := by simpa using hf


theorem norm_coeff_iff_of_power_series_lem {z : ℂ} {f : PowerSeries ℂ} :
    f ∈ powerSeriesSubringComplexDef_3 z ↔ Summable fun n => ‖coeff n f * z ^ n‖ := Iff.rfl

noncomputable def powerSeriesRingHomSubringDef_2 (z : ℂ) : powerSeriesSubringComplexDef_3 z →+* ℂ where
  toFun f := ∑' n, coeff n (f : PowerSeries ℂ) * z ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn => by simp [coeff_one, hn]]
    simp
  map_mul' f g := by
    simp only [Subring.coe_mul]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm f.2 g.2]
    exact tsum_congr fun n => finset_coeff_mem_of_power_series_lem _ _ z n
  map_zero' := by simp
  map_add' f g := by
    simp only [Subring.coe_add, map_add, add_mul]
    exact f.2.of_norm.tsum_add g.2.of_norm

theorem power_series_complex_lem_8 {z : ℂ} (f : powerSeriesSubringComplexDef_3 z) :
    HasSum (fun n => coeff n (f : PowerSeries ℂ) * z ^ n) (powerSeriesRingHomSubringDef_2 z f) :=
  f.2.of_norm.hasSum

theorem eq_of_power_series_complex_lem_3 {z : ℂ} (f : powerSeriesSubringComplexDef_3 z) {s : ℂ}
    (h : HasSum (fun n => coeff n (f : PowerSeries ℂ) * z ^ n) s) : powerSeriesRingHomSubringDef_2 z f = s :=
  (power_series_complex_lem_8 f).unique h

theorem mem_of_power_series_complex_lem_2 {z : ℂ} (hz : z ≠ 0) {f : PowerSeries ℂ} (k : ℕ)
    (h : X ^ k * f ∈ powerSeriesSubringComplexDef_3 z) : f ∈ powerSeriesSubringComplexDef_3 z := by
  rw [norm_coeff_iff_of_power_series_lem] at h ⊢
  have h' := (summable_nat_add_iff k).mpr h
  refine (h'.mul_left ‖z ^ k‖⁻¹).congr fun n => ?_
  simp only [coeff_X_pow_mul, norm_mul, pow_add]
  field_simp [norm_ne_zero_iff.mpr (pow_ne_zero k hz)]

theorem eq_of_power_series_complex_lem {z : ℂ} (k : ℕ) (f : powerSeriesSubringComplexDef_3 z)
    (h : X ^ k * (f : PowerSeries ℂ) ∈ powerSeriesSubringComplexDef_3 z) :
    powerSeriesRingHomSubringDef_2 z ⟨_, h⟩ = z ^ k * powerSeriesRingHomSubringDef_2 z f := by
  have hX : (X : PowerSeries ℂ) ^ k ∈ powerSeriesSubringComplexDef_3 z := by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [coeff_X_pow, hn]
  have e : (⟨_, h⟩ : powerSeriesSubringComplexDef_3 z) = ⟨_, hX⟩ * f := rfl
  rw [e, map_mul]
  congr 1
  refine eq_of_power_series_complex_lem_3 _ ?_
  rw [show z ^ k = coeff k (X ^ k : PowerSeries ℂ) * z ^ k by simp]
  exact hasSum_single k fun n hn => by simp [coeff_X_pow, hn]

theorem norm_of_complex_lem_17 {N : ℕ} (hN : 0 < N) {φ : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n => φ n * qParam N τ ^ n) (τ : ℍ) :
    Summable fun n => ‖φ n * qParam N τ ^ n‖ := by
  let τ' : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  have hq : ‖qParam N (τ : ℂ)‖ = ‖qParam N (τ' : ℂ)‖ ^ 2 := by
    rw [norm_qParam, norm_qParam, ← Real.exp_nat_mul]
    congr 1
    simp only [τ', Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, mul_one, UpperHalfPlane.coe_im]
    push_cast
    ring
  obtain ⟨C, hC⟩ := (h τ').tendsto_atTop_zero.norm.bddAbove_range
  have hr : ‖qParam N (τ' : ℂ)‖ < 1 := norm_qParam_lt_one (by exact_mod_cast hN) τ'.im_pos
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left C)
  have h1 : ‖φ n‖ * ‖qParam N (τ' : ℂ)‖ ^ n ≤ C := by
    simpa [norm_mul, norm_pow] using hC ⟨n, rfl⟩
  rw [norm_mul, norm_pow, hq]
  calc ‖φ n‖ * (‖qParam N (τ' : ℂ)‖ ^ 2) ^ n
      = ‖φ n‖ * ‖qParam N (τ' : ℂ)‖ ^ n * ‖qParam N (τ' : ℂ)‖ ^ n := by ring
    _ ≤ C * ‖qParam N (τ' : ℂ)‖ ^ n := by gcongr

theorem complex_norm_lt_of_power_series_lem {u : PowerSeries ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hu : u ∈ powerSeriesSubringComplexDef_3 z₀) (hu0 : constantCoeff u ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → u⁻¹ ∈ powerSeriesSubringComplexDef_3 z := by
  set C := ∑' n, ‖coeff n u * z₀ ^ n‖ with h_step_29206
  set R := max ‖z₀‖⁻¹ 1 with h_step_40938
  have hR1 : 1 ≤ R := le_max_right _ _
  have hC : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  have hb : ∀ n, ‖coeff n u‖ ≤ C * R ^ n := by
    intro n
    have h1 : ‖coeff n u * z₀ ^ n‖ ≤ C := hu.le_tsum n fun _ _ => norm_nonneg _
    have h2 : ‖coeff n u‖ = ‖coeff n u * z₀ ^ n‖ * ‖z₀‖⁻¹ ^ n := by
      rw [norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₀),
        one_pow, mul_one]
    rw [h2]
    exact mul_le_mul h1 (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (le_max_left _ _) n)
      (by positivity) hC
  set K := ‖constantCoeff u‖⁻¹ with h_step_23840
  have hK : 0 < K := inv_pos.mpr (norm_pos_iff.mpr hu0)
  set L := 2 * K * (C + 1) with h_step_47527
  set t := 2 * K * C + 2 with h_step_40009
  have aux_sym_799 : 1 < t := by nlinarith [mul_nonneg hK.le hC]
  have h_step_41314 : 1 ≤ t * R := by nlinarith
  have aux_sym_6589 : ∀ n, ‖coeff n u⁻¹‖ ≤ L * (t * R) ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have hmul := congrArg (coeff n) (PowerSeries.mul_inv_cancel u hu0)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i u * coeff j u⁻¹),
      Finset.sum_range_succ', Nat.sub_zero, coeff_zero_eq_constantCoeff_apply] at hmul
    have hrec : coeff n u⁻¹ = (constantCoeff u)⁻¹ * (coeff n (1 : PowerSeries ℂ) -
        ∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹) := by
      rw [← hmul]
      field_simp
      ring
    have h_step_12338 : ∀ k ∈ Finset.range n, ‖coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖ ≤
        C * L * R ^ n * t ^ (n - 1 - k) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [norm_mul]
      calc ‖coeff (k + 1) u‖ * ‖coeff (n - (k + 1)) u⁻¹‖
          ≤ (C * R ^ (k + 1)) * (L * (t * R) ^ (n - (k + 1))) :=
            mul_le_mul (hb _) (ih _ (by omega)) (norm_nonneg _) (by positivity)
        _ = C * L * (R ^ (k + 1) * R ^ (n - 1 - k)) * t ^ (n - 1 - k) := by
            rw [show n - (k + 1) = n - 1 - k by omega, mul_pow]; ring
        _ = C * L * R ^ n * t ^ (n - 1 - k) := by
            rw [← pow_add, show k + 1 + (n - 1 - k) = n by omega]
    have h_step_54523 : ∑ k ∈ Finset.range n, t ^ (n - 1 - k) ≤ t ^ n / (t - 1) := by
      rw [Finset.sum_range_reflect (fun j => t ^ j) n, le_div_iff₀ (by linarith), geom_sum_mul]
      linarith
    have aux_sym_3753 : ‖coeff n (1 : PowerSeries ℂ)‖ ≤ 1 := by
      rw [coeff_one]; split_ifs <;> simp
    have hsum : ‖∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖ ≤
        C * L * R ^ n * (t ^ n / (t - 1)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h_step_12338).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h_step_54523 (by positivity)
    rw [hrec, norm_mul, norm_inv, ← h_step_23840]
    have hKC : K * C / (t - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hK.le hC]
    calc K * ‖coeff n (1 : PowerSeries ℂ) - ∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖
        ≤ K * (1 + C * L * R ^ n * (t ^ n / (t - 1))) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add aux_sym_3753 hsum)) hK.le
      _ = K + (K * C / (t - 1)) * (L * (t * R) ^ n) := by rw [mul_pow]; field_simp
      _ ≤ L / 2 * (t * R) ^ n + 1 / 2 * (L * (t * R) ^ n) := by
          gcongr
          · calc K ≤ L / 2 := by rw [h_step_47527]; nlinarith [mul_nonneg hK.le hC]
              _ = L / 2 * 1 := (mul_one _).symm
              _ ≤ L / 2 * (t * R) ^ n := by gcongr; exact one_le_pow₀ h_step_41314
      _ = L * (t * R) ^ n := by ring
  refine ⟨1 / (2 * (t * R)), by positivity, fun z hz => ?_⟩
  have hz' : t * R * ‖z‖ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hz; nlinarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left L)
  rw [norm_mul, norm_pow]
  calc ‖coeff n u⁻¹‖ * ‖z‖ ^ n ≤ L * (t * R) ^ n * ‖z‖ ^ n := by gcongr; exact aux_sym_6589 n
    _ = L * (t * R * ‖z‖) ^ n := by rw [mul_pow (t * R)]; ring
    _ ≤ L * (1 / 2) ^ n := by gcongr

end h_step_54705


section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sum_eq_of_complex_finset_lem_2 {a : ι → ℕ → ℂ} {g : ℕ → ι → ℂ} {b : ℕ → ℂ}
    (h : ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), a k (n - m) * g m k = b n) :
    ∑ k, mk (a k) * mk (fun m => g m k) = mk b := by
  ext n
  rw [map_sum, coeff_mk, ← h n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk fun m => g m k) * coeff j (mk (a k)))]
  simp only [coeff_mk]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem matrix_det_eq_of_power_series_lem {z : ℂ} {Mf : Matrix ι ι (PowerSeries ℂ)} {aux_sym_4576 : ι → PowerSeries ℂ}
    (hM : ∀ i k, Mf i k ∈ powerSeriesSubringComplexDef_3 z) (hV : ∀ i, aux_sym_4576 i ∈ powerSeriesSubringComplexDef_3 z)
    {A : Matrix ι ι ℂ} {v : ι → ℂ} (hA : ∀ i k, powerSeriesRingHomSubringDef_2 z ⟨_, hM i k⟩ = A i k)
    (aux_sym_6589 : ∀ i, powerSeriesRingHomSubringDef_2 z ⟨_, hV i⟩ = v i) :
    ∃ (hd : Mf.det ∈ powerSeriesSubringComplexDef_3 z) (hh : ∀ k, (Mf.adjugate *ᵥ aux_sym_4576) k ∈ powerSeriesSubringComplexDef_3 z),
      powerSeriesRingHomSubringDef_2 z ⟨_, hd⟩ = A.det ∧ ∀ k, powerSeriesRingHomSubringDef_2 z ⟨_, hh k⟩ = (A.adjugate *ᵥ v) k := by
  let aux_sym_7035 : Matrix ι ι (powerSeriesSubringComplexDef_3 z) := Matrix.of fun i k => ⟨Mf i k, hM i k⟩
  let aux_sym_1603 : ι → powerSeriesSubringComplexDef_3 z := fun i => ⟨aux_sym_4576 i, hV i⟩
  have e1 : (powerSeriesSubringComplexDef_3 z).subtype.mapMatrix aux_sym_7035 = Mf := by ext; rfl
  have e2 : (powerSeriesRingHomSubringDef_2 z).mapMatrix aux_sym_7035 = A := by ext i k; exact hA i k
  have aux_sym_7858 : (powerSeriesRingHomSubringDef_2 z) ∘ aux_sym_1603 = v := funext aux_sym_6589
  have hd : Mf.det = (aux_sym_7035.det : PowerSeries ℂ) := by
    rw [← e1, ← RingHom.map_det]; rfl
  have hh : ∀ k, (Mf.adjugate *ᵥ aux_sym_4576) k = ((aux_sym_7035.adjugate *ᵥ aux_sym_1603) k : PowerSeries ℂ) := by
    intro k
    rw [← e1, ← RingHom.map_adjugate]
    exact (RingHom.map_mulVec (powerSeriesSubringComplexDef_3 z).subtype aux_sym_7035.adjugate aux_sym_1603 k).symm
  have hd' : Mf.det ∈ powerSeriesSubringComplexDef_3 z := by rw [hd]; exact aux_sym_7035.det.2
  have hh' : ∀ k, (Mf.adjugate *ᵥ aux_sym_4576) k ∈ powerSeriesSubringComplexDef_3 z := fun k => by
    rw [hh k]; exact ((aux_sym_7035.adjugate *ᵥ aux_sym_1603) k).2
  refine ⟨hd', hh', ?_, fun k => ?_⟩
  · rw [show (⟨_, hd'⟩ : powerSeriesSubringComplexDef_3 z) = aux_sym_7035.det from Subtype.ext hd, RingHom.map_det, e2]
  · rw [show (⟨_, hh' k⟩ : powerSeriesSubringComplexDef_3 z) = (aux_sym_7035.adjugate *ᵥ aux_sym_1603) k from Subtype.ext (hh k),
      RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, e2, aux_sym_7858]

theorem eq_of_matrix_complex_lem_63 {A : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0) (v : ι → ℂ) :
    (c • A)⁻¹ *ᵥ (c • v) = A⁻¹ *ᵥ v := by
  by_cases hA : A.det = 0
  · have : (c • A).det = 0 := by rw [det_smul, hA, mul_zero]
    rw [Matrix.inv_def, Matrix.inv_def, this, hA]
    simp
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]
  rw [hinv, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Matrix


section Inverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N E : ℕ} {M : ι → ι → ℍ → ℂ}
  {μ : ι → ι → ℕ → ℂ} {V : ι → ℍ → ℂ} {ν : ι → ℕ → ℂ} {g : ℕ → ι → ℂ}

theorem eq_of_complex_lem_696 (hN : 0 < N) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * qParam N τ ^ n) (qParam N τ ^ E * f τ)) (τ : ℍ) :
    ∃ hm : mk a ∈ powerSeriesSubringComplexDef_3 (qParam N τ),
      powerSeriesRingHomSubringDef_2 _ ⟨_, hm⟩ = qParam N τ ^ E * f τ := by
  have hm : mk a ∈ powerSeriesSubringComplexDef_3 (qParam N τ) := by
    rw [norm_coeff_iff_of_power_series_lem]
    simpa only [coeff_mk] using norm_of_complex_lem_17 hN (fun τ => (h τ).summable) τ
  exact ⟨hm, eq_of_power_series_complex_lem_3 _ (by simpa only [coeff_mk] using h τ)⟩

theorem matrix_det_eq_lem_95 (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ)) (τ : ℍ) :
    ∃ (hd : (Matrix.of fun i k => mk (μ i k)).det ∈ powerSeriesSubringComplexDef_3 (qParam N τ))
      (hh : ∀ k, ((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ fun i => mk (ν i)) k ∈
        powerSeriesSubringComplexDef_3 (qParam N τ)),
      powerSeriesRingHomSubringDef_2 _ ⟨_, hd⟩ = (qParam N τ ^ E • Matrix.of fun i k => M i k τ).det ∧
      ∀ k, powerSeriesRingHomSubringDef_2 _ ⟨_, hh k⟩ = ((qParam N τ ^ E • Matrix.of fun i k => M i k τ).adjugate *ᵥ
        (qParam N τ ^ E • fun i => V i τ)) k :=
  matrix_det_eq_of_power_series_lem (fun i k => (eq_of_complex_lem_696 hN (hM i k) τ).1)
    (fun i => (eq_of_complex_lem_696 hN (hV i) τ).1)
    (fun i k => (eq_of_complex_lem_696 hN (hM i k) τ).2) (fun i => (eq_of_complex_lem_696 hN (hV i) τ).2)

theorem matrix_det_of_finset_lem_2
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n) (k : ι) :
    ((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ fun i => mk (ν i)) k =
      (Matrix.of fun i k => mk (μ i k)).det * mk fun m => g m k := by
  have aux_sym_4336 : (Matrix.of fun i k => mk (μ i k)) *ᵥ (fun k => mk fun m => g m k) = fun i => mk (ν i) :=
    funext fun i => sum_eq_of_complex_finset_lem_2 (hg i)
  rw [← aux_sym_4336, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem matrix_det_ne_zero_of_finset_lem (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ))
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n)
    {τ₀ : ℍ} (h_step_13602 : (Matrix.of fun i k => M i k τ₀).det ≠ 0) :
    ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → (Matrix.of fun i k => M i k τ).det ≠ 0 ∧
      ∀ k, HasSum (fun m => g m k * qParam N τ ^ m)
        (((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) := by
  set Mf : Matrix ι ι (PowerSeries ℂ) := Matrix.of fun i k => mk (μ i k) with hMf
  set d := Mf.det with h_step_14440
  have aux_sym_6653 : d ≠ 0 := by
    intro h0
    obtain ⟨hd, -, h_step_37899, -⟩ := matrix_det_eq_lem_95 hN hM hV τ₀
    have : powerSeriesRingHomSubringDef_2 _ (⟨d, hd⟩ : powerSeriesSubringComplexDef_3 (qParam N τ₀)) = 0 := by
      rw [show (⟨d, hd⟩ : powerSeriesSubringComplexDef_3 (qParam N τ₀)) = 0 from Subtype.ext h0, map_zero]
    rw [h_step_37899, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (qParam_ne_zero _))) h_step_13602 this
  set u := d.divXPowOrder with h_step_37092
  set k₀ := d.order.toNat
  have hdu : X ^ k₀ * u = d := X_pow_order_mul_divXPowOrder
  have hu0 : constantCoeff u ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr aux_sym_6653
  have hu : ∀ τ : ℍ, u ∈ powerSeriesSubringComplexDef_3 (qParam N τ) := fun τ => by
    obtain ⟨hd, -⟩ := matrix_det_eq_lem_95 hN hM hV τ
    exact mem_of_power_series_complex_lem_2 (qParam_ne_zero _) k₀ (hdu ▸ hd)
  obtain ⟨δ, hδ, hinv⟩ := complex_norm_lt_of_power_series_lem (qParam_ne_zero _) (hu τ₀) hu0
  refine ⟨-(N / (2 * π)) * Real.log δ, fun τ hτ => ?_⟩
  set z := qParam N τ with hz
  have h_step_42960 : ‖z‖ < δ := by
    have h := (norm_qParam_lt_iff (by exact_mod_cast hN : (0 : ℝ) < N) _ (τ : ℂ)).mpr hτ
    rwa [show -2 * π * (-(N / (2 * π)) * Real.log δ) / N = Real.log δ by
      field_simp, Real.exp_log hδ] at h
  have h_step_18726 : z ≠ 0 := qParam_ne_zero _
  obtain ⟨hd, hh, h_step_37899, h_step_29782⟩ := matrix_det_eq_lem_95 hN hM hV τ
  have hui := hinv z h_step_42960
  have hh' : ∀ k, u * mk (fun m => g m k) ∈ powerSeriesSubringComplexDef_3 z := fun k =>
    mem_of_power_series_complex_lem_2 h_step_18726 k₀ (by
      rw [← mul_assoc, hdu, ← matrix_det_of_finset_lem_2 hg]; exact hh k)
  have hgm : ∀ k, mk (fun m => g m k) ∈ powerSeriesSubringComplexDef_3 z := fun k => by
    rw [show mk (fun m => g m k) = u⁻¹ * (u * mk fun m => g m k) by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel u hu0, one_mul]]
    exact mul_mem hui (hh' k)
  have huv : powerSeriesRingHomSubringDef_2 z ⟨u, hu τ⟩ * powerSeriesRingHomSubringDef_2 z ⟨u⁻¹, hui⟩ = 1 := by
    rw [← map_mul, ← map_one (powerSeriesRingHomSubringDef_2 z)]
    congr 1
    exact Subtype.ext (PowerSeries.mul_inv_cancel u hu0)
  have h_step_25847 : powerSeriesRingHomSubringDef_2 z ⟨d, hd⟩ = z ^ k₀ * powerSeriesRingHomSubringDef_2 z ⟨u, hu τ⟩ := by
    rw [← eq_of_power_series_complex_lem k₀ ⟨u, hu τ⟩ (hdu ▸ hd)]
    congr 1
    exact Subtype.ext hdu.symm
  have h_step_55943 : powerSeriesRingHomSubringDef_2 z ⟨d, hd⟩ ≠ 0 := by
    rw [h_step_25847]
    exact mul_ne_zero (pow_ne_zero _ h_step_18726) (left_ne_zero_of_mul_eq_one huv)
  set A := z ^ E • Matrix.of fun i k => M i k τ with hA
  have h_step_15243 : A.det ≠ 0 := h_step_37899 ▸ h_step_55943
  refine ⟨fun h => h_step_15243 (by rw [hA, det_smul, h, mul_zero]), fun k => ?_⟩
  have hgk := power_series_complex_lem_8 (⟨_, hgm k⟩ : powerSeriesSubringComplexDef_3 z)
  simp only [coeff_mk] at hgk
  convert hgk using 1
  have aux_sym_8200 : powerSeriesRingHomSubringDef_2 z ⟨_, hh k⟩ = powerSeriesRingHomSubringDef_2 z ⟨d, hd⟩ * powerSeriesRingHomSubringDef_2 z ⟨_, hgm k⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (matrix_det_of_finset_lem_2 hg k)
  rw [h_step_29782, h_step_37899] at aux_sym_8200
  rw [← eq_of_matrix_complex_lem_63 (pow_ne_zero E h_step_18726), ← hA, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, aux_sym_8200, ← mul_assoc, inv_mul_cancel₀ h_step_15243,
    one_mul]

theorem matrix_sum_eq_of_det_lem (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ))
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n)
    {E' : ℕ} {f : ι → ℍ → ℂ} {φ : ι → ℕ → ℂ} {Ψ : ℍ → ℂ} {ψ : ℕ → ℂ}
    (hf : ∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E' * f k τ))
    (hΨ : ∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E' * Ψ τ))
    (hfg : ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n)
    {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    ∑ k, f k τ * ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k = Ψ τ := by
  set z := qParam N τ with hz
  have h_step_18726 : z ≠ 0 := qParam_ne_zero _
  obtain ⟨hd, hh, h_step_37899, h_step_29782⟩ := matrix_det_eq_lem_95 hN hM hV τ
  have h_step_43955 : ∑ k, mk (φ k) * (((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ
      fun i => mk (ν i)) k) = (Matrix.of fun i k => mk (μ i k)).det * mk ψ :=
    calc _ = ∑ k, (Matrix.of fun i k => mk (μ i k)).det * (mk (φ k) * mk fun m => g m k) :=
          Finset.sum_congr rfl fun k _ => by rw [matrix_det_of_finset_lem_2 hg k]; ring
      _ = _ := by rw [← Finset.mul_sum, sum_eq_of_complex_finset_lem_2 hfg]
  let fs : ι → powerSeriesSubringComplexDef_3 z := fun k => ⟨_, (eq_of_complex_lem_696 hN (hf k) τ).1⟩
  let h_step_45066 : powerSeriesSubringComplexDef_3 z := ⟨_, (eq_of_complex_lem_696 hN hΨ τ).1⟩
  have hsum : (∑ k, fs k * ⟨_, hh k⟩ : powerSeriesSubringComplexDef_3 z) = ⟨_, hd⟩ * h_step_45066 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    exact h_step_43955)
  have h1 : ∑ k, powerSeriesRingHomSubringDef_2 z (fs k) * powerSeriesRingHomSubringDef_2 z ⟨_, hh k⟩ =
      powerSeriesRingHomSubringDef_2 z ⟨_, hd⟩ * powerSeriesRingHomSubringDef_2 z h_step_45066 := by
    rw [← map_mul, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_mul _ _ _).symm
  set A := z ^ E • Matrix.of fun i k => M i k τ with hA
  set x := (Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ with hx
  have h_step_15243 : A.det ≠ 0 := by
    rw [hA, det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_step_18726)) hτ
  have hadj : A.adjugate *ᵥ (z ^ E • fun i => V i τ) = A.det • x := by
    rw [hx, ← eq_of_matrix_complex_lem_63 (pow_ne_zero E h_step_18726), ← hA, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ h_step_15243, one_smul]
  have h2 : ∑ k, z ^ E' * f k τ * (A.det * x k) = A.det * (z ^ E' * Ψ τ) := by
    have e : ∀ k, z ^ E' * f k τ * (A.det * x k) =
        powerSeriesRingHomSubringDef_2 z (fs k) * powerSeriesRingHomSubringDef_2 z ⟨_, hh k⟩ := fun k => by
      rw [h_step_29782 k, hadj, Pi.smul_apply, smul_eq_mul]
      exact congrArg (· * _) (eq_of_complex_lem_696 hN (hf k) τ).2.symm
    rw [Finset.sum_congr rfl fun k _ => e k, h1, h_step_37899, (eq_of_complex_lem_696 hN hΨ τ).2]
  have hc : A.det * z ^ E' ≠ 0 := mul_ne_zero h_step_15243 (pow_ne_zero _ h_step_18726)
  refine mul_left_cancel₀ hc ?_
  calc A.det * z ^ E' * ∑ k, f k τ * x k = ∑ k, z ^ E' * f k τ * (A.det * x k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = A.det * z ^ E' * Ψ τ := by rw [h2]; ring

end Inverse

section Derivative

open scoped Manifold

variable {P : Polynomial ℂ}

theorem of_eval_lem_4 (hP : MDiff fun τ : ℍ => P.eval (aux_sym_10519 τ)) :
    MDiff (polyComplexDerivDef_2 P) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hP ⊢
  refine ((hP.deriv isOpen_upperHalfPlaneSet).const_mul (2 * π * Complex.I)⁻¹).congr fun z hz => ?_
  simp only [Function.comp_apply, polyComplexDerivDef_2, ofComplex_apply_of_im_pos hz]
  rfl

theorem complex_eq_of_eval_lem (h_step_40867 : complexDef_569) (hP : MDiff fun τ : ℍ => P.eval (aux_sym_10519 τ)) (τ : ℍ) :
    polyComplexDerivDef_2 P (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * polyComplexDerivDef_2 P τ := by
  set f : ℂ → ℂ := fun z => P.eval (aux_sym_10519 (ofComplex z)) with hf
  have hS : ∀ σ : ℍ, ((ModularGroup.S • σ : ℍ) : ℂ) = (-(σ : ℂ))⁻¹ := fun σ => by
    rw [modular_S_smul]
  have aux_sym_398 : f =ᶠ[𝓝 (τ : ℂ)] fun z => f (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have := hS ⟨z, hz⟩
    simp only [hf, ← show _ = (-z)⁻¹ from this, ofComplex_apply, ofComplex_apply_of_im_pos hz]
    rw [(h_step_40867.2 _ _).2 ⟨ModularGroup.S, rfl⟩]
  have h1 : HasDerivAt f (deriv f (-(τ : ℂ))⁻¹) (-(τ : ℂ))⁻¹ := by
    rw [← hS]
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hP _)).hasDerivAt
  have h2 := h1.comp (τ : ℂ) ((hasDerivAt_neg (τ : ℂ)).inv (neg_ne_zero.mpr τ.ne_zero))
  have h3 : deriv f τ = _ := aux_sym_398.deriv_eq.trans h2.deriv
  simp only [polyComplexDerivDef_2, hS]
  rw [← hf, h3]
  field_simp [τ.ne_zero]

theorem aux_eq_lem_9309 (h_step_40867 : complexDef_569) (τ : ℍ) :
    polyComplexDerivDef_2 P (ModularGroup.T • τ) = polyComplexDerivDef_2 P τ := by
  set f : ℂ → ℂ := fun z => P.eval (aux_sym_10519 (ofComplex z)) with hf
  have hT : ∀ σ : ℍ, ((ModularGroup.T • σ : ℍ) : ℂ) = σ + 1 := fun σ => by
    rw [modular_T_smul, coe_vadd, add_comm, Complex.ofReal_one]
  have aux_sym_398 : f =ᶠ[𝓝 (τ : ℂ)] fun z => f (z + 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have := hT ⟨z, hz⟩
    simp only [hf, ← show _ = z + 1 from this, ofComplex_apply, ofComplex_apply_of_im_pos hz]
    rw [(h_step_40867.2 _ _).2 ⟨ModularGroup.T, rfl⟩]
  simp only [polyComplexDerivDef_2, hT]
  rw [← hf, aux_sym_398.deriv_eq, deriv_comp_add_const]

theorem complex_of_eval_lem {d : ℕ} {b : ℕ → ℂ}
    (hb : AuxNs6518 1 d (fun τ => P.eval (aux_sym_10519 τ)) b) (τ : ℍ) :
    HasSum (fun k : ℕ => ((k : ℂ) - d) * b k * qParam (1 : ℕ) τ ^ k)
      (qParam (1 : ℕ) τ ^ d * polyComplexDerivDef_2 P τ) := by
  set f : ℂ → ℂ := fun z => P.eval (aux_sym_10519 (ofComplex z)) with hf
  have hq : ∀ (k : ℕ) (z : ℂ), HasDerivAt (fun w => qParam (1 : ℕ) w ^ k)
      (2 * π * Complex.I * k * qParam (1 : ℕ) z ^ k) z := fun k z => by
    have e : ∀ w : ℂ, qParam (1 : ℕ) w ^ k = Complex.exp (2 * π * Complex.I * k * w) := fun w => by
      rw [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * π * Complex.I * k)).cexp
  let τ' : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  have hτ' : (τ' : ℂ).im = τ.im / 2 := by simp [τ']
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ {w : ℂ | τ.im / 2 < w.im} := half_lt_self τ.im_pos
  have h1 := Complex.hasSum_deriv_of_summable_norm
    (F := fun k w => b k * qParam (1 : ℕ) w ^ k)
    (norm_of_complex_lem_17 one_pos (fun σ => (hb.2 σ).summable) τ')
    (fun k w _ => ((hq k w).const_mul (b k)).differentiableAt.differentiableWithinAt) hU
    (fun k w hw => by
      simp only [norm_mul, norm_pow, norm_qParam, hτ']
      have hw' : τ.im / 2 < w.im := hw
      gcongr _ * Real.exp ?_ ^ k
      simp only [Nat.cast_one, div_one]
      nlinarith [Real.pi_pos]) hτ
  have aux_sym_398 : (fun w => ∑' k, b k * qParam (1 : ℕ) w ^ k) =ᶠ[𝓝 (τ : ℂ)]
      fun w => qParam (1 : ℕ) w ^ d * f w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simpa only [hf, ofComplex_apply_of_im_pos hz] using (hb.2 ⟨z, hz⟩).tsum_eq
  have h2 : HasDerivAt f (deriv f τ) τ := (UpperHalfPlane.mdifferentiableAt_iff.mp (hb.1 τ)).hasDerivAt
  rw [aux_sym_398.deriv_eq, ((hq d τ).fun_mul h2).deriv] at h1
  simp only [((hq _ (τ : ℂ)).const_mul _).deriv] at h1
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  convert (h1.mul_left (2 * π * Complex.I)⁻¹).sub ((hb.2 τ).mul_left (d : ℂ)) using 1
  · funext k
    field_simp
  · simp only [polyComplexDerivDef_2, ← hf, show f τ = P.eval (aux_sym_10519 τ) by simp [hf]]
    field_simp
    ring

end Derivative


end AuxNs3019
