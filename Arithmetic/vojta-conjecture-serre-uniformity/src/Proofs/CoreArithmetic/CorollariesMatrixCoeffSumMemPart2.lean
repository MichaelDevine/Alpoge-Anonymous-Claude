module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real PowerSeries Function.Periodic Filter Topology

section h_step_hyp_61814

theorem coeff_sum_mem_lem_90 (f g : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    coeff n (f * g) * z ^ n =
      ∑ k ∈ Finset.range (n + 1), coeff k f * z ^ k * (coeff (n - k) g * z ^ (n - k)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]
  ring

noncomputable def coreArithmeticDef_1438 (z : ℂ) : Subring (PowerSeries ℂ) where
  carrier := {f | Summable fun n => ‖coeff n f * z ^ n‖}
  mul_mem' {f g} hf hg := by
    refine (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun n => ?_
    rw [coeff_sum_mem_lem_90]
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


theorem coeff_norm_iff_lem {z : ℂ} {f : PowerSeries ℂ} :
    f ∈ coreArithmeticDef_1438 z ↔ Summable fun n => ‖coeff n f * z ^ n‖ := Iff.rfl

noncomputable def coreArithmeticDef_2464 (z : ℂ) : coreArithmeticDef_1438 z →+* ℂ where
  toFun f := ∑' n, coeff n (f : PowerSeries ℂ) * z ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn => by simp [coeff_one, hn]]
    simp
  map_mul' f g := by
    simp only [Subring.coe_mul]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm f.2 g.2]
    exact tsum_congr fun n => coeff_sum_mem_lem_90 _ _ z n
  map_zero' := by simp
  map_add' f g := by
    simp only [Subring.coe_add, map_add, add_mul]
    exact f.2.of_norm.tsum_add g.2.of_norm

theorem has_sum_coeff_eq_lem_12 {z : ℂ} (f : coreArithmeticDef_1438 z) :
    HasSum (fun n => coeff n (f : PowerSeries ℂ) * z ^ n) (coreArithmeticDef_2464 z f) :=
  f.2.of_norm.hasSum

theorem core_arithmetic_eq_of_has_sum_coeff_lem {z : ℂ} (f : coreArithmeticDef_1438 z) {s : ℂ}
    (h : HasSum (fun n => coeff n (f : PowerSeries ℂ) * z ^ n) s) : coreArithmeticDef_2464 z f = s :=
  (has_sum_coeff_eq_lem_12 f).unique h

theorem core_arithmetic_mem_lem_1044 {z : ℂ} (hz : z ≠ 0) {f : PowerSeries ℂ} (k : ℕ)
    (h : X ^ k * f ∈ coreArithmeticDef_1438 z) : f ∈ coreArithmeticDef_1438 z := by
  rw [coeff_norm_iff_lem] at h ⊢
  have h' := (summable_nat_add_iff k).mpr h
  refine (h'.mul_left ‖z ^ k‖⁻¹).congr fun n => ?_
  simp only [coeff_X_pow_mul, norm_mul, pow_add]
  field_simp [norm_ne_zero_iff.mpr (pow_ne_zero k hz)]

theorem core_arithmetic_eq_lem_2912 {z : ℂ} (k : ℕ) (f : coreArithmeticDef_1438 z)
    (h : X ^ k * (f : PowerSeries ℂ) ∈ coreArithmeticDef_1438 z) :
    coreArithmeticDef_2464 z ⟨_, h⟩ = z ^ k * coreArithmeticDef_2464 z f := by
  have hX : (X : PowerSeries ℂ) ^ k ∈ coreArithmeticDef_1438 z := by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [coeff_X_pow, hn]
  have e : (⟨_, h⟩ : coreArithmeticDef_1438 z) = ⟨_, hX⟩ * f := rfl
  rw [e, map_mul]
  congr 1
  refine core_arithmetic_eq_of_has_sum_coeff_lem _ ?_
  rw [show z ^ k = coeff k (X ^ k : PowerSeries ℂ) * z ^ k by simp]
  exact hasSum_single k fun n hn => by simp [coeff_X_pow, hn]

theorem norm_eq_lem_340 {N : ℕ} (hN : 0 < N) {φ : ℕ → ℂ}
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

theorem norm_lt_lem_38 {u : PowerSeries ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hu : u ∈ coreArithmeticDef_1438 z₀) (hu0 : constantCoeff u ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → u⁻¹ ∈ coreArithmeticDef_1438 z := by
  set C := ∑' n, ‖coeff n u * z₀ ^ n‖ with h_step_hyp_33144
  set R := max ‖z₀‖⁻¹ 1 with h_eq_hyp_7114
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
  set K := ‖constantCoeff u‖⁻¹ with h_step_hyp_26958
  have hK : 0 < K := inv_pos.mpr (norm_pos_iff.mpr hu0)
  set L := 2 * K * (C + 1) with h_log_abs_hyp_20
  set t := 2 * K * C + 2 with h_step_hyp_45322
  have core_arithmetic_eq_lem_1284 : 1 < t := by nlinarith [mul_nonneg hK.le hC]
  have h_norm_le_hyp_128 : 1 ≤ t * R := by nlinarith
  have core_arithmetic_eq_lem_15176 : ∀ n, ‖coeff n u⁻¹‖ ≤ L * (t * R) ^ n := by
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
    have h_abs_hyp_36 : ∀ k ∈ Finset.range n, ‖coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖ ≤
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
    have h_eq_hyp_9550 : ∑ k ∈ Finset.range n, t ^ (n - 1 - k) ≤ t ^ n / (t - 1) := by
      rw [Finset.sum_range_reflect (fun j => t ^ j) n, le_div_iff₀ (by linarith), geom_sum_mul]
      linarith
    have matrix_linear_le_lem_796 : ‖coeff n (1 : PowerSeries ℂ)‖ ≤ 1 := by
      rw [coeff_one]; split_ifs <;> simp
    have hsum : ‖∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖ ≤
        C * L * R ^ n * (t ^ n / (t - 1)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h_abs_hyp_36).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h_eq_hyp_9550 (by positivity)
    rw [hrec, norm_mul, norm_inv, ← h_step_hyp_26958]
    have hKC : K * C / (t - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hK.le hC]
    calc K * ‖coeff n (1 : PowerSeries ℂ) - ∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖
        ≤ K * (1 + C * L * R ^ n * (t ^ n / (t - 1))) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add matrix_linear_le_lem_796 hsum)) hK.le
      _ = K + (K * C / (t - 1)) * (L * (t * R) ^ n) := by rw [mul_pow]; field_simp
      _ ≤ L / 2 * (t * R) ^ n + 1 / 2 * (L * (t * R) ^ n) := by
          gcongr
          · calc K ≤ L / 2 := by rw [h_log_abs_hyp_20]; nlinarith [mul_nonneg hK.le hC]
              _ = L / 2 * 1 := (mul_one _).symm
              _ ≤ L / 2 * (t * R) ^ n := by gcongr; exact one_le_pow₀ h_norm_le_hyp_128
      _ = L * (t * R) ^ n := by ring
  refine ⟨1 / (2 * (t * R)), by positivity, fun z hz => ?_⟩
  have hz' : t * R * ‖z‖ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hz; nlinarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left L)
  rw [norm_mul, norm_pow]
  calc ‖coeff n u⁻¹‖ * ‖z‖ ^ n ≤ L * (t * R) ^ n * ‖z‖ ^ n := by gcongr; exact core_arithmetic_eq_lem_15176 n
    _ = L * (t * R * ‖z‖) ^ n := by rw [mul_pow (t * R)]; ring
    _ ≤ L * (1 / 2) ^ n := by gcongr

end h_step_hyp_61814


section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sum_eq_lem_200 {a : ι → ℕ → ℂ} {g : ℕ → ι → ℂ} {b : ℕ → ℂ}
    (h : ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), a k (n - m) * g m k = b n) :
    ∑ k, mk (a k) * mk (fun m => g m k) = mk b := by
  ext n
  rw [map_sum, coeff_mk, ← h n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk fun m => g m k) * coeff j (mk (a k)))]
  simp only [coeff_mk]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem det_exists_of_matrix_lem_2 {z : ℂ} {Mf : Matrix ι ι (PowerSeries ℂ)} {matrixLinearDef_644 : ι → PowerSeries ℂ}
    (hM : ∀ i k, Mf i k ∈ coreArithmeticDef_1438 z) (hV : ∀ i, matrixLinearDef_644 i ∈ coreArithmeticDef_1438 z)
    {A : Matrix ι ι ℂ} {v : ι → ℂ} (hA : ∀ i k, coreArithmeticDef_2464 z ⟨_, hM i k⟩ = A i k)
    (core_arithmetic_eq_lem_15176 : ∀ i, coreArithmeticDef_2464 z ⟨_, hV i⟩ = v i) :
    ∃ (hd : Mf.det ∈ coreArithmeticDef_1438 z) (hh : ∀ k, (Mf.adjugate *ᵥ matrixLinearDef_644) k ∈ coreArithmeticDef_1438 z),
      coreArithmeticDef_2464 z ⟨_, hd⟩ = A.det ∧ ∀ k, coreArithmeticDef_2464 z ⟨_, hh k⟩ = (A.adjugate *ᵥ v) k := by
  let ArtinGaloisNs2070 : Matrix ι ι (coreArithmeticDef_1438 z) := Matrix.of fun i k => ⟨Mf i k, hM i k⟩
  let tensorLiouvilleDef_40 : ι → coreArithmeticDef_1438 z := fun i => ⟨matrixLinearDef_644 i, hV i⟩
  have e1 : (coreArithmeticDef_1438 z).subtype.mapMatrix ArtinGaloisNs2070 = Mf := by ext; rfl
  have e2 : (coreArithmeticDef_2464 z).mapMatrix ArtinGaloisNs2070 = A := by ext i k; exact hA i k
  have matrix_linear_eq_lem_9940 : (coreArithmeticDef_2464 z) ∘ tensorLiouvilleDef_40 = v := funext core_arithmetic_eq_lem_15176
  have hd : Mf.det = (ArtinGaloisNs2070.det : PowerSeries ℂ) := by
    rw [← e1, ← RingHom.map_det]; rfl
  have hh : ∀ k, (Mf.adjugate *ᵥ matrixLinearDef_644) k = ((ArtinGaloisNs2070.adjugate *ᵥ tensorLiouvilleDef_40) k : PowerSeries ℂ) := by
    intro k
    rw [← e1, ← RingHom.map_adjugate]
    exact (RingHom.map_mulVec (coreArithmeticDef_1438 z).subtype ArtinGaloisNs2070.adjugate tensorLiouvilleDef_40 k).symm
  have hd' : Mf.det ∈ coreArithmeticDef_1438 z := by rw [hd]; exact ArtinGaloisNs2070.det.2
  have hh' : ∀ k, (Mf.adjugate *ᵥ matrixLinearDef_644) k ∈ coreArithmeticDef_1438 z := fun k => by
    rw [hh k]; exact ((ArtinGaloisNs2070.adjugate *ᵥ tensorLiouvilleDef_40) k).2
  refine ⟨hd', hh', ?_, fun k => ?_⟩
  · rw [show (⟨_, hd'⟩ : coreArithmeticDef_1438 z) = ArtinGaloisNs2070.det from Subtype.ext hd, RingHom.map_det, e2]
  · rw [show (⟨_, hh' k⟩ : coreArithmeticDef_1438 z) = (ArtinGaloisNs2070.adjugate *ᵥ tensorLiouvilleDef_40) k from Subtype.ext (hh k),
      RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, e2, matrix_linear_eq_lem_9940]

theorem core_arithmetic_eq_of_matrix_lem_194 {A : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0) (v : ι → ℂ) :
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

theorem core_arithmetic_mem_of_has_sum_lem (hN : 0 < N) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * qParam N τ ^ n) (qParam N τ ^ E * f τ)) (τ : ℍ) :
    ∃ hm : mk a ∈ coreArithmeticDef_1438 (qParam N τ),
      coreArithmeticDef_2464 _ ⟨_, hm⟩ = qParam N τ ^ E * f τ := by
  have hm : mk a ∈ coreArithmeticDef_1438 (qParam N τ) := by
    rw [coeff_norm_iff_lem]
    simpa only [coeff_mk] using norm_eq_lem_340 hN (fun τ => (h τ).summable) τ
  exact ⟨hm, core_arithmetic_eq_of_has_sum_coeff_lem _ (by simpa only [coeff_mk] using h τ)⟩

theorem matrix_det_exists_of_has_sum_lem (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ)) (τ : ℍ) :
    ∃ (hd : (Matrix.of fun i k => mk (μ i k)).det ∈ coreArithmeticDef_1438 (qParam N τ))
      (hh : ∀ k, ((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ fun i => mk (ν i)) k ∈
        coreArithmeticDef_1438 (qParam N τ)),
      coreArithmeticDef_2464 _ ⟨_, hd⟩ = (qParam N τ ^ E • Matrix.of fun i k => M i k τ).det ∧
      ∀ k, coreArithmeticDef_2464 _ ⟨_, hh k⟩ = ((qParam N τ ^ E • Matrix.of fun i k => M i k τ).adjugate *ᵥ
        (qParam N τ ^ E • fun i => V i τ)) k :=
  det_exists_of_matrix_lem_2 (fun i k => (core_arithmetic_mem_of_has_sum_lem hN (hM i k) τ).1)
    (fun i => (core_arithmetic_mem_of_has_sum_lem hN (hV i) τ).1)
    (fun i k => (core_arithmetic_mem_of_has_sum_lem hN (hM i k) τ).2) (fun i => (core_arithmetic_mem_of_has_sum_lem hN (hV i) τ).2)

theorem matrix_det_eq_of_sum_lem_8
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n) (k : ι) :
    ((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ fun i => mk (ν i)) k =
      (Matrix.of fun i k => mk (μ i k)).det * mk fun m => g m k := by
  have sumDef_264 : (Matrix.of fun i k => mk (μ i k)) *ᵥ (fun k => mk fun m => g m k) = fun i => mk (ν i) :=
    funext fun i => sum_eq_lem_200 (hg i)
  rw [← sumDef_264, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem matrix_det_ne_zero_lem_52 (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ))
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n)
    {τ₀ : ℍ} (h_step_hyp_15398 : (Matrix.of fun i k => M i k τ₀).det ≠ 0) :
    ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → (Matrix.of fun i k => M i k τ).det ≠ 0 ∧
      ∀ k, HasSum (fun m => g m k * qParam N τ ^ m)
        (((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) := by
  set Mf : Matrix ι ι (PowerSeries ℂ) := Matrix.of fun i k => mk (μ i k) with hMf
  set d := Mf.det with h_step_hyp_16406
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    intro h0
    obtain ⟨hd, -, h_step_hyp_42908, -⟩ := matrix_det_exists_of_has_sum_lem hN hM hV τ₀
    have : coreArithmeticDef_2464 _ (⟨d, hd⟩ : coreArithmeticDef_1438 (qParam N τ₀)) = 0 := by
      rw [show (⟨d, hd⟩ : coreArithmeticDef_1438 (qParam N τ₀)) = 0 from Subtype.ext h0, map_zero]
    rw [h_step_hyp_42908, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (qParam_ne_zero _))) h_step_hyp_15398 this
  set u := d.divXPowOrder with h_step_hyp_42056
  set k₀ := d.order.toNat
  have hdu : X ^ k₀ * u = d := X_pow_order_mul_divXPowOrder
  have hu0 : constantCoeff u ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr core_arithmetic_exists_lem_828
  have hu : ∀ τ : ℍ, u ∈ coreArithmeticDef_1438 (qParam N τ) := fun τ => by
    obtain ⟨hd, -⟩ := matrix_det_exists_of_has_sum_lem hN hM hV τ
    exact core_arithmetic_mem_lem_1044 (qParam_ne_zero _) k₀ (hdu ▸ hd)
  obtain ⟨δ, hδ, hinv⟩ := norm_lt_lem_38 (qParam_ne_zero _) (hu τ₀) hu0
  refine ⟨-(N / (2 * π)) * Real.log δ, fun τ hτ => ?_⟩
  set z := qParam N τ with hz
  have h_step_hyp_48538 : ‖z‖ < δ := by
    have h := (norm_qParam_lt_iff (by exact_mod_cast hN : (0 : ℝ) < N) _ (τ : ℂ)).mpr hτ
    rwa [show -2 * π * (-(N / (2 * π)) * Real.log δ) / N = Real.log δ by
      field_simp, Real.exp_log hδ] at h
  have h_step_hyp_21172 : z ≠ 0 := qParam_ne_zero _
  obtain ⟨hd, hh, h_step_hyp_42908, h_step_hyp_33808⟩ := matrix_det_exists_of_has_sum_lem hN hM hV τ
  have hui := hinv z h_step_hyp_48538
  have hh' : ∀ k, u * mk (fun m => g m k) ∈ coreArithmeticDef_1438 z := fun k =>
    core_arithmetic_mem_lem_1044 h_step_hyp_21172 k₀ (by
      rw [← mul_assoc, hdu, ← matrix_det_eq_of_sum_lem_8 hg]; exact hh k)
  have hgm : ∀ k, mk (fun m => g m k) ∈ coreArithmeticDef_1438 z := fun k => by
    rw [show mk (fun m => g m k) = u⁻¹ * (u * mk fun m => g m k) by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel u hu0, one_mul]]
    exact mul_mem hui (hh' k)
  have huv : coreArithmeticDef_2464 z ⟨u, hu τ⟩ * coreArithmeticDef_2464 z ⟨u⁻¹, hui⟩ = 1 := by
    rw [← map_mul, ← map_one (coreArithmeticDef_2464 z)]
    congr 1
    exact Subtype.ext (PowerSeries.mul_inv_cancel u hu0)
  have h_eq_hyp_4486 : coreArithmeticDef_2464 z ⟨d, hd⟩ = z ^ k₀ * coreArithmeticDef_2464 z ⟨u, hu τ⟩ := by
    rw [← core_arithmetic_eq_lem_2912 k₀ ⟨u, hu τ⟩ (hdu ▸ hd)]
    congr 1
    exact Subtype.ext hdu.symm
  have h_mem_hyp_4368 : coreArithmeticDef_2464 z ⟨d, hd⟩ ≠ 0 := by
    rw [h_eq_hyp_4486]
    exact mul_ne_zero (pow_ne_zero _ h_step_hyp_21172) (left_ne_zero_of_mul_eq_one huv)
  set A := z ^ E • Matrix.of fun i k => M i k τ with hA
  have h_det_ne_zero_hyp_20 : A.det ≠ 0 := h_step_hyp_42908 ▸ h_mem_hyp_4368
  refine ⟨fun h => h_det_ne_zero_hyp_20 (by rw [hA, det_smul, h, mul_zero]), fun k => ?_⟩
  have hgk := has_sum_coeff_eq_lem_12 (⟨_, hgm k⟩ : coreArithmeticDef_1438 z)
  simp only [coeff_mk] at hgk
  convert hgk using 1
  have mvpoly_poly_tot_deg_le_lem_206 : coreArithmeticDef_2464 z ⟨_, hh k⟩ = coreArithmeticDef_2464 z ⟨d, hd⟩ * coreArithmeticDef_2464 z ⟨_, hgm k⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (matrix_det_eq_of_sum_lem_8 hg k)
  rw [h_step_hyp_33808, h_step_hyp_42908] at mvpoly_poly_tot_deg_le_lem_206
  rw [← core_arithmetic_eq_of_matrix_lem_194 (pow_ne_zero E h_step_hyp_21172), ← hA, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mvpoly_poly_tot_deg_le_lem_206, ← mul_assoc, inv_mul_cancel₀ h_det_ne_zero_hyp_20,
    one_mul]

theorem core_arithmetic_prop_of_has_sum_sum_lem (hN : 0 < N)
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
  have h_step_hyp_21172 : z ≠ 0 := qParam_ne_zero _
  obtain ⟨hd, hh, h_step_hyp_42908, h_step_hyp_33808⟩ := matrix_det_exists_of_has_sum_lem hN hM hV τ
  have h_sum_hyp_272 : ∑ k, mk (φ k) * (((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ
      fun i => mk (ν i)) k) = (Matrix.of fun i k => mk (μ i k)).det * mk ψ :=
    calc _ = ∑ k, (Matrix.of fun i k => mk (μ i k)).det * (mk (φ k) * mk fun m => g m k) :=
          Finset.sum_congr rfl fun k _ => by rw [matrix_det_eq_of_sum_lem_8 hg k]; ring
      _ = _ := by rw [← Finset.mul_sum, sum_eq_lem_200 hfg]
  let fs : ι → coreArithmeticDef_1438 z := fun k => ⟨_, (core_arithmetic_mem_of_has_sum_lem hN (hf k) τ).1⟩
  let h_step_hyp_50902 : coreArithmeticDef_1438 z := ⟨_, (core_arithmetic_mem_of_has_sum_lem hN hΨ τ).1⟩
  have hsum : (∑ k, fs k * ⟨_, hh k⟩ : coreArithmeticDef_1438 z) = ⟨_, hd⟩ * h_step_hyp_50902 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    exact h_sum_hyp_272)
  have h1 : ∑ k, coreArithmeticDef_2464 z (fs k) * coreArithmeticDef_2464 z ⟨_, hh k⟩ =
      coreArithmeticDef_2464 z ⟨_, hd⟩ * coreArithmeticDef_2464 z h_step_hyp_50902 := by
    rw [← map_mul, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_mul _ _ _).symm
  set A := z ^ E • Matrix.of fun i k => M i k τ with hA
  set x := (Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ with hx
  have h_det_ne_zero_hyp_20 : A.det ≠ 0 := by
    rw [hA, det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_step_hyp_21172)) hτ
  have hadj : A.adjugate *ᵥ (z ^ E • fun i => V i τ) = A.det • x := by
    rw [hx, ← core_arithmetic_eq_of_matrix_lem_194 (pow_ne_zero E h_step_hyp_21172), ← hA, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ h_det_ne_zero_hyp_20, one_smul]
  have h2 : ∑ k, z ^ E' * f k τ * (A.det * x k) = A.det * (z ^ E' * Ψ τ) := by
    have e : ∀ k, z ^ E' * f k τ * (A.det * x k) =
        coreArithmeticDef_2464 z (fs k) * coreArithmeticDef_2464 z ⟨_, hh k⟩ := fun k => by
      rw [h_step_hyp_33808 k, hadj, Pi.smul_apply, smul_eq_mul]
      exact congrArg (· * _) (core_arithmetic_mem_of_has_sum_lem hN (hf k) τ).2.symm
    rw [Finset.sum_congr rfl fun k _ => e k, h1, h_step_hyp_42908, (core_arithmetic_mem_of_has_sum_lem hN hΨ τ).2]
  have hc : A.det * z ^ E' ≠ 0 := mul_ne_zero h_det_ne_zero_hyp_20 (pow_ne_zero _ h_step_hyp_21172)
  refine mul_left_cancel₀ hc ?_
  calc A.det * z ^ E' * ∑ k, f k τ * x k = ∑ k, z ^ E' * f k τ * (A.det * x k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = A.det * z ^ E' * Ψ τ := by rw [h2]; ring

end Inverse

section Derivative

open scoped Manifold

variable {P : Polynomial ℂ}

theorem core_arithmetic_prop_lem_3478 (hP : MDiff fun τ : ℍ => P.eval (discrMatrixDef τ)) :
    MDiff (derivPolyDef P) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hP ⊢
  refine ((hP.deriv isOpen_upperHalfPlaneSet).const_mul (2 * π * Complex.I)⁻¹).congr fun z hz => ?_
  simp only [Function.comp_apply, derivPolyDef, ofComplex_apply_of_im_pos hz]
  rfl

theorem core_arithmetic_eq_lem_14734 (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (hP : MDiff fun τ : ℍ => P.eval (discrMatrixDef τ)) (τ : ℍ) :
    derivPolyDef P (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * derivPolyDef P τ := by
  set f : ℂ → ℂ := fun z => P.eval (discrMatrixDef (ofComplex z)) with hf
  have hS : ∀ σ : ℍ, ((ModularGroup.S • σ : ℍ) : ℂ) = (-(σ : ℂ))⁻¹ := fun σ => by
    rw [modular_S_smul]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : f =ᶠ[𝓝 (τ : ℂ)] fun z => f (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have := hS ⟨z, hz⟩
    simp only [hf, ← show _ = (-z)⁻¹ from this, ofComplex_apply, ofComplex_apply_of_im_pos hz]
    rw [(h_mem_hyp_3164.2 _ _).2 ⟨ModularGroup.S, rfl⟩]
  have h1 : HasDerivAt f (deriv f (-(τ : ℂ))⁻¹) (-(τ : ℂ))⁻¹ := by
    rw [← hS]
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hP _)).hasDerivAt
  have h2 := h1.comp (τ : ℂ) ((hasDerivAt_neg (τ : ℂ)).inv (neg_ne_zero.mpr τ.ne_zero))
  have h3 : deriv f τ = _ := matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq.trans h2.deriv
  simp only [derivPolyDef, hS]
  rw [← hf, h3]
  field_simp [τ.ne_zero]

theorem core_arithmetic_eq_lem_14438 (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (τ : ℍ) :
    derivPolyDef P (ModularGroup.T • τ) = derivPolyDef P τ := by
  set f : ℂ → ℂ := fun z => P.eval (discrMatrixDef (ofComplex z)) with hf
  have hT : ∀ σ : ℍ, ((ModularGroup.T • σ : ℍ) : ℂ) = σ + 1 := fun σ => by
    rw [modular_T_smul, coe_vadd, add_comm, Complex.ofReal_one]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : f =ᶠ[𝓝 (τ : ℂ)] fun z => f (z + 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have := hT ⟨z, hz⟩
    simp only [hf, ← show _ = z + 1 from this, ofComplex_apply, ofComplex_apply_of_im_pos hz]
    rw [(h_mem_hyp_3164.2 _ _).2 ⟨ModularGroup.T, rfl⟩]
  simp only [derivPolyDef, hT]
  rw [← hf, matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq, deriv_comp_add_const]

theorem has_sum_eq_lem_44 {d : ℕ} {b : ℕ → ℂ}
    (hb : PolynomialRingsNs2194 1 d (fun τ => P.eval (discrMatrixDef τ)) b) (τ : ℍ) :
    HasSum (fun k : ℕ => ((k : ℂ) - d) * b k * qParam (1 : ℕ) τ ^ k)
      (qParam (1 : ℕ) τ ^ d * derivPolyDef P τ) := by
  set f : ℂ → ℂ := fun z => P.eval (discrMatrixDef (ofComplex z)) with hf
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
    (norm_eq_lem_340 one_pos (fun σ => (hb.2 σ).summable) τ')
    (fun k w _ => ((hq k w).const_mul (b k)).differentiableAt.differentiableWithinAt) hU
    (fun k w hw => by
      simp only [norm_mul, norm_pow, norm_qParam, hτ']
      have hw' : τ.im / 2 < w.im := hw
      gcongr _ * Real.exp ?_ ^ k
      simp only [Nat.cast_one, div_one]
      nlinarith [Real.pi_pos]) hτ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun w => ∑' k, b k * qParam (1 : ℕ) w ^ k) =ᶠ[𝓝 (τ : ℂ)]
      fun w => qParam (1 : ℕ) w ^ d * f w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simpa only [hf, ofComplex_apply_of_im_pos hz] using (hb.2 ⟨z, hz⟩).tsum_eq
  have h2 : HasDerivAt f (deriv f τ) τ := (UpperHalfPlane.mdifferentiableAt_iff.mp (hb.1 τ)).hasDerivAt
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq, ((hq d τ).fun_mul h2).deriv] at h1
  simp only [((hq _ (τ : ℂ)).const_mul _).deriv] at h1
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  convert (h1.mul_left (2 * π * Complex.I)⁻¹).sub ((hb.2 τ).mul_left (d : ℂ)) using 1
  · funext k
    field_simp
  · simp only [derivPolyDef, ← hf, show f τ = P.eval (discrMatrixDef τ) by simp [hf]]
    field_simp
    ring

end Derivative


end Corollaries
