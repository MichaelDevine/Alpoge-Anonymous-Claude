module
public import Proofs.Metric.PrimeDistNnrealEq5

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field.AuxNs6869

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 800000 in
theorem le_of_nnreal_finset_lem_2 (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (aux_sym_2277 HI δ a₀ : ℝ≥0) (h_step_46242 : 0 < aux_sym_2277) (h_step_29385 : 0 < HI) (h_step_35839 : (HI : ℝ) ≤ V.card * aux_sym_2277 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha₀ : 0 < a₀) (h_step_49926 : a₀ ≤ aux_sym_2277)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' aux_sym_8763 : M.F} (hT : aux_sym_6440.aux_sym_9799 T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, aux_sym_8763 ⊞₂ Fs v = T) (aux_sym_1718 aux_sym_1612 mX' mY' N U e : ℝ)
    (hΦ : ∀ v ∈ V, aux_sym_2804 (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, aux_sym_2804 (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ aux_sym_6129 (Φ v) (u v))
    {ξ η : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) (hη : η.AuxNs1207) (h_step_15142 : aux_sym_2804 ξ ^ 2 ≤ N + o₁) (h_step_24164 : aux_sym_2804 η ^ 2 ≤ U + o₁)
    (h_step_32602 : HI * aux_sym_1612 - o ≤ AuxNs4528.aux_sym_281 OnePoint.infty (HI • aux_sym_8763) ξ - ξ.aux_sym_92)
    (h_step_14870 : HI * mY' - o ≤ AuxNs4528.aux_sym_281 OnePoint.infty (HI • aux_sym_8763) η - η.aux_sym_92)
    (h_step_55036 : ∀ v ∈ V, aux_sym_2277 * aux_sym_1718 - o ≤ AuxNs4528.aux_sym_281 v (aux_sym_2277 • Fs v) ξ)
    (h_step_56184 : ∀ v ∈ V, aux_sym_2277 * mX' - o ≤ AuxNs4528.aux_sym_281 v (aux_sym_2277 • Fs v) η)
    (h_step_48055 : ∀ v ∈ V, (δ * a₀ : ℝ≥0) * N - o ≤ AuxNs4528.aux_sym_281 v ((δ * a₀) • Φ v) ξ)
    (h_step_10903 : ∀ v ∈ V, a₀ * U - o ≤ AuxNs4528.aux_sym_281 v (a₀ • u v) η)
    (h_step_42460 : -HI * (aux_sym_1718 + aux_sym_1612) - o ≤ HI * aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ T'))
    (h_step_43579 : -HI * (mX' + mY') - o ≤ HI * aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ T')) :
    e ≤ aux_sym_6129 ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * a₀) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < aux_sym_2277 := by exact_mod_cast h_step_46242
  have hH : (0 : ℝ) < HI := by exact_mod_cast h_step_29385
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have aux_sym_1538 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have h_step_37854 : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  obtain ⟨χ, h_step_8569⟩ : ∃ χ : aux_sym_3096 p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.AuxNs1207 := h_step_8569 ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = AuxNs4528.aux_sym_281 v z ξ + δ * AuxNs4528.aux_sym_281 v z η - AuxNs4528.aux_sym_281 v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨aux_sym_5578, h_step_45611⟩ : ∃ aux_sym_5578 : OnePoint K → M.F, ∀ v,
      g v (aux_sym_2277 • Fs v) ≤ g v (aux_sym_5578 v) ∧ g v ((δ * a₀) • Φ v) ≤ g v (aux_sym_5578 v) :=
    ⟨fun v => if g v (aux_sym_2277 • Fs v) ≤ g v ((δ * a₀) • Φ v) then (δ * a₀) • Φ v else aux_sym_2277 • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have aux_sym_8036 : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, aux_sym_2099⟩ := V.exists_min_image (fun v => g v (aux_sym_5578 v)) aux_sym_8036
  have hqc : (V.card : ℝ) * g w (aux_sym_5578 w) ≤ ∑ v ∈ V, g v (aux_sym_5578 v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (aux_sym_5578 v)) (g w (aux_sym_5578 w)) aux_sym_2099
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (aux_sym_5578 v) = ∑ v ∈ V, AuxNs4528.aux_sym_281 v (aux_sym_5578 v) ξ + δ * ∑ v ∈ V, AuxNs4528.aux_sym_281 v (aux_sym_5578 v) η -
      ∑ v ∈ V, AuxNs4528.aux_sym_281 v (aux_sym_5578 v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := AuxNs4528.aux_le_lem_7187 (insert OnePoint.infty V) (Function.update aux_sym_5578 OnePoint.infty (HI • aux_sym_8763)) hξ (hη.smul δ)
  rw [← h_step_8569, AuxNs4528.eq_of_nnreal_lem_238] at hb
  simp only [eq_of_finset_lem_170 hV] at hb
  unfold AuxNs4528.AuxNs6552 at hb
  have h1 := aux_le_lem_9159 p OnePoint.infty w (HI • aux_sym_8763) hχ
  rw [eq_of_nnreal_lem_359] at h1
  have h_step_43802 := mul_le_mul_of_nonneg_left h_step_14870 hd.le
  have hG : ∑ v ∈ V, g v (aux_sym_5578 v) ≤ HI * aux_sym_6129 (χ.aux_sym_347 w) aux_sym_8763 - HI * aux_sym_1612 - δ * (HI * mY') + o + δ * o := by
    rw [hsum]
    linarith
  have hA := aux_sym_10020.aux_lem_27896 (χ.aux_sym_347 w) aux_sym_8763 (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.aux_le_lem_6218 (χ.aux_sym_347 w)
  have hD := AuxNs4528.aux_le_lem_412 χ (AuxNs4528.aux_sym_2745 _ T') w
  rw [AuxNs4528.aux_eq_lem_12057] at hD
  have hE := aux_sym_10020.aux_lem_27896 (AuxNs4528.aux_sym_2745 _ T') ξ (δ • η)
  rw [← h_step_8569, eq_of_nnreal_lem_359, aux_sym_876 (AuxNs4528.aux_sym_2745 _ T') ξ, aux_sym_876 (AuxNs4528.aux_sym_2745 _ T') η, aux_sym_876 (AuxNs4528.aux_sym_2745 _ T') χ] at hE
  have hB := AuxNs4528.aux_le_lem_9326 χ w (aux_sym_2277 • Fs w)
  rw [aux_sym_1725, aux_sym_876 (Fs w)] at hB
  have h_step_41195 := (h_step_45611 w).1
  rw [hg] at h_step_41195
  have aux_sym_4350 := mul_le_mul_of_nonneg_left (h_step_56184 w hw) hd.le
  have h_step_32377 : aux_sym_2277 * aux_sym_1718 - o + δ * (aux_sym_2277 * mX' - o) - g w (aux_sym_5578 w) ≤ aux_sym_2277 * aux_sym_6129 (χ.aux_sym_347 w) (Fs w) := by
    linarith [h_step_55036 w hw]
  have h_step_4910 : aux_sym_6129 (χ.aux_sym_347 w) aux_sym_8763 ≤ -aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ T') - δ * aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ T') - aux_sym_6129 (χ.aux_sym_347 w) (Fs w) := by
    linarith
  have aux_sym_1323 := mul_le_mul_of_nonneg_left hG hL.le
  have aux_sym_1492 := mul_le_mul_of_nonneg_left h_step_4910 (mul_pos hL hH).le
  have aux_sym_4257 := mul_le_mul_of_nonneg_left h_step_42460 hL.le
  have aux_sym_9620 := mul_le_mul_of_nonneg_left h_step_43579 (mul_pos hL hd).le
  have aux_sym_4065 := mul_le_mul_of_nonneg_left h_step_32377 hH.le
  have h_step_2030 : (aux_sym_2277 : ℝ) * ∑ v ∈ V, g v (aux_sym_5578 v) ≤
      2 * (1 + δ) * o * aux_sym_2277 + HI * ((1 + δ) * o + g w (aux_sym_5578 w)) := by
    linarith
  have h_step_19795 : g w (aux_sym_5578 w) ≤ 10 * o :=
    aux_le_lem_8626 hL (by exact_mod_cast hq) h_step_35839 hd.le aux_sym_1538 ho hqc h_step_2030
  have hgt := (h_step_45611 w).2
  rw [hg] at hgt
  have ha := h_step_48055 w hw
  push_cast at ha
  have hlip := AuxNs4528.dist_le_lem_345 η w (a₀ • u w) ((δ * a₀) • Φ w)
  have aux_sym_5488 : dist (a₀ • u w) ((δ * a₀) • Φ w) ^ 2 ≤ (a₀ : ℝ) ^ 2 * U + ((δ : ℝ) * a₀) ^ 2 * N -
      2 * a₀ * (δ * a₀) * e := by
    rw [dist_lem, aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_3973, mul_pow, mul_pow, hu w hw, hΦ w hw, aux_sym_876 (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ a₀ * (δ * a₀) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have h_step_1886 := sq_nonneg (dist (a₀ • u w) ((δ * a₀) • Φ w) - a₀ * aux_sym_2804 η)
  have r1 := mul_le_mul_of_nonneg_left hlip h_step_37854.le
  have r2 := mul_le_mul_of_nonneg_left (h_step_10903 w hw) h_step_37854.le
  have aux_sym_1252 := mul_le_mul_of_nonneg_left h_step_24164 (sq_nonneg (a₀ : ℝ))
  have h_step_48989 : a₀ * (δ * a₀) * e - (δ * a₀) ^ 2 * N / 2 - a₀ * o - a₀ ^ 2 * o₁ / 2 ≤
      (a₀ : ℝ) * AuxNs4528.aux_sym_281 w ((δ * a₀) • Φ w) η := by
    linarith
  have hcf := AuxNs4528.aux_le_lem_9326 χ w ((δ * a₀) • Φ w)
  rw [aux_sym_1725] at hcf
  have hcs := (le_abs_self _).trans (aux_le_lem_2748 (Φ w) (χ.aux_sym_347 w))
  rw [AuxNs4528.aux_eq_lem_8989] at hcs
  have hQ : aux_sym_2804 χ ^ 2 = aux_sym_2804 ξ ^ 2 + (δ : ℝ) ^ 2 * aux_sym_2804 η ^ 2 + 2 * δ * aux_sym_6129 ξ η := by
    rw [h_step_8569, aux_sym_10020.aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]
    ring
  have aux_sym_9449 : (0 : ℝ) ≤ δ * a₀ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs aux_sym_9449
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (aux_sym_2804 (Φ w)) (aux_sym_2804 χ)) aux_sym_9449
  have h_step_37603 : AuxNs4528.aux_sym_281 w ((δ * a₀) • Φ w) χ ≤
      δ * a₀ * (N + (aux_sym_2804 ξ ^ 2 + δ ^ 2 * aux_sym_2804 η ^ 2 + 2 * δ * aux_sym_6129 ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact aux_le_lem_4948 h_step_37854 hd aux_sym_1538 ho ho₁ ha h_step_48989 h_step_37603 (by linarith) h_step_15142 h_step_24164

end aux_sym_10207.AuxNs316
