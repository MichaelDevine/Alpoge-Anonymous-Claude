import Proofs.Measure.MeasureMvpolyLinIndep
import Proofs.Calculus.DerivDistNormLe
import Proofs.Topology.TendstoEventuallyNhdsLe10
import Proofs.Norm.NormEq2

namespace aux_sym_5167.aux_sym_7962.aux_sym_116

open Filter Topology
open DerivDistNs TendstoEventuallyNs NormNs

private theorem aux_eq_lem_13229 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem le_of_norm_lem_9 {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l Q : ℝ}
    (hE : ∀ l' > (0 : ℝ), ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l' →
      |v (l' • x + z) - l' ^ (n + 1) * v x - l' ^ n * D z| ≤ δ * l' ^ n * ‖z‖)
    (hδ : 0 < δ) (hl : 0 < l) (he : ‖e‖ ≤ 1) (hQ : ‖k‖ + ‖q‖ ≤ Q) (h_step_32379 : 1 + c + Q ≤ r * l)
    (h_step_25185 : y = l • x + e) {m : ℕ} (hm : 1 ≤ m) :
    v (k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q) ≤
      (m : ℝ) ^ n * m * (l * l ^ n * v x) + (m : ℝ) ^ n * l ^ n * ((m : ℝ) *
        (D e + c * D (Pi.single 0 1)) + (D k - D q)) +
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_17208 : 0 ≤ Q := (by positivity : (0 : ℝ) ≤ ‖k‖ + ‖q‖).trans hQ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 (c : ℝ) : Fin 3 → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + c := by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hc0]; linarith
  have hz : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ (m : ℝ) * (1 + c + Q) := by
    calc _ ≤ ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ))‖ + ‖k - q‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (1 + c) + Q * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        linarith [norm_sub_le k q]
      _ ≤ (m : ℝ) * (1 + c) + Q * m := by gcongr
      _ = (m : ℝ) * (1 + c + Q) := by ring
  have hzr : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ r * (m * l) := by
    refine hz.trans ?_
    calc (m : ℝ) * (1 + c + Q) ≤ m * (r * l) := mul_le_mul_of_nonneg_left h_step_32379 hm0.le
      _ = r * (m * l) := by ring
  have h2 := (abs_le.1 (hE (m * l) (mul_pos hm0 hl) _ hzr)).2
  rw [show ((m : ℝ) * l) • x + ((m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)) =
      k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q by subst h_step_25185; simp only [mul_smul, smul_add]; abel] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, aux_eq_lem_13229 D 0 (c : ℝ)] at h2
  rw [mul_pow, mul_pow, pow_succ, pow_succ] at h2
  have h3 : δ * ((m : ℝ) ^ n * l ^ n) * ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private theorem lt_of_norm_lem_3 {n : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l : ℝ}
    (h_step_4305 : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    (hδ1 : δ ≤ 1) (aux_sym_2961 : 1 ≤ l) (h_step_32379 : 2 ≤ r * l) (he : ‖e‖ ≤ 1) (h_step_25185 : y = l • x + e)
    (h_step_54298 : 2 * ‖D‖ + 2 < l * v x) :
    0 < v (y - Pi.single 0 l⁻¹) := by
  have h_step_17229 : 0 < l := by linarith
  have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 l⁻¹ : Fin 3 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h_step_17229)]
        have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_2961
        linarith
      _ = 2 := by norm_num
  have h1 := (abs_le.1 (h_step_4305 _ (hz.trans h_step_32379))).1
  rw [show l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ by rw [h_step_25185]; abel, pow_succ] at h1
  have h2 : |D (e - Pi.single 0 l⁻¹)| ≤ ‖D‖ * ‖e - Pi.single 0 l⁻¹‖ := by
    have h := D.le_opNorm (e - Pi.single 0 l⁻¹)
    rwa [Real.norm_eq_abs] at h
  have h3 : 0 ≤ ‖e - Pi.single 0 l⁻¹‖ := norm_nonneg _
  have hL : 0 < l ^ n := pow_pos h_step_17229 n
  have hG : 0 ≤ ‖D‖ := norm_nonneg D
  have p1 : 0 ≤ l ^ n * (D (e - Pi.single 0 l⁻¹) + ‖D‖ * ‖e - Pi.single 0 l⁻¹‖) :=
    mul_nonneg hL.le (by linarith [neg_abs_le (D (e - Pi.single 0 l⁻¹))])
  have p2 : δ * ‖e - Pi.single 0 l⁻¹‖ ≤ 1 * 2 := by
    rcases le_or_gt 0 δ with hδ | hδ
    · exact mul_le_mul hδ1 hz h3 zero_le_one
    · have := mul_nonpos_iff.2 (Or.inr ⟨hδ.le, h3⟩); linarith
  have aux_sym_838 : 0 ≤ l ^ n * (2 - δ * ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg hL.le (by linarith)
  have aux_sym_2364 : 0 ≤ l ^ n * ‖D‖ * (2 - ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg (by positivity) (by linarith)
  have aux_sym_7726 : 0 < l ^ n * (l * v x - 2 * ‖D‖ - 2) := mul_pos hL (by linarith)
  linarith

private theorem aux_le_lem_5639 {n c m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {F R V l L aux_sym_1348 aux_sym_6713 aux_sym_9604 aux_sym_8996 h A aux_sym_3389 δ G Q C1 aux_sym_2246 : ℝ}
    (hδ1 : δ ≤ 1) (aux_sym_9303 : 1 ≤ L) (h_step_41509 : 0 ≤ G) (h_step_17208 : 0 ≤ Q) (h_step_13491 : 0 ≤ C1) (h_step_32845 : 0 ≤ aux_sym_2246)
    (aux_sym_10764 : F * R ≤ (m : ℝ) ^ n * m * (l * L * V) + (m : ℝ) ^ n * L * ((m : ℝ) * (aux_sym_1348 + c * aux_sym_6713) + (aux_sym_9604 - aux_sym_8996)) +
      δ * ((m : ℝ) ^ n * L) * ((m : ℝ) * (1 + c + Q)) + δ)
    (aux_sym_8976 : (m : ℝ) ^ (n + 1) * h - A * m ^ n * aux_sym_3389 ≤ F * R)
    (hlo : L * (c * aux_sym_6713 - C1 * δ) ≤ h - l * L * V - L * aux_sym_1348)
    (aux_sym_989 : |aux_sym_3389 - L * aux_sym_6713| ≤ L * (aux_sym_2246 * δ)) (hg0 : |aux_sym_6713| ≤ G) (h_step_36560 : aux_sym_9604 - aux_sym_8996 ≤ G * Q) :
    |F * R - (m : ℝ) ^ (n + 1) * h| ≤ L * ((n : ℝ) ^ n * |A| * (G + aux_sym_2246) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) := by
  have h_step_16459 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hP0 : 0 ≤ (m : ℝ) ^ n := by positivity
  have hP : (m : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hmn' n
  have h_step_1237 : (m : ℝ) ^ n * m ≤ (n : ℝ) ^ n * n := mul_le_mul hP hmn' (by linarith) (by positivity)
  rw [pow_succ] at aux_sym_8976
  rw [pow_succ (m : ℝ), pow_succ (n : ℝ), abs_le]
  constructor
  · have v2 : |aux_sym_3389| ≤ L * (G + aux_sym_2246) := by
      have h1 : |L * aux_sym_6713| ≤ L * G := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
        exact mul_le_mul_of_nonneg_left hg0 (by linarith)
      have h2 : L * (aux_sym_2246 * δ) ≤ L * aux_sym_2246 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h_step_32845 hδ1) (by linarith)
      have h3 := abs_sub_abs_le_abs_sub aux_sym_3389 (L * aux_sym_6713)
      linarith
    have v1 : |A * (m : ℝ) ^ n * aux_sym_3389| = |A| * (m : ℝ) ^ n * |aux_sym_3389| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    have v3 : |A| * (m : ℝ) ^ n * |aux_sym_3389| ≤ |A| * (n : ℝ) ^ n * (L * (G + aux_sym_2246)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg A)) v2 (abs_nonneg _) (by positivity)
    have aux_sym_5719 := le_abs_self (A * (m : ℝ) ^ n * aux_sym_3389)
    have aux_sym_3314 : 0 ≤ L * ((n : ℝ) ^ n * G * Q) := by positivity
    have v6 : 0 ≤ L * ((n : ℝ) ^ n * n * C1) := by positivity
    have h_step_35123 : 0 ≤ L * ((n : ℝ) ^ n * n * (1 + c + Q)) := by positivity
    linarith
  · have u1 : 0 ≤ (m : ℝ) ^ n * m * (h - l * L * V - L * aux_sym_1348 - L * (c * aux_sym_6713 - C1 * δ)) :=
      mul_nonneg (by positivity) (by linarith)
    have aux_sym_8753 : 0 ≤ (m : ℝ) ^ n * L * (G * Q - (aux_sym_9604 - aux_sym_8996)) := mul_nonneg (by positivity) (by linarith)
    have aux_sym_10939 : 0 ≤ ((n : ℝ) ^ n - (m : ℝ) ^ n) * L * G * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_step_41509) h_step_17208
    have u4 : 0 ≤ (m : ℝ) ^ n * m * L * C1 * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have h_step_45198 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * C1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_step_13491
    have h_step_16111 : 0 ≤ (1 - δ) * ((m : ℝ) ^ n * m) * L * (1 + c + Q) := mul_nonneg (by positivity) (by positivity)
    have h_step_49931 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * (1 + c + Q) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h_step_54870 : 0 ≤ L * ((n : ℝ) ^ n * |A| * (G + aux_sym_2246)) := by positivity
    linarith

private theorem aux_le_lem_4377 {n : ℕ} {aux_sym_6047 F aux_sym_1951 S aux_sym_3340 Pm L K' A' aux_sym_1352 aux_sym_9604 aux_sym_8996 δ h aux_sym_6736 l V aux_sym_1348 aux_sym_6713 c C1 aux_sym_2246 Q : ℝ}
    (hF : F = (n + 1) * aux_sym_6047) (hFn : 0 < aux_sym_6047) (aux_sym_10051 : 0 ≤ aux_sym_1951) (aux_sym_9303 : 1 ≤ L) (hδ : 0 < δ) (h_step_1237 : 0 ≤ Pm)
    (hMp : 0 ≤ aux_sym_3340) (hA' : A' = L * K' / F)
    (h_step_44120 : aux_sym_1951 * ((aux_sym_1352 / (n + 1) - δ) / 2) - 2 ^ n * A' * S ≤ aux_sym_6736 - Pm * aux_sym_3340 * h / F)
    (hR1 : F * aux_sym_6736 ≤ Pm * aux_sym_3340 * (l * L * V) + Pm * L * (aux_sym_3340 * (aux_sym_1348 + c * aux_sym_6713) + (aux_sym_9604 - aux_sym_8996)) +
      δ * (Pm * L) * (aux_sym_3340 * (1 + c + Q)) + δ)
    (hlo : L * (c * aux_sym_6713 - C1 * δ) ≤ h - l * L * V - L * aux_sym_1348)
    (aux_sym_8713 : L * aux_sym_9604 - L * (3 * Q * aux_sym_2246 * δ) ≤ aux_sym_1352) :
    aux_sym_6047 / 2 * aux_sym_1951 * aux_sym_9604 - 2 ^ n * K' * S ≤ Pm * (aux_sym_9604 - aux_sym_8996) + δ * (Pm * aux_sym_3340 * C1 + Pm * (aux_sym_3340 * (1 + c + Q)) + 1 +
      aux_sym_6047 * aux_sym_1951 * (3 * Q * aux_sym_2246) / 2 + F * aux_sym_1951 / 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have m1 := mul_le_mul_of_nonneg_left h_step_44120 hF0.le
  have e1 : F * (aux_sym_1951 * ((aux_sym_1352 / (n + 1) - δ) / 2) - 2 ^ n * A' * S) =
      aux_sym_6047 * aux_sym_1951 * aux_sym_1352 / 2 - F * aux_sym_1951 * δ / 2 - 2 ^ n * (L * K') * S := by
    rw [hA', hF]; field_simp
  have e2 : F * (aux_sym_6736 - Pm * aux_sym_3340 * h / F) = F * aux_sym_6736 - Pm * aux_sym_3340 * h := by field_simp
  have aux_sym_3055 : 0 ≤ Pm * aux_sym_3340 * (h - l * L * V - L * aux_sym_1348 - L * (c * aux_sym_6713 - C1 * δ)) :=
    mul_nonneg (mul_nonneg h_step_1237 hMp) (by linarith)
  have aux_sym_2416 : 0 ≤ aux_sym_6047 * aux_sym_1951 / 2 * (aux_sym_1352 - (L * aux_sym_9604 - L * (3 * Q * aux_sym_2246 * δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have aux_sym_9490 : 0 ≤ δ * (L - 1) * (1 + F * aux_sym_1951 / 2) := mul_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
  have key : L * (aux_sym_6047 / 2 * aux_sym_1951 * aux_sym_9604 - 2 ^ n * K' * S) ≤ L * (Pm * (aux_sym_9604 - aux_sym_8996) + δ * (Pm * aux_sym_3340 * C1 +
      Pm * (aux_sym_3340 * (1 + c + Q)) + 1 + aux_sym_6047 * aux_sym_1951 * (3 * Q * aux_sym_2246) / 2 + F * aux_sym_1951 / 2)) := by
    linarith only [m1, e1, e2, hR1, aux_sym_3055, aux_sym_2416, aux_sym_9490]
  exact le_of_mul_le_mul_left key (by linarith)

private theorem norm_sum_le_lem_15 {k b g : Fin 3 → ℝ} {L ε : ℝ} (hb : ∀ i, |b i - L * g i| ≤ ε) :
    L * ∑ i, k i * g i - 3 * ‖k‖ * ε ≤ k ⬝ᵥ b := by
  have h_step_12338 : ∀ i, L * (k i * g i) - ‖k‖ * ε ≤ k i * b i := by
    intro i
    have h2 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
    have h3 : |k i * (b i - L * g i)| ≤ ‖k‖ * ε := by
      rw [abs_mul]; exact mul_le_mul h2 (hb i) (abs_nonneg _) (norm_nonneg _)
    have h4 := neg_abs_le (k i * (b i - L * g i))
    have h5 : k i * (b i - L * g i) = k i * b i - L * (k i * g i) := by ring
    linarith
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [h_step_12338 0, h_step_12338 1, h_step_12338 2]
private theorem sum_eq_lem_664 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (k : Fin 3 → ℝ) :
    D k = ∑ i, k i * D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single k]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => aux_eq_lem_13229 D i (k i)

private theorem deriv_finset_le_of_norm_lem (hdiff : tendstoNhdsFilterDef_7) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η)
    {G Q C1 aux_sym_2246 K' : ℝ} (hG : G = ‖fderiv ℝ v x‖) (hQ : Q = ‖k‖ + ‖q‖) (aux_sym_9197 : C1 = (1 + c) * (G + 4))
    (aux_sym_2752 : aux_sym_2246 = 2 + c + C1) (hK' : K' = (n : ℝ) ^ n * |A| * (G + aux_sym_2246) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k - 2 ^ n * K' * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤
      ((M : ℝ) + 1) ^ n * (fderiv ℝ v x k - fderiv ℝ v x q) + δ * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * aux_sym_2246) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by
  set D := fderiv ℝ v x with hD
  have h_step_41509 : 0 ≤ G := hG ▸ norm_nonneg _
  have h_step_17208 : 0 ≤ Q := by rw [hQ]; positivity
  have h_step_13491 : 0 ≤ C1 := by rw [aux_sym_9197]; positivity
  have h_step_32845 : 0 ≤ aux_sym_2246 := by rw [aux_sym_2752]; positivity
  obtain ⟨r, hr, hE⟩ := deriv_norm_le_lem_10 hd hom hδ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min r 1 / 2 := ⟨_, rfl⟩
  have h_step_31128 : 0 < τ := by rw [hτ]; exact half_pos (lt_min hr one_pos)
  obtain ⟨l, hl⟩ : ∃ l : ℝ,
      l = max (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)) + 1 := ⟨_, rfl⟩
  have h_step_21920 := le_max_left (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have h_step_10577 := le_max_right (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have h_step_4718 := le_max_left (1 : ℝ) (1 / (τ * δ))
  have h_step_53581 := le_max_right (1 : ℝ) (1 / (τ * δ))
  have h_step_1325 := le_max_left (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have h_step_1135 := le_max_right (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have aux_sym_2961 : 1 ≤ l := by rw [hl]; linarith only [h_step_21920, h_step_4718]
  have h_step_17229 : 0 < l := by linarith
  have h_step_21483 : 1 ≤ min r 1 / 2 * l * δ := by
    rw [← hτ]
    have h1 : 1 / (τ * δ) < l := by rw [hl]; linarith only [h_step_21920, h_step_53581]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith only [h1]
  have h_step_32379 : 2 * (1 + c + Q) ≤ r * l := by
    have h1 : 2 * (1 + c + Q) / r < l := by rw [hl]; linarith only [h_step_10577, h_step_1325]
    rw [div_lt_iff₀ hr] at h1
    linarith only [h1]
  have h_step_54298 : 2 * ‖D‖ + 2 < l * v x := by
    have h1 : (2 * G + 2) / v x < l := by rw [hl]; linarith only [h_step_10577, h_step_1135]
    rw [div_lt_iff₀ hx] at h1
    rw [← hG]
    linarith only [h1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℤ, w = fun i => ⌈l * x i⌉ := ⟨_, rfl⟩
  have hy : ‖(fun i => (w i : ℝ)) - l • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [hw, Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (l * x i), Int.ceil_lt_add_one (l * x i)]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = (fun i => (w i : ℝ)) - l • x := ⟨_, rfl⟩
  have h_step_25185 : (fun i => (w i : ℝ)) = l • x + e := by rw [he]; abel
  rw [← he] at hy
  have h_step_38488 : 2 ≤ r * l := by linarith only [h_step_32379, h_step_17208, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos := lt_of_norm_lem_3 (hE l h_step_17229) hδ1 aux_sym_2961 h_step_38488 hy h_step_25185 h_step_54298
  obtain ⟨h, h', b', b, hb1, hb2, h_step_52102, h_step_34045, h5⟩ := H w l⁻¹ (inv_pos.2 h_step_17229) hpos
  obtain ⟨hlo, -, aux_sym_6026⟩ := norm_le_lem_226 (n := n) hδ hδ1 hr aux_sym_2961 h_step_21483 (by linarith only [h_step_32379, h_step_17208])
    (hE l h_step_17229) (by rw [← he]; exact hy) hb1 hb2 h_step_52102 h_step_34045
  rw [← he, pow_succ', ← hG, ← aux_sym_9197] at hlo
  rw [← hG, ← aux_sym_9197, ← aux_sym_2752] at aux_sym_6026
  obtain ⟨R, h_step_30107, hRb, h_step_44942⟩ := h5 (M + 1) δ hδ
  have h_step_12739 : ‖k‖ + ‖q‖ ≤ Q := hQ.ge
  have h_step_27937 : 1 + c + Q ≤ r * l := by linarith only [h_step_32379, h_step_17208, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have h_step_36560 : D k - D q ≤ G * Q := by
    have h1 : |D (k - q)| ≤ ‖D‖ * ‖k - q‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm (k - q)
    have h2 : ‖k - q‖ ≤ Q := (norm_sub_le k q).trans h_step_12739
    rw [map_sub, ← hG] at h1
    have := mul_le_mul_of_nonneg_left h2 h_step_41509
    linarith [le_abs_self (D k - D q)]
  have hg0 : |D (Pi.single 0 1)| ≤ G := by
    have h1 : |D (Pi.single 0 1)| ≤ ‖D‖ * ‖(Pi.single 0 1 : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one, ← hG] at h1
    exact h1
  have aux_sym_9303 : 1 ≤ l ^ n := one_le_pow₀ aux_sym_2961
  have hFn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hF : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have h_step_37780 : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = l ^ n * K' / (n + 1).factorial := ⟨_, rfl⟩
  have h_step_18679 : ∀ m ∈ Set.Icc 1 n, |R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial| ≤ A' := by
    rintro m ⟨hm1, hmn⟩
    have aux_sym_10764 := (h_step_44942 m (by omega)).trans (add_le_add (le_of_norm_lem_9 (D := D) hE hδ h_step_17229 hy h_step_12739 h_step_27937 h_step_25185 hm1) le_rfl)
    have hb := aux_le_lem_5639 hm1 hmn hδ1 aux_sym_9303 h_step_41509 h_step_17208 h_step_13491 h_step_32845 aux_sym_10764 (hRb m hm1) hlo (aux_sym_6026 0) hg0 h_step_36560
    rw [← hK'] at hb
    rw [hA', show R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial =
      ((n + 1).factorial * R m - (m : ℝ) ^ (n + 1) * h) / (n + 1).factorial by field_simp,
      abs_div, abs_of_pos h_step_37780]
    exact div_le_div_of_nonneg_right hb h_step_37780.le
  have h_step_44120 := (hdiff n R).2 h (k ⬝ᵥ b / (n + 1) - δ) A' M h_step_30107 h_step_18679
  have hR1 := (h_step_44942 (M + 1) le_rfl).trans
    (add_le_add (le_of_norm_lem_9 (D := D) hE hδ h_step_17229 hy h_step_12739 h_step_27937 h_step_25185 (Nat.le_add_left 1 M)) le_rfl)
  push_cast at hR1 h_step_44120
  rw [pow_succ] at h_step_44120
  have aux_sym_8713 : l ^ n * D k - l ^ n * (3 * Q * aux_sym_2246 * δ) ≤ k ⬝ᵥ b := by
    have h1 := norm_sum_le_lem_15 (k := k) (g := fun i => D (Pi.single i 1)) aux_sym_6026
    rw [← sum_eq_lem_664 D k] at h1
    have h2 : 3 * ‖k‖ * (l ^ n * (aux_sym_2246 * δ)) ≤ l ^ n * (3 * Q * aux_sym_2246 * δ) := by
      have : ‖k‖ ≤ Q := by linarith only [h_step_12739, norm_nonneg q]
      have h3 : 0 ≤ l ^ n * (aux_sym_2246 * δ) := by positivity
      have := mul_le_mul_of_nonneg_right this h3
      linarith
    linarith
  exact aux_le_lem_4377 hF hFn (Nat.cast_nonneg _) aux_sym_9303 hδ (by positivity) (by positivity) hA' h_step_44120 hR1 hlo aux_sym_8713

private theorem deriv_finset_le_lem (hdiff : tendstoNhdsFilterDef_7) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) :
    ∃ K : ℝ, ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * fderiv ℝ v x (k - q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ‖fderiv ℝ v x‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖k‖ + ‖q‖ := ⟨_, rfl⟩
  obtain ⟨C1, aux_sym_9197⟩ : ∃ C1 : ℝ, C1 = (1 + c) * (G + 4) := ⟨_, rfl⟩
  obtain ⟨aux_sym_2246, aux_sym_2752⟩ : ∃ aux_sym_2246 : ℝ, aux_sym_2246 = 2 + c + C1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (n : ℝ) ^ n * |A| * (G + aux_sym_2246) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ n * K', fun M hM => ?_⟩
  have aux_sym_5024 := fun (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) =>
    deriv_finset_le_of_norm_lem hdiff hx hd hom H hG hQ aux_sym_9197 aux_sym_2752 hK' hM hδ hδ1
  have h_step_40556 : 0 ≤ (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * aux_sym_2246) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by rw [aux_sym_2752, aux_sym_9197, hQ, hG]; positivity
  generalize (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * aux_sym_2246) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) = aux_sym_1204 at aux_sym_5024 h_step_40556
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have hδ : 0 < min 1 (θ / (aux_sym_1204 + 1)) := lt_min one_pos (by positivity)
  have h_step_2030 := aux_sym_5024 _ hδ (min_le_left _ _)
  have h_step_41736 : min 1 (θ / (aux_sym_1204 + 1)) * aux_sym_1204 ≤ θ := by
    calc min 1 (θ / (aux_sym_1204 + 1)) * aux_sym_1204 ≤ θ / (aux_sym_1204 + 1) * (aux_sym_1204 + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) h_step_40556 (by positivity)
      _ = θ := by field_simp
  rw [map_sub]
  linarith

theorem AuxNs3963 : auxDef_9397 := by
  intro hdiff n c v x k q A _ hx hd hom H
  obtain ⟨K, hK⟩ := deriv_finset_le_lem hdiff hx hd hom H
  have := le_of_finset_sum_lem_12 hK
  simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
  linarith

end aux_sym_5167.aux_sym_7962.aux_sym_116
