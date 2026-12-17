module
public import Proofs.MvPolynomial.MvpolyMatrixFinset10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855


theorem aux_le_lem_9018 {r e M s u v m w φ ε₁ ε₂ a b c : ℝ} (hr : 0 < r) (he : 0 < e)
    (hM : 1 ≤ M) (hrM : r ≤ M) (hs : 1 ≤ s) (hu : e * s ^ 12 ≤ u) (aux_sym_6589 : e * s ^ 18 ≤ v)
    (hu' : |u| ≤ M * s ^ 12) (hv' : |v| ≤ M * s ^ 18) (hφ : |φ| ≤ M * s ^ 30)
    (h₂ : |ε₂| ≤ M * s ^ 30) (h₁ : |ε₁| ≤ M * s ^ 36) (hw : |w| ≤ M * s ^ 36)
    (hmw : |m * w| ≤ M * s ^ 42) (ha : |a| ≤ M * s ^ 24) (hb : |b| ≤ M * s ^ 18)
    (hc : |c| ≤ M * s ^ 12) (h_step_16293 : r * v ^ 2 = u ^ 3 - φ) (hwe : w = 2 * r * v ^ 2 + ε₂)
    (h_step_44880 : m * w = 3 * u ^ 2 * v + ε₁) (h_step_37040 : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6) :
    2 * r * e ^ 7 / M ^ 2 * s ^ 30 ≤
      |3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2| := by
  have aux_sym_7333 : 0 < M := by linarith
  have hs0 : 0 < s := by linarith
  have h_step_35330 : M ^ 4 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have hM3 : M ^ 3 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have h_step_935 : s ^ 90 ≤ s ^ 96 := pow_le_pow_right₀ hs (by norm_num)
  have hd : |ε₂ - φ| ≤ 2 * M * s ^ 30 := by
    calc |ε₂ - φ| ≤ |ε₂| + |φ| := abs_sub _ _
      _ ≤ M * s ^ 30 + M * s ^ 30 := add_le_add h₂ hφ
      _ = 2 * M * s ^ 30 := by ring
  have aux_sym_9572 : |12 * r * u * v ^ 3 * (ε₂ - φ)| ≤ 24 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| * |v| ^ 3 * |ε₂ - φ|
        ≤ 12 * M * (M * s ^ 12) * (M * s ^ 18) ^ 3 * (2 * M * s ^ 30) := by gcongr
      _ = 24 * M ^ 6 * s ^ 96 := by ring
  have aux_sym_10464 : |3 * u * v * ε₂ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| * |v| * |ε₂| ^ 2 ≤ 3 * (M * s ^ 12) * (M * s ^ 18) * (M * s ^ 30) ^ 2 := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have aux_sym_9278 : |9 * u ^ 4 * v * ε₂| ≤ 9 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 9 * |u| ^ 4 * |v| * |ε₂| ≤ 9 * (M * s ^ 12) ^ 4 * (M * s ^ 18) * (M * s ^ 30) := by
          gcongr
      _ = 9 * M ^ 6 * s ^ 96 := by ring
  have aux_sym_2708 : |12 * r * u ^ 2 * v ^ 2 * ε₁| ≤ 12 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| ^ 2 * |v| ^ 2 * |ε₁|
        ≤ 12 * M * (M * s ^ 12) ^ 2 * (M * s ^ 18) ^ 2 * (M * s ^ 36) := by gcongr
      _ = 12 * M ^ 6 * s ^ 96 := by ring
  have aux_sym_8951 : |3 * u ^ 2 * ε₁ * ε₂| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| ^ 2 * |ε₁| * |ε₂| ≤ 3 * (M * s ^ 12) ^ 2 * (M * s ^ 36) * (M * s ^ 30) := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have aux_sym_2979 : |3 * r * v * ε₁ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 3 * r * |v| * |ε₁| ^ 2 ≤ 3 * M * (M * s ^ 18) * (M * s ^ 36) ^ 2 := by gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have h_step_6786 : |a * w ^ 2| ≤ M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow]
    calc |a| * |w| ^ 2 ≤ (M * s ^ 24) * (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have h_step_44833 : |b * (m * w) * w| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_mul b]
    calc |b| * |m * w| * |w| ≤ (M * s ^ 18) * (M * s ^ 42) * (M * s ^ 36) := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have h_step_5649 : |c * (m * w) ^ 2| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_pow]
    calc |c| * |m * w| ^ 2 ≤ (M * s ^ 12) * (M * s ^ 42) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have h_step_7688 : 3 * r * e ^ 7 * s ^ 102 ≤ 3 * r * u ^ 4 * v ^ 3 := by
    calc 3 * r * e ^ 7 * s ^ 102 = 3 * r * (e * s ^ 12) ^ 4 * (e * s ^ 18) ^ 3 := by ring
      _ ≤ 3 * r * u ^ 4 * v ^ 3 := by gcongr
  have hsum : 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 102 := by
    calc 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 6 * s ^ 96 := by gcongr
      _ = r * e ^ 7 * s ^ 102 := by ring
  set p := 3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2 with hp
  have hsplit : 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 =
      3 * r * u ^ 4 * v ^ 3 + (12 * r * u * v ^ 3 * (ε₂ - φ) + 3 * u * v * ε₂ ^ 2 +
        9 * u ^ 4 * v * ε₂ - 12 * r * u ^ 2 * v ^ 2 * ε₁ + 3 * u ^ 2 * ε₁ * ε₂ -
        3 * r * v * ε₁ ^ 2) := by
    rw [h_step_44880, hwe]
    linear_combination (12 * r * u * v ^ 3) * h_step_16293
  have h_step_2030 : w ^ 2 * p = 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 +
      (a * w ^ 2 + b * (m * w) * w + c * (m * w) ^ 2) := by
    rw [hp]; ring
  have aux_sym_8976 : 2 * r * e ^ 7 * s ^ 102 ≤ w ^ 2 * p := by
    rw [h_step_2030, hsplit]
    linarith [neg_abs_le (12 * r * u * v ^ 3 * (ε₂ - φ)), neg_abs_le (3 * u * v * ε₂ ^ 2),
      neg_abs_le (9 * u ^ 4 * v * ε₂), le_abs_self (12 * r * u ^ 2 * v ^ 2 * ε₁),
      neg_abs_le (3 * u ^ 2 * ε₁ * ε₂), le_abs_self (3 * r * v * ε₁ ^ 2),
      neg_abs_le (a * w ^ 2), neg_abs_le (b * (m * w) * w), neg_abs_le (c * (m * w) ^ 2)]
  have aux_sym_5848 : w ^ 2 ≤ M ^ 2 * s ^ 72 := by
    calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      _ ≤ (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 2 * s ^ 72 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < s ^ 72)
  calc s ^ 72 * (2 * r * e ^ 7 * s ^ 30) = 2 * r * e ^ 7 * s ^ 102 := by ring
    _ ≤ w ^ 2 * p := aux_sym_8976
    _ ≤ w ^ 2 * |p| := mul_le_mul_of_nonneg_left (le_abs_self p) (sq_nonneg w)
    _ ≤ M ^ 2 * s ^ 72 * |p| := mul_le_mul_of_nonneg_right aux_sym_5848 (abs_nonneg p)
    _ = s ^ 72 * (|p| * M ^ 2) := by ring

theorem aux_le_lem_3678 {γ : ℕ → ℕ → ℝ} (hγ : aux_sym_5568 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ κ s₄ : ℝ, 0 < κ ∧ 1 ≤ s₄ ∧ ∀ s u v m : ℝ, s₄ ≤ s →
      AuxNs6425 e s u v → |sumDef_162 (auxDef_7760 r + γ) u v| ≤ s ^ 27 →
      |auxDef_8631 (auxDef_7760 r + γ) 1 0 u v + auxDef_8631 (auxDef_7760 r + γ) 0 1 u v * m| ≤
        s ^ 33 →
      κ * s ^ 30 ≤ |auxDef_8631 (auxDef_7760 r + γ) 2 0 u v +
        auxDef_8631 (auxDef_7760 r + γ) 1 1 u v * m +
        auxDef_8631 (auxDef_7760 r + γ) 0 2 u v * m ^ 2| := by
  obtain ⟨K₁, hK₁⟩ := aux_le_lem_368 hγ he r
  have hK : 1 ≤ 1 + 1 / e := by have := one_div_pos.mpr he; linarith
  generalize h_step_23840 : 1 + 1 / e = K at hK
  have hK0 : 0 ≤ K := by linarith
  have hB : 0 ≤ auxDef_8181 γ := by unfold auxDef_8181; positivity
  obtain ⟨C, hC⟩ : ∃ C, auxDef_8181 γ * K ^ 7 = C := ⟨_, rfl⟩
  have aux_sym_9176 : 0 ≤ C := hC ▸ mul_nonneg hB (pow_nonneg hK0 7)
  obtain ⟨M, h_step_20107⟩ : ∃ M, M = 1 + r + K + |K₁| + C + 2 * r * K ^ 2 + 3 * K ^ 3 := ⟨_, rfl⟩
  have hK2 : 0 ≤ 2 * r * K ^ 2 := by positivity
  have h_step_2971 : 0 ≤ 3 * K ^ 3 := by positivity
  have habs : 0 ≤ |K₁| := abs_nonneg K₁
  have hM : 1 ≤ M := by linarith
  have h_step_16030 : 0 ≤ 57 * M ^ 6 / (r * e ^ 7) := by positivity
  refine ⟨2 * r * e ^ 7 / M ^ 2, 1 + 57 * M ^ 6 / (r * e ^ 7), by positivity, by linarith, ?_⟩
  intro s u v m hs aux_sym_903 aux_sym_1515 hp1
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨hu', hv'⟩ := AuxNs6425.aux_lem_262 he hs1 aux_sym_903
  rw [h_step_23840] at hu' hv'
  have h_step_4266 : |auxDef_8631 γ 1 0 u v| ≤ C * s ^ 36 := hC ▸ aux_le_lem_4590 hγ 1 0 hK hs1 hu' hv'
  have h_step_52969 : |auxDef_8631 γ 0 1 u v| ≤ C * s ^ 30 := hC ▸ aux_le_lem_4590 hγ 0 1 hK hs1 hu' hv'
  have h_step_17246 : |auxDef_8631 γ 2 0 u v| ≤ C * s ^ 24 := hC ▸ aux_le_lem_4590 hγ 2 0 hK hs1 hu' hv'
  have h_step_45607 : |auxDef_8631 γ 1 1 u v| ≤ C * s ^ 18 := hC ▸ aux_le_lem_4590 hγ 1 1 hK hs1 hu' hv'
  have h_step_29975 : |auxDef_8631 γ 0 2 u v| ≤ C * s ^ 12 := hC ▸ aux_le_lem_4590 hγ 0 2 hK hs1 hu' hv'
  simp only [aux_eq_lem_5305, aux_eq_lem_10641, aux_eq_lem_4961,
    aux_eq_lem_8619, aux_eq_lem_13033,
    aux_eq_lem_2222] at hp1 ⊢
  generalize auxDef_8631 γ 1 0 u v = MvpolySubmoduleNs5 at h_step_4266 hp1
  generalize auxDef_8631 γ 0 1 u v = h_step_38350 at h_step_52969 hp1
  have h_step_38790 : s ^ 30 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have h_step_32283 : s ^ 33 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have h_step_48463 : s ^ 36 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
  have hφ : |u ^ 3 - r * v ^ 2| ≤ |K₁| * s ^ 30 :=
    (hK₁ s u v hs1 aux_sym_903 aux_sym_1515).trans (by gcongr; exact le_abs_self K₁)
  have h₂ : |-(u ^ 3 - r * v ^ 2) - h_step_38350| ≤ (|K₁| + C) * s ^ 30 := by
    calc |-(u ^ 3 - r * v ^ 2) - h_step_38350| ≤ |-(u ^ 3 - r * v ^ 2)| + |h_step_38350| := abs_sub _ _
      _ = |u ^ 3 - r * v ^ 2| + |h_step_38350| := by rw [abs_neg]
      _ ≤ |K₁| * s ^ 30 + C * s ^ 30 := add_le_add hφ h_step_52969
      _ = (|K₁| + C) * s ^ 30 := by ring
  have h₂' : |-(u ^ 3 - r * v ^ 2) - h_step_38350| ≤ (|K₁| + C) * s ^ 36 :=
    h₂.trans (mul_le_mul_of_nonneg_left h_step_38790 (by linarith))
  have h₁ : |MvpolySubmoduleNs5 - (3 * u ^ 2 * v + MvpolySubmoduleNs5 + (u ^ 3 - 3 * r * v ^ 2 + h_step_38350) * m)| ≤
      (C + 1) * s ^ 36 := by
    calc _ ≤ |MvpolySubmoduleNs5| + |3 * u ^ 2 * v + MvpolySubmoduleNs5 + (u ^ 3 - 3 * r * v ^ 2 + h_step_38350) * m| := abs_sub _ _
      _ ≤ C * s ^ 36 + s ^ 36 := add_le_add h_step_4266 (hp1.trans h_step_32283)
      _ = (C + 1) * s ^ 36 := by ring
  have h₁' : |MvpolySubmoduleNs5 - (3 * u ^ 2 * v + MvpolySubmoduleNs5 + (u ^ 3 - 3 * r * v ^ 2 + h_step_38350) * m)| ≤
      (C + 1) * s ^ 42 := h₁.trans (mul_le_mul_of_nonneg_left h_step_48463 (by linarith))
  have hw : |2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - h_step_38350)| ≤
      (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by
    calc _ ≤ |2 * r * v ^ 2| + |-(u ^ 3 - r * v ^ 2) - h_step_38350| := abs_add_le _ _
      _ = 2 * r * |v| ^ 2 + |-(u ^ 3 - r * v ^ 2) - h_step_38350| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos hr, abs_two]
      _ ≤ 2 * r * (K * s ^ 18) ^ 2 + (|K₁| + C) * s ^ 36 := by gcongr
      _ = (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by ring
  have h_step_44880 : m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - h_step_38350)) =
      3 * u ^ 2 * v + (MvpolySubmoduleNs5 - (3 * u ^ 2 * v + MvpolySubmoduleNs5 + (u ^ 3 - 3 * r * v ^ 2 + h_step_38350) * m)) := by
    ring
  have hmw : |m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - h_step_38350))| ≤
      (3 * K ^ 3 + C + 1) * s ^ 42 := by
    rw [h_step_44880]
    calc _ ≤ |3 * u ^ 2 * v| +
          |MvpolySubmoduleNs5 - (3 * u ^ 2 * v + MvpolySubmoduleNs5 + (u ^ 3 - 3 * r * v ^ 2 + h_step_38350) * m)| := abs_add_le _ _
      _ = 3 * |u| ^ 2 * |v| +
          |MvpolySubmoduleNs5 - (3 * u ^ 2 * v + MvpolySubmoduleNs5 + (u ^ 3 - 3 * r * v ^ 2 + h_step_38350) * m)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 3 * (K * s ^ 12) ^ 2 * (K * s ^ 18) + (C + 1) * s ^ 42 := by gcongr
      _ = (3 * K ^ 3 + C + 1) * s ^ 42 := by ring
  have h_step_37040 : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6 := by
    have h_step_52984 : s ≤ s ^ 6 := le_self_pow₀ hs1 (by norm_num)
    have aux_sym_10106 : 57 * M ^ 6 / (r * e ^ 7) ≤ s ^ 6 := by linarith
    rw [div_le_iff₀ (by positivity)] at aux_sym_10106
    linarith
  exact aux_le_lem_9018 hr he hM (by linarith) hs1 aux_sym_903.1 aux_sym_903.2.2.1
    (hu'.trans (by gcongr; linarith)) (hv'.trans (by gcongr; linarith))
    (hφ.trans (by gcongr; linarith)) (h₂.trans (by gcongr; linarith))
    (h₁.trans (by gcongr; linarith)) (hw.trans (by gcongr; linarith))
    (hmw.trans (by gcongr; linarith)) (h_step_17246.trans (by gcongr; linarith))
    (h_step_45607.trans (by gcongr; linarith)) (h_step_29975.trans (by gcongr; linarith)) (by ring) rfl h_step_44880 h_step_37040

end aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855
