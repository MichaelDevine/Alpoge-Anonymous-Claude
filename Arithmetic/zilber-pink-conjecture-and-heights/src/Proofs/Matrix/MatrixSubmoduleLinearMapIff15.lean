import Mathlib
import Proofs.Matrix.MatrixDetFinrank24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix

section h_step_25551
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K]

theorem aux_iff_lem_459 {h y : aux_sym_3583 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y :=
  Module.End.mem_eigenspace_iff

theorem aux_mem_lem_2661 {h y z : aux_sym_3583 n K} {i j : ℤ} (hy : y ∈ wt L h i) (hz : z ∈ wt L h j) :
    ad L K z *ᵥ y ∈ wt L h (j + i) := by
  rw [aux_iff_lem_459] at hy hz ⊢
  rw [aux_sym_6671.L.aux_sym_211, hz, hy, aux_sym_6671.L.aux_sym_8511, Matrix.smul_mulVec, Matrix.mulVec_smul, Int.cast_add, add_smul]

theorem aux_eq_zero_lem_1385 {h y : aux_sym_3583 n K} {c : ℕ} {i : ℤ} (aux_sym_5944 : aux_sym_9732 L c h) (hi : i ∉ Set.Icc (-c : ℤ) c)
    (hy : y ∈ wt L h i) : y = 0 := by
  have hd : Disjoint (wt L h i) (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) := by
    have hle : (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) ≤
        ⨆ μ ∈ {μ : K | μ ≠ (i : K)}, Module.End.eigenspace (ad L K h).mulVecLin μ := by
      refine iSup₂_le fun j hj => ?_
      have aux_sym_8036 : (j : K) ≠ (i : K) := fun e => hi ((Int.cast_injective e) ▸ hj)
      exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ {μ : K | μ ≠ (i : K)}) =>
        Module.End.eigenspace (ad L K h).mulVecLin μ) (j : K) aux_sym_8036 le_rfl
    exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup (x := (i : K))
      (y := {μ : K | μ ≠ (i : K)}) (by simp)).mono_right hle
  have hb : wt L h i = ⊥ := by
    have := hd
    unfold aux_sym_9732 at aux_sym_5944
    rw [aux_sym_5944, disjoint_top] at this
    exact this
  rw [hb] at hy
  exact (Submodule.mem_bot K).1 hy

theorem aux_eq_lem_8650 {h : aux_sym_3583 n K} {c : ℕ} (aux_sym_5944 : aux_sym_9732 L c h) {A B : aux_sym_5046 n K}
    (hAB : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  have hk : ⊤ ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    unfold aux_sym_9732 at aux_sym_5944
    rw [← aux_sym_5944]
    exact iSup₂_le fun i hi y hy => by simp [sub_eq_zero, hAB i hi y hy]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := hk (Submodule.mem_top (x := v))
  simpa [sub_eq_zero] using this

def auxDef_1952 (A : aux_sym_5046 n K) (c : K) : aux_sym_5046 n K := 1 + c • A + (2⁻¹ : K) • (c • A) ^ 2

theorem aux_eq_lem_12618 (A : aux_sym_5046 n K) (c : K) (v : aux_sym_3583 n K) :
    auxDef_1952 A c *ᵥ v = v + c • (A *ᵥ v) + (2⁻¹ * c ^ 2) • (A *ᵥ A *ᵥ v) := by
  rw [auxDef_1952, smul_pow, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pow_two A, ← mulVec_mulVec, smul_smul]

theorem exp_eq_lem_58 {A : aux_sym_5046 n K} (h3 : A ^ 3 = 0) (c : K) : IsNilpotent.exp (c • A) = auxDef_1952 A c := by
  have h_step_54981 : (c • A) ^ 3 = 0 := by rw [smul_pow, h3, smul_zero]
  have hq : ∀ M : aux_sym_5046 n K, (2⁻¹ : ℚ) • M = (2⁻¹ : K) • M := fun M => by
    ext i j; simp [Rat.smul_def]
  rw [IsNilpotent.exp_eq_sum h_step_54981, auxDef_1952]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, hq]

theorem aux_eq_lem_4396 {A : aux_sym_5046 n K} {u : aux_sym_3583 n K} (h : A *ᵥ u = 0) (c : K) : auxDef_1952 A c *ᵥ u = u := by
  rw [aux_eq_lem_12618, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem aux_eq_lem_15225 {A Q : aux_sym_5046 n K} (h : A * Q = 0) (c : K) : auxDef_1952 A c * Q = Q := by
  simp only [auxDef_1952, add_mul, one_mul, smul_mul_assoc, smul_pow, pow_two, mul_assoc, h, mul_zero, smul_zero,
    add_zero]

theorem aux_lem_31514 {P A : aux_sym_5046 n K} (h : Commute P A) (c : K) : Commute P (auxDef_1952 A c) := by
  unfold auxDef_1952
  exact ((Commute.one_right _).add_right (h.smul_right c)).add_right (((h.smul_right c).pow_right 2).smul_right _)

section str
variable {X Y : aux_sym_5046 n K} {u0 u1 aux_sym_8753 : aux_sym_3583 n K}

theorem aux_eq_lem_16422 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = (2 : K) • u0) (h2 : X *ᵥ aux_sym_8753 = (2 : K) • u1) (c a b d : K) :
    auxDef_1952 X c *ᵥ (a • u0 + b • u1 + d • aux_sym_8753) = (a + 2 * c * b + 2 * c ^ 2 * d) • u0 + (b + 2 * c * d) • u1 + d • aux_sym_8753 := by
  rw [aux_eq_lem_12618]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem aux_eq_lem_12135 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = aux_sym_8753) (h2 : Y *ᵥ aux_sym_8753 = 0) (c a b d : K) :
    auxDef_1952 Y c *ᵥ (a • u0 + b • u1 + d • aux_sym_8753) = a • u0 + (b + c * a) • u1 + (d + c * b + 2⁻¹ * c ^ 2 * a) • aux_sym_8753 := by
  rw [aux_eq_lem_12618]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem aux_eq_lem_9067 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = u0) (c a b : K) :
    auxDef_1952 X c *ᵥ (a • u0 + b • u1) = (a + c * b) • u0 + b • u1 := by
  rw [aux_eq_lem_12618]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

theorem aux_eq_lem_3616 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = 0) (c a b : K) :
    auxDef_1952 Y c *ᵥ (a • u0 + b • u1) = a • u0 + (b + c * a) • u1 := by
  rw [aux_eq_lem_12618]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

def auxDef_9591 (X Y : aux_sym_5046 n K) (μ : K) : aux_sym_5046 n K :=
  auxDef_1952 X μ * auxDef_1952 Y (-μ⁻¹) * auxDef_1952 X μ * auxDef_1952 X (-1) * auxDef_1952 Y 1 * auxDef_1952 X (-1)

theorem aux_eq_lem_14323 (h_step_54353 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = (2 : K) • u0) (hX2 : X *ᵥ aux_sym_8753 = (2 : K) • u1)
    (h_step_33655 : Y *ᵥ u0 = u1) (h_step_40752 : Y *ᵥ u1 = aux_sym_8753) (h_step_33477 : Y *ᵥ aux_sym_8753 = 0) {μ : K} (hμ : μ ≠ 0) (a b d : K) :
    auxDef_9591 X Y μ *ᵥ (a • u0 + b • u1 + d • aux_sym_8753) = (μ ^ 2 * a) • u0 + b • u1 + (μ⁻¹ ^ 2 * d) • aux_sym_8753 := by
  simp only [auxDef_9591, ← mulVec_mulVec, aux_eq_lem_16422 h_step_54353 hX1 hX2, aux_eq_lem_12135 h_step_33655 h_step_40752 h_step_33477]
  match_scalars <;> field_simp <;> ring

theorem aux_eq_lem_9499 (h_step_54353 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = u0) (h_step_33655 : Y *ᵥ u0 = u1) (h_step_40752 : Y *ᵥ u1 = 0)
    {μ : K} (hμ : μ ≠ 0) (a b : K) :
    auxDef_9591 X Y μ *ᵥ (a • u0 + b • u1) = (μ * a) • u0 + (μ⁻¹ * b) • u1 := by
  simp only [auxDef_9591, ← mulVec_mulVec, aux_eq_lem_9067 h_step_54353 hX1, aux_eq_lem_3616 h_step_33655 h_step_40752]
  match_scalars <;> field_simp <;> ring

theorem aux_eq_lem_16426 {u : aux_sym_3583 n K} (hX : X *ᵥ u = 0) (hY : Y *ᵥ u = 0) (μ : K) : auxDef_9591 X Y μ *ᵥ u = u := by
  simp only [auxDef_9591, ← mulVec_mulVec, aux_eq_lem_4396 hX, aux_eq_lem_4396 hY]
end str

section aux_sym_9805
variable {x E F : aux_sym_3583 n K} (aux_sym_5944 : aux_sym_9732 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)

include hEF in
theorem aux_eq_lem_11765 (v : aux_sym_3583 n K) :
    ad L K E *ᵥ ad L K F *ᵥ v = ad L K F *ᵥ ad L K E *ᵥ v + ad L K x *ᵥ v := by
  rw [aux_sym_6671.L.aux_sym_211, hEF, add_comm]

include aux_sym_5944 in
theorem aux_eq_zero_lem_410 {y : aux_sym_3583 n K} {i : ℤ} (hi : 2 < i ∨ i < -2) (hy : y ∈ wt L x i) : y = 0 :=
  aux_eq_zero_lem_1385 aux_sym_5944 (fun h => by obtain ⟨h1, h2⟩ := h; push_cast at h1 h2; omega) hy

include aux_sym_5944 hE in
theorem aux_eq_zero_lem_1393 : ad L K E ^ 3 = 0 := aux_eq_lem_8650 aux_sym_5944 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact aux_eq_zero_lem_410 aux_sym_5944 (i := 2 + (2 + (2 + i))) (by omega) (aux_mem_lem_2661 (aux_mem_lem_2661 (aux_mem_lem_2661 hy hE) hE) hE)

include aux_sym_5944 hF in
theorem aux_eq_zero_lem_1881 : ad L K F ^ 3 = 0 := aux_eq_lem_8650 aux_sym_5944 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h2
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact aux_eq_zero_lem_410 aux_sym_5944 (i := -2 + (-2 + (-2 + i))) (by omega) (aux_mem_lem_2661 (aux_mem_lem_2661 (aux_mem_lem_2661 hy hF) hF) hF)

include aux_sym_5944 hE hF hEF in
theorem aux_eq_zero_lem_419 {u : aux_sym_3583 n K} (hu : u ∈ wt L x 2) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u ∧
    ad L K E *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = (2 : K) • ad L K F *ᵥ u ∧ ad L K F *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := aux_eq_zero_lem_410 aux_sym_5944 (i := 2 + 2) (by norm_num) (aux_mem_lem_2661 hu hE)
  have b : ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u := by
    rw [aux_eq_lem_11765 hEF, a, mulVec_zero, zero_add, aux_iff_lem_459.1 hu]; norm_num
  refine ⟨a, b, ?_, aux_eq_zero_lem_410 aux_sym_5944 (i := -2 + (-2 + (-2 + 2))) (by norm_num)
    (aux_mem_lem_2661 (aux_mem_lem_2661 (aux_mem_lem_2661 hu hF) hF) hF)⟩
  rw [aux_eq_lem_11765 hEF, b, mulVec_smul, aux_iff_lem_459.1 (aux_mem_lem_2661 hu hF)]; norm_num

include aux_sym_5944 hE hF hEF in
theorem aux_eq_zero_lem_161 {u : aux_sym_3583 n K} (hu : u ∈ wt L x 1) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = u ∧
    ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := aux_eq_zero_lem_410 aux_sym_5944 (i := 2 + 1) (by norm_num) (aux_mem_lem_2661 hu hE)
  refine ⟨a, ?_, aux_eq_zero_lem_410 aux_sym_5944 (i := -2 + (-2 + 1)) (by norm_num) (aux_mem_lem_2661 (aux_mem_lem_2661 hu hF) hF)⟩
  rw [aux_eq_lem_11765 hEF, a, mulVec_zero, zero_add, aux_iff_lem_459.1 hu, Int.cast_one, one_smul]

include aux_sym_5944 hF hEF in
theorem aux_eq_zero_lem_1524 {z : aux_sym_3583 n K} (hz : z ∈ wt L x (-2)) (h_step_48588 : ad L K E *ᵥ z = 0) : z = 0 := by
  have h0 : ad L K F *ᵥ z = 0 := aux_eq_zero_lem_410 aux_sym_5944 (i := -2 + -2) (by norm_num) (aux_mem_lem_2661 hz hF)
  have h := aux_eq_lem_11765 hEF z
  rw [h0, mulVec_zero, h_step_48588, mulVec_zero, zero_add, aux_iff_lem_459.1 hz] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by norm_num)

include aux_sym_5944 hE hF hEF in
theorem aux_eq_lem_13460 {μ : K} (hμ : μ ≠ 0) {i : ℤ} (hi : i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) {y : aux_sym_3583 n K}
    (hy : y ∈ wt L x i) : auxDef_9591 (ad L K E) (ad L K F) μ *ᵥ y = μ ^ i • y := by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1 h2
  interval_cases i
  ·
    have h_step_16711 : ad L K F *ᵥ y = 0 := aux_eq_zero_lem_410 aux_sym_5944 (i := -2 + -2) (by norm_num) (aux_mem_lem_2661 hy hF)
    have e1 : ad L K F *ᵥ ad L K E *ᵥ y = (2 : K) • y := by
      have h := aux_eq_lem_11765 hEF y
      rw [h_step_16711, mulVec_zero, aux_iff_lem_459.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_ofNat, neg_smul, add_neg_eq_zero] at h3
      exact h3
    have hw : ad L K E *ᵥ y ∈ wt L x 0 := by simpa using aux_mem_lem_2661 hy hE
    have e2 : ad L K F *ᵥ ad L K E *ᵥ ad L K E *ᵥ y = (2 : K) • ad L K E *ᵥ y := by
      have h := aux_eq_lem_11765 hEF (ad L K E *ᵥ y)
      rw [e1, aux_iff_lem_459.1 hw, Int.cast_zero, zero_smul, add_zero, mulVec_smul] at h
      exact h.symm
    obtain ⟨u, hu⟩ : ∃ u, u = (4⁻¹ : K) • ad L K E *ᵥ ad L K E *ᵥ y := ⟨_, rfl⟩
    have hu2 : u ∈ wt L x 2 := by
      rw [hu]; exact Submodule.smul_mem _ _ (by simpa using aux_mem_lem_2661 (aux_mem_lem_2661 hy hE) hE)
    have h_step_241 : ad L K F *ᵥ ad L K F *ᵥ u = y := by
      rw [hu, mulVec_smul, mulVec_smul, e2, mulVec_smul, e1, smul_smul, smul_smul]; norm_num
    obtain ⟨a, b, c, d⟩ := aux_eq_zero_lem_419 aux_sym_5944 hE hF hEF hu2
    have := aux_eq_lem_14323 a b c rfl rfl d hμ 0 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_step_241] at this
    rw [this]; simp [_root_.zpow_neg, _root_.inv_pow]
  ·
    have h_step_16711 : ad L K F *ᵥ y = 0 := aux_eq_zero_lem_410 aux_sym_5944 (i := -2 + -1) (by norm_num) (aux_mem_lem_2661 hy hF)
    have hu1 : ad L K E *ᵥ y ∈ wt L x 1 := by simpa using aux_mem_lem_2661 hy hE
    have h_step_241 : ad L K F *ᵥ ad L K E *ᵥ y = y := by
      have h := aux_eq_lem_11765 hEF y
      rw [h_step_16711, mulVec_zero, aux_iff_lem_459.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, add_neg_eq_zero] at h3
      exact h3
    obtain ⟨a, b, c⟩ := aux_eq_zero_lem_161 aux_sym_5944 hE hF hEF hu1
    have := aux_eq_lem_9499 a b rfl c hμ 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_step_241] at this
    rw [this, _root_.zpow_neg_one]
  ·
    have hu2 : (2⁻¹ : K) • ad L K E *ᵥ y ∈ wt L x 2 := Submodule.smul_mem _ _ (by simpa using aux_mem_lem_2661 hy hE)
    obtain ⟨u, hu⟩ : ∃ u, u = (2⁻¹ : K) • ad L K E *ᵥ y := ⟨_, rfl⟩
    rw [← hu] at hu2
    obtain ⟨a, b, c, d⟩ := aux_eq_zero_lem_419 aux_sym_5944 hE hF hEF hu2
    obtain ⟨r, hr⟩ : ∃ r, r = y - ad L K F *ᵥ u := ⟨_, rfl⟩
    have hr0 : r ∈ wt L x 0 := by
      rw [hr]; exact sub_mem hy (by simpa using aux_mem_lem_2661 hu2 hF)
    have h_step_55049 : ad L K E *ᵥ r = 0 := by
      rw [hr, mulVec_sub, b, hu, smul_smul]; norm_num
    have h_step_52911 : ad L K F *ᵥ r = 0 := by
      refine aux_eq_zero_lem_1524 aux_sym_5944 hF hEF (by simpa using aux_mem_lem_2661 hr0 hF) ?_
      rw [aux_eq_lem_11765 hEF, h_step_55049, mulVec_zero, aux_iff_lem_459.1 hr0, Int.cast_zero, zero_smul, add_zero]
    have h_step_33282 : y = ad L K F *ᵥ u + r := by rw [hr]; abel
    have := aux_eq_lem_14323 a b c rfl rfl d hμ 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at this
    rw [h_step_33282, mulVec_add, this, aux_eq_lem_16426 h_step_55049 h_step_52911, _root_.zpow_zero, one_smul]
  ·
    obtain ⟨a, b, c⟩ := aux_eq_zero_lem_161 aux_sym_5944 hE hF hEF hy
    have := aux_eq_lem_9499 a b rfl c hμ 1 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this, _root_.zpow_one]
  ·
    obtain ⟨a, b, c, d⟩ := aux_eq_zero_lem_419 aux_sym_5944 hE hF hEF hy
    have := aux_eq_lem_14323 a b c rfl rfl d hμ 1 0 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this]; norm_num
end aux_sym_9805

theorem aux_eq_lem_2822 {E : aux_sym_3583 n K} {Z : aux_sym_5046 n K} (hz : Z ∈ aux_sym_5619 L K) (h_step_18620 : Z *ᵥ E = E) :
    ad L K E * Z = ad L K E := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : ad L K E * Z = Z * ad L K E := (hz E).symm
  have h2 : ad L K E *ᵥ v = Z *ᵥ ad L K E *ᵥ v := by
    calc ad L K E *ᵥ v = -(ad L K v *ᵥ E) := aux_sym_6671.L.aux_eq_lem_10312 E v
      _ = -(ad L K v *ᵥ Z *ᵥ E) := by rw [h_step_18620]
      _ = -(Z *ᵥ ad L K v *ᵥ E) := by rw [mulVec_mulVec, ← hz v, ← mulVec_mulVec]
      _ = Z *ᵥ ad L K E *ᵥ v := by rw [aux_sym_6671.L.aux_eq_lem_10312 E v, mulVec_neg]
  rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← h2]
end h_step_25551

theorem aux_lem_14975 (aux_sym_2719 : auxDef_9297) : auxDef_10127 := by
  intro c
  obtain ⟨C, hC⟩ := aux_sym_2719 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_step_38913, -, hex⟩ := hC n L ℚ_[l] (aux_sym_10744 l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, aux_sym_2947, aux_sym_4641, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, h_step_29080, h_step_1316⟩ := ty.aux_sym_1289
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_step_44800⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_step_44800]; exact pow_ne_zero _ hl
  have aux_sym_2639 := aux_eq_zero_lem_1393 hZ2 aux_sym_2947
  have aux_sym_10335 := aux_eq_zero_lem_1881 hZ2 aux_sym_4641
  have aux_sym_3303 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = auxDef_1952 (ad L ℚ_[l] d.E) c ∧ aux_sym_2678 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [aux_sym_6671.L.aux_sym_8511, smul_pow, aux_sym_2639, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, aux_sym_6671.L.aux_sym_8511, exp_eq_lem_58 aux_sym_2639], hg⟩
  have aux_sym_10862 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = auxDef_1952 (ad L ℚ_[l] d.F) c ∧ aux_sym_2678 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [aux_sym_6671.L.aux_sym_8511, smul_pow, aux_sym_10335, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, aux_sym_6671.L.aux_sym_8511, exp_eq_lem_58 aux_sym_10335], hg⟩
  choose h_step_27899 h_step_11311 using aux_sym_3303
  choose h_step_24144 h_step_9428 using aux_sym_10862
  have aux_sym_7866 : ∀ c, (h_step_27899 c).1 = auxDef_1952 (ad L ℚ_[l] d.E) c := fun c => (h_step_11311 c).1
  have aux_sym_7955 : ∀ c, (h_step_24144 c).1 = auxDef_1952 (ad L ℚ_[l] d.F) c := fun c => (h_step_9428 c).1
  have aux_sym_6829 : ∀ c, h_step_27899 c ∈ aux_sym_9965 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_11311 c).2⟩
  have mF : ∀ c, h_step_24144 c ∈ aux_sym_9965 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_9428 c).2⟩
  have hT : d.t₀ = h_step_27899 μ * h_step_24144 (-μ⁻¹) * h_step_27899 μ * h_step_27899 (-1) * h_step_24144 1 * h_step_27899 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, aux_sym_7866, aux_sym_7955]
    refine aux_eq_lem_8650 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = auxDef_9591 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [aux_eq_lem_13460 hZ2 aux_sym_2947 aux_sym_4641 hEF hμ hi hy, h_step_44800, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have h_step_43441 : t ∈ aux_sym_9965 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (aux_sym_6829 _) (mF _)) (aux_sym_6829 _)) (aux_sym_6829 _)) (mF _)) (aux_sym_6829 _)
  obtain ⟨s, hs⟩ : ∃ s, s = h_step_27899 1 * h_step_24144 (-1) * h_step_27899 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_step_38913 (by rw [hs]; exact mul_mem (mul_mem (aux_sym_6829 _) (mF _)) (aux_sym_6829 _))
  have h_step_11377 : s.1 = auxDef_1952 (ad L ℚ_[l] d.E) 1 * auxDef_1952 (ad L ℚ_[l] d.F) (-1) * auxDef_1952 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, aux_sym_7866, aux_sym_7955]
  have h_step_27892 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 aux_sym_2947]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := aux_sym_6671.L.aux_sym_6513 _
  have h_step_6022 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 aux_sym_4641]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [aux_sym_6671.L.aux_eq_lem_10312, hEF]
  have h_step_52333 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := aux_sym_6671.L.aux_sym_6513 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : auxDef_1952 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [aux_eq_lem_12618]; simp only [h_step_27892, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : auxDef_1952 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [aux_eq_lem_12618]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_step_6022, hYE, h_step_52333, smul_zero]; module
    have aux_sym_7098 : auxDef_1952 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [aux_eq_lem_12618]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, h_step_27892, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_step_11377, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, aux_sym_7098]
  have hHs : aux_sym_6671.L.aux_sym_10576 L s.1 := hsG.1.1
  have h_step_12413 : ∀ {i : ℤ} {y : aux_sym_3583 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, aux_sym_6671.L.aux_eq_lem_14178, neg_mulVec, aux_iff_lem_459.1 hy, mulVec_smul] at e
    rw [aux_iff_lem_459, Int.cast_neg, neg_smul, e, neg_neg]
  have h_step_22194 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 h_step_29080]; simp
  have h_step_25392 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 h_step_1316]; simp
  have h_step_45126 : s.1 *ᵥ d.h = d.h := by
    rw [h_step_11377, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_4396 h_step_22194, aux_eq_lem_4396 h_step_25392, aux_eq_lem_4396 h_step_22194]
  have h_step_33639 : s ∈ aux_decl_371 d.h := ⟨h_step_45126, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_step_45126]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_step_50366 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_step_13937 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, aux_eq_lem_2822 d.cut.1 h_step_50366, sub_self]
  have h_step_20093 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, aux_eq_lem_2822 d.cut.1 h_step_13937, sub_self]
  have h_step_11770 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_step_11377, mul_assoc, mul_assoc, aux_eq_lem_15225 hXe, aux_eq_lem_15225 h_step_20093, aux_eq_lem_15225 hXe]
  have hsδ : s ∈ aux_decl_411 {δ.1} := (d.ww.2.2 s hsG).1 h_step_11770 h_step_33639
  have h_step_9457 : aux_sym_6671.L.aux_sym_10576 L w.1 := d.ww.1.1.1
  have h_step_5862 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_step_35565 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have h_step_9326 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [h_step_9457 d.E, h_step_5862]
  have h_step_21484 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [h_step_9457 d.F, h_step_35565]
  have hws : Commute w.1 s.1 := by
    rw [h_step_11377]; exact ((aux_lem_31514 h_step_9326 1).mul_right (aux_lem_31514 h_step_21484 (-1))).mul_right (aux_lem_31514 h_step_9326 1)
  have h_step_8781 : s ∈ aux_decl_411 {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_step_48525 : (s : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_step_48525 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨h_step_43441, s, ⟨hsG, h_step_8781⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine aux_eq_lem_8650 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (h_step_12413 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]

theorem aux_lem_15427 (aux_sym_2719 : auxDef_9297) : auxDef_10127 := aux_lem_14975 aux_sym_2719

end aux_sym_6671.aux_sym_6929
