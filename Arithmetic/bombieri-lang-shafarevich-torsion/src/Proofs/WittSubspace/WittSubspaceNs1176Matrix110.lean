module
public import Proofs.MatrixLinear.WittSubspaceNs1176MatrixMatrix84

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1176

open Matrix Complex MvPolynomial Filter Topology

def matrixDef_110 {g : ℕ} (L : ℕ) (a : (matrixDef_580 g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : matrixDef_580 g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem witt_subspace_le_lem_96 {g : ℕ} {T : matrixDef_580 g → ℤ}
    (hT : ConvexMeasureNs624 T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
  have h := hT (Pi.single i 1)
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩] at h
  · simpa using h
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem witt_subspace_eq_of_sum_lem_26 {g : ℕ} (T : matrixDef_580 g → ℤ) (i : Fin g) :
    ∑ q : matrixDef_580 g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.2) = T ⟨(i, i), le_rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
  · simp
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem witt_subspace_eq_of_sum_lem_30 {g : ℕ} (T : matrixDef_580 g → ℤ) (p : matrixDef_580 g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : matrixDef_580 g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.2 + (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.2) = T p := by
  rw [Finset.sum_eq_single p]
  · simp [Ne.symm hp]
  · intro q _ hq
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hq (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
      hp (le_antisymm p.2 (by rw [← a, ← b]; exact q.2))
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  · simp

theorem witt_subspace_eq_zero_lem_130 {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem witt_subspace_eq_zero_lem_182 {g : ℕ} {T : matrixDef_580 g → ℤ} (hT : ConvexMeasureNs624 T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : matrixDef_580 g) (hp : p.1.1 = j ∨ p.1.2 = j) :
    T p = 0 := by
  rcases eq_or_ne p.1.1 p.1.2 with hpp | hpp
  · have : p = ⟨(j, j), le_rfl⟩ := by
      apply Subtype.ext
      rcases hp with h | h
      · exact Prod.ext h (hpp ▸ h)
      · exact Prod.ext (hpp.trans h) h
    rw [this]; exact hj
  · set u : Fin g → ℝ := Pi.single p.1.1 1
    set v : Fin g → ℝ := Pi.single p.1.2 1
    have matrix_linear_eq_lem_5150 : ∀ α β : ℝ, ∑ q : matrixDef_580 g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← witt_subspace_eq_of_sum_lem_26 T p.1.1, ← witt_subspace_eq_of_sum_lem_30 T p hpp, ← witt_subspace_eq_of_sum_lem_26 T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : matrixDef_580 g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine witt_subspace_eq_zero_lem_130 (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [matrix_linear_eq_lem_5150, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : matrixDef_580 g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine witt_subspace_eq_zero_lem_130 (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [matrix_linear_eq_lem_5150, h0, hj] at this
      simp at this
      linarith

theorem exp_eq_of_matrix_lem {g : ℕ} (L : ℕ) (a : (matrixDef_580 g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : matrixDef_580 g → ℤ) (j : Fin g) (y : ℝ) :
    matrixDef_110 L a (matrixMatrixDef_84 τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        matrixDef_110 L a τ T := by
  have hsum : ∑ p : matrixDef_580 g, (T p : ℂ) * matrixMatrixDef_84 τ j y p.1.1 p.1.2 =
      ∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [matrixMatrixDef_84, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold matrixDef_110
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem tendsto_sum_eq_zero_of_matrix_has_sum_lem {g L : ℕ} (hL : 0 < L) {a : (matrixDef_580 g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → ConvexMeasureNs624 T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, Siegel τ → HasSum (matrixDef_110 L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (matrixMatrixDef_84 τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then matrixDef_110 L a τ T else 0)) := by
  have h_step_hyp_1150 : Summable fun T => ‖matrixDef_110 L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => matrixDef_110 L a (matrixMatrixDef_84 τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then matrixDef_110 L a τ T else 0) h_step_hyp_1150 ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (matrix_linear_prop_of_matrix_lem_28 hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [matrixDef_110, ha0]
    · have hd := witt_subspace_le_lem_96 (ha T ha0) j
      simp only [exp_eq_of_matrix_lem]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have matrixLinearDef_1242 : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have matrix_linear_eq_lem_5150 := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp matrixLinearDef_1242)
        simpa using matrix_linear_eq_lem_5150.mul_const (matrixDef_110 L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [exp_eq_of_matrix_lem, norm_mul]
    by_cases ha0 : a T = 0
    · simp [matrixDef_110, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast witt_subspace_le_lem_96 (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def matrixMatrixDef_276 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem witt_subspace_prop_of_matrix_lem_20 {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : Siegel τ') : Siegel (matrixMatrixDef_276 j τ') := by
  classical
  have h_step_hyp_38906 : matrixMatrixDef_276 j τ' j j = I := by simp [matrixMatrixDef_276, finSuccEquiv'_at]
  have hjk : ∀ k, matrixMatrixDef_276 j τ' j (j.succAbove k) = 0 := by
    intro k; simp [matrixMatrixDef_276, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, matrixMatrixDef_276 j τ' (j.succAbove k) j = 0 := by
    intro k; simp [matrixMatrixDef_276, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, matrixMatrixDef_276 j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [matrixMatrixDef_276, finSuccEquiv'_succAbove]
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    induction a using Fin.succAboveCases j with
    | x =>
      induction b using Fin.succAboveCases j with
      | x => rfl
      | p k => rw [hjk, hkj]
    | p i =>
      induction b using Fin.succAboveCases j with
      | x => rw [hjk, hkj]
      | p k => rw [hik, hik, hτ'.1.apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [Matrix.map_apply, star_trivial]
      induction a using Fin.succAboveCases j with
      | x =>
        induction b using Fin.succAboveCases j with
        | x => rfl
        | p k => rw [hjk, hkj]
      | p i =>
        induction b using Fin.succAboveCases j with
        | x => rw [hjk, hkj]
        | p k => rw [hik, hik, hτ'.1.apply]
    · have hq : star x ⬝ᵥ ((matrixMatrixDef_276 j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, h_step_hyp_38906, hjk, hkj, hik]
        simp
      rw [hq]
      by_cases hx' : x ∘ j.succAbove = 0
      · have hxj : x j ≠ 0 := by
          intro h0
          apply hx
          funext a
          induction a using Fin.succAboveCases j with
          | x => exact h0
          | p i => exact congrFun hx' i
        rw [hx']
        simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_self_pos.mpr hxj
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hτ'.2.dotProduct_mulVec_pos hx')

theorem witt_subspace_eq_of_matrix_lem_122 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    mvpolyPolyMatrixDef_126 j (matrixMatrixDef_276 j τ') = τ' := by
  ext i k
  simp [mvpolyPolyMatrixDef_126, matrixMatrixDef_276, finSuccEquiv'_succAbove]

def wittSubspaceDef_736 {g : ℕ} (j : Fin (g + 1)) (T : matrixDef_580 g → ℤ) :
    matrixDef_580 (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def injDef_50 {g : ℕ} (j : Fin (g + 1)) (q : matrixDef_580 g) : matrixDef_580 (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem inj_prop_lem_178 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (injDef_50 (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : matrixDef_580 (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : matrixDef_580 (g + 1) => p.1.2) h
  simp only [injDef_50] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem witt_subspace_eq_lem_1960 {g : ℕ} (j : Fin (g + 1))
    {p : matrixDef_580 (g + 1)} (hp : p ∉ Set.range (injDef_50 j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem witt_subspace_eq_lem_852 {g : ℕ} (j : Fin (g + 1)) (T : matrixDef_580 g → ℤ)
    (q : matrixDef_580 g) : wittSubspaceDef_736 j T (injDef_50 j q) = T q := by
  simp only [wittSubspaceDef_736, injDef_50, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem witt_subspace_eq_zero_lem_98 {g : ℕ} (j : Fin (g + 1))
    (T : matrixDef_580 g → ℤ) {p : matrixDef_580 (g + 1)} (hp : p ∉ Set.range (injDef_50 j)) :
    wittSubspaceDef_736 j T p = 0 := by
  rcases witt_subspace_eq_lem_1960 j hp with h | h
  · simp only [wittSubspaceDef_736, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [wittSubspaceDef_736, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem witt_subspace_prop_of_sum_lem_16 {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : matrixDef_580 g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : matrixDef_580 (g + 1), (wittSubspaceDef_736 j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : matrixDef_580 g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (injDef_50 j) (inj_prop_lem_178 j) _ _ ?_ ?_
  · intro p hp
    simp [witt_subspace_eq_zero_lem_98 j T hp]
  · intro q
    rw [witt_subspace_eq_lem_852]
    rfl

theorem inj_prop_lem_76 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (wittSubspaceDef_736 (g := g) j) := by
  intro T T' h
  funext q
  rw [← witt_subspace_eq_lem_852 j T q, ← witt_subspace_eq_lem_852 j T' q, h]

theorem witt_subspace_prop_of_matrix_has_sum_lem {g L : ℕ} {t : ℝ} {a : (matrixDef_580 (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → ConvexMeasureNs624 T ∧ t ≤ sumDef_70 T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, Siegel τ → HasSum (matrixDef_110 L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, Siegel τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then matrixDef_110 L a τ T else 0) = F' (mvpolyPolyMatrixDef_126 j τ)) :
    IsMatrixHasSumSumExistsPred g L t F' := by
  have h_step_hyp_38906 : ∀ T' : matrixDef_580 g → ℤ, wittSubspaceDef_736 j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [wittSubspaceDef_736, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (wittSubspaceDef_736 j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨h_step_hyp_50324, matrix_linear_mem_lem_1702⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := witt_subspace_prop_of_sum_lem_16 (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := h_step_hyp_50324 (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : sumDef_70 (wittSubspaceDef_736 j T') = sumDef_70 T' := by
        unfold sumDef_70
        rw [Fin.sum_univ_succAbove _ j, h_step_hyp_38906, zero_add]
        exact Finset.sum_congr rfl fun i _ => witt_subspace_eq_lem_852 j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact matrix_linear_mem_lem_1702
  · set τ := matrixMatrixDef_276 j τ' with h_step_hyp_22742
    have hτ : Siegel τ := witt_subspace_prop_of_matrix_lem_20 j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (witt_subspace_eq_of_matrix_lem_122 j τ') i) k
    have e := hF' τ hτ
    rw [h_step_hyp_22742, witt_subspace_eq_of_matrix_lem_122] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then matrixDef_110 L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then matrixDef_110 L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (wittSubspaceDef_736 j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then matrixDef_110 L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [matrixDef_110, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ injDef_50 j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (injDef_50 j)
          · obtain ⟨q, rfl⟩ := hp
            rw [witt_subspace_eq_lem_852]
            rfl
          · rw [witt_subspace_eq_zero_lem_98 j _ hp]
            exact (witt_subspace_eq_zero_lem_182 (ha T ha0).1 h p
              (witt_subspace_eq_lem_1960 j hp)).symm
      · rfl
    have := ((inj_prop_lem_76 j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, h_step_hyp_38906, ↓reduceIte, matrixDef_110]
    congr 4
    rw [witt_subspace_prop_of_sum_lem_16 (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def mvpolyPolyMvpolyDef_218 {g M : ℕ} (j : Fin (g + 1))
    (σ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M) (ζ : CoreArithmeticNs3768 (g + 1) M → ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (CoreArithmeticNs3768 g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (matrixLinearDef_1412 j (σ c))
    else 0) fun _ => 0) G

def wittSubspaceDef_98 {g M : ℕ} (j : Fin (g + 1)) :
    CoreArithmeticNs3768 (g + 1) M ≃ (Fin M × Fin M) × CoreArithmeticNs3768 g M where
  toFun d := ((d.1 j, d.2 j), matrixLinearDef_1412 j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [matrixLinearDef_1412]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [matrixLinearDef_1412, Function.comp_def]

def wittSubspaceDef_1064 {g M : ℕ} (j : Fin (g + 1)) (σ' : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) :
    CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M :=
  ((wittSubspaceDef_98 j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (wittSubspaceDef_98 j).symm

theorem witt_subspace_eq_zero_lem_110 {g M : ℕ} (j : Fin (g + 1))
    (σ' : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (d : CoreArithmeticNs3768 (g + 1) M) :
    (wittSubspaceDef_1064 j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → matrixLinearDef_1412 j (wittSubspaceDef_1064 j σ' d) = σ' (matrixLinearDef_1412 j d)) := by
  have h : wittSubspaceDef_98 j (wittSubspaceDef_1064 j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (matrixLinearDef_1412 j d) else matrixLinearDef_1412 j d) := by
    simp only [wittSubspaceDef_1064, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [wittSubspaceDef_98, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, wittSubspaceDef_98] using h2

theorem witt_subspace_prop_of_mvpoly_poly_lem_20 {g M k : ℕ} (j : Fin (g + 1))
    (σ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M) (ζ : CoreArithmeticNs3768 (g + 1) M → ℂ)
    {G : MvPolynomial (CoreArithmeticNs3768 (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (polynomialRingsDef_156 (g + 1) M) k) :
    (mvpolyPolyMvpolyDef_218 j σ ζ G).IsHomogeneous k := by
  classical
  set s : CoreArithmeticNs3768 (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (CoreArithmeticNs3768 g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (matrixLinearDef_1412 j (σ c)) else 0)
      fun _ => 0 with hs
  have artin_galois_eq_lem_4258 : ∀ v, (s v).IsHomogeneous (polynomialRingsDef_156 (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, polynomialRingsDef_156]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold mvpolyPolyMvpolyDef_218
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have mvpoly_poly_tot_deg_le_lem_206 : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * polynomialRingsDef_156 (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (artin_galois_eq_lem_4258 v).pow (d v)
  have hk : (d.sum fun v e => e * polynomialRingsDef_156 (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at mvpoly_poly_tot_deg_le_lem_206
  simpa [algebraMap_eq] using mvpoly_poly_tot_deg_le_lem_206.C_mul (G.coeff d)

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_60 {g M : ℕ} (j : Fin (g + 1))
    (σ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M) (ζ : CoreArithmeticNs3768 (g + 1) M → ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : CoreArithmeticNs3768 g M → ℂ) :
    eval x (mvpolyPolyMvpolyDef_218 j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (matrixLinearDef_1412 j (σ c)) else 0) fun _ => 0) G := by
  unfold mvpolyPolyMvpolyDef_218
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem matrix_prop_of_mvpoly_poly_lem_2 {g M : ℕ} (j : Fin (g + 1))
    (σ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M) (ζ : CoreArithmeticNs3768 (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ζ' : CoreArithmeticNs3768 g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (CoreArithmeticNs3768 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M)
      (ζ₁ : CoreArithmeticNs3768 (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (matrixDef_180 j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * matrixDef_668 M τ' (σ' c)) (mvpolyPolyMvpolyDef_218 j σ ζ G) := by
  refine ⟨σ.trans (wittSubspaceDef_1064 j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (matrixLinearDef_1412 j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [witt_subspace_eq_zero_of_mvpoly_poly_lem_60]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := witt_subspace_eq_zero_lem_110 j σ' (σ c)
      simp only [matrixDef_180, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [matrixDef_180]

end Arithmetic2.AbelianHeights.WittSubspaceNs1176
