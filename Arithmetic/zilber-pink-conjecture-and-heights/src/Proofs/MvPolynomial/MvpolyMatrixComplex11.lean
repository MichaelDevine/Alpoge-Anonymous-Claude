module
public import Proofs.MvPolynomial.MvpolyMatrixDet60

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6747

open Matrix Complex MvPolynomial Filter Topology

def matrixComplexExpDef_2 {g : ℕ} (L : ℕ) (a : (auxDef_8359 g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : auxDef_8359 g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem aux_le_lem_929 {g : ℕ} {T : auxDef_8359 g → ℤ}
    (hT : AuxNs2031 T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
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

theorem sum_eq_lem_665 {g : ℕ} (T : auxDef_8359 g → ℤ) (i : Fin g) :
    ∑ q : auxDef_8359 g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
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

theorem sum_eq_lem_875 {g : ℕ} (T : auxDef_8359 g → ℤ) (p : auxDef_8359 g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : auxDef_8359 g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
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

theorem aux_eq_zero_lem_1009 {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem aux_eq_zero_lem_1326 {g : ℕ} {T : auxDef_8359 g → ℤ} (hT : AuxNs2031 T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : auxDef_8359 g) (hp : p.1.1 = j ∨ p.1.2 = j) :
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
    have aux_sym_4200 : ∀ α β : ℝ, ∑ q : auxDef_8359 g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← sum_eq_lem_665 T p.1.1, ← sum_eq_lem_875 T p hpp, ← sum_eq_lem_665 T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : auxDef_8359 g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine aux_eq_zero_lem_1009 (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [aux_sym_4200, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : auxDef_8359 g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine aux_eq_zero_lem_1009 (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [aux_sym_4200, h0, hj] at this
      simp at this
      linarith

theorem complex_exp_of_matrix_lem_13 {g : ℕ} (L : ℕ) (a : (auxDef_8359 g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : auxDef_8359 g → ℤ) (j : Fin g) (y : ℝ) :
    matrixComplexExpDef_2 L a (matrixComplexDef_42 τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        matrixComplexExpDef_2 L a τ T := by
  have hsum : ∑ p : auxDef_8359 g, (T p : ℂ) * matrixComplexDef_42 τ j y p.1.1 p.1.2 =
      ∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [matrixComplexDef_42, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold matrixComplexExpDef_2
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem tendsto_nhds_eq_zero_of_matrix_lem_2 {g L : ℕ} (hL : 0 < L) {a : (auxDef_8359 g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → AuxNs2031 T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, AuxNs1421 τ → HasSum (matrixComplexExpDef_2 L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (matrixComplexDef_42 τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then matrixComplexExpDef_2 L a τ T else 0)) := by
  have h_step_968 : Summable fun T => ‖matrixComplexExpDef_2 L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => matrixComplexExpDef_2 L a (matrixComplexDef_42 τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then matrixComplexExpDef_2 L a τ T else 0) h_step_968 ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (of_matrix_complex_lem_13 hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [matrixComplexExpDef_2, ha0]
    · have hd := aux_le_lem_929 (ha T ha0) j
      simp only [complex_exp_of_matrix_lem_13]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have aux_sym_8385 : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have aux_sym_4200 := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp aux_sym_8385)
        simpa using aux_sym_4200.mul_const (matrixComplexExpDef_2 L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [complex_exp_of_matrix_lem_13, norm_mul]
    by_cases ha0 : a T = 0
    · simp [matrixComplexExpDef_2, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast aux_le_lem_929 (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def aux_sym_9814 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem of_matrix_complex_lem_54 {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : AuxNs1421 τ') : AuxNs1421 (aux_sym_9814 j τ') := by
  classical
  have h_step_34372 : aux_sym_9814 j τ' j j = I := by simp [aux_sym_9814, finSuccEquiv'_at]
  have hjk : ∀ k, aux_sym_9814 j τ' j (j.succAbove k) = 0 := by
    intro k; simp [aux_sym_9814, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, aux_sym_9814 j τ' (j.succAbove k) j = 0 := by
    intro k; simp [aux_sym_9814, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, aux_sym_9814 j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [aux_sym_9814, finSuccEquiv'_succAbove]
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
    · have hq : star x ⬝ᵥ ((aux_sym_9814 j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, h_step_34372, hjk, hkj, hik]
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

theorem eq_of_matrix_complex_lem_272 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    auxDef_11137 j (aux_sym_9814 j τ') = τ' := by
  ext i k
  simp [auxDef_11137, aux_sym_9814, finSuccEquiv'_succAbove]

def auxDef_9640 {g : ℕ} (j : Fin (g + 1)) (T : auxDef_8359 g → ℤ) :
    auxDef_8359 (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def auxDef_4025 {g : ℕ} (j : Fin (g + 1)) (q : auxDef_8359 g) : auxDef_8359 (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem aux_injective_lem_278 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (auxDef_4025 (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : auxDef_8359 (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : auxDef_8359 (g + 1) => p.1.2) h
  simp only [auxDef_4025] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem aux_sym_6161 {g : ℕ} (j : Fin (g + 1))
    {p : auxDef_8359 (g + 1)} (hp : p ∉ Set.range (auxDef_4025 j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem aux_eq_lem_4013 {g : ℕ} (j : Fin (g + 1)) (T : auxDef_8359 g → ℤ)
    (q : auxDef_8359 g) : auxDef_9640 j T (auxDef_4025 j q) = T q := by
  simp only [auxDef_9640, auxDef_4025, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem aux_eq_zero_lem_724 {g : ℕ} (j : Fin (g + 1))
    (T : auxDef_8359 g → ℤ) {p : auxDef_8359 (g + 1)} (hp : p ∉ Set.range (auxDef_4025 j)) :
    auxDef_9640 j T p = 0 := by
  rcases aux_sym_6161 j hp with h | h
  · simp only [auxDef_9640, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [auxDef_9640, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem sum_lem_96 {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : auxDef_8359 g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : auxDef_8359 (g + 1), (auxDef_9640 j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : auxDef_8359 g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (auxDef_4025 j) (aux_injective_lem_278 j) _ _ ?_ ?_
  · intro p hp
    simp [aux_eq_zero_lem_724 j T hp]
  · intro q
    rw [aux_eq_lem_4013]
    rfl

theorem aux_injective_lem_122 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (auxDef_9640 (g := g) j) := by
  intro T T' h
  funext q
  rw [← aux_eq_lem_4013 j T q, ← aux_eq_lem_4013 j T' q, h]

theorem of_matrix_complex_lem_49 {g L : ℕ} {t : ℝ} {a : (auxDef_8359 (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → AuxNs2031 T ∧ t ≤ sumDef_26 T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, AuxNs1421 τ → HasSum (matrixComplexExpDef_2 L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, AuxNs1421 τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then matrixComplexExpDef_2 L a τ T else 0) = F' (auxDef_11137 j τ)) :
    matrixComplexExpDef_24 g L t F' := by
  have h_step_34372 : ∀ T' : auxDef_8359 g → ℤ, auxDef_9640 j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [auxDef_9640, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (auxDef_9640 j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨h_step_44544, aux_sym_6778⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := sum_lem_96 (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := h_step_44544 (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : sumDef_26 (auxDef_9640 j T') = sumDef_26 T' := by
        unfold sumDef_26
        rw [Fin.sum_univ_succAbove _ j, h_step_34372, zero_add]
        exact Finset.sum_congr rfl fun i _ => aux_eq_lem_4013 j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact aux_sym_6778
  · set τ := aux_sym_9814 j τ' with h_step_20118
    have hτ : AuxNs1421 τ := of_matrix_complex_lem_54 j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (eq_of_matrix_complex_lem_272 j τ') i) k
    have e := hF' τ hτ
    rw [h_step_20118, eq_of_matrix_complex_lem_272] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then matrixComplexExpDef_2 L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then matrixComplexExpDef_2 L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (auxDef_9640 j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then matrixComplexExpDef_2 L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [matrixComplexExpDef_2, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ auxDef_4025 j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (auxDef_4025 j)
          · obtain ⟨q, rfl⟩ := hp
            rw [aux_eq_lem_4013]
            rfl
          · rw [aux_eq_zero_lem_724 j _ hp]
            exact (aux_eq_zero_lem_1326 (ha T ha0).1 h p
              (aux_sym_6161 j hp)).symm
      · rfl
    have := ((aux_injective_lem_122 j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, h_step_34372, ↓reduceIte, matrixComplexExpDef_2]
    congr 4
    rw [sum_lem_96 (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def mvpolyDef_166 {g M : ℕ} (j : Fin (g + 1))
    (σ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M) (ζ : aux_sym_10374 (g + 1) M → ℂ)
    (G : MvPolynomial (aux_sym_10374 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (aux_sym_10374 g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (auxDef_12233 j (σ c))
    else 0) fun _ => 0) G

def auxDef_1014 {g M : ℕ} (j : Fin (g + 1)) :
    aux_sym_10374 (g + 1) M ≃ (Fin M × Fin M) × aux_sym_10374 g M where
  toFun d := ((d.1 j, d.2 j), auxDef_12233 j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [auxDef_12233]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [auxDef_12233, Function.comp_def]

def auxDef_14277 {g M : ℕ} (j : Fin (g + 1)) (σ' : aux_sym_10374 g M ≃ aux_sym_10374 g M) :
    aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M :=
  ((auxDef_1014 j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (auxDef_1014 j).symm

theorem aux_eq_zero_lem_890 {g M : ℕ} (j : Fin (g + 1))
    (σ' : aux_sym_10374 g M ≃ aux_sym_10374 g M) (d : aux_sym_10374 (g + 1) M) :
    (auxDef_14277 j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → auxDef_12233 j (auxDef_14277 j σ' d) = σ' (auxDef_12233 j d)) := by
  have h : auxDef_1014 j (auxDef_14277 j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (auxDef_12233 j d) else auxDef_12233 j d) := by
    simp only [auxDef_14277, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [auxDef_1014, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, auxDef_1014] using h2

theorem of_mvpoly_complex_lem_10 {g M k : ℕ} (j : Fin (g + 1))
    (σ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M) (ζ : aux_sym_10374 (g + 1) M → ℂ)
    {G : MvPolynomial (aux_sym_10374 (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (auxDef_1708 (g + 1) M) k) :
    (mvpolyDef_166 j σ ζ G).IsHomogeneous k := by
  classical
  set s : aux_sym_10374 (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (aux_sym_10374 g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (auxDef_12233 j (σ c)) else 0)
      fun _ => 0 with hs
  have aux_sym_4750 : ∀ v, (s v).IsHomogeneous (auxDef_1708 (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, auxDef_1708]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold mvpolyDef_166
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have aux_sym_8200 : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * auxDef_1708 (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (aux_sym_4750 v).pow (d v)
  have hk : (d.sum fun v e => e * auxDef_1708 (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at aux_sym_8200
  simpa [algebraMap_eq] using aux_sym_8200.C_mul (G.coeff d)

theorem aeval_eval_eq_zero_of_mvpoly_lem_7 {g M : ℕ} (j : Fin (g + 1))
    (σ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M) (ζ : aux_sym_10374 (g + 1) M → ℂ)
    (G : MvPolynomial (aux_sym_10374 (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : aux_sym_10374 g M → ℂ) :
    eval x (mvpolyDef_166 j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (auxDef_12233 j (σ c)) else 0) fun _ => 0) G := by
  unfold mvpolyDef_166
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem matrix_complex_eq_of_mvpoly_lem_4 {g M : ℕ} (j : Fin (g + 1))
    (σ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M) (ζ : aux_sym_10374 (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ζ' : aux_sym_10374 g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (aux_sym_10374 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M)
      (ζ₁ : aux_sym_10374 (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (auxDef_2328 j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * matrixComplexDef_138 M τ' (σ' c)) (mvpolyDef_166 j σ ζ G) := by
  refine ⟨σ.trans (auxDef_14277 j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (auxDef_12233 j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [aeval_eval_eq_zero_of_mvpoly_lem_7]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := aux_eq_zero_lem_890 j σ' (σ c)
      simp only [auxDef_2328, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [auxDef_2328]

end aux_sym_5167.aux_sym_6953.AuxNs6747
