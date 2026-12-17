import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.MvPolynomial.MvpolyMatrixFinrank16

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_6091

theorem aux_lem_5761 (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem aux_ne_zero_lem_866 (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem aux_lem_4512 (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem aux_lem_30912 {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem aux_eq_lem_9488 {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have aux_sym_1090 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (aux_lem_30912 p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [aux_lem_4512, ← aux_lem_5761 (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem aux_lem_30812 (t0 : complexSumDef_75) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : aux_sym_6975 g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : aux_sym_3628 g, (aux_sym_5344 τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * aux_sym_5344 τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have aux_sym_3759 : (N : ℚ) ≠ 0 := by positivity
  have aux_sym_10678 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem aux_eq_lem_14968 (t0 : complexSumDef_75) {N : ℕ} (hN : 0 < N) {a b : aux_sym_6975 g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : aux_sym_3628 g) :
    (aux_sym_5344 τ fun i => (a i : ℚ) / N) = aux_sym_5344 τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := aux_lem_30812 t0 hN N h
  have aux_sym_10678 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, aux_lem_5761, one_mul]
theorem aux_lem_30385 {K : ℕ} {A B : AuxNs196 g ℤ} (h : AuxNs1940 K A B) (a : aux_sym_6975 g → ℤ) (i : aux_sym_6975 g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem aux_lem_5515 {K : ℕ} {A : AuxNs196 g ℤ} (h : AuxNs1940 K A 1) (a : aux_sym_6975 g → ℤ) (i : aux_sym_6975 g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := aux_lem_30385 (aux_lem_27892 h) a i
  rwa [one_mulVec] at this
theorem aux_eq_lem_4366 (M : ℕ) (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : aux_sym_9136 M τ c = aux_sym_5344 τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [aux_sym_9136]
theorem aux_eq_lem_8768 (l : ℕ) (τ : aux_sym_3628 g) (a : AuxStruct24 g) : aux_sym_3191 (2 * l) τ a = aux_sym_5344 τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold aux_sym_3191; congr 1; funext i; push_cast; ring

theorem aux_ne_zero_lem_922 (t0 : complexSumDef_75) {M : ℕ} (M0 : 0 < M) (c₀ : aux_sym_6119 g M) {u : ℕ → AuxNs196 g ℤ}
    (hu : AuxNs1940 (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', AuxNs1714 σ τ τ' u → aux_sym_9136 M τ c₀ ≠ 0 →
      aux_sym_9136 M τ' c₀ ≠ 0 ∧ (AuxNs1940 (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (aux_decl_215 l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * aux_decl_215 l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := aux_lem_30812 t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using aux_lem_5515 hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := aux_eq_lem_9488 M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, h_step_15108, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← aux_eq_lem_4366] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (aux_ne_zero_lem_866 _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N aux_sym_3759 d a => ?_⟩
  · rw [aux_eq_lem_4366, aux_eq_lem_14968 t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := aux_lem_5515 h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [aux_decl_215, aux_decl_215, map_div₀, aux_eq_lem_8768, aux_eq_lem_8768, hκ (4 * l) N aux_sym_3759 (by convert d using 1; ring), e1, e2]
    field_simp

theorem aux_lem_9050 {K : ℕ} {A : AuxNs196 g ℤ} (d : 4 ∣ K) (h : AuxNs1940 4 A 1) (h' : AuxNs1940 K A 1 ∨ AuxNs1940 K A (-1)) :
    AuxNs1940 K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := aux_sym_7137 d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem aux_sym_10528 (a2 : aux_sym_10) (h4 : ringHomComplexDef_24) (t0 : complexSumDef_75) : auxDef_8036 := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ aux_sym_10046
  have c2 := aux_lem_9050 (lv.2.1.mul_left 2) aux_sym_10046 (of_finset_lem_242 lv hγ)
  obtain ⟨k, hk⟩ := aux_ne_zero_lem_922 t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl aux_sym_10046)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l aux_sym_7933 => ?_⟩
  · funext c
    rw [aux_sym_177, aux_sym_177, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, aux_decl_215 l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (aux_sym_7137 ⟨16 * l ^ 2, by ring⟩ c), one_mul, aux_decl_215, aux_decl_215, aux_eq_lem_8768, aux_eq_lem_8768,
      aux_eq_lem_14968 t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (aux_lem_5515 c a i)]

end aux_sym_9078.AuxNs2418
