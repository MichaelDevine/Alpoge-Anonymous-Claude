import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

namespace aux_sym_2859

open Matrix Complex

private lemma aux_eq_lem_13196 {ι : Type} (N m : ℕ) (hm : 0 < m) (a : ι → ℤ) :
    aux_sym_53 (N * m) ((m : ℤ) • a) = aux_sym_53 N a := by
  funext i
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [aux_sym_53, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [mul_comm (m : ℝ), mul_div_mul_right _ _ hm']

private lemma eq_of_matrix_lem_206 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (N : ℕ) (hN : 0 < N) (a b : ι → ℤ) :
    aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2 = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / ((2 * N ^ 2 : ℕ) : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [aux_sym_165, aux_sym_53, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma aux_iff_lem_1159 (n : ℕ) (hn : 0 < n) (k : ℤ) :
    aux_sym_2758 ((k : ℝ) / (n : ℝ)) = 1 ↔ (n : ℤ) ∣ k := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold aux_sym_2758
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨j, hj⟩
    push_cast at hj
    have h1 : (k : ℂ) / n = j := by
      apply mul_left_cancel₀ two_pi_I_ne_zero
      rw [hj]
      ring
    rw [div_eq_iff hn'] at h1
    exact ⟨j, by exact_mod_cast (h1.trans (mul_comm _ _))⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    push_cast
    field_simp

theorem aux_lem_7285 : AuxNs195 := by
  intro ι _ _ E θ σ u N hN
  refine ⟨fun m hm h => ?_, fun hE hC => ?_⟩
  · obtain ⟨⟨κ, e, h1⟩, h2⟩ := h
    refine ⟨⟨κ, e, fun a => ?_⟩, fun a b => ?_⟩
    · have := h1 ((m : ℤ) • a)
      simpa only [mulVec_smul, aux_eq_lem_13196 N m hm] using this
    · have := h2 ((m : ℤ) • a) ((m : ℤ) • b)
      simpa only [mulVec_smul, aux_eq_lem_13196 N m hm] using this
  · obtain ⟨-, h2⟩ := hC
    set n : ℕ := 2 * N ^ 2 with hn
    have aux_sym_1930 : 0 < n := by positivity
    have : NeZero n := ⟨aux_sym_1930.ne'⟩
    have key : ∀ a b : ι → ℤ, (n : ℤ) ∣ (u *ᵥ a) ⬝ᵥ E *ᵥ (u *ᵥ b) → (n : ℤ) ∣ a ⬝ᵥ E *ᵥ b := by
      intro a b h
      have h3 := h2 a b
      simp only [eq_of_matrix_lem_206 E N hN] at h3
      rw [(aux_iff_lem_1159 n aux_sym_1930 _).2 h, ← map_one σ] at h3
      exact (aux_iff_lem_1159 n aux_sym_1930 _).1 (σ.injective h3)
    have dvd_iff : ∀ k : ℤ, (n : ℤ) ∣ k ↔ (k : ZMod n) = 0 :=
      fun k => (ZMod.intCast_zmod_eq_zero_iff_dvd k n).symm
    have lift : ∀ w : ι → ZMod n, ∃ a : ι → ℤ, (fun i => (a i : ZMod n)) = w :=
      fun w => ⟨fun i => ((w i).val : ℤ), by funext i; simp⟩
    have aux_sym_6487 : ∀ (A : Matrix ι ι ℤ) (a : ι → ℤ),
        (fun i => ((A *ᵥ a) i : ZMod n)) = A.map (Int.cast : ℤ → ZMod n) *ᵥ fun i => (a i : ZMod n) := by
      intro A a
      funext i
      simp only [mulVec, dotProduct, Matrix.map_apply]
      push_cast
      rfl
    have aux_sym_8557 : ∀ a b : ι → ℤ, ((a ⬝ᵥ E *ᵥ b : ℤ) : ZMod n) =
        (fun i => (a i : ZMod n)) ⬝ᵥ E.map (Int.cast : ℤ → ZMod n) *ᵥ fun i => (b i : ZMod n) := by
      intro a b
      rw [← aux_sym_6487]
      simp only [dotProduct]
      push_cast
      rfl
    have h_step_7437 : IsUnit (E.map (Int.cast : ℤ → ZMod n)) := by
      rw [isUnit_iff_isUnit_det]
      have : (E.map (Int.cast : ℤ → ZMod n)).det = ((E.det : ℤ) : ZMod n) :=
        ((Int.castRingHom (ZMod n)).map_det E).symm
      rw [this]
      exact hE.map (Int.castRingHom (ZMod n))
    have inj : Function.Injective (u.map (Int.cast : ℤ → ZMod n)).mulVec := by
      intro x y hxy
      obtain ⟨a, ha⟩ := lift (x - y)
      have h0 : u.map (Int.cast : ℤ → ZMod n) *ᵥ (x - y) = 0 := by
        rw [mulVec_sub, hxy, sub_self]
      have hua : ∀ b : ι → ℤ, (n : ℤ) ∣ a ⬝ᵥ E *ᵥ b := fun b =>
        key a b (by rw [dvd_iff, aux_sym_8557, aux_sym_6487 u a, ha, h0, zero_dotProduct])
      have aux_sym_6589 : vecMul (x - y) (E.map (Int.cast : ℤ → ZMod n)) = 0 := by
        funext i
        obtain ⟨b, hb⟩ := lift (Pi.single i 1)
        have h4 := (dvd_iff _).1 (hua b)
        rw [aux_sym_8557, ha, hb, dotProduct_mulVec, dotProduct_single, mul_one] at h4
        exact h4
      exact sub_eq_zero.1 (vecMul_injective_of_isUnit h_step_7437 (by simp only [aux_sym_6589, zero_vecMul]))
    have h_step_14736 : IsUnit (u.map (Int.cast : ℤ → ZMod n)) :=
      mulVec_surjective_iff_isUnit.1 (Finite.surjective_of_injective inj)
    rw [isUnit_iff_isUnit_det,
      show (u.map (Int.cast : ℤ → ZMod n)).det = ((u.det : ℤ) : ZMod n) from
        ((Int.castRingHom (ZMod n)).map_det u).symm,
      ZMod.coe_int_isUnit_iff_isCoprime] at h_step_14736
    have hn' : ((n : ℕ) : ℤ) = 2 * (N : ℤ) ^ 2 := by rw [hn]; push_cast; rfl
    rw [hn'] at h_step_14736
    exact h_step_14736.symm

end aux_sym_2859
