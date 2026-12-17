import Proofs.Submodule.FinrankSubmoduleSum

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

namespace index

variable {N : Type} [AddCommGroup N] [Module ℚ N]

lemma aux_lem_238 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B (r • x) y = (r : ℝ) * B x y := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

lemma aux_eq_lem_121 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B x (r • y) = (r : ℝ) * B x y := by
  rw [map_smul, Rat.smul_def]

lemma aux_eq_lem_74 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (z x y : N) :
    B z (x + r • y) = B z x + (r : ℝ) * B z y := by
  rw [map_add, aux_eq_lem_121]

lemma eq_of_linear_map_lem_80 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ D D', B D D' = B D' D) (r : ℚ) (x y : N) :
    B (x + r • y) (x + r • y) = B x x + 2 * (r : ℝ) * B x y + (r : ℝ) ^ 2 * B y y := by
  simp only [map_add, LinearMap.add_apply, aux_lem_238, aux_eq_lem_121]
  rw [hs y x]
  ring

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] (Z : AuxNs4519 K W N)

lemma aux_sym_1729 (aux_sym_5944 : Z.AuxNs263) : 0 < Z.B Z.f Z.H := by
  rcases aux_sym_5944.aux_sym_5331.2.lt_or_eq with h | h
  · exact h
  · have := aux_sym_5944.aux_sym_5093 Z.H h.symm
    linarith [aux_sym_5944.aux_sym_5331.1]

lemma aux_sym_527 (aux_sym_5944 : Z.AuxNs263) (s : ℝ) (hs : 0 ≤ s) (D : N) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2 := by
  have he := aux_sym_1729 Z aux_sym_5944
  obtain ⟨t, ht⟩ := aux_sym_5944.rat D
  obtain ⟨p, hp⟩ := aux_sym_5944.rat Z.H
  have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact he.ne'
  set r : ℚ := t / p with hr
  have aux_sym_6778 : (t : ℝ) = (r : ℝ) * p := by
    rw [hr, Rat.cast_div]; field_simp
  have hf : Z.B Z.f (D + (-r) • Z.H) = 0 := by
    rw [aux_eq_lem_74, ht, hp, aux_sym_6778]; push_cast; ring
  have ha := aux_sym_5944.aux_sym_5093 _ hf
  rw [eq_of_linear_map_lem_80 Z.B aux_sym_5944.symm] at ha
  have hb := aux_eq_lem_74 Z.B (-r) Z.H D Z.H
  rw [aux_sym_5944.symm D Z.H] at ha
  rw [ht, aux_sym_6778, ← hp]
  push_cast at ha
  have hh : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [aux_sym_5944.aux_sym_5331.1]
  nlinarith [sq_nonneg (Z.B Z.H D - r * Z.B Z.H Z.H - r * s * Z.B Z.f Z.H),
    mul_nonneg hh (by linarith : 0 ≤ -(Z.B D D + 2 * (-(r : ℝ)) * Z.B Z.H D
      + (-(r : ℝ)) ^ 2 * Z.B Z.H Z.H))]

lemma aux_decl_194 (aux_sym_5944 : Z.AuxNs263) (P D : N) (hP : 0 < Z.B P P) (hfP : 0 < Z.B Z.f P)
    (hD : 0 < Z.B D D) (h_step_49761 : 0 ≤ Z.B P D) : 0 < Z.B Z.f D := by
  obtain ⟨t, ht⟩ := aux_sym_5944.rat D
  obtain ⟨p, hp⟩ := aux_sym_5944.rat P
  rcases lt_trichotomy (Z.B Z.f D) 0 with h | h | h
  · have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact hfP.ne'
    set r : ℚ := -t / p with hr
    have hrp : (r : ℝ) * p = -t := by rw [hr, Rat.cast_div]; field_simp; push_cast; ring
    have hr0 : 0 < (r : ℝ) := by
      rw [hr, Rat.cast_div]; push_cast
      exact div_pos (by rw [← ht]; linarith) (by rw [← hp]; exact hfP)
    have hf : Z.B Z.f (D + r • P) = 0 := by
      rw [aux_eq_lem_74, ht, hp]; linarith
    have hE := aux_sym_5944.aux_sym_5093 _ hf
    rw [eq_of_linear_map_lem_80 Z.B aux_sym_5944.symm, aux_sym_5944.symm D P] at hE
    nlinarith [mul_pos hr0 hr0, mul_nonneg hr0.le h_step_49761]
  · have := aux_sym_5944.aux_sym_5093 D h
    linarith
  · exact h

lemma aux_le_lem_10462 (aux_sym_5944 : Z.AuxNs263) (D : N) : 0 ≤ q Z D := by
  have := aux_sym_527 Z aux_sym_5944 0 le_rfl D
  unfold q
  simp only [mul_zero, zero_mul, add_zero] at this
  linarith

def aux_sym_5331 (x y : N) : ℝ := Z.B Z.H x * Z.B Z.H y - Z.B Z.H Z.H * Z.B x y

lemma aux_lem_21772 (aux_sym_5944 : Z.AuxNs263) (r : ℚ) (x y : N) :
    q Z (x + r • y) = q Z y * ((r : ℝ) * r) + 2 * aux_sym_5331 Z x y * r + q Z x := by
  unfold q aux_sym_5331
  rw [eq_of_linear_map_lem_80 Z.B aux_sym_5944.symm, aux_eq_lem_74]
  ring

lemma aux_sym_13 (aux_sym_5944 : Z.AuxNs263) (x y : N) : aux_sym_5331 Z x y ^ 2 ≤ q Z x * q Z y := by
  have key : ∀ r : ℝ, 0 ≤ q Z y * (r * r) + 2 * aux_sym_5331 Z x y * r + q Z x := by
    intro r
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro a
      rw [← aux_lem_21772 Z aux_sym_5944]
      exact aux_le_lem_10462 Z aux_sym_5944 _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma aux_le_lem_5070 (aux_sym_5944 : Z.AuxNs263) (x y : N) (u v : ℝ) (hu : 0 ≤ u) (aux_sym_6589 : 0 ≤ v)
    (hx : q Z x ≤ u ^ 2) (hy : q Z y ≤ v ^ 2) : q Z (x + y) ≤ (u + v) ^ 2 := by
  have e := aux_lem_21772 Z aux_sym_5944 1 x y
  simp only [one_smul, Rat.cast_one, mul_one] at e
  have hc := aux_sym_13 Z aux_sym_5944 x y
  have hxy : q Z x * q Z y ≤ u ^ 2 * v ^ 2 :=
    mul_le_mul hx hy (aux_le_lem_10462 Z aux_sym_5944 y) (sq_nonneg u)
  have huv : 0 ≤ u * v := mul_nonneg hu aux_sym_6589
  have hb : aux_sym_5331 Z x y ≤ u * v := by
    rcases le_or_gt (aux_sym_5331 Z x y) (u * v) with h | h
    · exact h
    · nlinarith
  rw [e]
  nlinarith

lemma aux_sym_39 (aux_sym_5944 : Z.AuxNs263) : ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2 := by
  intro m
  induction m with
  | zero => intro D b _; simp [q]
  | succ m ih =>
    intro D b hb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact aux_le_lem_5070 Z aux_sym_5944 _ _ _ _ (hb 0).1
      (Finset.sum_nonneg fun i _ => (hb i.succ).1) (hb 0).2
      (ih (fun i => D i.succ) (fun i => b i.succ) fun i => hb i.succ)

end index

theorem index : AuxNs1440 := by
  intro K W N _ _ _ _ _ Z aux_sym_5944
  exact ⟨index.aux_sym_1729 Z aux_sym_5944, index.aux_sym_527 Z aux_sym_5944, index.aux_decl_194 Z aux_sym_5944, index.aux_sym_39 Z aux_sym_5944⟩

end aux_sym_5167.AuxNs6225.aux_sym_25
