module
public import Proofs.MvPolynomial.MvpolyPolyMatrix105
import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem eq_zero_of_complex_lem_65 {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam (p : ℝ) τ ^ n) 0) : a = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : cuspFunction (p : ℝ) (0 : ℍ → ℂ) = 0 := by
    funext z
    simp only [cuspFunction, Function.Periodic.cuspFunction, Pi.zero_apply]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Function.update_self]
      exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
    · rw [Function.update_of_ne hz]
      rfl
  have han : AnalyticAt ℂ (cuspFunction (p : ℝ) (0 : ℍ → ℂ)) 0 := by
    rw [h0]
    exact analyticAt_const
  have H := hasFPowerSeriesOnBall_cuspFunction (f := (0 : ℍ → ℂ)) (c := a) hp han
    (by simpa [smul_eq_mul] using h)
  rw [h0] at H
  have H0 := H.hasFPowerSeriesAt.eq_zero
  funext m
  have hm := congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff m) H0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  exact hm.trans (by simp [FormalMultilinearSeries.coeff])

private theorem AuxNs596.of_complex_lem_537 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : AuxNs596 F A c) (B : ℕ) :
    AuxNs596 F (A + B) c := by
  intro X
  obtain ⟨⟨hd, hs⟩, aux_sym_8976, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m hm => aux_sym_8976 m (by push_cast at hm; omega), hcong⟩
  set q := Function.Periodic.qParam (p : ℝ) τ
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [aux_sym_8976 _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  have h2 : HasSum (fun n : ℕ => c (((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ (n + B))
      (q ^ (A + B) * F X τ - ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i) := by
    rw [hz, sub_zero]
    convert (hs τ).mul_left (q ^ B) using 1
    · funext n
      have e : ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A := by push_cast; ring
      rw [e, pow_add]
      ring
    · ring
  exact (hasSum_nat_add_iff' B).mp h2

theorem AuxNs596.aux_sym_213 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A A' : ℕ} {c c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (h : AuxNs596 F A c) (h' : AuxNs596 F A' c') : c = c' := by
  have e1 := h.of_complex_lem_537 A'
  have e2 := h'.of_complex_lem_537 A
  rw [Nat.add_comm A' A] at e2
  funext m X
  obtain ⟨⟨-, hs⟩, aux_sym_8976, -⟩ := e1 X
  obtain ⟨⟨-, hs'⟩, h_step_7295, -⟩ := e2 X
  have hd : (fun k : ℕ => c ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X - c' ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X) = 0 :=
    eq_zero_of_complex_lem_65 fun τ => by
      simpa [sub_mul] using (hs τ).sub (hs' τ)
  by_cases hm : m < -((A + A' : ℕ) : ℤ)
  · rw [aux_sym_8976 m hm, h_step_7295 m hm]
  · have := congr_fun hd (m + ((A + A' : ℕ) : ℤ)).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.mp this

private theorem eq_of_matrix_zmod_lem_98 (f g : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodComplexDef_13 (fun Y => f Y + g Y) X = matrixZmodComplexDef_13 f X + matrixZmodComplexDef_13 g X := by
  simp only [matrixZmodComplexDef_13, mul_add, Finset.sum_add_distrib]

private theorem eq_of_matrix_zmod_lem_95 (a : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodComplexDef_13 (fun Y => a * f Y) X = a * matrixZmodComplexDef_13 f X := by
  simp only [matrixZmodComplexDef_13, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

private theorem aux_lem_29853 :
    AuxNs596 (p := p) (fun _ _ => 0) 0 (fun _ _ => 0) := fun _ =>
  ⟨⟨mdifferentiable_const, fun τ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem AuxNs596.add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : AuxNs596 F A c)
    (hG : AuxNs596 G A d) :
    AuxNs596 (fun X τ => F X τ + G X τ) A (fun m X => c m X + d m X) := by
  intro X
  obtain ⟨⟨aux_sym_2568, aux_sym_4641⟩, aux_sym_9959, aux_sym_6735⟩ := hF X
  obtain ⟨⟨aux_sym_4939, aux_sym_7803⟩, aux_sym_7114, aux_sym_4670⟩ := hG X
  refine ⟨⟨aux_sym_2568.add aux_sym_4939, fun τ => ?_⟩, fun m hm => by simp [aux_sym_9959 m hm, aux_sym_7114 m hm],
    fun m hm => by simp [aux_sym_6735 m hm, aux_sym_4670 m hm]⟩
  simpa [add_mul, mul_add] using (aux_sym_4641 τ).add (aux_sym_7803 τ)

private theorem AuxNs596.aux_lem_541 {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A B : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : AuxNs596 F A c)
    (hG : AuxNs596 G B d) :
    AuxNs596 (fun X τ => F X τ + G X τ) (A + B) (fun m X => c m X + d m X) := by
  have hG' := hG.of_complex_lem_537 A
  rw [Nat.add_comm] at hG'
  exact (hF.of_complex_lem_537 B).add hG'

private theorem AuxNs596.aux_lem_188 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : AuxNs596 F A c) (a : ℂ) :
    AuxNs596 (fun X τ => a * F X τ) A (fun m X => a * c m X) := by
  intro X
  obtain ⟨⟨aux_sym_2568, aux_sym_4641⟩, aux_sym_9959, aux_sym_6735⟩ := hF X
  refine ⟨⟨mdifferentiable_const.mul aux_sym_2568, fun τ => ?_⟩, fun m hm => by simp [aux_sym_9959 m hm],
    fun m hm => by simp [aux_sym_6735 m hm]⟩
  simpa [mul_assoc, mul_left_comm] using (aux_sym_4641 τ).mul_left a

private theorem matrix_zmod_exists_lem :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, AuxNs6511 F ∧ AuxNs2393 F 0 :=
  ⟨fun _ _ => 0, ⟨⟨⟨0, _, aux_lem_29853⟩, fun X τ => by simp [matrixZmodComplexDef_13]⟩,
    0, 1, _, one_pos, aux_lem_29853, fun _ _ => ⟨0, by simp⟩⟩,
    0, _, aux_lem_29853, fun _ _ => by simp⟩

private theorem exists_of_matrix_zmod_lem_2 {P P' : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, AuxNs6511 F ∧ AuxNs2393 F P)
    (hP' : ∃ F, AuxNs6511 F ∧ AuxNs2393 F P') :
    ∃ F, AuxNs6511 F ∧ AuxNs2393 F (P + P') := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  obtain ⟨F', ⟨⟨⟨A', c', hc'⟩, hS'⟩, B', d', e', hd', aux_sym_7719, h_step_10810⟩, C', f', hf', h_step_12800⟩ := hP'
  refine ⟨fun X τ => F X τ + F' X τ, ⟨⟨⟨_, _, hc.aux_lem_541 hc'⟩, fun X τ => ?_⟩,
    B + B', d * d', _, Nat.mul_pos hd hd', he.aux_lem_541 aux_sym_7719, fun m X => ?_⟩,
    _, _, hf.aux_lem_541 hf', fun m X => ?_⟩
  · show F X (ModularGroup.S • τ) + F' X (ModularGroup.S • τ) =
      matrixZmodComplexDef_13 (fun Y => F Y τ + F' Y τ) X
    rw [hS, hS', eq_of_matrix_zmod_lem_98]
  · obtain ⟨z, hz⟩ := hed m X
    obtain ⟨z', hz'⟩ := h_step_10810 m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    refine ⟨z * d' + z' * d, ?_⟩
    rw [hz, hz']
    push_cast
    field_simp
  · simp [hfP m X, h_step_12800 m X]

private theorem exists_of_matrix_zmod_lem_4 (r : ℚ) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, AuxNs6511 F ∧ AuxNs2393 F P) :
    ∃ F, AuxNs6511 F ∧ AuxNs2393 F (r • P) := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  refine ⟨fun X τ => (r : ℂ) * F X τ, ⟨⟨⟨_, _, hc.aux_lem_188 (r : ℂ)⟩, fun X τ => ?_⟩,
    B, d * r.den, _, Nat.mul_pos hd r.den_pos, he.aux_lem_188 (r : ℂ), fun m X => ?_⟩,
    _, _, hf.aux_lem_188 (r : ℂ), fun m X => ?_⟩
  · show (r : ℂ) * F X (ModularGroup.S • τ) = matrixZmodComplexDef_13 (fun Y => (r : ℂ) * F Y τ) X
    rw [hS, eq_of_matrix_zmod_lem_95]
  · obtain ⟨z, hz⟩ := hed m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.num * z, ?_⟩
    rw [hz, Rat.cast_def]
    push_cast
    field_simp
  · simp [hfP m X]

theorem iff_of_matrix_zmod_lem_5 {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} :
    P ∈ matrixSubmoduleZmodDef_2 p ↔ ∃ F, AuxNs6511 F ∧ AuxNs2393 F P := by
  refine ⟨fun hP => ?_, fun hP => Submodule.subset_span hP⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact matrix_zmod_exists_lem
  | add x y _ _ hx hy => exact exists_of_matrix_zmod_lem_2 hx hy
  | smul r x _ hx => exact exists_of_matrix_zmod_lem_4 r hx

end AuxNs3019
