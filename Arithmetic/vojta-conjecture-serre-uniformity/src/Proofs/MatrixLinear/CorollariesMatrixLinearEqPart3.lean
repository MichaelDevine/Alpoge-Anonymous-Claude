module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part2
import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem matrix_linear_eq_zero_of_has_sum_lem_2 {a : ℕ → ℂ}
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

private theorem CoreArithmeticNs320.combinatorics_graph_le_lem_1884 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : CoreArithmeticNs320 F A c) (B : ℕ) :
    CoreArithmeticNs320 F (A + B) c := by
  intro X
  obtain ⟨⟨hd, hs⟩, polynomial_rings_le_of_mvpoly_poly_lem_152, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m hm => polynomial_rings_le_of_mvpoly_poly_lem_152 m (by push_cast at hm; omega), hcong⟩
  set q := Function.Periodic.qParam (p : ℝ) τ
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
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

theorem CoreArithmeticNs320.coeff_eq_of_mvpoly_poly_lem_10 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A A' : ℕ} {c c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (h : CoreArithmeticNs320 F A c) (h' : CoreArithmeticNs320 F A' c') : c = c' := by
  have e1 := h.combinatorics_graph_le_lem_1884 A'
  have e2 := h'.combinatorics_graph_le_lem_1884 A
  rw [Nat.add_comm A' A] at e2
  funext m X
  obtain ⟨⟨-, hs⟩, polynomial_rings_le_of_mvpoly_poly_lem_152, -⟩ := e1 X
  obtain ⟨⟨-, hs'⟩, h_eq_hyp_1262, -⟩ := e2 X
  have hd : (fun k : ℕ => c ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X - c' ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X) = 0 :=
    matrix_linear_eq_zero_of_has_sum_lem_2 fun τ => by
      simpa [sub_mul] using (hs τ).sub (hs' τ)
  by_cases hm : m < -((A + A' : ℕ) : ℤ)
  · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 m hm, h_eq_hyp_1262 m hm]
  · have := congr_fun hd (m + ((A + A' : ℕ) : ℤ)).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.mp this

private theorem matrix_linear_eq_of_matrix_zmod_lem_64 (f g : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_8 (fun Y => f Y + g Y) X = matrixZmodDef_8 f X + matrixZmodDef_8 g X := by
  simp only [matrixZmodDef_8, mul_add, Finset.sum_add_distrib]

private theorem matrix_linear_eq_of_matrix_zmod_lem_62 (a : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_8 (fun Y => a * f Y) X = a * matrixZmodDef_8 f X := by
  simp only [matrixZmodDef_8, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

private theorem matrix_linear_prop_lem_2288 :
    CoreArithmeticNs320 (p := p) (fun _ _ => 0) 0 (fun _ _ => 0) := fun _ =>
  ⟨⟨mdifferentiable_const, fun τ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem CoreArithmeticNs320.add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : CoreArithmeticNs320 F A c)
    (hG : CoreArithmeticNs320 G A d) :
    CoreArithmeticNs320 (fun X τ => F X τ + G X τ) A (fun m X => c m X + d m X) := by
  intro X
  obtain ⟨⟨val_fld_1424, val_fld_2760⟩, val_fld_6084, val_fld_4034⟩ := hF X
  obtain ⟨⟨val_fld_2938, val_fld_4718⟩, val_fld_4290, val_fld_2790⟩ := hG X
  refine ⟨⟨val_fld_1424.add val_fld_2938, fun τ => ?_⟩, fun m hm => by simp [val_fld_6084 m hm, val_fld_4290 m hm],
    fun m hm => by simp [val_fld_4034 m hm, val_fld_2790 m hm]⟩
  simpa [add_mul, mul_add] using (val_fld_2760 τ).add (val_fld_4718 τ)

private theorem CoreArithmeticNs320.artin_galois_eq_lem_112 {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A B : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : CoreArithmeticNs320 F A c)
    (hG : CoreArithmeticNs320 G B d) :
    CoreArithmeticNs320 (fun X τ => F X τ + G X τ) (A + B) (fun m X => c m X + d m X) := by
  have hG' := hG.combinatorics_graph_le_lem_1884 A
  rw [Nat.add_comm] at hG'
  exact (hF.combinatorics_graph_le_lem_1884 B).add hG'

private theorem CoreArithmeticNs320.sum_mem_lem_8 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : CoreArithmeticNs320 F A c) (a : ℂ) :
    CoreArithmeticNs320 (fun X τ => a * F X τ) A (fun m X => a * c m X) := by
  intro X
  obtain ⟨⟨val_fld_1424, val_fld_2760⟩, val_fld_6084, val_fld_4034⟩ := hF X
  refine ⟨⟨mdifferentiable_const.mul val_fld_1424, fun τ => ?_⟩, fun m hm => by simp [val_fld_6084 m hm],
    fun m hm => by simp [val_fld_4034 m hm]⟩
  simpa [mul_assoc, mul_left_comm] using (val_fld_2760 τ).mul_left a

private theorem matrix_zmod_prop_lem_6 :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F 0 :=
  ⟨fun _ _ => 0, ⟨⟨⟨0, _, matrix_linear_prop_lem_2288⟩, fun X τ => by simp [matrixZmodDef_8]⟩,
    0, 1, _, one_pos, matrix_linear_prop_lem_2288, fun _ _ => ⟨0, by simp⟩⟩,
    0, _, matrix_linear_prop_lem_2288, fun _ _ => by simp⟩

private theorem matrix_linear_exists_of_matrix_zmod_lem_2 {P P' : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P)
    (hP' : ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P') :
    ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F (P + P') := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  obtain ⟨F', ⟨⟨⟨A', c', hc'⟩, hS'⟩, B', d', e', hd', matrix_linear_eq_zero_lem_1192, h_lt_hyp_420⟩, C', f', hf', h_eq_hyp_2212⟩ := hP'
  refine ⟨fun X τ => F X τ + F' X τ, ⟨⟨⟨_, _, hc.artin_galois_eq_lem_112 hc'⟩, fun X τ => ?_⟩,
    B + B', d * d', _, Nat.mul_pos hd hd', he.artin_galois_eq_lem_112 matrix_linear_eq_zero_lem_1192, fun m X => ?_⟩,
    _, _, hf.artin_galois_eq_lem_112 hf', fun m X => ?_⟩
  · show F X (ModularGroup.S • τ) + F' X (ModularGroup.S • τ) =
      matrixZmodDef_8 (fun Y => F Y τ + F' Y τ) X
    rw [hS, hS', matrix_linear_eq_of_matrix_zmod_lem_64]
  · obtain ⟨z, hz⟩ := hed m X
    obtain ⟨z', hz'⟩ := h_lt_hyp_420 m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    refine ⟨z * d' + z' * d, ?_⟩
    rw [hz, hz']
    push_cast
    field_simp
  · simp [hfP m X, h_eq_hyp_2212 m X]

private theorem matrix_linear_exists_of_matrix_zmod_lem_6 (r : ℚ) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P) :
    ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F (r • P) := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  refine ⟨fun X τ => (r : ℂ) * F X τ, ⟨⟨⟨_, _, hc.sum_mem_lem_8 (r : ℂ)⟩, fun X τ => ?_⟩,
    B, d * r.den, _, Nat.mul_pos hd r.den_pos, he.sum_mem_lem_8 (r : ℂ), fun m X => ?_⟩,
    _, _, hf.sum_mem_lem_8 (r : ℂ), fun m X => ?_⟩
  · show (r : ℂ) * F X (ModularGroup.S • τ) = matrixZmodDef_8 (fun Y => (r : ℂ) * F Y τ) X
    rw [hS, matrix_linear_eq_of_matrix_zmod_lem_62]
  · obtain ⟨z, hz⟩ := hed m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.num * z, ?_⟩
    rw [hz, Rat.cast_def]
    push_cast
    field_simp
  · simp [hfP m X]

theorem matrix_linear_iff_of_matrix_zmod_lem_4 {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} :
    P ∈ IsSubmoduleMatrixAbsExistsPred4 p ↔ ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P := by
  refine ⟨fun hP => ?_, fun hP => Submodule.subset_span hP⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact matrix_zmod_prop_lem_6
  | add x y _ _ hx hy => exact matrix_linear_exists_of_matrix_zmod_lem_2 hx hy
  | smul r x _ hx => exact matrix_linear_exists_of_matrix_zmod_lem_6 r hx

end Corollaries
