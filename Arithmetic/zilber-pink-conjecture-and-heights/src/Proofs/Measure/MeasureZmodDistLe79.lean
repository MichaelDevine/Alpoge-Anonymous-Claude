module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasureZmodPrime178
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686)

theorem aux_le_lem_6681 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem AuxNs1686.eq_of_zmod_nnreal_lem_52 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    (P : Nat.Primes) {Δ : Type} {V : aux_sym_1797 → Δ} (hV : Loc V) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E)
    (hi : Indep E V) (κ : Δ → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_194 P n a (fun ω => E ω + κ (V ω)) ⊞₂ aux_sym_9505 (w.A.res P) V = w.aux_decl_194 P n a E ⊞₂ aux_sym_9505 (w.A.res P) V := by
  unfold AuxNs1686.aux_decl_194
  split_ifs with h7
  · rw [← (w.core P).aux_eq_lem_12468 hV, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
    congr 1
    have h := Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => aux_sym_4153 0 μ) hE hi
    simpa only [one_smul] using h
  · rfl

theorem AuxNs1686.dist_le_lem_364 {x x' : w.A.M.F} {R R' B B' e e' δ S K : ℝ} (hx : w.aux_sym_49 x R B e)
    (hx' : w.aux_sym_49 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : AuxNs26) :
    ω.AuxNs6603 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
      dist (w.A.auxDef_6224 P (x ⊞₂ x')) (w.A.auxDef_6224 P x ⊞₂ w.A.auxDef_6224 P x') ≤ 2 * (e + e' + 4 * δ) + √(8 * S * K) := by
  obtain ⟨y, z, hy, hz, -, -, -, h_step_50292⟩ := w.dist_le_lem_28 hx hx' hδ hS hS'
  refine (h_step_50292 ω K hK).mono ω le_rfl fun P _ hP => ?_
  have h1 : dist (w.A.auxDef_6224 P (x ⊞₂ x')) (w.A.auxDef_6224 P (y ⊞₂ z)) ≤ e + e' + 4 * δ := by
    refine (w.dist_le_lem_162 P _ _).trans ((dist_lem_19 _ _ _ _).trans ?_)
    rw [dist_comm x y, dist_comm x' z]
    linarith
  have h2 : dist (w.A.auxDef_6224 P (y ⊞₂ z)) (w.A.auxDef_6224 P y ⊞₂ w.A.auxDef_6224 P z) ≤ √(8 * S * K) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hP.1)
  have h3 : dist (w.A.auxDef_6224 P y ⊞₂ w.A.auxDef_6224 P z) (w.A.auxDef_6224 P x ⊞₂ w.A.auxDef_6224 P x') ≤ e + e' + 4 * δ := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    have := w.dist_le_lem_162 P y x
    have := w.dist_le_lem_162 P z x'
    linarith
  calc _ ≤ _ := dist_triangle4 _ (w.A.auxDef_6224 P (y ⊞₂ z)) (w.A.auxDef_6224 P y ⊞₂ w.A.auxDef_6224 P z) _
    _ ≤ _ := by linarith

theorem aux_le_lem_10688 {X Λ A : ℝ} (hX : 10 ^ 4 ≤ X) (hA : A ≤ 10 ^ 13 * X ^ 9) (hΛ : X ^ 20 ≤ Λ) :
    A / Λ ≤ 1 / 10 := by
  have h_step_54353 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (pow_pos h_step_54353 20) hΛ
  have h_step_11541 : (10 : ℝ) ^ 14 ≤ X ^ 11 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 11)
  rw [div_le_iff₀ h_step_24673]
  have : 10 * A ≤ X ^ 20 := by
    calc 10 * A ≤ 10 * (10 ^ 13 * X ^ 9) := by linarith
      _ = 10 ^ 14 * X ^ 9 := by ring
      _ ≤ X ^ 11 * X ^ 9 := mul_le_mul_of_nonneg_right h_step_11541 (by positivity)
      _ = X ^ 20 := by ring
  linarith

end aux_sym_9833
