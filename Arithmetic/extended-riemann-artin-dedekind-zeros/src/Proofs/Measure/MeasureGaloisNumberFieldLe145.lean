module

public import Proofs.Measure.MeasureGaloisNumberField155
public import Proofs.Measure.MeasureGaloisNumberFieldLe301
public import Proofs.Measure.MeasureGaloisNumberFieldBijective2
public import Proofs.Measure.MeasureGaloisNumberFieldEq113

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5805

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_zmod_le_of_nnreal_lem {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0)
    (hA : AuxNs2219 ω S n fun _ (ν : κ × Fin (r + 1) × w.D) => A ν.1 ν.2.1)
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_step_19041 : q₃ = q₂ * m) (h_step_34892 : aux_sym_6058 ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_step_12836 : AuxNs2627 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃)
    (v : ℤ) (aux_sym_6589 : 1 ≤ v ∧ v ≤ 3) (Z : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D q₂)
    (U : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D m) (hZU : AuxNs2909 (aux_sym_352 (fun o ν => Z ν o) fun o ν => U ν o))
    (aux_sym_8534 : aux_sym_788) (h_step_23733 : aux_sym_8534.Is fun o ν => U ν o) (hoff : aux_sym_8534.auxDef_7216 fun o ν => Z ν o) (ϱ : ℝ≥0)
    (h_step_1873 : (ϱ : ℝ) ≤ S) (h_step_2350 : ∀ P ∈ ω.S, ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E' : κ × Fin (r + 1) × w.D → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      aux_sym_9833.AuxNs1163 (aux_sym_358 S) E' (fun ν => aux_sym_4249.aux_sym_1256.aux_sym_1850 (aux_sym_3168 w q₂ m q₃ v Z U ν)) ∧
      ∀ E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
        w.algHomZmodDef_5 P n (aux_sym_358 S) E (fun ν => w.algHomDef_175 1 (Z ν)) →
        dist (aux_sym_10207.AuxNs214.aux_sym_314 (w.A.res P) aux_sym_8534 ϱ (w.aux_sym_345.aux_decl_413 P n (fun ν => A ν.1 ν.2.1) E'))
          (algHomZmodNnrealDef w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := by
  classical
  obtain ⟨hSt, h_step_15435, h_step_38524⟩ := hA
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  obtain ⟨F₀, Q, ψ, h_step_7463, hX, hH⟩ := AuxNs1163.zmod_le_lem hreg h_step_19041 h_step_34892 hm h_step_12836 v aux_sym_6589 Z U hZU hP
  refine ⟨_, hH, fun E hE => ?_⟩
  have h1 := MeasureGaloisNs10.zmod_dist_le_of_nnreal_lem_12 hreg h_step_19041 h_step_15435 h_step_34892 h_step_12836 v Z U hZU aux_sym_8534 h_step_23733 hoff hP F₀ Q h_step_7463 hX A
    (hSt P hP).1 ϱ h_step_1873 (h_step_2350 P hP) ψ
  have h2 := aux_sym_2427.zmod_dist_le_of_alg_hom_lem hreg hcard h_step_34892 hP (h_step_38524 P hP) Z F₀ Q U h_step_7463 hX v A (hSt P hP).1 ϱ h_step_1873
    (h_step_2350 P hP) E hE
  have hS0 : (0 : ℝ) < S := by linarith
  have aux_sym_6595 : S ^ (-5 : ℝ) = (S ^ 5)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h_step_28134 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h4 : (14 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 4]
  have h_step_17503 : (S ^ 13)⁻¹ ≤ (S ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hfin : 7 * (S ^ 5)⁻¹ ≤ 1 / (2 * S) := by
    rw [show S ^ 5 = S * S ^ 4 by ring, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hS0.le]
  refine le_trans (dist_triangle _ _ _) (le_trans (add_le_add h1 h2) ?_)
  rw [aux_sym_6595, h_step_28134]
  linarith

end aux_sym_10207.AuxNs214.AuxNs5805
