module
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Metric.ZmodDistNnreal13
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Measure.MeasureZmodPrime178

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

theorem AuxNs1686.dist_le_of_zmod_log_lem_10 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (aux_sym_4153 : ∀ m μ, a m μ ≤ 1) {E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') {τ₀ T : ℝ}
    (hτ : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ τ₀) (h_step_13602 : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.aux_decl_194 P n a E) (w.aux_decl_194 P n a E') ≤ 4 * aux_sym_2300 τ₀ T := by
  unfold AuxNs1686.aux_decl_194
  split_ifs with h7
  · rw [(w.core P).aux_lem_6748.dist_eq]
    have hm := Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) ha (ϱ := 1) (fun μ _ => aux_sym_4153 0 μ) hE h_step_42058
    have h_step_46249 : Loc fun ω => E ω - E' ω := by
      obtain ⟨I, hI⟩ := hE.1
      obtain ⟨I', hI'⟩ := h_step_42058.1
      refine ⟨I ∪ I', fun x y hxy => ?_⟩
      have h1 := hI fun i hi => hxy i (by simp [hi])
      have h2 := hI' fun i hi => hxy i (by simp [hi])
      show E x - E' x = E y - E' y
      rw [h1, h2]
    have hpr : (aux_sym_297 fun ω => E ω - E' ω ≠ 0) = aux_sym_297 fun ω => E ω ≠ E' ω := by
      congr 1
      funext ω
      exact propext sub_ne_zero
    have hF := log_card_le_lem_33 h_step_46249 (0 : ZMod ((P : ℕ) ^ n))
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    have aux_sym_5293 : 0 ≤ aux_sym_297 fun ω => E ω ≠ E' ω := measureReal_nonneg
    have hb : Real.binEntropy (aux_sym_297 fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨aux_sym_5293, by linarith⟩ ⟨aux_sym_5293.trans hτ, by linarith⟩ hτ
    have aux_sym_5417 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (aux_sym_297 fun ω => E ω ≠ E' ω) * (n * Real.log P) ≤ τ₀ * T :=
      mul_le_mul hτ hT aux_sym_5417 (aux_sym_5293.trans hτ)
    calc dist (zmodPrimeNnrealDef_6 (w.sys P h7) n a E) (zmodPrimeNnrealDef_6 (w.sys P h7) n a E')
        ≤ 4 * ((1 : ℝ≥0) : ℝ) * √(H fun ω => E ω - E' ω) := hm
      _ ≤ 4 * aux_sym_2300 τ₀ T := by
        rw [NNReal.coe_one, mul_one, aux_sym_2300]
        gcongr
        linarith
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem AuxNs1686.AuxNs5963.aux_sym_1710 {ω : AuxNs26} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} {x : w.A.M.F} {e τ τ' ε T : ℝ} (h : w.AuxNs5963 ω n a X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 τ E (aux_sym_1850 X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.AuxNs5963 ω n a X x (e + 4 * aux_sym_2300 (τ + τ') T) τ' ε := by
  unfold AuxNs1686.AuxNs5963 at h ⊢
  refine AuxNs26.AuxNs6603.mono ω h le_rfl fun P hP hQ E' h_step_42058 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.dist_le_of_zmod_log_lem_10 P ha aux_sym_4153 hE.aux_sym_4795 h_step_42058.aux_sym_4795 (hE.aux_lem_22193 h_step_42058) hτ (hT P hP)
  calc dist (w.A.auxDef_6224 P x) (w.aux_decl_194 P n a E')
      ≤ dist (w.A.auxDef_6224 P x) (w.aux_decl_194 P n a E) + dist (w.aux_decl_194 P n a E) (w.aux_decl_194 P n a E') := dist_triangle _ _ _
    _ ≤ e + 4 * aux_sym_2300 (τ + τ') T := add_le_add (hQ E hE) hd

end aux_sym_9833
