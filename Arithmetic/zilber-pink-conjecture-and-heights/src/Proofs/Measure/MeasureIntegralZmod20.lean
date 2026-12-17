module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureMatrixDetLe11
public import Proofs.ZMod.AlgHomZmodPrime4
public import Proofs.Measure.MeasureZmodPrime153
public import Proofs.Measure.MeasureZmodPrime188

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime]

theorem integral_of_nnreal_lem (k : ℕ) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * nnreal_aux_2 k f μ ∂measureEnnrealDef p) -
        (k : ℝ) ^ 2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ) ^ 2 ∂measureEnnrealDef p + ∫ μ, ((f - nnreal_aux_2 k f) μ : ℝ) ^ 2 ∂measureEnnrealDef p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (nnreal_aux_2 k f μ : ℝ) - f μ) :=
  AuxNs5807.integral_of_nnreal_lem_3 k hf

variable {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)

theorem zmod_dist_le_lem_25 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_step_28272 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂))
    (s : ℤ) :
    dist (aux_sym_5944 p (AuxNs284.aux_sym_118 k) (fun v => D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p :=
  AuxNs5807.zmod_dist_le_lem_16 D hk hkp hf hfμ hhi h_step_28272 he s

omit [W.IsDense] in
theorem aux_eq_lem_13200 {k : ℕ} (hkp : k ≤ p) (E : aux_sym_10033.AuxStruct29 W.M k)
    (hg : ∀ v, E.g v = aux_sym_9362 _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) :
    (E.h W.mass).aux_sym_347 ((s : aux_sym_7932 p), 1) = aux_sym_5944 p (AuxNs284.aux_sym_118 k) E.z s :=
  (aux_eq_lem_16577 p (AuxNs284.aux_injective_lem_112 (aux_sym_7932 p) p hkp) W.mass E
    (fun v => (hg v).trans (AuxNs284.aux_eq_lem_4456 (aux_sym_7932 p) v)) s).symm

omit [W.IsDense] in
theorem dist_sum_le_lem_29 (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : aux_sym_10033.AuxStruct29 W.M k)
    (hg : ∀ v, E.g v = aux_sym_9362 _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).aux_sym_347 ((s : aux_sym_7932 p), 1)) (c.aux_decl_62 (aux_sym_5944 p (AuxNs284.aux_sym_118 k) x s)) ≤
      ∑ v, dist (E.z v) (c.aux_decl_62 (x v)) := by
  have hc := AuxNs284.aux_injective_lem_112 (aux_sym_7932 p) p hkp
  have h : c.aux_decl_62 (aux_sym_5944 p (AuxNs284.aux_sym_118 k) x s) = aux_sym_5944 p (AuxNs284.aux_sym_118 k) (fun v => c.aux_decl_62 (x v)) s :=
    (aux_eq_lem_5917 p hc c.φ (c.aux_sym_6360 Unit) x s).symm
  rw [aux_eq_lem_13200 hkp E hg s, h]
  exact dist_sum_le_lem_22 p hc _ _ s

end aux_sym_9833
