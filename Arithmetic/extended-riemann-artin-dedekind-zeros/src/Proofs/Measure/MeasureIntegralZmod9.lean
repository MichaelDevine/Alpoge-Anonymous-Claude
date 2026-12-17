module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasurableMeasureSubgroup2
public import Proofs.Measure.MeasureZmodPrimeEq39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

def nnrealDef_190 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j => (r - (i : ℕ)) • ω j + c j

def integralZmodPrimeDef_2 (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), ((aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N ω j μ : ℝ) * aux_sym_7793 r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂measureEnnrealDef p

theorem le_of_zmod_nnreal_lem_12 (hW : aux_sym_9833.auxDef_5356) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 1)} (aux_sym_5944 : AuxNs2909 Z)
    {Δ : Type} {Z' : aux_sym_1797 → Δ} (h_step_29191 : Indep Z Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, aux_sym_5666 p (ω v)) (hc : ∀ v, aux_sym_5666 p (c v))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (nnrealDef_190 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v))) Z (ℓ v)
            ⊞₂ y v) s) ^ 2 ≤
      integralZmodPrimeDef_2 p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v)) 0 +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  obtain ⟨ι, g, hg, hoff⟩ := AuxNs1062.eq_of_zmod_lem_229 aux_sym_5944 h_step_29191
  have key := AuxNs1062.le_of_zmod_nnreal_lem_6 S hW N ω c hω hc ι ℓ hℓ hoff
    (y := fun v => g • y v) (fun v aux_sym_6589 => (hy v aux_sym_6589).smul g) s
  have hn : ∀ x : W.M.F, aux_sym_2804 (g • x) ^ 2 = aux_sym_2804 x ^ 2 := fun x => by
    rw [← aux_sym_2604, ← aux_sym_2604, aux_sym_5245]
  have e1 : g • aux_sym_312 p N (fun v => zmodDef_159 S 1 (nnrealDef_190 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v))) Z (ℓ v) ⊞₂
      y v) s = aux_sym_312 p N (fun v => zmodDef_159 S 1 (AuxNs1062.aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v))
        (aux_sym_9833.Cone.auxDef_5939 1 (c v))) (zmodDef_278 ι r) (ℓ v) ⊞₂ g • y v) s := by
    rw [eq_of_zmod_lem_330]
    congr 1
    funext v
    rw [aux_sym_5795, ← hg]
    exact congrArg (· ⊞₂ g • y v) (AuxNs1062.of_zmod_nnreal_lem_72 S aux_sym_5944 (hω v) (hc v) g (ℓ v))
  rw [← hn, e1, ← hn (aux_sym_312 p N y s), eq_of_zmod_lem_330]
  exact key

end aux_sym_10207.AuxNs829
