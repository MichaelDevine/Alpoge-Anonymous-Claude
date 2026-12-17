module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasureZmodPrimeLe48
public import Proofs.Measure.MeasurableMeasureZmodLe15
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem dist_le_of_zmod_finset_lem_2 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {Z₁ : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (h_step_50207 : AuxNs2909 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : measurableDef L B) {aux_sym_5046 : aux_decl_584 r}
    (h_step_13727 : auxDef_3059 n aux_sym_5046) (h_step_29218 : ∀ i j μ, μ ∈ auxDef_1974 L.a → nnrealIndicatorDef_4 r L.a L.b L.c i j μ ≤ aux_sym_5046 i j μ)
    (h_step_22929 : ∀ i j μ, μ ∉ auxDef_1974 L.a → aux_sym_5046 i j μ = aux_sym_5046 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_6444 : ∀ j μ, μ ∉ auxDef_1974 L.a → j < L.aux_sym_7644 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ aux_sym_5046 0 j μ) (s : AuxNs269) :
    dist (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s)
        (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s) ≤ 2 * √(aux_decl_862 p r n) := by
  obtain ⟨u, h₁, h₂⟩ := dist_le_of_zmod_finset_lem_3 (S := S) hW hn hp hrp L hN ℓ hℓ h_step_50207 hB s
  have e := of_zmod_finset_lem_8 (S := S) (N := N) hW hn hp hrp L h_step_50207 hB h_step_13727 h_step_29218 h_step_22929 hc₀ h_step_6444 s u
  have k₁ : dist (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s)
      (zmodDef_156 S L B Z s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ≤ √(aux_decl_862 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₁)
  have k₂ : dist (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
      (zmodDef_156 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ≤ √(aux_decl_862 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₂)
  have aux_sym_2596 : ∀ x x' y : W.M.F, dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := fun x x' y => by
    simpa using dist_lem_19 x y x' y
  calc _ ≤ dist (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s)
          ((zmodDef_156 S L B Z s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s) +
        dist ((zmodDef_156 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ⊞₂
            zmodDef_159 S n aux_sym_5046 Z₁ s)
          (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ √(aux_decl_862 p r n) + √(aux_decl_862 p r n) := by
        gcongr
        · exact (aux_sym_2596 _ _ _).trans k₁
        · exact (aux_sym_2596 _ _ _).trans (by rw [dist_comm]; exact k₂)
    _ = 2 * √(aux_decl_862 p r n) := by ring

end aux_sym_10207.AuxNs4689
