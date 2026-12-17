module
public import Proofs.Measure.MeasurableMeasureMatrixEq10
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasureZmodPrime180

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem aux_lem_8366 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) : AuxNs5949 n (a + b) := by
  obtain ⟨aux_sym_4153, ⟨A, hA⟩, aux_sym_8664, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, h_step_52102, h_step_34045⟩ := hb
  refine ⟨fun m => (aux_sym_4153 m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aux_sym_8664 m μ) (h_step_52102 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, h_step_34045 m hm, add_zero]

theorem dist_eq_of_zmod_lem_3 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodNnrealDef_14 S n a c E₁ E₂ v) (zmodNnrealDef_14 S n b e E₁ E₂ v) ^ 2 = aux_sym_6029 p n a b + aux_sym_6029 p n c e := by
  have hl := (aux_lem_14401 (p := p) hE v).1
  have h1 := AuxNs2909.aux_decl_90 hl
  have h2 := AuxNs2909.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) => ((S.aux_lem_5543 h1).2 _ (aux_sym_6999 S (E := aux_sym_4010 E₁ E₂ v) hx)).2
  have aux_sym_10730 := fun {x : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) => ((S.aux_lem_5543 h2).2 _ (aux_sym_6999 S (E := aux_sym_8286 E₁ E₂ v) hx)).2
  have hsum : AuxNs3846 (zmodPrimeNnrealDef_6 S n a (aux_sym_4010 E₁ E₂ v) ⊞₂ zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ v)) := by
    rw [← aux_eq_lem_14879 S ha hb h1]
    exact (aux_sym_460 S (aux_lem_8366 ha hb)).aux_sym_3123 _ h1
  obtain ⟨hd, -, -⟩ := dist_eq_lem_155 (AuxNs2909.aux_lem_150 hl) ((aux_sym_460 S ha).aux_sym_3123 _ h1) ((aux_sym_460 S hb).aux_sym_3123 _ h1) hsum
    (fx ha) (fx hb) (aux_sym_10730 hc) (aux_sym_10730 he)
  simp only [zmodNnrealDef_14, aux_sym_5829]
  rw [hd, dist_eq_lem_91 S ha hb h1, dist_eq_lem_91 S hc he h2]

end aux_sym_9833.Cone.AuxNs2527
