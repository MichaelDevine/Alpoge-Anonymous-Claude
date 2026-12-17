module
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Topology.TendstoNhdsFilter34
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Measure.MeasureZmodPrimeEq66
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs6175
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

theorem sum_le_of_finset_lem_48 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, aux_sym_6129 (f q) z ≤ aux_sym_6129 (aux_sym_4518 t f) z := by
  have key : ∀ l : List σ, (l.map fun q => aux_sym_6129 (f q) z).sum ≤ aux_sym_6129 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := aux_lem_27896 z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [aux_sym_876 z (f q), aux_sym_876 z, aux_sym_876 z] at h
      linarith
  have e : ∑ q ∈ t, aux_sym_6129 (f q) z = (t.toList.map fun q => aux_sym_6129 (f q) z).sum := by
    first
      | exact (Finset.sum_map_toList t _).symm
      | exact (Finset.h_step_17402 t _).symm
      | simp
  rw [e]
  exact key t.toList

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem of_zmod_lem_19 (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    auxDef_10189 (aux_sym_4010 E₁ E₂ v) (aux_sym_352 E₁ E₂) ∧ auxDef_10189 (aux_sym_8286 E₁ E₂ v) (aux_sym_352 E₁ E₂) := by
  constructor <;> intro ω ω' h <;> simp only [aux_sym_352, Prod.mk.injEq] at h <;> cases v <;>
    simp [aux_sym_4010, aux_sym_8286, h.1, h.2]

private theorem of_zmod_nnreal_lem_85 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_34 E (zmodPrimeNnrealDef_6 S n a E) := by
  have h := (aux_eq_lem_12799 S ha le_rfl hE).1
  refine aux_sym_34.mono h ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem of_zmod_nnreal_lem_25 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) : AuxNs3846 (zmodNnrealDef_14 S n a c E₁ E₂ v) :=
  AuxNs148.aux_lem_26905 (aux_sym_460 S ha) (aux_sym_460 S hc) (aux_lem_14401 hE v).1

omit [W.IsDense] in
theorem aux_eq_lem_7184 [W.IsDense] {Γ Δ : Type} {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : AuxNs3846 x) (hx₁ : aux_sym_34 Z₁ x) (hy : aux_sym_34 Z₂ y) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 := by
  have h := (dist_eq_lem_155 hi hx aux_sym_4366.aux_sym_610 (by rw [aux_sym_4274]; exact hx) hx₁ (AuxNs423.aux_sym_10174 Z₁) hy
    (AuxNs423.aux_sym_10174 Z₂)).1
  rw [aux_sym_4274] at h
  simpa [aux_sym_2804] using h

end aux_sym_9833.Cone.AuxNs6175
