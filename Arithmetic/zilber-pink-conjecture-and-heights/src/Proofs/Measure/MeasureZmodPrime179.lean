module
public import Proofs.Measure.MeasurableMeasureIntegral123
public import Proofs.Measure.MeasureMatrixDet37
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxStruct209
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

def zmodDef_222 (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : aux_sym_1797 → Fin 2 → ZMod (p ^ n) :=
  fun ω α => ![aux_sym_4010 E₁ E₂ s, aux_sym_8286 E₁ E₂ s] α ω

theorem of_zmod_lem_120 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) : AuxNs2909 (zmodDef_222 E₁ E₂ s) :=
  aux_lem_21941.2 (aux_lem_14401 hE s).1

theorem of_zmod_lem_4 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    auxDef_10189 (zmodDef_222 E₁ E₂ s) (aux_sym_352 E₁ E₂) := by
  intro ω ω' h
  have h' := (aux_lem_14401 (p := p) hE s).2.1 ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h'
  funext α
  fin_cases α
  · exact h'.1
  · exact h'.2

theorem eq_of_zmod_nnreal_lem_10 (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n a c E₁ E₂ s = aux_decl_413 S n ![a, c] (zmodDef_222 E₁ E₂ s) := by
  rw [aux_decl_413, AuxNs2796.finset_eq_lem_94]
  rfl

theorem aux_lem_19158 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) : ∀ α, AuxNs5949 n (![a, c] α) := by
  intro α
  fin_cases α
  · exact ha
  · exact hc

theorem of_zmod_lem_230 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    AuxNs3846 (zmodNnrealDef_14 S n a c E₁ E₂ s) ∧ aux_sym_34 (aux_sym_352 E₁ E₂) (zmodNnrealDef_14 S n a c E₁ E₂ s) := by
  rw [eq_of_zmod_nnreal_lem_10]
  exact ⟨(aux_lem_11819 S (aux_lem_19158 ha hc)).aux_sym_3123 _ (of_zmod_lem_120 hE s),
    (aux_lem_11205 S (aux_lem_19158 ha hc) (of_zmod_lem_120 hE s)).mono (of_zmod_lem_4 hE s)⟩

omit [W.IsDense] in
theorem of_nnreal_lem_191 {b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) : AuxNs5949 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, aux_sym_1895, az⟩ := ha
  obtain ⟨aux_sym_2756, ⟨B, hB⟩, aux_sym_10261, aux_sym_490⟩ := hb
  refine ⟨fun m => (am m).add (aux_sym_2756 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aux_sym_1895 m μ) (aux_sym_10261 m μ), fun m hm => ?_⟩
  simp [az m hm, aux_sym_490 m hm]

omit [W.IsDense] in
theorem aux_eq_lem_7453 (x : W.M.F) : aux_sym_6129 x x = aux_sym_2804 x ^ 2 := by
  simp [aux_sym_6129]

theorem dist_eq_of_zmod_lem_3 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (ha' : AuxNs5949 n a') (hc' : AuxNs5949 n c')
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (zmodNnrealDef_14 S n a c E₁ E₂ s) (zmodNnrealDef_14 S n a' c' E₁ E₂ s) ^ 2 = aux_sym_6029 p n a a' + aux_sym_6029 p n c c' := by
  rw [eq_of_zmod_nnreal_lem_10, eq_of_zmod_nnreal_lem_10,
    dist_sum_eq_lem_10 S (aux_lem_19158 ha hc) (aux_lem_19158 ha' hc') (of_zmod_lem_120 hE s), Fin.sum_univ_two]
  rfl

theorem eq_of_zmod_lem_171 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (zmodNnrealDef_14 S n a c E₁ E₂ s) ^ 2 = aux_decl_156 p n a a + aux_decl_156 p n c c := by
  rw [← aux_eq_lem_7453, eq_of_zmod_nnreal_lem_10, sum_eq_lem_225 S (aux_lem_19158 ha hc) (aux_lem_19158 ha hc) (of_zmod_lem_120 hE s),
    Fin.sum_univ_two]
  rfl

theorem eq_of_zmod_nnreal_lem_53 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (t : ℝ≥0) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (s : OnePoint (ZMod p)) : zmodNnrealDef_14 S n (t • a) (t • c) E₁ E₂ s = t • zmodNnrealDef_14 S n a c E₁ E₂ s := by
  rw [eq_of_zmod_nnreal_lem_10, eq_of_zmod_nnreal_lem_10, ← eq_of_nnreal_lem_142 S (aux_lem_19158 ha hc) t (of_zmod_lem_120 hE s)]
  congr 1
  funext α
  fin_cases α <;> rfl

omit [W.IsDense] in
theorem eq_of_zmod_lem_84 (ha : ∀ i, ∀ μ ∈ aux_decl_165 p, a i μ = a' i μ) (hc : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ = c' i μ)
    (s : OnePoint (ZMod p)) : zmodNnrealDef_14 S n a c E₁ E₂ s = zmodNnrealDef_14 S n a' c' E₁ E₂ s := by
  unfold zmodNnrealDef_14
  rw [aux_eq_lem_9027 S ha, aux_eq_lem_9027 S hc]

end aux_sym_9833.Cone.AuxStruct209
