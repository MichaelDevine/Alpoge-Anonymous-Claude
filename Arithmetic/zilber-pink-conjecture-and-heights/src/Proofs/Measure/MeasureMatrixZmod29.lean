module
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureSubgroupZmodEq3
public import Proofs.Finset.NnrealFinsetCardEq5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
namespace AuxNs3554

def nnrealDef_152 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem of_nnreal_lem_271 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem of_nnreal_lem_190 {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) :
    AuxNs5949 n (nnrealDef_152 a c) := by
  obtain ⟨ham, ⟨A, hA⟩, aux_sym_5150, h_step_48051⟩ := ha
  obtain ⟨aux_sym_7610, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (aux_sym_7610 m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold nnrealDef_152
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold nnrealDef_152
    gcongr
    · exact aux_sym_5150 m μ
    · exact hcd m μ
  · funext μ
    simp [nnrealDef_152, h_step_48051 m hm, hcz m hm]

section AuxNs1686
variable (w : AuxNs1686) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem eq_of_zmod_nnreal_lem_21 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n a E = (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P hP) n a fun o α => E α o) := by
  unfold AuxNs1686.aux_decl_413 Cone.aux_decl_413 AuxNs1686.aux_decl_194
  simp only [dif_pos hP]
  rw [eq_of_finset_lem_235]

theorem zmod_eq_of_nnreal_lem_5 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.aux_decl_413 P n ![a, c] ![E₀, E₁] := by
  rw [eq_of_zmod_nnreal_lem_21 w hP, eq_of_zmod_nnreal_lem_21 w hP]
  congr 1
  have hA : ∀ α, AuxNs5949 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.zmod_lem_109 (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem eq_of_zmod_nnreal_lem_30 (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n ![a, c] ![F₀, F₁] = w.aux_decl_413 P n ![c, a] ![F₁, F₀] := by
  unfold AuxNs1686.aux_decl_413
  rw [finset_eq_lem_70, finset_eq_lem_70]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact aux_sym_7494 _ _

theorem nnreal_of_zmod_lem_6 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {F : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hF : AuxNs2909 fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![c, a] F =
      w.aux_decl_413 P n ![nnrealDef_152 a c, nnrealDef_152 a c] F := by
  have hA : ∀ α, AuxNs5949 n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, AuxNs5949 n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [eq_of_zmod_nnreal_lem_21 w hP, eq_of_zmod_nnreal_lem_21 w hP, eq_of_zmod_nnreal_lem_21 w hP, ← Core.eq_of_nnreal_lem_250, ← Core.eq_of_nnreal_lem_250, ← Core.aux_eq_lem_1073,
    ← Cone.eq_of_nnreal_lem_142 (w.sys P hP) hA _ hF, ← Cone.eq_of_nnreal_lem_142 (w.sys P hP) hB _ hF]
  have e1 := Cone.aux_eq_lem_7198 (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => of_nnreal_lem_271 (hA α) _) (fun α => of_nnreal_lem_271 (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [nnrealDef_152] <;> ring

end AuxNs1686

theorem of_zmod_lem_111 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → aux_sym_1797 → ZMod m}
    {V : σ → aux_sym_1797 → ℤ} (h : AuxNs1163 τ E V) (hV : ∀ α, Loc (V α)) (g : auxDef_4947) :
    AuxNs1163 τ (fun α => aux_decl_574 g (E α)) (fun α => aux_decl_574 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.aux_decl_574 g
  · have hloc : Loc fun o => E α o ≠ aux_sym_4713 m (V α) o :=
      ((h.1.1.comp fun x => x α).aux_sym_352 ((hV α).comp fun v => (v : ZMod m))).comp fun p => p.1 ≠ p.2
    have := aux_eq_lem_7317 g hloc
    calc aux_sym_297 (fun o => aux_decl_574 g (E α) o ≠ aux_sym_4713 m (aux_decl_574 g (V α)) o) = aux_sym_297 (aux_decl_574 g fun o => E α o ≠ aux_sym_4713 m (V α) o) := rfl
      _ = aux_sym_297 (fun o => E α o ≠ aux_sym_4713 m (V α) o) := this
      _ ≤ τ := h.2 α

end AuxNs3554
end aux_sym_9833
