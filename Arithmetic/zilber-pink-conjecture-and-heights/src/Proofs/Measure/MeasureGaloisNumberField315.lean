module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureLinIndepZmodEq3
import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs5678
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_33143 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : AuxNs2909 fun o (_ : Unit) => E o := by
  have h' := aux_sym_1069.aux_lem_17925 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem of_zmod_lem_81 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : aux_sym_1797 → 𝓞 L} (h : w.AuxNs4512 P n τ E V) :
    w.AuxNs1163 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨aux_lem_33143 h.1, fun _ => h.2⟩

theorem eq_of_zmod_nnreal_lem_81 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : w.aux_decl_413 P n (fun _ : Unit => a) E = w.aux_decl_194 P n a (E ()) := by
  unfold aux_sym_9833.AuxNs1686.aux_decl_413 aux_sym_4518
  simp [Finset.univ_unique, aux_sym_4274]

theorem eq_of_zmod_nnreal_lem_79 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : w.aux_decl_413 P n (fun _ : Unit => a) (fun _ => E) = w.aux_decl_194 P n a E := by
  simp [aux_sym_9833.AuxNs1686.aux_decl_413, aux_sym_4518, aux_sym_4274]

theorem aux_eq_lem_11605 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) :
    w.aux_sym_27 P y = w.auxDef_6224 (w.auxDef_7721 P hP) y := by
  unfold AuxNs1686.aux_sym_27
  rw [dif_pos hP]
  rfl

theorem aux_eq_lem_8484 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (g : auxDef_4947) (y : w.W.M.F) :
    w.aux_sym_27 P (g • y) = g • w.aux_sym_27 P y := by
  rw [aux_eq_lem_11605 w hP, aux_eq_lem_11605 w hP]
  exact AuxStruct6.aux_lem_31005 _ _ g y

theorem of_zmod_lem_186 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : aux_sym_1797 → 𝓞 L} (hV : Loc V) (g : auxDef_4947)
    (h : w.AuxNs4512 P n τ E (aux_decl_574 g V)) : w.AuxNs4512 P n τ (aux_decl_574 g⁻¹ E) V := by
  refine ⟨h.1.aux_decl_574 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w.aux_sym_3555 P n (aux_decl_574 g V o) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, aux_sym_5952⟩ := hV.aux_decl_574 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : aux_decl_574 g V o = aux_decl_574 g V o' :=
      aux_sym_5952 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => aux_decl_574 g⁻¹ E o ≠ w.aux_sym_3555 P n (V o)) = aux_decl_574 g⁻¹ (fun o => E o ≠ w.aux_sym_3555 P n (aux_decl_574 g V o)) := by
    conv_lhs => rw [← aux_sym_1069.aux_eq_lem_2021 g⁻¹ V, inv_inv]
    rfl
  rw [e, aux_eq_lem_7317 g⁻¹ hA]
  exact h.2

theorem of_alg_hom_nnreal_lem_30 (w : AuxNs1686 L) {ω : AuxNs26} (hω : w.AuxStruct101 ω) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, AuxNs5949 n a) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X)
    {x : w.W.M.F} {e τ ε : ℝ} (h : w.AuxNs5963 ω n a β X x e τ ε) (g : auxDef_4947) :
    w.AuxNs5963 ω n a β (aux_decl_574 g X) (g • x) e τ ε := by
  have hV : Loc (w.algHomDef_175 β X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      simp only [AuxNs1686.algHomDef_175, h']⟩
  refine AuxNs26.AuxNs6603.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  have hSp : P ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 hP)
  have h_step_42058 : w.AuxNs4512 P n τ (aux_decl_574 g⁻¹ E) (w.algHomDef_175 β X) := of_zmod_lem_186 hV g hE
  have hU : AuxNs2909 fun o (_ : Unit) => aux_decl_574 g⁻¹ E o := aux_lem_33143 h_step_42058.1
  have hm := w.aux_sym_345.eq_of_zmod_nnreal_lem_92 P h7 (fun _ : Unit => ha P hP) g hU
  rw [eq_of_zmod_nnreal_lem_81, eq_of_zmod_nnreal_lem_81] at hm
  simp only [aux_sym_1069.aux_eq_lem_2021] at hm
  rw [aux_eq_lem_8484 w hSp, ← hm]
  calc _ = dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_194 P n a (aux_decl_574 g⁻¹ E)) := _root_.dist_smul g _ _
    _ ≤ e := hQ _ h_step_42058

end aux_sym_9833.Field.AuxNs305.AuxNs5678
