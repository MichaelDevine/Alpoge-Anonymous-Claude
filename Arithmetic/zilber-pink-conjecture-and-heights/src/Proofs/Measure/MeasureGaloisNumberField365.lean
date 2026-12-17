module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs4512.aux_decl_574 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : aux_sym_1797 → 𝓞 L} (h : w.AuxNs4512 P n τ E V) (hV : Loc V) (g : auxDef_4947) :
    w.AuxNs4512 P n τ (aux_decl_574 g E) (aux_decl_574 g V) := by
  refine ⟨h.1.aux_decl_574 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w.aux_sym_3555 P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, aux_sym_5952⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := aux_sym_5952 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω => aux_sym_4249.aux_sym_1256.aux_decl_574 g E ω ≠ w.aux_sym_3555 P n (aux_sym_4249.aux_sym_1256.aux_decl_574 g V ω)) =
      aux_sym_4249.aux_sym_1256.aux_decl_574 g (fun ω => E ω ≠ w.aux_sym_3555 P n (V ω)) := rfl
  rw [e, aux_eq_lem_7317 g hA]
  exact h.2

private theorem aux_eq_lem_1300 (w : AuxNs1686 L) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (g : auxDef_4947) (y : w.W.M.F) :
    w.aux_sym_27 P (g • y) = g • w.aux_sym_27 P y := by
  simp only [AuxNs1686.aux_sym_27, dif_pos hP, AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224]
  refine aux_sym_6440.aux_eq_lem_550 (D := Set.univ) dense_univ fun a _ => ?_
  rw [aux_sym_6440.aux_sym_824, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406,
    aux_sym_6440.aux_sym_824]
  simp only [w.aux_sym_5909]
  exact w.aux_sym_510 P (w.fld_1709 P hP) (w.ι P hP) g (y.step a)

theorem dist_eq_of_zmod_nnreal_lem_2 (w : AuxNs1686 L) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (g : auxDef_4947) (y : w.W.M.F)
    {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 (P : ℕ) (aux_sym_23 P γ)) {e : aux_sym_1797 → ZMod (P : ℕ)} (he : AuxNs2909 e) :
    dist (w.aux_sym_27 P (g • y)) (w.aux_sym_345.aux_sym_2265 P γ e) = dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_sym_2265 P γ (aux_decl_574 g⁻¹ e)) := by
  have hb : g⁻¹ • w.aux_sym_345.aux_sym_2265 P γ e = w.aux_sym_345.aux_sym_2265 P γ (aux_decl_574 g⁻¹ e) := by
    unfold aux_sym_9833.AuxNs1686.aux_sym_2265
    rw [← Core.aux_sym_5140, (w.aux_sym_345.digits P).eqv _ hγ g⁻¹ e he]
  rw [aux_eq_lem_1300 w P hP g y, ← smul_inv_smul g (w.aux_sym_345.aux_sym_2265 P γ e), hb]
  exact _root_.dist_smul g _ _

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
