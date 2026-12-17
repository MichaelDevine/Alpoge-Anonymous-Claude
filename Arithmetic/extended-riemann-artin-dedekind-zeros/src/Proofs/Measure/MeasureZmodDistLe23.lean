module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Finset.SubgroupFinsetIff
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureZmodNs36
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.aux_sym_142

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem zmod_dist_le_lem_44 {sc : AuxStruct286} {τ' e : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hE : ∀ P, Eqv (yp P))
    (h : auxDef_258 sc τ' y yp e) :
    sc.ω.AuxNs6603 e fun P => ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → ∀ E : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      (∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.auxDef_6224 P (y.Y X)) ((w.core P).aux_decl_62 (yp P E)) ≤ e := by
  classical
  obtain ⟨aux_sym_2679, h_step_54353, -⟩ := aux_lem_9289 (∀ α, ZMod (q α)) (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩
  refine AuxNs26.AuxNs6603.mono _ (h aux_sym_2679 h_step_54353) le_rfl fun P _ hP => ?_
  intro X hX E h_step_50981 hτ
  obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_54353 hX
  have h_step_4308 : AuxNs2909 (aux_decl_574 g⁻¹ E) := h_step_50981.aux_decl_574 g⁻¹
  have h_step_31128 : ∀ α, aux_sym_297 (fun o => aux_decl_574 g⁻¹ E o α ≠ aux_sym_4713 _ (fun o' => ((aux_sym_2679 o' α).val : ℤ)) o) ≤ τ' := by
    intro α
    have hA : Loc fun o => E o α ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (fun o' => ((aux_decl_574 g aux_sym_2679 o' α).val : ℤ)) o := by
      refine Loc.aux_decl_1006 (Loc.aux_sym_352 h_step_50981.1 hX.1) fun o o' ho => ?_
      simp only [Prod.mk.injEq] at ho
      simp only [aux_sym_4713, ho.1, ho.2]
    have e : (fun o => aux_decl_574 g⁻¹ E o α ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (fun o' => ((aux_sym_2679 o' α).val : ℤ)) o) =
        aux_decl_574 g⁻¹ (fun o => E o α ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (fun o' => ((aux_decl_574 g aux_sym_2679 o' α).val : ℤ)) o) := by
      conv_lhs => rw [← AuxNs811.aux_eq_lem_7773 g aux_sym_2679]
      rfl
    rw [e, aux_eq_lem_7317 _ hA]
    exact hτ α
  have key := hP (aux_decl_574 g⁻¹ E) h_step_4308 h_step_31128
  have hy : y.Y (aux_decl_574 g aux_sym_2679) = g • y.Y aux_sym_2679 := (y.eqv g aux_sym_2679 h_step_54353).symm
  have hyp : yp P E = g • yp P (aux_decl_574 g⁻¹ E) := by
    rw [hE P g _ h_step_4308, ← AuxNs811.aux_eq_lem_8772, mul_inv_cancel, AuxNs811.aux_eq_lem_11966]
  rw [hy, hyp, Core.aux_sym_5140, aux_eq_lem_8263, _root_.dist_smul]
  exact key

end aux_sym_10207.aux_sym_142.MeasureZmodNs36
