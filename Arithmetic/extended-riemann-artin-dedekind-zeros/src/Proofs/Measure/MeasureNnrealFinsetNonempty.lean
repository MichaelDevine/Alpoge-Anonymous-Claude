module

public import Proofs.Finset.ExpLogNnreal7
public import Proofs.General.LogNnreal3
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Metric.ZmodDistLogEq7
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs386 aux_sym_10207.AuxNs200.AuxNs5531

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

theorem card_nonempty_lem {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) {D R o ε : ℝ}
    (s : AuxStruct23 w sc h η
      (fun p : Fin N₄ × (((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) =>
        AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) p.2.1)
      (fun p => 2 ^ F (p.2.1.2 : ℕ)) D R o ε) :
    Nonempty (AuxStruct23 w sc h η
      (AuxNs5455.auxDef_4878 r fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => AuxStruct21.auxDef_2240 η β r h₀ t.1)
      (AuxNs5455.aux_sym_7643 r F) D R o ε) := by
  classical
  obtain ⟨eK⟩ : Nonempty (((Φ × Fin N₂) × Fin N₃) × Fin N₄ ≃ Fin (Fintype.card Φ * N₂ * N₃ * N₄)) :=
    ⟨((((((Fintype.equivFin Φ).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin N₃))).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin N₄))).trans finProdFinEquiv⟩
  obtain ⟨s', -⟩ := aux_exists_lem_107
    ({ toFun := fun a => ((eK.symm a.1.2).2, (((a.1.1, (eK.symm a.1.2).1.1), a.2), (eK.symm a.1.2).1.2))
       invFun := fun p => ((p.2.1.1.1, eK ((p.2.1.1.2, p.2.2), p.1)), p.2.1.2)
       left_inv := fun a => by simp
       right_inv := fun p => by simp } :
      (Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1) ≃
        Fin N₄ × (((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) s
  obtain ⟨s'', -⟩ := AuxStruct23.aux_eq_lem_14791
    (P' := AuxNs5455.auxDef_4878 r fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => AuxStruct21.auxDef_2240 η β r h₀ t.1) (funext fun a => rfl) s'
  exact ⟨s''⟩

theorem card_sum_lem_10 {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) :
    ∑ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1),
        aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) =>
          AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0 (AuxNs5455.logDef_54 η) * (F α.2 : ℝ) =
      (N₃ * N₄ : ℝ) * ∑ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0
          (AuxNs5455.logDef_54 η) * (F α.2 : ℝ) := by
  classical
  have key : ∀ (Λ' : Type) [Fintype Λ'] (G : Fin (AuxStruct21.aux_decl_913 β r h₀) → Fin (r + 1) → ℝ),
      ∑ a : (Fin (AuxStruct21.aux_decl_913 β r h₀) × Λ') × Fin (r + 1), G a.1.1 a.2 = (Fintype.card Λ' : ℝ) * ∑ t, ∑ l, G t l := by
    intro Λ' _ G
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h1 := key (Fin (Fintype.card Φ * N₂ * N₃ * N₄)) (fun (t : Fin (AuxStruct21.aux_decl_913 β r h₀)) (l : Fin (r + 1)) => aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t' : Fin (AuxStruct21.aux_decl_913 β r h₀) => AuxStruct21.auxDef_2240 η β r h₀ t') (t, l)) η r 0 (AuxNs5455.logDef_54 η) * (F l : ℝ))
  have h2 := key (Φ × Fin N₂) (fun (t : Fin (AuxStruct21.aux_decl_913 β r h₀)) (l : Fin (r + 1)) => aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t' : Fin (AuxStruct21.aux_decl_913 β r h₀) => AuxStruct21.auxDef_2240 η β r h₀ t') (t, l)) η r 0 (AuxNs5455.logDef_54 η) * (F l : ℝ))
  refine Eq.trans h1 (Eq.trans ?_ (congrArg (fun z => (N₃ * N₄ : ℝ) * z) h2).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028
