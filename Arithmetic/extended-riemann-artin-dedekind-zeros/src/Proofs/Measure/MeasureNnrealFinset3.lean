module

public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Finset.FinsetMod37
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Measure.MeasureFilterDist24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3096.AuxNs6714

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.AuxNs1985 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem of_finset_lem_77 {g : auxDef_4947} {I I' : Finset aux_sym_247} (hg : AuxNs4454 g I I') {u : w.A.M.F}
    (h : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F I) Unit (u.step a)) :
    ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F I') Unit ((g • u).step a) := by
  obtain ⟨τ, hg1, hinv, h_step_5657, -⟩ := hg
  have hsymm : ∀ k m, (τ k).symm m = τ k m := fun k m => by
    have h := congrArg Prod.snd (hinv (k, m))
    simp only [auxDef_1269] at h
    rw [Equiv.symm_apply_eq]
    exact h.symm
  let σ : Equiv.Perm aux_sym_247 := ⟨auxDef_1269 τ, auxDef_1269 τ, hinv, hinv⟩
  have hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n := fun _ => rfl
  have h_step_27897 : g.1 = auxDef_7825 σ hσ := by
    rw [hg1]
    refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
    change ((ω (n.1, (τ n.1).symm n.2) : Fin _) : ℕ) = ((ω (σ.symm n)).cast (aux_eq_lem_2874 hσ n) : ℕ)
    rw [Fin.coe_cast, hsymm]
    rfl
  have hI : I.image σ = I' := h_step_5657
  have h₁ : (aux_sym_3124 I).move g.1 = aux_sym_3124 I' := by rw [h_step_27897, eq_of_finset_lem_416 hσ I, hI]
  have h₂ : (aux_sym_90 I).move g.1 = aux_sym_90 I' := by rw [h_step_27897, eq_of_finset_lem_197 hσ I, hI]
  intro a
  rw [aux_eq_lem_12783]
  exact AuxStruct26.Hom.aux_sym_133 (φ := w.A.act.hom g) (fun U hU => AuxStruct26.AuxNs457.gen (mem_of_finset_lem_21 h₁ h₂ hU)) (h a)

end aux_sym_10207.AuxNs3096.AuxNs6714
