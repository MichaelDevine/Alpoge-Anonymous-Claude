import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldDerivationPolyDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3602
open IntermediateField Set
theorem aux_decl_416 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (pow : aux_sym_9017.auxDef_12860) (vec : aux_sym_9017.derivationMatrixLinIndepDef) (aux_sym_2442 : aux_sym_9017.auxDef_3520) : aux_sym_9017.auxDef_11238 := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ aux_sym_5256 gt
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine ⟨r + 4, fun s hs L _ _ _ _ ι aux_sym_9569 => ?_⟩
  obtain ⟨aux_sym_6612, li, top⟩ := aux_sym_5256
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι aux_sym_9569
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (aux_sym_2442 k Ω R fg ge r ψ ⟨aux_sym_6612, li, top⟩ (Fin s) L ι aux_sym_9569).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, aux_sym_7758, tb⟩ := aux_sym_6664 _ top
  have aux_sym_8806 : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := aux_sym_7758 h; ⟨(i, j), q.symm⟩
  have := aux_sym_8806.fintype
  choose u u' hu using fun a : t => aux_sym_7758 a.2
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 Ω R fg t _ tb).1
  have aux_sym_538 : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := aux_sym_216 ψ ⟨0, aux_sym_6612⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (aux_sym_538 ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => aux_sym_378 δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, aux_sym_6612⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (aux_sym_8253 (AlgHom.id Ω L) δ).aux_sym_6806 := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (aux_sym_9569.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, aux_sym_9191⟩ := aux_sym_6664 _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (aux_sym_7649 E L ⟨S, hS'⟩ w _ aux_sym_9191).1
  refine aux_sym_9191.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
end aux_sym_9017.AuxNs3602
