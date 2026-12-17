module
public import Proofs.Measure.MeasureGaloisNumberField367

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureNumberFieldNs7
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

theorem of_finset_lem_165 {ν : Type} {G : ν → Type} {X : ∀ γ, aux_sym_1797 → G γ} (hX : Loc fun o γ => X γ o)
    {Γ : Type} {Z : aux_sym_1797 → Γ} (S : Finset ν) (aux_sym_5944 : auxDef_10189 Z (fun o (γ : S) => X γ o)) : Loc Z := by
  obtain ⟨J, aux_sym_5952⟩ := hX
  exact ⟨J, fun ω ω' h => aux_sym_5944 ω ω' (funext fun γ => congrFun (aux_sym_5952 h) γ.1)⟩

theorem finset_i_union_lem [DecidableEq aux_sym_247] {ν : Type} {G : ν → Type} {X : ∀ γ, aux_sym_1797 → G γ} (g : auxDef_4947)
    (I : ν → Finset aux_sym_247) (hI : ∀ γ, DependsOn (aux_decl_574 g (X γ)) (I γ : Set aux_sym_247)) {Γ : Type} {Z : aux_sym_1797 → Γ}
    (S : Finset ν) (aux_sym_5944 : auxDef_10189 Z (fun o (γ : S) => X γ o)) :
    DependsOn (aux_decl_574 g Z) ((S.biUnion I : Finset aux_sym_247) : Set aux_sym_247) := by
  intro ω ω' h
  apply aux_sym_5944
  funext γ
  apply hI γ.1
  intro n hn
  exact h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem i_union_of_finset_lem [DecidableEq aux_sym_247] {ν : Type} {I : ν → Finset aux_sym_247}
    (hIp : Pairwise fun a b => Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]
  intro γ hγ
  rw [Finset.disjoint_biUnion_right]
  intro δ hδ
  exact hIp fun e => Finset.disjoint_left.mp hS hγ (e ▸ hδ)

theorem of_finset_lem_309 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, aux_sym_1797 → G γ} (hX : AuxNs2909 fun o γ => X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, aux_sym_1797 → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β => Disjoint (S α) (S β))
    (aux_sym_5944 : ∀ α, auxDef_10189 (Z α) (fun o (γ : S α) => X γ o)) : AuxNs2970 Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (aux_iff_lem_1763.mp hX).2.aux_lem_24768
  have hloc : ∀ α, Loc (Z α) := fun α => of_finset_lem_165 hX.1 (S α) (aux_sym_5944 α)
  have hg : AuxNs2970 fun α => aux_decl_574 g (Z α) :=
    aux_sym_1069.of_finset_lem_367 (I := fun α => (S α).biUnion I)
      (fun α => finset_i_union_lem g I hI (S α) (aux_sym_5944 α))
      (fun a b hab => i_union_of_finset_lem hIp (hS hab))
  have ht : Loc (fun o α => Z α o) := by
    obtain ⟨J, aux_sym_5952⟩ := hX.1
    exact ⟨J, fun ω ω' h => funext fun α => aux_sym_5944 α _ _ (funext fun γ => congrFun (aux_sym_5952 h) γ.1)⟩
  refine ⟨hloc, fun c => ?_⟩
  have e1 := aux_sym_1069.aux_lem_28442 ht g c
  have h1 : (fun ω => ∀ α, Z α ω = c α) = fun ω => (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  have h2 : (fun ω => ∀ α, aux_decl_574 g (Z α) ω = c α) = fun ω => aux_decl_574 g (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  rw [h1, ← e1, ← h2, hg.2 c]
  exact Finset.prod_congr rfl fun α _ => aux_sym_1069.aux_lem_28442 (hloc α) g (c α)

theorem of_finset_lem_211 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, aux_sym_1797 → G γ} (hX : AuxNs2909 fun o γ => X γ o) {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (aux_sym_5944 : auxDef_10189 Z (fun o (γ : S) => X γ o))
    (hZ' : auxDef_10189 Z' (fun o (γ : S') => X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (aux_iff_lem_1763.mp hX).2.aux_lem_24768
  have h := (of_finset_lem_76 (finset_i_union_lem g I hI S aux_sym_5944) (finset_i_union_lem g I hI S' hZ')
    (i_union_of_finset_lem hIp hS)).aux_decl_574 g⁻¹
  have hinv : ∀ {T : Type} (Y : aux_sym_1797 → T), aux_decl_574 g⁻¹ (aux_decl_574 g Y) = Y := fun Y => by
    funext ω
    show Y (g.1.symm ((g⁻¹).1.symm ω)) = Y ω
    congr 1
    simp [Equiv.Perm.inv_def]
  rwa [hinv, hinv] at h

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureNumberFieldNs7
