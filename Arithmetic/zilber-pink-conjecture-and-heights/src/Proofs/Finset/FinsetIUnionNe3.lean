module
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Finset.FinsetSumProd15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

namespace aux_sym_1819

theorem finset_ne_lem_3 {D Γ : Type} [DecidableEq D] {V : aux_sym_1797 → Γ} (hV : Loc V) (J : Finset aux_sym_247)
    (s : Finset D) : ∃ (h : D → auxDef_4947) (I : D → Finset aux_sym_247), (∀ j ∈ s, DependsOn (aux_decl_574 (h j) V) (I j : Set aux_sym_247)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := finset_exists_lem_12 hV (J ∪ s.biUnion I)
    have aux_sym_5952 : Disjoint J I' := (Finset.disjoint_union_left.1 hd).1
    have hs : ∀ j ∈ s, Disjoint (I j) I' := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    have aux_sym_8036 : ∀ j ∈ s, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hg
      · simp only [Function.update_of_ne (aux_sym_8036 j hj)]
        exact h1 j hj
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact aux_sym_5952
      · simp only [Function.update_of_ne (aux_sym_8036 j hj)]
        exact h2 j hj
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hia | his
      · subst hia
        rcases Finset.mem_insert.1 hj with h_step_6138 | hjs
        · exact absurd h_step_6138.symm hij
        · simp only [Function.update_self, Function.update_of_ne (aux_sym_8036 j hjs)]
          exact (hs j hjs).symm
      · rcases Finset.mem_insert.1 hj with h_step_6138 | hjs
        · subst h_step_6138
          simp only [Function.update_self, Function.update_of_ne (aux_sym_8036 i his)]
          exact hs i his
        · simp only [Function.update_of_ne (aux_sym_8036 i his), Function.update_of_ne (aux_sym_8036 j hjs)]
          exact h3 i his j hjs hij

theorem of_finset_lem_269 {D : Type} [Fintype D] {Γ : D → Type} {Y : ∀ j, aux_sym_1797 → Γ j} {I : D → Finset aux_sym_247}
    (h : ∀ j, DependsOn (Y j) (I j : Set aux_sym_247)) :
    DependsOn (fun ω j => Y j ω) ((Finset.univ.biUnion I : Finset aux_sym_247) : Set aux_sym_247) := by
  intro x y hxy
  funext j
  exact h j fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩))

theorem aux_lem_3876 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z) (g : auxDef_4947) :
    AuxNs2970 fun α => aux_decl_574 g (Z α) := by
  refine ⟨fun α => (h.1 α).aux_decl_574 g, fun c => ?_⟩
  have hl : Loc fun ω => ∀ α, Z α ω = c α := (Loc.aux_decl_151 h.1).comp (fun z => ∀ α, z α = c α)
  rw [show (fun ω => ∀ α, aux_decl_574 g (Z α) ω = c α) = aux_decl_574 g (fun ω => ∀ α, Z α ω = c α) from rfl, aux_eq_lem_7317 g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hl' : Loc fun ω => Z α ω = c α := (h.1 α).comp (fun z => z = c α)
  rw [show (fun ω => aux_decl_574 g (Z α) ω = c α) = aux_decl_574 g (fun ω => Z α ω = c α) from rfl, aux_eq_lem_7317 g hl']

end aux_sym_1819

theorem aux_lem_8542 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, aux_sym_1797 → Γ α} {B : ∀ α, aux_sym_1797 → Δ α}
    (h : AuxNs2970 fun α => aux_sym_352 (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  classical
  haveI : ∀ α, Fintype (Set.range (aux_sym_352 (A α) (B α))) := fun α => (h.1 α).aux_lem_204.fintype
  let T : ∀ α, aux_sym_1797 → Set.range (aux_sym_352 (A α) (B α)) := fun α ω => ⟨aux_sym_352 (A α) (B α) ω, ω, rfl⟩
  have hT : AuxNs2970 T := by
    refine ⟨fun α => (h.1 α).aux_decl_1006 fun ω ω' e => Subtype.ext e, fun c => ?_⟩
    have e1 : aux_sym_297 (fun ω => ∀ α, T α ω = c α) = aux_sym_297 (fun ω => ∀ α, aux_sym_352 (A α) (B α) ω = (c α).1) :=
      aux_eq_lem_4678 fun ω => forall_congr' fun α => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [e1, h.2 fun α => (c α).1]
    exact Finset.prod_congr rfl fun α _ => aux_eq_lem_4678 fun ω => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  exact aux_sym_9833.aux_lem_22004 hT (A := A) (B := B) (fun α ω ω' e => congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e => congrArg Prod.snd (congrArg Subtype.val e)) h'

theorem aux_eq_lem_3637 {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → aux_sym_1797 → Γ}
    (hL : AuxNs2909 fun ω j => L j ω) {Z : aux_sym_1797 → Θ} (hi : Indep (fun ω j => L j ω) Z) {ℓ : aux_sym_1797 → Γ} (hℓ : AuxNs2909 ℓ)
    {W : aux_sym_1797 → Δ} (hW : Loc W) :
    ∃ g : D → auxDef_4947, (∀ j, aux_decl_574 (g j) ℓ = L j) ∧ AuxNs2970 (fun j => aux_sym_352 (L j) (aux_decl_574 (g j) W)) ∧
      Indep (fun ω j => (L j ω, aux_decl_574 (g j) W ω)) Z := by
  obtain ⟨aux_sym_9461, h_step_35628⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := aux_sym_1819.finset_ne_lem_3 (hℓ.1.aux_sym_352 hW) aux_sym_9461 (Finset.univ : Finset D)
  let C : D → aux_sym_1797 → Γ × Δ := fun j => aux_decl_574 (h j) (aux_sym_352 ℓ W)
  have h_step_47312 : ∀ j, DependsOn (C j) (I j : Set aux_sym_247) := fun j => h1 j (Finset.mem_univ _)
  have h_step_38512 : Pairwise fun i j => Disjoint (I i) (I j) := fun i j hij =>
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) aux_sym_9461 :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => (h2 j (Finset.mem_univ _)).symm
  have h_step_26067 : ∀ j, DependsOn (aux_decl_574 (h j) ℓ) (I j : Set aux_sym_247) := fun j =>
    aux_lem_12682 (h_step_47312 j) fun ω ω' e => congrArg Prod.fst e
  have h_step_73 : AuxNs2909 fun ω j => aux_decl_574 (h j) ℓ ω :=
    aux_iff_lem_1763.2 ⟨fun j => hℓ.aux_decl_574 (h j), of_finset_lem_367 h_step_26067 h_step_38512⟩
  have h_step_37116 : Indep (fun ω j => aux_decl_574 (h j) ℓ ω) Z := of_finset_lem_76 (aux_sym_1819.of_finset_lem_269 h_step_26067) h_step_35628 hdis
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := aux_lem_2523 (h_step_37116.1.aux_sym_352 h_step_37116.2.1) (hi.1.aux_sym_352 hi.2.1)
    (aux_lem_3397 h_step_37116 hi (aux_lem_22646 h_step_73 hL) fun _ => rfl)
  have c1 : ∀ j, aux_decl_574 (k * h j) ℓ = L j := by
    intro j
    rw [aux_eq_lem_8772]
    funext ω
    exact congrFun (congrFun aux_sym_6640 ω) j
  have c2 : ∀ j, aux_sym_352 (L j) (aux_decl_574 (k * h j) W) = aux_decl_574 k (C j) := by
    intro j
    rw [← c1 j, aux_eq_lem_8772, aux_eq_lem_8772]
    rfl
  refine ⟨fun j => k * h j, c1, ?_, ?_⟩
  · rw [show (fun j => aux_sym_352 (L j) (aux_decl_574 (k * h j) W)) = fun j => aux_decl_574 k (C j) from funext c2]
    exact aux_sym_1819.aux_lem_3876 (of_finset_lem_367 h_step_47312 h_step_38512) k
  · have e : (fun ω j => (L j ω, aux_decl_574 (k * h j) W ω)) = aux_decl_574 k (fun ω j => C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have h_step_48370 : Indep (fun ω j => C j ω) Z := of_finset_lem_76 (aux_sym_1819.of_finset_lem_269 h_step_47312) h_step_35628 hdis
    have := h_step_48370.aux_decl_574 k
    rw [aux_sym_969] at this
    rw [e]
    exact this

end aux_sym_9833.Field
