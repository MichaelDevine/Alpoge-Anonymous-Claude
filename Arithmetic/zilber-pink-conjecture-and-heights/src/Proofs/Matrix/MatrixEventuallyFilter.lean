module

public import Proofs.Matrix.MatrixEnnrealNnrealEq
import Proofs.Matrix.MatrixTendstoNhdsLe8

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal aux_sym_4249.aux_sym_3498
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2007
open AuxStruct26 AuxStruct26.Sub aux_sym_3498 AuxNs2179
variable {C R : Type} [Preorder C] [Preorder R] {r r' : AuxNs1445 C R} {ρ : AuxNs2179 r}
  {ρ' : AuxNs2179 r'} {ι aux_sym_6518 : Type} [Fintype ι] [Fintype aux_sym_6518] {b₀ : aux_sym_6518 → R}

private def auxDef_4616 (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r') (b₀ : aux_sym_6518 → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | AuxNs285 ρ ρ' b₀ p.1 p.2}

private theorem mem_of_continuous_lem_4 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β => f p.1 p.2) (hf' : Continuous fun p : α' × β' => f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : AuxStruct328.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_lem_220 (L : M.toAuxStruct26.Sub κ) :
    Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => p.1.map t ⊔ L :=
  continuous_lem_148 (f := fun A (_ : M.toAuxStruct26.Sub ι) => A.map t ⊔ L) fun A A' _ _ =>
    ((M.aux_le_lem_7067 _ _ L).trans (M.aux_le_lem_1306 t A A')).trans le_self_add
private theorem continuous_lem_186 :
    Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub κ => p.1 ⊓ p.2.aux_sym_254 t :=
  continuous_lem_148 (f := fun A B => A ⊓ B.aux_sym_254 t) fun A A' B B' =>
    (M.aux_le_lem_10618 _ _ _ _).trans (add_le_add le_rfl (M.le_of_matrix_lem_122 t B B'))
end ops

private theorem aux_lem_88 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : AuxNs504 ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (auxDef_4616 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (AuxNs285.mk (aux_sym_9970.mk a b q p) m)
  | sup _ _ h_step_34693 h_step_53008 =>
    exact mem_of_continuous_lem_4 h_step_34693 h_step_53008 (· ⊔ ·) (· ⊔ ·) aux_sym_3498.continuous_lem aux_sym_3498.continuous_lem
      fun p hp q hq => AuxNs285.aux_decl_213 hp hq
  | inf _ _ h_step_34693 h_step_53008 =>
    exact mem_of_continuous_lem_4 h_step_34693 h_step_53008 (· ⊓ ·) (· ⊓ ·) aux_sym_3498.continuous_lem_5 aux_sym_3498.continuous_lem_5
      fun p hp q hq => AuxNs285.aux_decl_208 hp hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact mem_of_continuous_lem_4 ih ih (fun X _ => X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ => X.map t ⊔ (ρ'.low b₀).pow κ) (continuous_lem_220 t _) (continuous_lem_220 t _)
      fun p hp _ _ => AuxNs285.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ h_step_34693 h_step_53008 =>
    exact mem_of_continuous_lem_4 h_step_34693 h_step_53008 (fun X Y => X ⊓ Y.aux_sym_254 t) (fun X Y => X ⊓ Y.aux_sym_254 t)
      (continuous_lem_186 t) (continuous_lem_186 t)
      fun p hp q hq => AuxNs285.aux_sym_254 (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
  | lim _ h₁ h₂ ih =>
    exact isClosed_closure.mem_of_tendsto
      ((aux_sym_3498.tendsto_nhds_iff_of_filter_lem.2 h₁).prodMk_nhds (aux_sym_3498.tendsto_nhds_iff_of_filter_lem.2 h₂)) (Eventually.of_forall ih)

theorem eq_of_matrix_nnreal_lem_4 {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R)
    (a : ι → C) (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : AuxNs504 ρ ρ' b₀ ι A A') (hB : AuxNs504 ρ ρ' b₀ ι B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have key : closure (auxDef_4616 ρ ρ' b₀ ι ×ˢ auxDef_4616 ρ ρ' b₀ ι) ⊆
      {x | ρ'.M.rel x.1.2 x.2.2 = c * ρ.M.rel x.1.1 x.2.1} :=
    closure_minimal (fun x hx => AuxNs285.aux_lem_343 hN hx.1 hx.2) (isClosed_eq
      (continuous_lem_128.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_lem_128.comp (continuous_fst.fst.prodMk continuous_snd.fst))))
  exact key (closure_prod_eq.symm.subset (Set.mk_mem_prod (aux_lem_88 hA) (aux_lem_88 hB)))

end aux_sym_4249.AuxNs65.AuxNs2007
