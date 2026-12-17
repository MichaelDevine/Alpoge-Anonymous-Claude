module

public import Proofs.Matrix.MatrixEnnrealNnrealEq
import Proofs.Matrix.MatrixTendstoNhdsLe4

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal aux_sym_4249.aux_sym_3498
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2007
open AuxStruct26 AuxStruct26.Sub aux_sym_3498 AuxNs2179
variable {C R : Type} [Preorder C] [Preorder R] {r r' : AuxNs1445 C R} {ρ : AuxNs2179 r} {ρ' : AuxNs2179 r'}
  {ι aux_sym_6518 : Type} [Fintype ι] [Fintype aux_sym_6518] {b₀ : aux_sym_6518 → R}

private def auxDef_4616 (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r') (b₀ : aux_sym_6518 → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | AuxNs285 ρ ρ' b₀ p.1 p.2}

private theorem mem_of_continuous_lem_4 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : AuxStruct328.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_lem_220 (L : M.toAuxStruct26.Sub κ) :
    Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => p.1.map t ⊔ L :=
  continuous_lem_148 fun _ _ _ _ => le_add_right ((M.aux_le_lem_7067 _ _ _).trans (M.aux_le_lem_1306 t _ _))
private theorem continuous_lem_186 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub κ => p.1 ⊓ p.2.aux_sym_254 t :=
  continuous_lem_148 fun _ _ _ _ => (M.aux_le_lem_10618 _ _ _ _).trans (add_le_add le_rfl (M.le_of_matrix_lem_122 t _ _))
end ops

private theorem aux_lem_88 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : AuxNs504 ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (auxDef_4616 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (AuxNs285.mk (.mk a b q p) m)
  | sup _ _ h_step_34693 h_step_53008 =>
    exact mem_of_continuous_lem_4 (· ⊔ ·) (· ⊔ ·) aux_sym_3498.continuous_lem aux_sym_3498.continuous_lem
      h_step_34693 h_step_53008 fun _ h _ h' => AuxNs285.aux_decl_213 h h'
  | inf _ _ h_step_34693 h_step_53008 =>
    exact mem_of_continuous_lem_4 (· ⊓ ·) (· ⊓ ·) aux_sym_3498.continuous_lem_5 aux_sym_3498.continuous_lem_5
      h_step_34693 h_step_53008 fun _ h _ h' => AuxNs285.aux_decl_208 h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact mem_of_continuous_lem_4 (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (continuous_lem_220 t ((ρ.low b₀).pow κ))
      (continuous_lem_220 t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => AuxNs285.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ h_step_34693 h_step_53008 =>
    exact mem_of_continuous_lem_4 (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.aux_sym_254 t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.aux_sym_254 t) (continuous_lem_186 t) (continuous_lem_186 t)
      h_step_34693 h_step_53008 fun _ h _ h' => AuxNs285.aux_sym_254 t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((tendsto_nhds_iff_of_filter_lem.2 lim).prodMk_nhds (tendsto_nhds_iff_of_filter_lem.2 lim')) (.of_forall ih)

theorem eq_of_matrix_nnreal_lem_4 {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : AuxNs504 ρ ρ' b₀ ι A A') (hB : AuxNs504 ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuous_lem_128.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_lem_128.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (auxDef_4616 ρ ρ' b₀ ι ×ˢ auxDef_4616 ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨aux_lem_88 hA, aux_lem_88 hB⟩
  exact closed.closure_subset_iff.2 (fun _ h => AuxNs285.aux_lem_343 hN h.1 h.2) mem

end aux_sym_4249.AuxNs65.AuxNs2007
