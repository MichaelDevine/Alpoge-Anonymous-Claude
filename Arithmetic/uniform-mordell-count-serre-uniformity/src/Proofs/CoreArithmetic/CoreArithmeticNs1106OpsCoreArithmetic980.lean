module

public import Proofs.CoreArithmetic.CoreArithmeticNs1106OneTensorLiouvilleEq
import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendstoConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal PlacedTensorLiouville.CoreArithmeticTendstoNs
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticTendstoNs CoreArithmeticNs1212
variable {C R : Type} [Preorder C] [Preorder R] {r r' : CoreArithmeticNs760 C R} {ρ : CoreArithmeticNs1212 r} {ρ' : CoreArithmeticNs1212 r'}
  {ι inf_place_fld_8 : Type} [Fintype ι] [Fintype inf_place_fld_8] {b₀ : inf_place_fld_8 → R}

private def coreArithmeticDef_980 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | PolynomialRingsNs74 ρ ρ' b₀ p.1 p.2}

private theorem core_arithmetic_prop_of_cont_lem_10 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : CoreArithmeticNs3872.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem core_arithmetic_eq_of_cont_lem_28 (L : M.toCoreArithmeticNs170.Sub κ) :
    Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => p.1.map t ⊔ L :=
  core_arithmetic_eq_of_cont_lem_10 fun _ _ _ _ => le_add_right ((M.convex_measure_le_lem_2880 _ _ _).trans (M.convex_measure_le_of_mono_lem t _ _))
private theorem core_arithmetic_mem_of_cont_lem_4 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub κ => p.1 ⊓ p.2.tensorLiouvilleDef_10 t :=
  core_arithmetic_eq_of_cont_lem_10 fun _ _ _ _ => (M.core_arithmetic_le_lem_6790 _ _ _ _).trans (add_le_add le_rfl (M.matrix_linear_le_of_matrix_lem_42 t _ _))
end ops

private theorem abs_mem_lem {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : CoreArithmeticNs262 ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (coreArithmeticDef_980 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (PolynomialRingsNs74.mk (.mk a b q p) m)
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    exact core_arithmetic_prop_of_cont_lem_10 (· ⊔ ·) (· ⊔ ·) CoreArithmeticTendstoNs.cont_eq_lem_2 CoreArithmeticTendstoNs.cont_eq_lem_2
      h_step_hyp_39254 h_step_hyp_59888 fun _ h _ h' => PolynomialRingsNs74.abs_eq_lem_14 h h'
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    exact core_arithmetic_prop_of_cont_lem_10 (· ⊓ ·) (· ⊓ ·) CoreArithmeticTendstoNs.cont_eq_lem_12 CoreArithmeticTendstoNs.cont_eq_lem_12
      h_step_hyp_39254 h_step_hyp_59888 fun _ h _ h' => PolynomialRingsNs74.convex_measure_prop_lem_8 h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact core_arithmetic_prop_of_cont_lem_10 (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (core_arithmetic_eq_of_cont_lem_28 t ((ρ.low b₀).pow κ))
      (core_arithmetic_eq_of_cont_lem_28 t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => PolynomialRingsNs74.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    exact core_arithmetic_prop_of_cont_lem_10 (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.tensorLiouvilleDef_10 t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.tensorLiouvilleDef_10 t) (core_arithmetic_mem_of_cont_lem_4 t) (core_arithmetic_mem_of_cont_lem_4 t)
      h_step_hyp_39254 h_step_hyp_59888 fun _ h _ h' => PolynomialRingsNs74.tensorLiouvilleDef_10 t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((tendsto_iff_lem_6.2 lim).prodMk_nhds (tendsto_iff_lem_6.2 lim')) (.of_forall ih)

theorem core_arithmetic_eq_of_matrix_lem_336 {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : CoreArithmeticNs262 ρ ρ' b₀ ι A A') (hB : CoreArithmeticNs262 ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (core_arithmetic_le_of_cont_lem_2.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (core_arithmetic_le_of_cont_lem_2.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (coreArithmeticDef_980 ρ ρ' b₀ ι ×ˢ coreArithmeticDef_980 ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨abs_mem_lem hA, abs_mem_lem hB⟩
  exact closed.closure_subset_iff.2 (fun _ h => PolynomialRingsNs74.tensor_liouville_eq_of_matrix_lem_4 hN h.1 h.2) mem

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
