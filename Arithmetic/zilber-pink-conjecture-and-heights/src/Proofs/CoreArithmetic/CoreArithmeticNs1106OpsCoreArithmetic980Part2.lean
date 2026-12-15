module

public import Proofs.CoreArithmetic.CoreArithmeticNs1106OneTensorLiouvilleEq
import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendstoConvexMeasureEqPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal PlacedTensorLiouville.CoreArithmeticTendstoNs
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticTendstoNs CoreArithmeticNs1212
variable {C R : Type} [Preorder C] [Preorder R] {r r' : CoreArithmeticNs760 C R} {ρ : CoreArithmeticNs1212 r}
  {ρ' : CoreArithmeticNs1212 r'} {ι inf_place_fld_8 : Type} [Fintype ι] [Fintype inf_place_fld_8] {b₀ : inf_place_fld_8 → R}

private def coreArithmeticDef_980 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | PolynomialRingsNs74 ρ ρ' b₀ p.1 p.2}

private theorem core_arithmetic_prop_of_cont_lem_10 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β => f p.1 p.2) (hf' : Continuous fun p : α' × β' => f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : CoreArithmeticNs3872.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem core_arithmetic_eq_of_cont_lem_28 (L : M.toCoreArithmeticNs170.Sub κ) :
    Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => p.1.map t ⊔ L :=
  core_arithmetic_eq_of_cont_lem_10 (f := fun A (_ : M.toCoreArithmeticNs170.Sub ι) => A.map t ⊔ L) fun A A' _ _ =>
    ((M.convex_measure_le_lem_2880 _ _ L).trans (M.convex_measure_le_of_mono_lem t A A')).trans le_self_add
private theorem core_arithmetic_mem_of_cont_lem_4 :
    Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub κ => p.1 ⊓ p.2.tensorLiouvilleDef_10 t :=
  core_arithmetic_eq_of_cont_lem_10 (f := fun A B => A ⊓ B.tensorLiouvilleDef_10 t) fun A A' B B' =>
    (M.core_arithmetic_le_lem_6790 _ _ _ _).trans (add_le_add le_rfl (M.matrix_linear_le_of_matrix_lem_42 t B B'))
end ops

private theorem abs_mem_lem {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : CoreArithmeticNs262 ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (coreArithmeticDef_980 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (PolynomialRingsNs74.mk (CoreArithmeticOneNs.mk a b q p) m)
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    exact core_arithmetic_prop_of_cont_lem_10 h_step_hyp_39254 h_step_hyp_59888 (· ⊔ ·) (· ⊔ ·) CoreArithmeticTendstoNs.cont_eq_lem_2 CoreArithmeticTendstoNs.cont_eq_lem_2
      fun p hp q hq => PolynomialRingsNs74.abs_eq_lem_14 hp hq
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    exact core_arithmetic_prop_of_cont_lem_10 h_step_hyp_39254 h_step_hyp_59888 (· ⊓ ·) (· ⊓ ·) CoreArithmeticTendstoNs.cont_eq_lem_12 CoreArithmeticTendstoNs.cont_eq_lem_12
      fun p hp q hq => PolynomialRingsNs74.convex_measure_prop_lem_8 hp hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact core_arithmetic_prop_of_cont_lem_10 ih ih (fun X _ => X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ => X.map t ⊔ (ρ'.low b₀).pow κ) (core_arithmetic_eq_of_cont_lem_28 t _) (core_arithmetic_eq_of_cont_lem_28 t _)
      fun p hp _ _ => PolynomialRingsNs74.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    exact core_arithmetic_prop_of_cont_lem_10 h_step_hyp_39254 h_step_hyp_59888 (fun X Y => X ⊓ Y.tensorLiouvilleDef_10 t) (fun X Y => X ⊓ Y.tensorLiouvilleDef_10 t)
      (core_arithmetic_mem_of_cont_lem_4 t) (core_arithmetic_mem_of_cont_lem_4 t)
      fun p hp q hq => PolynomialRingsNs74.tensorLiouvilleDef_10 (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
  | lim _ h₁ h₂ ih =>
    exact isClosed_closure.mem_of_tendsto
      ((CoreArithmeticTendstoNs.tendsto_iff_lem_6.2 h₁).prodMk_nhds (CoreArithmeticTendstoNs.tendsto_iff_lem_6.2 h₂)) (Eventually.of_forall ih)

theorem core_arithmetic_eq_of_matrix_lem_336 {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R)
    (a : ι → C) (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : CoreArithmeticNs262 ρ ρ' b₀ ι A A') (hB : CoreArithmeticNs262 ρ ρ' b₀ ι B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have key : closure (coreArithmeticDef_980 ρ ρ' b₀ ι ×ˢ coreArithmeticDef_980 ρ ρ' b₀ ι) ⊆
      {x | ρ'.M.rel x.1.2 x.2.2 = c * ρ.M.rel x.1.1 x.2.1} :=
    closure_minimal (fun x hx => PolynomialRingsNs74.tensor_liouville_eq_of_matrix_lem_4 hN hx.1 hx.2) (isClosed_eq
      (core_arithmetic_le_of_cont_lem_2.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (core_arithmetic_le_of_cont_lem_2.comp (continuous_fst.fst.prodMk continuous_snd.fst))))
  exact key (closure_prod_eq.symm.subset (Set.mk_mem_prod (abs_mem_lem hA) (abs_mem_lem hB)))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
