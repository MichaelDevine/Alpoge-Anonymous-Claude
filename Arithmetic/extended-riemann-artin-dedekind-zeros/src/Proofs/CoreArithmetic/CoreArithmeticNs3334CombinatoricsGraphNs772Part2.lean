module

public import Proofs.MatrixLinear.CoreArithmeticNs3334CoeffLe120

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub CoreArithmeticNs1212

variable {C R : Type} {r r' : PolynomialRingsNs2058 C R} {ρ : CoreArithmeticNs1212 r} {ρ' : CoreArithmeticNs1212 r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def CombinatoricsGraphNs772 (k₀ : Tag R) (W : CoreArithmeticNs106 ρ.M A B) (W' : CoreArithmeticNs106 ρ'.M A' B') (ι : Type) [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem matrix_eq_lem_2284 (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ := by
  simp [CoreArithmeticNs1212.low]

private theorem core_arithmetic_eq_lem_82 {M : CoreArithmeticNs3872.{0} ℚ} {A B : M.toCoreArithmeticNs170.Sub Unit} (W : CoreArithmeticNs106 M A B) (hBA : B ≤ A)
    {Z : M.toCoreArithmeticNs170.Sub ι} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.convex_measure_eq_lem_5094 ι _ _ (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hBA) le_rfl hB hA, W.prop_fld_1422, h]
    exact W.N.convex_measure_eq_zero_lem_766 le_rfl

variable {W : CoreArithmeticNs106 ρ.M A B} {W' : CoreArithmeticNs106 ρ'.M A' B'}

namespace CombinatoricsGraphNs772

theorem matrix_linear_eq_lem_11716 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S')
    (h₀ : CombinatoricsGraphNs772 k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.convex_measure_eq_lem_5094 _ _ _ hB hA hC hD, W'.convex_measure_eq_lem_5094 _ _ _ hB' hA' hC' hD',
    hX.tensor_liouville_eq_of_matrix_lem_4 (c := 1) (fun b a m => by rw [hN, one_mul]) hY, ENNReal.coe_one, one_mul]

theorem abs_eq_lem_14 {S S' T T'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') (h₀ : CombinatoricsGraphNs772 k₀ W W' ι T T') :
    CombinatoricsGraphNs772 k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.prop_fld_2222 _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.prop_fld_2222 _ _ _ hB' hA' hC' hD'⟩

theorem convex_measure_prop_lem_8 {S S' T T'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') (h₀ : CombinatoricsGraphNs772 k₀ W W' ι T T') :
    CombinatoricsGraphNs772 k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.convex_measure_eq_lem_4902 _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.convex_measure_eq_lem_4902 _ _ _ hB' hA' hC' hD'⟩
end CombinatoricsGraphNs772

structure CoreArithmeticNs2200 (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace CoreArithmeticNs2200
variable {c₀ : Tag C} (L : CoreArithmeticNs2200 c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') :
    CombinatoricsGraphNs772 k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  rw [matrix_eq_lem_2284, matrix_eq_lem_2284, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((matrix_le_lem_6 t hA).trans (sum_le_of_matrix_lem_28 t A))
    (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 L.le), W.matrix_le_fld_4 t X hB hA⟩, le_sup_right,
    sup_le ((matrix_le_lem_6 t hA').trans (sum_le_of_matrix_lem_28 t A')) (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 L.le'),
    W'.matrix_le_fld_4 t X' hB' hA'⟩

theorem core_arithmetic_eq_lem_19518 : CombinatoricsGraphNs772 k₀ W W' Unit ⊤ ⊤ := by
  have e := CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp only [matrix_eq_lem_208, inf_top_eq, matrix_eq_lem_2734, Function.comp_def, matrix_eq_lem_2984, matrix_mem_lem_262,
    CoreArithmeticNs170.Sub.matrix_eq_lem, matrix_eq_lem_2284] at e
  rw [← L.hA, ← L.hA'] at e
  have h := W.prop_fld_1422 Unit
  have h' := W'.prop_fld_1422 Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [matrix_mem_lem_262, L.le, L.le', le_rfl]

theorem IsWittSubspaceLePred2 (ι : Type) [Fintype ι] : CombinatoricsGraphNs772 k₀ W W' ι ⊥ ⊥ := by
  simpa only [matrix_abs_lt_lem_54] using L.map (0 : Matrix ι Unit ℚ) L.core_arithmetic_eq_lem_19518

theorem core_arithmetic_prop_lem_48 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, CombinatoricsGraphNs772 k₀ W W' ι (S j) (S' j)) : CombinatoricsGraphNs772 k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.IsWittSubspaceLePred2 ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).abs_eq_lem_14 ih

theorem det_ne_zero_of_lin_indep_lem (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, CombinatoricsGraphNs772 k₀ W W' Unit (U i) (U' i)) : CombinatoricsGraphNs772 k₀ W W' μ (det_ne_zero_of_lin_indep_lem q U) (det_ne_zero_of_lin_indep_lem q U') :=
  L.core_arithmetic_prop_lem_48 _ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : CombinatoricsGraphNs772 k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [matrix_eq_lem_2734, matrix_eq_lem_2984, matrix_linear_le_lem_1510] using L.det_ne_zero_of_lin_indep_lem (1 : Matrix ι ι ℚ) fun _ => L.core_arithmetic_eq_lem_19518

theorem tensorLiouvilleDef_10 (t : Matrix κ ι ℚ) {T T'} (h : CombinatoricsGraphNs772 k₀ W W' κ T T') :
    CombinatoricsGraphNs772 k₀ W W' ι (T.tensorLiouvilleDef_10 t) (T'.tensorLiouvilleDef_10 t) := by
  obtain ⟨Z, Z', IsConvexMeasureExistsPred82, ⟨h_disjoint_hyp_40, h_mem_hyp_714, h_step_hyp_40950⟩, h_step_hyp_53758, h_step_hyp_60242, h_step_hyp_52892⟩ := L.top ι
  obtain rfl := core_arithmetic_eq_lem_82 W L.le h_disjoint_hyp_40 h_mem_hyp_714 h_step_hyp_40950
  obtain rfl := core_arithmetic_eq_lem_82 W' L.le' h_step_hyp_53758 h_step_hyp_60242 h_step_hyp_52892
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, IsConvexMeasureExistsPred82.comap t hY, ⟨le_inf h_disjoint_hyp_40 (submodule_matrix_iff_lem_4.1 ((sum_le_of_matrix_lem_28 t B).trans hB)),
    inf_le_left, W.matrix_le_fld_6 t Y hB hA⟩, le_inf h_step_hyp_53758 (submodule_matrix_iff_lem_4.1
    ((sum_le_of_matrix_lem_28 t B').trans hB')), inf_le_left, W'.matrix_le_fld_6 t Y' hB' hA'⟩

theorem core_arithmetic_prop_lem_52 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, CombinatoricsGraphNs772 k₀ W W' ι (S j) (S' j)) : CombinatoricsGraphNs772 k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).convex_measure_prop_lem_8 ih

theorem polynomial_rings_eq_lem_4394 (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, CombinatoricsGraphNs772 k₀ W W' Unit (K k) (K' k)) : CombinatoricsGraphNs772 k₀ W W' μ (polynomial_rings_eq_lem_4394 p K) (polynomial_rings_eq_lem_4394 p K') :=
  L.core_arithmetic_prop_lem_52 _ fun k => L.tensorLiouvilleDef_10 _ (h k)

theorem convexMeasureDef_624 {S S' T T'} (hS : CombinatoricsGraphNs772 k₀ W W' ι S S') (hT : CombinatoricsGraphNs772 k₀ W W' κ T T') :
    CombinatoricsGraphNs772 k₀ W W' (ι × κ) (S.convexMeasureDef_624 T) (S'.convexMeasureDef_624 T') := by
  rw [matrix_eq_lem_142, matrix_eq_lem_142]
  exact (L.core_arithmetic_prop_lem_52 _ fun _ => L.tensorLiouvilleDef_10 _ hS).convex_measure_prop_lem_8 (L.core_arithmetic_prop_lem_52 _ fun _ => L.tensorLiouvilleDef_10 _ hT)

theorem matrix_linear_eq_lem_11716 {S S'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') : ConvexMeasureNs826.matrixLinearDef_900 S = ConvexMeasureNs826.matrixLinearDef_900 S' := by
  rw [ConvexMeasureNs826.matrixLinearDef_900, ConvexMeasureNs826.matrixLinearDef_900, CombinatoricsGraphNs772.matrix_linear_eq_lem_11716 L.hN h (L.IsWittSubspaceLePred2 ι)]

theorem core_arithmetic_exists_lem_20 {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', CombinatoricsGraphNs772 k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : MatrixLinearNs116 𝒰 ι S) :
    ∃ S', CombinatoricsGraphNs772 k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = LiouvilleMeasureExtraction.det_ne_zero_of_lin_indep_lem q U') ∨ ∃ p, S' = LiouvilleMeasureExtraction.polynomial_rings_eq_lem_4394 p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := MatrixLinearStruct252 hS
  have core_arithmetic_eq_lem_8462 : ∀ k, ∃ U', CombinatoricsGraphNs772 k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    exacts [h𝒰 _ h, ⟨⊤, by rw [h]; exact L.core_arithmetic_eq_lem_19518, ht⟩, ⟨⊥, by rw [h]; exact L.IsWittSubspaceLePred2 Unit, hb⟩]
  choose U' hU' hQ using core_arithmetic_eq_lem_8462
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.det_ne_zero_of_lin_indep_lem q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.polynomial_rings_eq_lem_4394 p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end CoreArithmeticNs2200

theorem core_arithmetic_le_lem_3158 (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c b ∧ ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  have h := abs_exists_lem_32 ρ k₀ γ c b
  refine ⟨h.2 ?_, h.1 ⟨0, le_rfl, by simp⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact le_sup_right

theorem CoreArithmeticNs2200.core_arithmetic_prop_lem_2 {γ : ℝ → C} {c : ℝ} (L : CoreArithmeticNs2200 ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    CombinatoricsGraphNs772 k₀ W W' Unit (W.read Unit (ρ.core_arithmetic_prop_lem_2 k₀ γ c b)) (W'.read Unit (ρ'.core_arithmetic_prop_lem_2 k₀ γ c b)) := by
  have h := core_arithmetic_le_lem_3158 ρ k₀ γ c b
  have h' := core_arithmetic_le_lem_3158 ρ' k₀ γ c b
  refine ⟨_, _, tensor_liouville_eq_lem_736 ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [matrix_mem_lem_262, L.hA, L.hB, L.hA', L.hB', h.1, h.2, h'.1, h'.2]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
