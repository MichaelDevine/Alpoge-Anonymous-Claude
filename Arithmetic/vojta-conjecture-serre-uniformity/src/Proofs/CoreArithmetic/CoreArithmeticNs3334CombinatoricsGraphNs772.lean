module

public import Proofs.MatrixLinear.CoreArithmeticNs3334MatrixLinearEq

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub CoreArithmeticNs1212

variable {C R : Type} {r r' : PolynomialRingsNs2058 C R} {ρ : CoreArithmeticNs1212 r} {ρ' : CoreArithmeticNs1212 r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def CombinatoricsGraphNs772 (k₀ : Tag R) (W : CoreArithmeticNs106 ρ.M A B) (W' : CoreArithmeticNs106 ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem matrix_eq_lem_2284 (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (abs_le_lem_1646 ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : CoreArithmeticNs106 ρ.M A B} {W' : CoreArithmeticNs106 ρ'.M A' B'}

namespace CombinatoricsGraphNs772

theorem matrix_linear_eq_lem_11716 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') (h₀ : CombinatoricsGraphNs772 k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_step_hyp_36200, rfl⟩ := h₀
  rw [W.convex_measure_eq_lem_5094 ι _ _ h₁ h₂ h₃ h₄, W'.convex_measure_eq_lem_5094 ι _ _ h₁' h₂' h₃' h_step_hyp_36200,
    CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem abs_eq_lem_14 {S S' T T'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') (h₀ : CombinatoricsGraphNs772 k₀ W W' ι T T') : CombinatoricsGraphNs772 k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_step_hyp_36200, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.prop_fld_2222 ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' h_step_hyp_36200, W'.prop_fld_2222 ι _ _ h₁' h₂' h₃' h_step_hyp_36200⟩

theorem convex_measure_prop_lem_8 {S S' T T'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') (h₀ : CombinatoricsGraphNs772 k₀ W W' ι T T') : CombinatoricsGraphNs772 k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_step_hyp_36200, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.convex_measure_eq_lem_4902 ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.convex_measure_eq_lem_4902 ι _ _ h₁' h₂' h₃' h_step_hyp_36200⟩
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

theorem map (t : Matrix κ ι ℚ) {S S'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') : CombinatoricsGraphNs772 k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [matrix_eq_lem_2284, matrix_eq_lem_2284, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((matrix_le_lem_6 t h₂).trans (sum_le_of_matrix_lem_28 t A)) (matrix_linear_le_lem_1692 L.le),
    W.matrix_le_fld_4 t X h₁ h₂⟩, le_sup_right, sup_le ((matrix_le_lem_6 t h₂').trans (sum_le_of_matrix_lem_28 t A')) (matrix_linear_le_lem_1692 L.le'),
    W'.matrix_le_fld_4 t X' h₁' h₂'⟩

theorem core_arithmetic_eq_lem_19518 : CombinatoricsGraphNs772 k₀ W W' Unit ⊤ ⊤ := by
  have hc := CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : PolynomialRingsNs2058 C R} (σ : CoreArithmeticNs1212 s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [matrix_eq_lem_208, inf_top_eq, CoreArithmeticNs170.Sub.matrix_eq_lem, matrix_eq_lem_2284, matrix_mem_lem_262, e, matrix_eq_lem_2734, matrix_eq_lem_2984] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(matrix_mem_lem_262 B).le.trans L.le, (matrix_mem_lem_262 A).ge, (congrArg _ (matrix_mem_lem_262 A).symm).trans (W.prop_fld_1422 _)⟩,
    (matrix_mem_lem_262 B').le.trans L.le', (matrix_mem_lem_262 A').ge, (congrArg _ (matrix_mem_lem_262 A').symm).trans (W'.prop_fld_1422 _)⟩

theorem IsWittSubspaceLePred2 (ι : Type) [Fintype ι] : CombinatoricsGraphNs772 k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.core_arithmetic_eq_lem_19518
  have e : ∀ (M : CoreArithmeticNs170.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (submodule_matrix_iff_lem_4.2 (matrix_abs_lt_lem _).ge)
  rwa [e, e] at h

theorem core_arithmetic_prop_lem_48 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, CombinatoricsGraphNs772 k₀ W W' ι (S j) (S' j)) : CombinatoricsGraphNs772 k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.IsWittSubspaceLePred2 ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).abs_eq_lem_14 ih

theorem det_ne_zero_of_lin_indep_lem (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, CombinatoricsGraphNs772 k₀ W W' Unit (U i) (U' i)) : CombinatoricsGraphNs772 k₀ W W' μ (det_ne_zero_of_lin_indep_lem q U) (det_ne_zero_of_lin_indep_lem q U') :=
  L.core_arithmetic_prop_lem_48 univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : CombinatoricsGraphNs772 k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.det_ne_zero_of_lin_indep_lem (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.core_arithmetic_eq_lem_19518
  rwa [matrix_eq_lem_2734, matrix_eq_lem_2734, matrix_eq_lem_2984, matrix_eq_lem_2984, matrix_linear_le_lem_1510, matrix_linear_le_lem_1510] at h

theorem tensorLiouvilleDef_10 (t : Matrix κ ι ℚ) {T T'} (h : CombinatoricsGraphNs772 k₀ W W' κ T T') : CombinatoricsGraphNs772 k₀ W W' ι (T.tensorLiouvilleDef_10 t) (T'.tensorLiouvilleDef_10 t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.convex_measure_eq_lem_5094 ι _ _ (matrix_linear_le_lem_1692 L.le) le_rfl h₁ h₂, e]; exact W.N.convex_measure_eq_zero_lem_766 le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.convex_measure_eq_lem_5094 ι _ _ (matrix_linear_le_lem_1692 L.le') le_rfl h₁' h₂', e']; exact W'.N.convex_measure_eq_zero_lem_766 le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_step_hyp_36200, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (submodule_matrix_iff_lem_4.1 ((sum_le_of_matrix_lem_28 t B).trans h₃)), inf_le_left, W.matrix_le_fld_6 t Y h₃ h₄⟩,
    le_inf h₁' (submodule_matrix_iff_lem_4.1 ((sum_le_of_matrix_lem_28 t B').trans h₃')), inf_le_left, W'.matrix_le_fld_6 t Y' h₃' h_step_hyp_36200⟩

theorem core_arithmetic_prop_lem_52 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, CombinatoricsGraphNs772 k₀ W W' ι (S j) (S' j)) : CombinatoricsGraphNs772 k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).convex_measure_prop_lem_8 ih

theorem polynomial_rings_eq_lem_4394 (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, CombinatoricsGraphNs772 k₀ W W' Unit (K k) (K' k)) : CombinatoricsGraphNs772 k₀ W W' μ (polynomial_rings_eq_lem_4394 p K) (polynomial_rings_eq_lem_4394 p K') :=
  L.core_arithmetic_prop_lem_52 univ fun k => L.tensorLiouvilleDef_10 _ (h k)

theorem convexMeasureDef_624 {S S' T T'} (hS : CombinatoricsGraphNs772 k₀ W W' ι S S') (hT : CombinatoricsGraphNs772 k₀ W W' κ T T') :
    CombinatoricsGraphNs772 k₀ W W' (ι × κ) (S.convexMeasureDef_624 T) (S'.convexMeasureDef_624 T') := by
  rw [matrix_eq_lem_142, matrix_eq_lem_142]
  exact (L.core_arithmetic_prop_lem_52 univ fun _ => L.tensorLiouvilleDef_10 _ hS).convex_measure_prop_lem_8 (L.core_arithmetic_prop_lem_52 univ fun _ => L.tensorLiouvilleDef_10 _ hT)

theorem matrix_linear_eq_lem_11716 {S S'} (h : CombinatoricsGraphNs772 k₀ W W' ι S S') : ConvexMeasureNs826.matrixLinearDef_900 S = ConvexMeasureNs826.matrixLinearDef_900 S' := by
  rw [ConvexMeasureNs826.matrixLinearDef_900, ConvexMeasureNs826.matrixLinearDef_900, h.matrix_linear_eq_lem_11716 L.hN (L.IsWittSubspaceLePred2 ι)]

theorem core_arithmetic_exists_lem_20 {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', CombinatoricsGraphNs772 k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : MatrixLinearNs116 𝒰 ι S) :
    ∃ S', CombinatoricsGraphNs772 k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = LiouvilleMeasureExtraction.det_ne_zero_of_lin_indep_lem q U') ∨ ∃ p, S' = LiouvilleMeasureExtraction.polynomial_rings_eq_lem_4394 p U') := by
  obtain ⟨κ, _, U, hU, sumDef_264⟩ := MatrixLinearStruct252 hS
  have : ∀ k, ∃ U', CombinatoricsGraphNs772 k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.core_arithmetic_eq_lem_19518, ht⟩
    · exact ⟨⊥, h ▸ L.IsWittSubspaceLePred2 Unit, hb⟩
  choose U' hU' hQ using this
  rcases sumDef_264 with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.det_ne_zero_of_lin_indep_lem q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.polynomial_rings_eq_lem_4394 p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end CoreArithmeticNs2200

theorem core_arithmetic_le_lem_3158 (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c b ∧ ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.abs_exists_lem_32 k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.abs_exists_lem_32 k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem CoreArithmeticNs2200.core_arithmetic_prop_lem_2 {γ : ℝ → C} {c : ℝ} (L : CoreArithmeticNs2200 ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    CombinatoricsGraphNs772 k₀ W W' Unit (W.read Unit (ρ.core_arithmetic_prop_lem_2 k₀ γ c b)) (W'.read Unit (ρ'.core_arithmetic_prop_lem_2 k₀ γ c b)) := by
  refine ⟨_, _, ρ.tensor_liouville_eq_lem_736 ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [matrix_mem_lem_262]
  · rw [L.hB]; exact (core_arithmetic_le_lem_3158 ρ k₀ γ c b).1
  · rw [L.hA]; exact (core_arithmetic_le_lem_3158 ρ k₀ γ c b).2
  · rw [L.hB']; exact (core_arithmetic_le_lem_3158 ρ' k₀ γ c b).1
  · rw [L.hA']; exact (core_arithmetic_le_lem_3158 ρ' k₀ γ c b).2

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
