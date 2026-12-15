module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleClassesConvexMeasureClassesPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1644
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 ConvexMeasureNs826

theorem ConvexMeasureNs406.ConvexMeasureNs1992.matrix_linear_eq_zero_of_lin_indep_sum_lem_12 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} {I I' : Finset CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : x = .mvpoly_poly_eq_lem_20 := by
  funext t
  rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs with ht
  ·
    refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
    by_cases hn : n ∈ I
    · exact CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (((h'.neg t ht).le.trans inf_le_right) e) n
        (Finset.disjoint_left.1 hd hn)
    · exact CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  ·
    refine top_unique fun ω ω' _ => ?_
    let h_step_hyp_22558 : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun n => if n ∈ I then ω n else ω' n
    have e₁ : coreArithmeticDef_826 I ω h_step_hyp_22558 := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => by simp [h_step_hyp_22558, hn]
    have e₂ : coreArithmeticDef_826 I' h_step_hyp_22558 ω' := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => by
      simp [h_step_hyp_22558, Finset.disjoint_right.1 hd hn]
    exact (x t).iseqv.trans (h.pos t (not_le.1 ht) e₁) (h'.pos t (not_le.1 ht) e₂)

theorem ConvexMeasureNs406.convex_measure_ne_lem_54 {I : Finset CombinatoricsGraphNs16} (hI : I.Nonempty) : ConvexMeasureNs406.F (coreArithmeticDef_826 I) ≠ .mvpoly_poly_eq_lem_20 := by
  intro h
  have e := congrFun h 1
  norm_num [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F] at e
  obtain ⟨n, hn⟩ := hI
  have two := ConvexMeasureTypeclass.two_le n
  let ω : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun k => ⟨0, by have := ConvexMeasureTypeclass.two_le k; omega⟩
  let ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16 := Function.update ω n ⟨1, by omega⟩
  have : coreArithmeticDef_826 I ω ω' := e.ge (by trivial)
  have := congrArg Fin.val (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 this n hn)
  simp [ω', ω] at this
  omega

namespace ConvexMeasureNs2058
variable (m : ConvexMeasureNs2058 CombinatoricsGraphNs16)

abbrev IsCombinatoricsGraphIffPred16 (I : Finset CombinatoricsGraphNs16) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I) ι S}
abbrev top (I : Finset CombinatoricsGraphNs16) : m.M.F := m.F (.F (coreArithmeticDef_826 I))

variable {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}
theorem convex_measure_eq_lem_1572 (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) : ConvexMeasureClassesNs2 (m.IsCombinatoricsGraphIffPred16 I) (m.F x) :=
  fun a => CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x, a, hx, h, rfl⟩
theorem convex_measure_eq_zero_lem_860 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureClassesNs2 (m.IsCombinatoricsGraphIffPred16 I) (m.top I) :=
  m.convex_measure_eq_lem_1572 (ConvexMeasureNs406.convex_measure_lt_lem_286 le_rfl) (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl)
theorem convex_measure_eq_zero_lem_400 (I : Finset CombinatoricsGraphNs16) : (m.top I).integrable_integral_eq_of_tendsto_lem = 0 :=
  ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal).2.1 _ (ConvexMeasureNs406.convex_measure_lt_lem_286 le_rfl)).1
theorem convex_measure_eq_zero_lem_990 (hI : I.Nonempty) (a : ℝ) : (m.top I).schemes_curves_eq_lem_2 {a} = 0 :=
  m.rep.convex_measure_eq_zero_lem_506 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (ConvexMeasureNs406.convex_measure_lt_lem_286 le_rfl) (ConvexMeasureNs406.convex_measure_ne_lem_54 hI) a
theorem convex_measure_le_lem_2470 (I : Finset CombinatoricsGraphNs16) (ϱ : ℝ≥0) : m.F (ConvexMeasureNs406.mvpoly_poly_eq_lem_20.lift ϱ I) = ϱ • m.top I := by
  rw [m.convex_measure_eq_lem_320 convex_measure_eq_lem_2768.zero ConvexMeasureNs406.combinatorics_graph_prop_lem_654 ϱ,
    (ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal).1, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
theorem convex_measure_eq_lem_4966 (h : x.ConvexMeasureNs1992 I) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (hc : (x.lift ϱ I).Chain2) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.convex_measure_eq_lem_108 ϱ τ]
  exact (m.convex_measure_eq_lem_320 hc (h.lift h_lt_hyp_82) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → ConvexMeasureNs406 CombinatoricsGraphNs16) (β : κ → ℝ)

def convexMeasureDef_496 (I I' : Finset CombinatoricsGraphNs16) (ϱ h_step_hyp_29182 : ℝ) : ℝ :=
  diff_matrix_det_eq_lem v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_hyp_29182 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem disjoint_le_lem_2 (ϱ h_step_hyp_29182 : ℝ) : m.convexMeasureDef_496 v y y' β I I' ϱ h_step_hyp_29182 = m.convexMeasureDef_496 v y' y β I' I h_step_hyp_29182 ϱ :=
  congrArg (fun z => diff_matrix_det_eq_lem v z β) (funext fun _ => CoreArithmeticNs3666.convex_measure_eq_lem_5090 _ _)

variable {v y y'} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (hd : Disjoint I I') (hy : ∀ i, (y i).ConvexMeasureNs1992 I) (hy' : ∀ i, (y' i).ConvexMeasureNs1992 I')
  {h_step_hyp_9558 : ℝ} (h₀ : 0 ≤ h_step_hyp_9558) (ch : ∀ ϱ ≥ h_step_hyp_9558, ∀ i, ((y i).lift ϱ I).Chain2) (ch' : ∀ ϱ ≥ h_step_hyp_9558, ∀ i, ((y' i).lift ϱ I').Chain2)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem convex_measure_eq_lem_3120 {ϱ : ℝ} (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) : m.convexMeasureDef_496 v y y' β I I' ϱ ϱ =
    convexMeasureDef_412 m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ).convexMeasureDef_724 (ConvexMeasureNs406.lift ϱ (I ∪ I'))) := by
  have h_lt_hyp_1714 := h₀.trans h_lt_hyp_82
  rw [convexMeasureDef_496, convex_measure_eq_lem_5310]
  refine congrArg (fun z => diff_matrix_det_eq_lem v z β) (funext fun i => ?_)
  show _ = m.F (((y i).add (y' i)).lift ϱ (I ∪ I'))
  rw [ConvexMeasureNs406.convex_measure_eq_of_disjoint_lem_26 (hy i) (hy' i) hd h_lt_hyp_1714,
    m.add I I' _ _ (ch ϱ h_lt_hyp_82 i) (ch' ϱ h_lt_hyp_82 i) ((hy i).lift h_lt_hyp_1714) ((hy' i).lift h_lt_hyp_1714) hd]

omit [DecidableEq ρ] [Fintype κ] in
private theorem convex_measure_eq_lem_4296 {ϱ h_step_hyp_29182 : ℝ} (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) (h_le_hyp_3258 : h_step_hyp_9558 ≤ h_step_hyp_29182) (τ : ℝ≥0) :
    m.convexMeasureDef_496 v y y' β I I' (ϱ + τ) h_step_hyp_29182 =
      diff_matrix_det_eq_lem v (fun i => τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_hyp_29182 I'))) β := by
  have h_lt_hyp_1714 := h₀.trans h_lt_hyp_82
  rw [convexMeasureDef_496]
  refine congrArg (fun z => diff_matrix_det_eq_lem v z β) (funext fun i => ?_)
  rw [← m.convex_measure_eq_lem_4966 (hy i) h_lt_hyp_1714 (ch ϱ h_lt_hyp_82 i) τ]
  exact ConvexMeasureNs826.Indep.convex_measure_eq_lem_1594 (fun S hS T hT => m.prod I I' hd S T hS hT)
    (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _)
    ((m.convex_measure_eq_zero_lem_860 I).smul (CoreArithmeticNs170.abs_eq_lem_342 _) τ)
    (m.convex_measure_eq_lem_1572 (ch ϱ h_lt_hyp_82 i) ((hy i).lift h_lt_hyp_1714))
    (m.convex_measure_eq_lem_1572 (ch' h_step_hyp_29182 h_le_hyp_3258 i) ((hy' i).lift (h₀.trans h_le_hyp_3258)))

include core_arithmetic_eq_lem_15176
theorem convex_measure_le_lem_2586 {ϱ σ h_step_hyp_29182 : ℝ} (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) (hσ : ϱ ≤ σ) (h_le_hyp_3258 : h_step_hyp_9558 ≤ h_step_hyp_29182) :
    m.convexMeasureDef_496 v y y' β I I' σ h_step_hyp_29182 ≤ m.convexMeasureDef_496 v y y' β I I' ϱ h_step_hyp_29182 := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add := convex_measure_eq_lem_4296 m (v := v) β hd hy hy' h₀ ch ch' h_lt_hyp_82 h_le_hyp_3258
  have artin_galois_prop_lem_2030 := add 0
  rw [NNReal.coe_zero, add_zero] at artin_galois_prop_lem_2030
  rw [add, artin_galois_prop_lem_2030]
  exact convex_measure_eq_lem_6142 m.mass core_arithmetic_eq_lem_15176 (m.convex_measure_eq_zero_lem_400 I) _ β (zero_le : 0 ≤ τ)

theorem convex_measure_le_of_tendsto_lem_16 {L : ℝ} (lim : Tendsto (fun ϱ => m.convexMeasureDef_496 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ h_step_hyp_29182 : ℝ}
    (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) (h_le_hyp_3258 : h_step_hyp_9558 ≤ h_step_hyp_29182) : L ≤ m.convexMeasureDef_496 v y y' β I I' ϱ h_step_hyp_29182 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop h_step_hyp_29182] with s h₁ h₂
  calc _ ≤ m.convexMeasureDef_496 v y y' β I I' ϱ s :=
        convex_measure_le_lem_2586 m β core_arithmetic_eq_lem_15176 hd hy hy' h₀ ch ch' h_lt_hyp_82 h₁ (h_le_hyp_3258.trans h₂)
    _ ≤ _ := by
        simpa only [disjoint_le_lem_2 m v y'] using convex_measure_le_lem_2586 m β core_arithmetic_eq_lem_15176 hd.symm hy' hy h₀ ch' ch h_le_hyp_3258 h₂ h_lt_hyp_82

theorem card_mem_of_tendsto_lem {L : ℝ} (lim : Tendsto (fun ϱ => m.convexMeasureDef_496 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) {η : ℝ} (B : ConvexMeasureStruct66 (m.IsCombinatoricsGraphIffPred16 I) (m.IsCombinatoricsGraphIffPred16 I') (m.top I) (m.top I') ϱ η) :
    diff_matrix_det_eq_lem v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.convexMeasureDef_496 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have polynomialRingsDef_692 := fun i => m.convex_measure_eq_lem_1572 (ch ϱ h_lt_hyp_82 i) ((hy i).lift ϱ.2)
  have artin_galois_le_lem_2234 := fun i => m.convex_measure_eq_lem_1572 (ch' ϱ h_lt_hyp_82 i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, h_step_hyp_9558 ≤ ϱ + τ := fun τ => le_add_of_le_of_nonneg h_lt_hyp_82 τ.2
  refine ⟨B.lower core_arithmetic_eq_lem_15176 _ _ β polynomialRingsDef_692 artin_galois_le_lem_2234 (fun σ i => ?_) L (fun τ σ => ?_), B.upper core_arithmetic_eq_lem_15176 _ _ β polynomialRingsDef_692 artin_galois_le_lem_2234⟩
  · convert m.convex_measure_eq_lem_1572 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.convex_measure_eq_lem_4966 (hy' i) ϱ.2 (ch' ϱ h_lt_hyp_82 i) σ
  · convert convex_measure_le_of_tendsto_lem_16 m β core_arithmetic_eq_lem_15176 hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z => diff_matrix_det_eq_lem v z β) (funext fun i => congrArg₂ CoreArithmeticNs3666.box
      (m.convex_measure_eq_lem_4966 (hy i) ϱ.2 (ch ϱ h_lt_hyp_82 i) τ) (m.convex_measure_eq_lem_4966 (hy' i) ϱ.2 (ch' ϱ h_lt_hyp_82 i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : ConvexMeasureStruct66 (m.IsCombinatoricsGraphIffPred16 I) (m.IsCombinatoricsGraphIffPred16 I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : B.N.F :=
  if x = .mvpoly_poly_eq_lem_20 then 0 else if x.ConvexMeasureNs1992 I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem convex_measure_eq_zero_lem_998 : approx B .mvpoly_poly_eq_lem_20 = 0 := by
  simp [approx]

theorem disjoint_eq_lem_68 (h : x.ConvexMeasureNs1992 I) (hc : (x.lift ϱ I).Chain2) : ConvexMeasureClassesNs2 B.𝒱 (approx B x) := by
  unfold approx
  split_ifs
  · exact ConvexMeasureClassesNs2.mvpoly_poly_eq_lem_20 B.closed
  · exact B.steps _ (m.convex_measure_eq_lem_1572 hc (h.lift ϱ.2))

theorem convex_measure_prop_of_disjoint_lem_4 (hd : Disjoint I I') (h : x.ConvexMeasureNs1992 I') (hc : (x.lift ϱ I').Chain2) :
    ConvexMeasureClassesNs2 B.prop_fld_496 (approx B x) := by
  unfold approx
  split_ifs with h0 h1
  · exact ConvexMeasureClassesNs2.mvpoly_poly_eq_lem_20 B.closed'
  · exact absurd (h1.matrix_linear_eq_zero_of_lin_indep_sum_lem_12 h hd) h0
  · exact B.steps' _ (m.convex_measure_eq_lem_1572 hc (h.lift ϱ.2))

open Classical in
theorem tensor_liouville_le_lem_122 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) :
    dist (approx B x) (B.G (m.F ((if x.ConvexMeasureNs1992 I then x else .mvpoly_poly_eq_lem_20).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.ConvexMeasureNs1992 I then .mvpoly_poly_eq_lem_20 else x).lift ϱ I'))) ≤ 2 * η := by
  have val_fld_3528 : 0 ≤ η := (dist_nonneg).trans B.small
  unfold approx
  by_cases h0 : x = .mvpoly_poly_eq_lem_20
  ·
    subst h0
    simp only [ite_self, m.convex_measure_le_lem_2470]
    have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.artin_galois_le_of_matrix_prime_lem).trans_eq (two_mul η).symm)
  · by_cases h : x.ConvexMeasureNs1992 I
    · simp only [h0, h, ite_false, ite_true, m.convex_measure_le_lem_2470, CoreArithmeticNs3666.convex_measure_le_lem_3588]
      linarith [B.artin_galois_le_of_matrix_prime_lem]
    · simp only [h0, h, ite_false, m.convex_measure_le_lem_2470, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (B.G _), CoreArithmeticNs3666.convex_measure_le_lem_3588]
      linarith [B.small]

theorem ConvexMeasureNs94.tendsto_eq_of_disjoint_lem {J : MatrixStruct66 CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : m.ConvexMeasureNs94 J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, ConvexMeasureStruct66 (m.IsCombinatoricsGraphIffPred16 I) (m.IsCombinatoricsGraphIffPred16 I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ)
    (hs : s.CoreArithmeticModelNs fun x => x.ConvexMeasureNs1992 I ∨ x.ConvexMeasureNs1992 I') :
    Tendsto (fun n => convexMeasureDef_412 (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, core_arithmetic_eq_lem_15176⟩ := hs
  let y : κ → ConvexMeasureNs406 CombinatoricsGraphNs16 := fun i => if (s.x i).ConvexMeasureNs1992 I then s.x i else .mvpoly_poly_eq_lem_20
  let y' : κ → ConvexMeasureNs406 CombinatoricsGraphNs16 := fun i => if (s.x i).ConvexMeasureNs1992 I then .mvpoly_poly_eq_lem_20 else s.x i
  have hy : ∀ i, (y i).ConvexMeasureNs1992 I := fun i => by
    by_cases h : (s.x i).ConvexMeasureNs1992 I <;> simp [y, h, ConvexMeasureNs406.combinatorics_graph_prop_lem_654]
  have hy' : ∀ i, (y' i).ConvexMeasureNs1992 I' := fun i => by
    by_cases h : (s.x i).ConvexMeasureNs1992 I <;> simp [y', h, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, (hx i).resolve_left]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i => by
    by_cases h : (s.x i).ConvexMeasureNs1992 I <;> simp [y, y', h, ConvexMeasureNs406.convex_measure_eq_lem_310, ConvexMeasureNs406.add_comm' ConvexMeasureNs406.mvpoly_poly_eq_lem_20]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (hy i).convex_measure_eq_lem_2282).and
    ((eventually_all.2 fun i => (hy' i).convex_measure_eq_lem_2282).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h => (ha ϱ h).1
  have ch' := fun ϱ h => (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ => m.convexMeasureDef_496 s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (matrix_eq_zero_lem_168 s (I ∪ I') ⟨fun i => (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), core_arithmetic_eq_lem_15176⟩ fun i => (hx i).elim
      (·.convex_measure_eq_lem_60 Finset.subset_union_left) (·.convex_measure_eq_lem_60 Finset.subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ h_lt_hyp_82
    rw [convex_measure_eq_lem_3120 m s.β hd hy hy' h₀ ch ch' h_lt_hyp_82]
    simp only [hsum]
  have err (n : ℕ) : |convexMeasureDef_412 (approx (B n)) s - diff_matrix_det_eq_lem s.v (fun i =>
      (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂ (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) s.β|
      ≤ Fintype.card κ * (2 * (1 / ((n : ℝ) + 1))) := by
    rw [convex_measure_eq_lem_5310]
    refine (abs_sum_le_lem_64 (B n).mass core_arithmetic_eq_lem_15176 _ _ s.β).trans
      ((Finset.sum_le_sum fun i _ => tensor_liouville_le_lem_122 (B n) (s.x i)).trans ?_)
    simp
  have e : Tendsto (fun n : ℕ => (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Fintype.card ρ + 2 * Fintype.card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => J s - (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (h := fun n : ℕ => m.convexMeasureDef_496 s.v y y' s.β I I' ((n : ℝ≥0) : ℝ) ((n : ℝ≥0) : ℝ) +
      (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_const_nhds.sub e)
    (by simpa [Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := card_mem_of_tendsto_lem m s.β core_arithmetic_eq_lem_15176 hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 (err n)
    linarith [b.1, b.2, c.1, c.2]

end ConvexMeasureNs2058
end PlacedTensorLiouville
