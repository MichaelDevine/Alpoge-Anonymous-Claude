module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleClassesConvexMeasureClasses
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1644
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 ConvexMeasureNs826

theorem ConvexMeasureNs406.ConvexMeasureNs1992.matrix_linear_eq_zero_of_lin_indep_sum_lem_12 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} {I I' : Finset CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : x = .mvpoly_poly_eq_lem_20 := by
  have h₀ := h.convex_measure_eq_lem_2 h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs with ht
  · rw [h₀.neg t ht, CombinatoricsGraphNs422.combinatorics_graph_le_lem_1098, inf_bot_eq]
  · exact top_unique (CombinatoricsGraphNs422.combinatorics_graph_eq_lem_260.ge.trans (h₀.pos t (not_le.1 ht)))

theorem ConvexMeasureNs406.convex_measure_ne_lem_54 {I : Finset CombinatoricsGraphNs16} (hI : I.Nonempty) : ConvexMeasureNs406.F (coreArithmeticDef_826 I) ≠ .mvpoly_poly_eq_lem_20 := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : coreArithmeticDef_826 I = ⊤ := by simpa [ConvexMeasureNs406.F, ConvexMeasureNs406.mvpoly_poly_eq_lem_20, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : coreArithmeticDef_826 I (fun _ => 0) fun k => ⟨1, ConvexMeasureTypeclass.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 h₂ n hn

namespace ConvexMeasureNs2058
variable (m : ConvexMeasureNs2058 CombinatoricsGraphNs16)

abbrev IsCombinatoricsGraphIffPred16 (I : Finset CombinatoricsGraphNs16) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I) ι S}
abbrev top (I : Finset CombinatoricsGraphNs16) : m.M.F := m.F (.F (coreArithmeticDef_826 I))

variable {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}
theorem convex_measure_eq_lem_1572 (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) : ConvexMeasureClassesNs2 (m.IsCombinatoricsGraphIffPred16 I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem convex_measure_eq_zero_lem_860 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureClassesNs2 (m.IsCombinatoricsGraphIffPred16 I) (m.top I) :=
  m.convex_measure_eq_lem_1572 (ConvexMeasureNs406.convex_measure_lt_lem_286 le_rfl) (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl)
theorem convex_measure_eq_zero_lem_400 (I : Finset CombinatoricsGraphNs16) : (m.top I).integrable_integral_eq_of_tendsto_lem = 0 :=
  (m.rep.integral_eq_lem_234 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (ConvexMeasureNs406.convex_measure_lt_lem_286 le_rfl)).1
theorem convex_measure_eq_zero_lem_990 (hI : I.Nonempty) (a : ℝ) : (m.top I).schemes_curves_eq_lem_2 {a} = 0 :=
  m.rep.convex_measure_eq_zero_lem_506 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (ConvexMeasureNs406.convex_measure_lt_lem_286 le_rfl) (ConvexMeasureNs406.convex_measure_ne_lem_54 hI) a
theorem convex_measure_le_lem_2470 (I : Finset CombinatoricsGraphNs16) (ϱ : ℝ≥0) : m.F (ConvexMeasureNs406.mvpoly_poly_eq_lem_20.lift ϱ I) = ϱ • m.top I := by
  rw [m.convex_measure_eq_lem_320 convex_measure_eq_lem_2768.zero ConvexMeasureNs406.combinatorics_graph_prop_lem_654, m.rep.zero, convex_measure_eq_lem_2852]
theorem convex_measure_eq_lem_4966 (h : x.ConvexMeasureNs1992 I) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (hc : (x.lift ϱ I).Chain2) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.convex_measure_eq_lem_108, m.convex_measure_eq_lem_320 hc (h.lift h_lt_hyp_82)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → ConvexMeasureNs406 CombinatoricsGraphNs16) (β : κ → ℝ)

def convexMeasureDef_496 (I I' : Finset CombinatoricsGraphNs16) (ϱ h_step_hyp_29182 : ℝ) : ℝ :=
  diff_matrix_det_eq_lem v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_hyp_29182 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem disjoint_le_lem_2 (ϱ h_step_hyp_29182 : ℝ) : m.convexMeasureDef_496 v y y' β I I' ϱ h_step_hyp_29182 = m.convexMeasureDef_496 v y' y β I' I h_step_hyp_29182 ϱ := by
  simp only [convexMeasureDef_496, convex_measure_eq_lem_5090 (m.F ((y _).lift ϱ I))]

variable {v y y'} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (hd : Disjoint I I') (hy : ∀ i, (y i).ConvexMeasureNs1992 I) (hy' : ∀ i, (y' i).ConvexMeasureNs1992 I')
  {h_step_hyp_9558 : ℝ} (h₀ : 0 ≤ h_step_hyp_9558) (ch : ∀ ϱ ≥ h_step_hyp_9558, ∀ i, ((y i).lift ϱ I).Chain2) (ch' : ∀ ϱ ≥ h_step_hyp_9558, ∀ i, ((y' i).lift ϱ I').Chain2)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem convex_measure_eq_lem_3120 {ϱ : ℝ} (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) : m.convexMeasureDef_496 v y y' β I I' ϱ ϱ =
    convexMeasureDef_412 m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ).convexMeasureDef_724 (ConvexMeasureNs406.lift ϱ (I ∪ I'))) := by
  rw [convex_measure_eq_lem_5310, convexMeasureDef_496]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ h_lt_hyp_82 i) (ch' ϱ h_lt_hyp_82 i) ((hy i).lift (h₀.trans h_lt_hyp_82)) ((hy' i).lift (h₀.trans h_lt_hyp_82)) hd,
    ← ConvexMeasureNs406.convex_measure_eq_of_disjoint_lem_26 (hy i) (hy' i) hd (h₀.trans h_lt_hyp_82)]
  rfl

include core_arithmetic_eq_lem_15176
theorem convex_measure_le_lem_2586 {ϱ σ h_step_hyp_29182 : ℝ} (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) (hσ : ϱ ≤ σ) (h_le_hyp_3258 : h_step_hyp_9558 ≤ h_step_hyp_29182) :
    m.convexMeasureDef_496 v y y' β I I' σ h_step_hyp_29182 ≤ m.convexMeasureDef_496 v y y' β I I' ϱ h_step_hyp_29182 := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := card_le_lem_308 m.mass core_arithmetic_eq_lem_15176 (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_hyp_29182 I')) β
  rw [FilteredRingGrading.integral_le_lem_12, convex_measure_eq_zero_lem_400, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [convexMeasureDef_496]
  congr 1
  funext i
  rw [← m.convex_measure_eq_lem_4966 (hy i) (h₀.trans h_lt_hyp_82) (ch ϱ h_lt_hyp_82 i)]
  exact Indep.convex_measure_eq_lem_1594 (m.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _)
    ((m.convex_measure_eq_zero_lem_860 I).smul (CoreArithmeticNs170.abs_eq_lem_342 _) τ) (m.convex_measure_eq_lem_1572 (ch ϱ h_lt_hyp_82 i) ((hy i).lift (h₀.trans h_lt_hyp_82)))
    (m.convex_measure_eq_lem_1572 (ch' h_step_hyp_29182 h_le_hyp_3258 i) ((hy' i).lift (h₀.trans h_le_hyp_3258)))

theorem convex_measure_le_of_tendsto_lem_16 {L : ℝ} (lim : Tendsto (fun ϱ => m.convexMeasureDef_496 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ h_step_hyp_29182 : ℝ}
    (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) (h_le_hyp_3258 : h_step_hyp_9558 ≤ h_step_hyp_29182) : L ≤ m.convexMeasureDef_496 v y y' β I I' ϱ h_step_hyp_29182 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop h_step_hyp_29182] with σ h h'
  refine (m.convex_measure_le_lem_2586 β core_arithmetic_eq_lem_15176 hd hy hy' h₀ ch ch' h_lt_hyp_82 h (h_le_hyp_3258.trans h')).trans ?_
  rw [disjoint_le_lem_2, m.disjoint_le_lem_2 v y]
  exact m.convex_measure_le_lem_2586 β core_arithmetic_eq_lem_15176 hd.symm hy' hy h₀ ch' ch h_le_hyp_3258 h' h_lt_hyp_82

theorem card_mem_of_tendsto_lem {L : ℝ} (lim : Tendsto (fun ϱ => m.convexMeasureDef_496 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) {η : ℝ} (B : ConvexMeasureStruct66 (m.IsCombinatoricsGraphIffPred16 I) (m.IsCombinatoricsGraphIffPred16 I') (m.top I) (m.top I') ϱ η) :
    diff_matrix_det_eq_lem v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.convexMeasureDef_496 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.convex_measure_eq_lem_1572 (ch ϱ h_lt_hyp_82 i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.convex_measure_eq_lem_1572 (ch' ϱ h_lt_hyp_82 i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, h_step_hyp_9558 ≤ ϱ + σ := fun σ => h_lt_hyp_82.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower core_arithmetic_eq_lem_15176 _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper core_arithmetic_eq_lem_15176 _ _ β s s'⟩
  · rw [m.convex_measure_eq_lem_4966 (hy' i) ϱ.coe_nonneg (ch' ϱ h_lt_hyp_82 i)]
    exact m.convex_measure_eq_lem_1572 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.convex_measure_eq_lem_4966 (hy i) ϱ.coe_nonneg (ch ϱ h_lt_hyp_82 i),
      fun i => m.convex_measure_eq_lem_4966 (hy' i) ϱ.coe_nonneg (ch' ϱ h_lt_hyp_82 i)]
    exact m.convex_measure_le_of_tendsto_lem_16 β core_arithmetic_eq_lem_15176 hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : ConvexMeasureStruct66 (m.IsCombinatoricsGraphIffPred16 I) (m.IsCombinatoricsGraphIffPred16 I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : B.N.F :=
  if x = .mvpoly_poly_eq_lem_20 then 0 else if x.ConvexMeasureNs1992 I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem convex_measure_eq_zero_lem_998 : approx B .mvpoly_poly_eq_lem_20 = 0 := ite_eq_left rfl

theorem disjoint_eq_lem_68 (h : x.ConvexMeasureNs1992 I) (hc : (x.lift ϱ I).Chain2) : ConvexMeasureClassesNs2 B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.mvpoly_poly_eq_lem_20 B.closed, B.steps _ (m.convex_measure_eq_lem_1572 hc (h.lift ϱ.coe_nonneg))]

theorem convex_measure_prop_of_disjoint_lem_4 (hd : Disjoint I I') (h : x.ConvexMeasureNs1992 I') (hc : (x.lift ϱ I').Chain2) :
    ConvexMeasureClassesNs2 B.prop_fld_496 (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.mvpoly_poly_eq_lem_20 B.closed', absurd (h₁.matrix_linear_eq_zero_of_lin_indep_sum_lem_12 h hd) h₀,
    B.steps' _ (m.convex_measure_eq_lem_1572 hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem tensor_liouville_le_lem_122 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) :
    dist (approx B x) (B.G (m.F ((if x.ConvexMeasureNs1992 I then x else .mvpoly_poly_eq_lem_20).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.ConvexMeasureNs1992 I then .mvpoly_poly_eq_lem_20 else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.artin_galois_le_of_matrix_prime_lem
  have h₃ := (convex_measure_eq_zero_lem_728 _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := convex_measure_eq_lem_7224 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [convex_measure_eq_lem_2852, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [convex_measure_le_lem_2470, convex_measure_le_lem_2470]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ ConvexMeasureNs406.combinatorics_graph_prop_lem_654) h
  · rw [convex_measure_le_lem_2470, convex_measure_le_lem_3588]; linarith
  · rw [convex_measure_le_lem_2470, convex_measure_eq_lem_5090, convex_measure_le_lem_3588]; linarith

theorem ConvexMeasureNs94.tendsto_eq_of_disjoint_lem {J : MatrixStruct66 CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : m.ConvexMeasureNs94 J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, ConvexMeasureStruct66 (m.IsCombinatoricsGraphIffPred16 I) (m.IsCombinatoricsGraphIffPred16 I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ)
    (hs : s.CoreArithmeticModelNs fun x => x.ConvexMeasureNs1992 I ∨ x.ConvexMeasureNs1992 I') :
    Tendsto (fun n => convexMeasureDef_412 (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v := hs.2
  set y : κ → ConvexMeasureNs406 CombinatoricsGraphNs16 := fun i => if (x i).ConvexMeasureNs1992 I then x i else .mvpoly_poly_eq_lem_20 with hy₀
  set y' : κ → ConvexMeasureNs406 CombinatoricsGraphNs16 := fun i => if (x i).ConvexMeasureNs1992 I then .mvpoly_poly_eq_lem_20 else x i with h_step_hyp_39296
  have hy : ∀ i, (y i).ConvexMeasureNs1992 I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, ConvexMeasureNs406.combinatorics_graph_prop_lem_654]
  have hy' : ∀ i, (y' i).ConvexMeasureNs1992 I' := fun i => by
    simp only [h_step_hyp_39296]; split_ifs with h
    exacts [ConvexMeasureNs406.combinatorics_graph_prop_lem_654, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, h_step_hyp_39296]; split_ifs
    exacts [ConvexMeasureNs406.convex_measure_eq_lem_310 _, (ConvexMeasureNs406.add_comm' _ _).trans (ConvexMeasureNs406.convex_measure_eq_lem_310 _)]
  have on : WittSubspaceNs1120.ArtinGaloisNs2186 ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨h_step_hyp_9558, h_step_hyp_61716⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).convex_measure_eq_lem_2282).and
      (eventually_all.2 fun i => (hy' i).convex_measure_eq_lem_2282)))
  have h₀ := (h_step_hyp_61716 h_step_hyp_9558 le_rfl).1
  have ch := fun ϱ h => (h_step_hyp_61716 ϱ h).2.1
  have ch' := fun ϱ h => (h_step_hyp_61716 ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.convexMeasureDef_496 v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (matrix_eq_zero_lem_168 ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, core_arithmetic_eq_lem_15176⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop h_step_hyp_9558] with ϱ h_lt_hyp_82
    rw [m.convex_measure_eq_lem_3120 β hd hy hy' h₀ ch ch' h_lt_hyp_82, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have sum_ne_zero_of_abs_lem : ∀ n : ℕ, |convexMeasureDef_412 (approx (B n)) ⟨v, x, β⟩ - diff_matrix_det_eq_lem v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [convex_measure_eq_lem_5310]
    refine (abs_sum_le_lem_64 (B n).mass core_arithmetic_eq_lem_15176 _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => tensor_liouville_le_lem_122 (B n) (x i)
  have abs_le_lem_2164 : ∀ᶠ n : ℕ in atTop, h_step_hyp_9558 ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop h_step_hyp_9558
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [abs_le_lem_2164] with n hn
    have h₁ := (m.card_mem_of_tendsto_lem β core_arithmetic_eq_lem_15176 hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (sum_ne_zero_of_abs_lem n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [abs_le_lem_2164] with n hn
    have h₁ := (m.card_mem_of_tendsto_lem β core_arithmetic_eq_lem_15176 hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (sum_ne_zero_of_abs_lem n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end ConvexMeasureNs2058
end PlacedTensorLiouville
