import Proofs.CombinatoricsGraph.CoreArithmeticNs3364ZmodEq396
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart20
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.convex_measure_le_lem_3904 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a b a']

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.mono_le_lem_122 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a b a']

private theorem core_arithmetic_le_lem_3588 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n}
    (h : K.CombinatoricsGraphNs1010) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have h_eq_hyp_1494 := h.core_arithmetic_le_lem_3370 (i := 9) (j := 20) (by norm_num)
  have hQ := h.core_arithmetic_le_lem_914 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.core_arithmetic_le_lem_5734
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.coreArithmeticDef_1400.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.core_arithmetic_le_lem_4090, h.core_arithmetic_le_lem_914 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace CoreArithmeticLawsNs2
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}

theorem CombinatoricsGraphNs180.mono (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {T : A.M.Sub Unit}
    {U : primeZmodDef_32 A n (MatrixLinearNs1586 dep)} {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ} (hT : a.CombinatoricsGraphNs180 T U ϱ c)
    (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) (hc : c ≤ c') : a.CombinatoricsGraphNs180 T U h_step_hyp_29182 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := core_arithmetic_eq_lem_12288
  obtain ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2, matrix_linear_ne_zero_lem_350⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2.trans (mul_le_mul_of_nonneg_right hc' h.core_arithmetic_le_lem_4090.le),
    hmono K.level _ _ _ _ matrix_linear_ne_zero_lem_350 (mul_le_mul_of_nonneg_right hc' h.core_arithmetic_le_lem_5734)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_lt_hyp_82⟩⟩

private theorem CombinatoricsGraphNs180.convex_measure_eq_zero_lem_4 (h : K.CombinatoricsGraphNs1010) {T T' : A.M.Sub Unit}
    {U U' : primeZmodDef_32 A n (MatrixLinearNs1586 dep)} {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ} (hT : a.CombinatoricsGraphNs180 T U ϱ c)
    (hT' : a.CombinatoricsGraphNs180 T' U' h_step_hyp_29182 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.CombinatoricsGraphNs180 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.CombinatoricsGraphNs180 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := core_arithmetic_eq_lem_12288
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := CoreArithmeticNs2860.core_arithmetic_eq_lem_17328
  obtain ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2, matrix_linear_ne_zero_lem_350⟩ := hT
  obtain ⟨h_step_hyp_23780, h_step_hyp_53506, h_step_hyp_6138⟩ := hT'
  obtain ⟨-, hi, h_step_hyp_6724, h_det_ne_zero_hyp_24⟩ := hI A d T T' h_mem_hyp_3980 h_step_hyp_23780
  have hD := h.core_arithmetic_le_lem_4090
  have h_step_hyp_50860 : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.matrixPrimeDef_8 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.matrixPrimeDef_8 P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.matrixPrimeDef_8 P T T' :=
      (PlacedTensorLiouville.CoreArithmeticNs3746.log_prime_eq_lem_2 d h_mem_hyp_3980 h_step_hyp_23780).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold CoreArithmeticNs2860.logPrimeAbsDef_2 at hi
    simp only [mul_comm (A.matrixPrimeDef_8 _ T T')]
    linarith
  have idealDef_180 := hsum K.level (fun P => A.matrixPrimeDef_8 P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.core_arithmetic_le_lem_914 60; positivity) h_step_hyp_50860
  have h_eq_hyp_14 := hand K.level _ _ _ _ (hand K.level _ _ _ _ matrix_linear_ne_zero_lem_350 h_step_hyp_6138) idealDef_180
  have h_card_hyp_132 : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [core_arithmetic_le_lem_3588 h hc]
  refine ⟨⟨MatrixLinearNs110.convex_measure_eq_lem_6516 h_mem_hyp_3980 h_step_hyp_23780, ?_, hmono K.level _ _ _ _ h_eq_hyp_14 h_card_hyp_132
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨MatrixLinearNs110.convex_measure_eq_lem_690 h_mem_hyp_3980 h_step_hyp_23780, ?_, hmono K.level _ _ _ _ h_eq_hyp_14 h_card_hyp_132
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' h_mem_hyp_3980 h_step_hyp_23780).1, core_arithmetic_le_lem_4666 (A.red P T) (A.red P T') (U P E) (U' P E),
      ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' h_mem_hyp_3980 h_step_hyp_23780).2, core_arithmetic_le_lem_4044 (A.red P T) (A.red P T') (U P E) (U' P E),
      ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem CombinatoricsGraphNs180.abs_eq_lem_14 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {T T' : A.M.Sub Unit}
    {U U' : primeZmodDef_32 A n (MatrixLinearNs1586 dep)} {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ} (hT : a.CombinatoricsGraphNs180 T U ϱ c)
    (hT' : a.CombinatoricsGraphNs180 T' U' h_step_hyp_29182 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.CombinatoricsGraphNs180 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.convex_measure_eq_zero_lem_4 h hT' hc).1

theorem CombinatoricsGraphNs180.convex_measure_prop_lem_8 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {T T' : A.M.Sub Unit}
    {U U' : primeZmodDef_32 A n (MatrixLinearNs1586 dep)} {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ} (hT : a.CombinatoricsGraphNs180 T U ϱ c)
    (hT' : a.CombinatoricsGraphNs180 T' U' h_step_hyp_29182 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.CombinatoricsGraphNs180 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.convex_measure_eq_zero_lem_4 h hT' hc).2

private theorem CombinatoricsGraphNs180.combinatorics_graph_eq_lem_2524 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primeZmodDef_32 A n (MatrixLinearNs1586 dep)) (ϱ : ℝ) (c : ℕ) (x : ArtinGaloisJoinNs α)
    (hx : x.CoreArithmeticNs186 fun i => a.CombinatoricsGraphNs180 (f i) (U i) ϱ c) (hw : absDef_456 x * (c + 1) ≤ K.Q ^ 9) :
    a.CombinatoricsGraphNs180 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (absDef_456 x * ϱ + ((absDef_456 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (absDef_456 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact CombinatoricsGraphNs180.mono h hs hx (by simp [absDef_456]) (by simp [absDef_456])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (MatrixLinearNs1650.ConvexMeasureNs1770.abs_exists_lem_324 x)
    have hwy := Nat.mul_le_mul_right (c + 1) (MatrixLinearNs1650.ConvexMeasureNs1770.abs_exists_lem_324 y)
    change (absDef_456 x + absDef_456 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).convex_measure_eq_zero_lem_4 h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [absDef_456]; push_cast; ring
    · simp only [absDef_456]; rw [add_mul]; omega

theorem CombinatoricsGraphNs180.eval (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primeZmodDef_32 A n (MatrixLinearNs1586 dep)) (ϱ : ℝ) (c : ℕ) (x : ArtinGaloisJoinNs α)
    (hx : x.CoreArithmeticNs186 fun i => a.CombinatoricsGraphNs180 (f i) (U i) ϱ c) (hw : absDef_456 x * (c + 1) ≤ K.Q ^ 9) :
    a.CombinatoricsGraphNs180 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (absDef_456 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (absDef_456 x * (c + 1)) := by
  refine (CombinatoricsGraphNs180.combinatorics_graph_eq_lem_2524 h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ absDef_456 x := by exact_mod_cast MatrixLinearNs1650.ConvexMeasureNs1770.abs_exists_lem_324 x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem CombinatoricsGraphNs180.combinatorics_graph_le_lem_2000 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    {T T' : A.M.Sub Unit} {U : primeZmodDef_32 A n (MatrixLinearNs1586 dep)} {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ}
    (hT : a.CombinatoricsGraphNs180 T U ϱ c) (hT' : a.CombinatoricsGraphNs180 T' U h_step_hyp_29182 c') (hc : c + c' ≤ K.Q ^ 9) :
    ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 2 * (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.convex_measure_eq_zero_lem_4 h hT' hc
  obtain ⟨B₃, h_not_hyp_12, h₃⟩ := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 (Z' := a.frame) h 1 a.val_fld_160 (fun α => (a.size α).2)
    (card_le_lem_654 h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    core_arithmetic_eq_lem_20226
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.core_arithmetic_le_lem_5590 (i := 9) (j := 60) (by norm_num)
    have := h.core_arithmetic_le_lem_418 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_step_hyp_48220, h_le_hyp_15198⟩ : ∃ P ∈ K.level.IsDisjointAbsPrimeEventuallyPred, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! coeff_ne_zero_of_val_lem
    have hcard : (K.level.IsDisjointAbsPrimeEventuallyPred.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => coeff_ne_zero_of_val_lem P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.exp_eventually_lem_18, mul_le_mul_of_nonneg_right h2 h.core_arithmetic_le_lem_5734]
  obtain ⟨E, hE⟩ := h₃ P h_step_hyp_48220 fun hB => h_le_hyp_15198 (by simp [hB])
  have h_exp_le_hyp_114 := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.normDef_24.1])
  have hd₁ := (h₁ P h_step_hyp_48220 fun hB => h_le_hyp_15198 (by simp [hB])).2 E h_exp_le_hyp_114
  have hd₂ := (h₂ P h_step_hyp_48220 fun hB => h_le_hyp_15198 (by simp [hB])).2 E h_exp_le_hyp_114
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := ConvexMeasureNs2062.abs_le_lem_772 (A.red P (T ⊔ T')) (U P E)
  have v₂ := ConvexMeasureNs2062.abs_le_lem_772 (A.red P (T ⊓ T')) (U P E)
  rw [show ConvexMeasureNs2062.val (A.red P (T ⊔ T')) = ConvexMeasureNs2062.val (T ⊔ T') from A.convex_measure_eq_lem_6836 P _, abs_le] at v₁
  rw [show ConvexMeasureNs2062.val (A.red P (T ⊓ T')) = ConvexMeasureNs2062.val (T ⊓ T') from A.convex_measure_eq_lem_6836 P _, abs_le] at v₂
  change ConvexMeasureNs2062.val (T ⊔ T') - ConvexMeasureNs2062.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem CoreArithmeticNs64.combinatorics_graph_prop_lem_850 (h : K.CombinatoricsGraphNs1010) (V : a.CoreArithmeticNs64) {g : SchemesCurvesNs400} {z : ι → ℤ}
    {s t : WittSubspaceNs122 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g a.frame) (G.matrix_linear_exists_lem dep z a.frame) K.π) :
    K.CoreArithmeticNs3568 (G.matrix_linear_exists_lem dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.mvpolyPolyFinrankDef 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.val_fld_160.1).matrix_linear_eq_lem_8810 (i := 99) h hoff).mono h
    (h.core_arithmetic_le_lem_1632 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem CoreArithmeticNs64.combinatorics_graph_prop_lem_652 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (V : a.CoreArithmeticNs64) {g : SchemesCurvesNs400} {z : ι → ℤ} {s t : WittSubspaceNs122 dep → ℝ≥0} (l : ℤ) (hw : IsCoreArithmeticExistsPred78 s t)
    (hy : K.CoreArithmeticNs3568 (G.matrix_linear_exists_lem dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.mvpolyPolyFinrankDef 52) 90 1) :
    a.CombinatoricsGraphNs180 (CoreArithmeticNs2618.primeDef_246 A g ((V.rep s t).step l)) (a.coreArithmeticDef_2120 z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.combinatorics_graph_prop_of_abs_lem_40 h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem CoreArithmeticNs64.combinatorics_graph_le_lem_1418 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (V : a.CoreArithmeticNs64)
    (g : SchemesCurvesNs400) (z : ι → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (l : ℤ) (hw : IsCoreArithmeticExistsPred78 s t)
    (hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g a.frame) (G.matrix_linear_exists_lem dep z a.frame) K.π) :
    a.CombinatoricsGraphNs180 (CoreArithmeticNs2618.primeDef_246 A g ((V.rep s t).step l)) (a.coreArithmeticDef_2120 z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.CombinatoricsGraphNs180 (CoreArithmeticNs2618.primeDef_246 A g ((V.rep s t).step l)) (a.coreArithmeticDef_2120 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.combinatorics_graph_prop_lem_850 h hw.1 hoff
  refine ⟨V.combinatorics_graph_prop_lem_652 h hs l hw hy, fun hle => V.combinatorics_graph_prop_lem_652 h hs l hw ?_⟩
  exact (CombinatoricsGraphNs514.combinatorics_graph_iff_lem_40 _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((CombinatoricsGraphNs514.combinatorics_graph_iff_lem_40 _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem CoreArithmeticNs64.combinatorics_graph_prop_lem_600 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (V : a.CoreArithmeticNs64)
    (x : G.CoreArithmeticModNs dep (ι → ℤ)) (hx : a.IsCoreArithmeticEqPred2242 x) :
    a.CombinatoricsGraphNs180 (V.matrixDef_172 x) (V.coreArithmeticDef_1966 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.CombinatoricsGraphNs180 (V.matrixDef_172 x) (a.coreArithmeticDef_2120 x.y x.s x.t (x.β * K.coreArithmeticDef_1074)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.combinatorics_graph_eq_lem_1886 x.y hx.1
  refine ⟨(V.combinatorics_graph_le_lem_1418 h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have h_le_hyp_860 := V.prop_fld_656 x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.coreArithmeticDef_1074| ≤
      2 * K.mvpolyPolyFinrankDef 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_le_hyp_860.1, h_le_hyp_860.2]
  have hT := a.combinatorics_graph_prop_of_abs_lem_40 h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.combinatorics_graph_prop_lem_850 h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.mvpolyPolyFinrankDef 4) / K.coreArithmeticDef_152 = 4 / (K.Q : ℝ) ^ 4 := by
    rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796]
    field_simp [h.core_arithmetic_le_lem_2562.ne', (h.core_arithmetic_le_lem_914 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.core_arithmetic_le_lem_914 4) (h.core_arithmetic_le_lem_2596 (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end CoreArithmeticLawsNs2

end ExplicitBounds.CoreArithmeticNs3364
