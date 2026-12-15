import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 ConvexMeasureNs826 CoreArithmeticNs170

namespace ConvexMeasureLiftNs
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurable_le_lem_54 (β : B) : Measurable fun ω : ConvexMeasureSitesNs B => (ω β).1 := (measurable_pi_apply β).fst

private theorem convex_measure_le_of_measurable_lem_54 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.PolynomialRingsNs1660 ⊆ F) : X.mvpoly_poly_eq_lem_4 P (X.C.cell E) ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) := by
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have hK := hM.diff P.measurable_abs_lt_lem
  rw [MatrixLinearPolyNs4.matrix_linear_iff_lem_606, CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs98, ← X.C.measurable_eq_fld _ _ hE hM, ← X.C.measurable_eq_fld _ _ hF hM,
    ← X.C.measurable_eq_fld_2 _ _ (hF.inter hM) hK]
  refine X.C.convex_measure_le_of_measurable_lem_48 (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.PolynomialRingsNs1660
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def IsAbsExistsPred8 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) : Set (ConvexMeasureSitesNs B) :=
  {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_eq_lem_240 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (IsAbsExistsPred8 p P D H) := by
  have m : Measurable (CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D : ConvexMeasureSitesNs B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_le_lem_54 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def primeDef_226 (P : ConvexMeasureNs1122) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem convex_measure_mem_lem_260 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} (hω : ω ∈ P.PolynomialRingsNs1660) :
    ω ∈ IsAbsExistsPred8 p P D (primeDef_226 B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have polynomial_rings_prop_of_finrank_lem : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have core_arithmetic_eq_lem_15176 := hω.1 β
    have hx := hω.2 β
    simp only [polynomial_rings_eq_lem_2610] at core_arithmetic_eq_lem_15176
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [core_arithmetic_eq_lem_15176.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [core_arithmetic_eq_lem_15176.2, hx.1]) hq)⟩
  refine ⟨fun β => (CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := polynomial_rings_prop_of_finrank_lem β
    rw [Finset.mem_range, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem]
    omega
  · have := polynomial_rings_prop_of_finrank_lem β
    simp only [CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem abs_lt_lem_300 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ} (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', ConvexMeasureNs1122.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_le_lem_2428 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [ConvexMeasureNs1770.IsConvexMeasureLePred102, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_prop_lem_1254 (P : ConvexMeasureNs1122) {D s : ℕ} (hs : s ≤ p ^ D) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D := by
    simpa using convex_measure_le_lem_2428 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [ConvexMeasureNs1770.IsConvexMeasureLePred102, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (abs_lt_lem_300 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c s : ℕ} {w : CoreArithmeticNs106 M j c} {η : ℝ} (g : ConvexMeasureModNs w s η)
omit [Fintype B] in
private theorem mono_eq_lem_2 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem convex_measure_eq_lem_102 : g.lift ⊥ = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (L := g.N.Sub Unit) ((g.log_le_lem_776 ⊥).trans_eq (by rw [convex_measure_eq_zero_lem_754, mul_zero]))
end Lift

private theorem convex_measure_le_lem_1652 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (S : Ω.Sub Unit) : matrixLinearDef_900 (X.mvpoly_poly_eq_lem_4 P S) ≤ 1 := by
  have top : matrixLinearDef_900 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.prop_fld_1436, ← convex_measure_eq_lem_1920, X.C.measurable_eq_fld_4 _ .univ, X.law, probReal_univ]
  have h₁ : matrixLinearDef_900 (S ⊓ X.M P) ≤ matrixLinearDef_900 (⊤ : Ω.Sub Unit) := tendsto_mono_exists_lem_2.monotone le_top
  have h₂ : 0 ≤ matrixLinearDef_900 (S ⊓ X.CoreArithmeticNs98 P) := ENNReal.toReal_nonneg
  rw [MatrixLinearPolyNs4.tensor_liouville_eq_lem_782]
  linarith

private theorem abs_sum_exists_lem_4 (T : Finset B) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [ConvexMeasureNs1770.matrix_linear_prop_of_mvpoly_poly_lem_16, ConvexMeasureNs1770.polynomial_rings_prop_of_mvpoly_poly_lem_412, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : CoreArithmeticNs1034 p Ω j κ} {P : ConvexMeasureNs1122} {D c s : ℕ} {η : ℝ} {w : CoreArithmeticNs106 (X.CoreArithmeticNs1920 P) j (c + 1)} (g : ConvexMeasureModNs w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_abs_le_lem_4 (d : B → ℕ) :
    MeasurableSet (P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2}) := by
  refine P.measurable_abs_lt_lem.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_eq_lem_226).sub_const _).abs measurable_const

include hw
private theorem convex_measure_le_of_measurable_lem_40 {H : Set (B → ℕ)} {F : Set (ConvexMeasureSitesNs B)} (hF : MeasurableSet F)
    (h : IsAbsExistsPred8 p P D H ∩ P.PolynomialRingsNs1660 ⊆ F) : w.G.core_arithmetic_prop_lem_12 H ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) :=
  (hw H).trans_le (convex_measure_le_of_measurable_lem_54 X P (measurable_eq_lem_240 P D H) hF h)

private theorem abs_le_lem_698 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.core_arithmetic_prop_lem_12 {d} ≤ g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell (P.PolynomialRingsNs1660 ∩ {ω | ∀ β, |P.y ω β - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2}))) := by
  refine (g.abs_le_lem_1434 d).trans (mono_eq_lem_2 g (convex_measure_le_of_measurable_lem_40 hw (measurable_abs_le_lem_4 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => convex_measure_prop_lem_1254 P hs (e β) (hh β)⟩

private theorem abs_exists_of_measurable_lem (hs : s ≤ p ^ D) (E : Set (ConvexMeasureSitesNs B)) (hE : MeasurableSet E) : g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell E)) ≤
    g.a.G.core_arithmetic_prop_lem_12 {d | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, |P.y ω β - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2} := by
  have cover : X.mvpoly_poly_eq_lem_4 P (X.C.cell E) ≤ w.G.core_arithmetic_prop_lem_12 {h | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β} := by
    rw [hw]
    refine convex_measure_le_of_measurable_lem_54 X P hE (measurable_eq_lem_240 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := convex_measure_mem_lem_260 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (mono_eq_lem_2 g cover).trans ((g.abs_exists_lem_216 _).trans (g.a.G.matrix_linear_eq_zero_lem_30 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => convex_measure_prop_lem_1254 P hs (e β) (hd β)⟩

private theorem convex_measure_le_lem_864 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, sum_ne_zero_of_abs_lem⟩ => ?_
    have h₁ := (abs_le.1 (sum_ne_zero_of_abs_lem β)).1
    have h₂ := (hω.1 β).1
    simp only [ConvexMeasureNs1122.y, polynomial_rings_eq_lem_2610] at h₁ h₂
    linarith [(hω.2 β).2]
  have := abs_le_lem_698 g hw hs d
  rw [empty, X.C.measurable_le_lem_26, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_3434, convex_measure_eq_lem_102 g, le_bot_iff, ConvexMeasureNs1770.MatrixLinearNs1280.core_arithmetic_prop_lem_12, ConvexMeasureNs1770.MatrixLinearNs1280.supp_eq_lem_60,
    ConvexMeasureNs2020.core_arithmetic_iff_lem_976] at this
  exact hd this

private theorem convex_measure_prop_of_sum_lem_48 (u : ConvexMeasureModNs2 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (w.U ξ).1 = X.mvpoly_poly_eq_lem_4 P (S.matrixLinearDef_58 (u.U ξ).1))
    (x : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a).matrixLinearDef_58 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β)) :
    (g.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 g.a.T x) ≤ g.lift (X.mvpoly_poly_eq_lem_4 P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have hL : MeasurableSet {ω : ConvexMeasureSitesNs B | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_eq_lem_82 _ _)
  have cover : w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.mvpoly_poly_eq_lem_4 P (X.M P ⊓ X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.CoreArithmeticNs918 ∩ {ω | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω}) := by
      rw [X.matrix_lt_lem_96]
      exact (X.C.measurable_eq_fld _ _ hM hL).symm
    rw [cut]
    refine convex_measure_le_of_measurable_lem_40 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (abs_lt_lem_300 P D (e β))).2
      have h₂ := convex_measure_le_lem_2428 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [ConvexMeasureNs1122.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, abs_sum_exists_lem_4]
    linarith
  refine (g.move _ d).trans (mono_eq_lem_2 g ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (convexMeasureDef_906 _ Unit).mono ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem convex_measure_le_of_sum_lem_30 (u : ConvexMeasureModNs2 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (w.U ξ).1 = X.mvpoly_poly_eq_lem_4 P (S.matrixLinearDef_58 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β)) :
    (g.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 g.a.T (WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)) ≤ g.lift (X.mvpoly_poly_eq_lem_4 P (X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412], X.matrix_lt_lem_96, ← X.C.prop_fld_1436]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [abs_sum_exists_lem_4] using ha)
    rw [this, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_5424, g.lift_top]
    exact le_top
  exact convex_measure_prop_of_sum_lem_48 g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end ConvexMeasureLiftNs

open ConvexMeasureLiftNs in
theorem convex_measure_lt_lem_132 : ConvexMeasureLiftNs := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.matrix_linear_mem_of_mvpoly_poly_lem_134])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := convex_measure_nonempty_lem_16 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_eq_hyp_5872 h_step_hyp_41072 u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := tensor_liouville_eq_lem_190 u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.mvpoly_poly_eq_lem_4 P S)
    mono := (mono_eq_lem_2 g).comp (convexMeasureDef_906 (X.convex_measure_le_lem_2610 P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_7474 _ ((Sub.matrix_mem_lem_262 _).trans_le h)]
    prop_fld_2162 S := congrArg g.lift (MatrixLinearPolyNs4.matrix_linear_eq_lem_5164 _ S)
    lift_top := by rw [CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_5424, g.lift_top]
    prop_fld_1546 S := (MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 _ S).ge.trans (g.prop_fld_1546 _)
    log_le_lem_776 S := by
      rw [← MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 (X.convex_measure_le_lem_2610 P)]
      refine (g.log_le_lem_776 _).trans ?_
      nlinarith [convex_measure_le_lem_1652 X P S]
    top := convex_measure_le_lem_864 g hw (h_eq_hyp_5872.trans pow)
    abs_le_lem_954 := abs_le_lem_698 g hw (h_eq_hyp_5872.trans pow)
    abs_exists_of_measurable_lem_4 := abs_exists_of_measurable_lem g hw (h_eq_hyp_5872.trans pow)
    move := convex_measure_le_of_sum_lem_30 g hw u (h_step_hyp_41072.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact convex_measure_prop_of_sum_lem_48 g hw u (h_step_hyp_41072.trans pow) hU x hT hY d a ha

end Arithmetic2.AllDegreesForm
