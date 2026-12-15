module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ArtinGalois1574Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableEq146
public import Proofs.PolynomialRings.WittSubspaceNs1048CoreArithmetic16Part2
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFacPart2
public import Proofs.MatrixLinear.WittSubspaceNs1048CountNormLt
import Proofs.MatrixLinear.MatrixLinearNs1766MvpolyPolyEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1766ShiftMatrixLinearEqPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem convex_measure_nonempty_of_prime_lem {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A]
    {T : WittSubspaceNs1048.CombinatoricsGraphNs4 (WittSubspaceNs1048.convexMeasureDef_112 dep) →₀ A} {D : ℕ}
    (h : WittSubspaceNs1048.MatrixLinearCommNs p (CoreArithmeticNs2718 p) T)
    (h_eq_hyp_4572 : ∀ I (β : WittSubspaceNs1048.ConvexMeasureNs106 dep),
      p ^ (D + β.1.2 + 1) ≤ WittSubspaceNs1048.absDef_436 p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (PrimeStruct p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WittSubspaceNs1048.coreArithmeticDef_16 p dep (CoreArithmeticNs2718 p)
  obtain ⟨ϱ, ν, hL⟩ := hl A D T h h_eq_hyp_4572
  obtain ⟨μ, hμ⟩ := MatrixLinearNs1766.mvpoly_poly_eq_lem_1032 (K := CoreArithmeticNs2718 p) ν fun β γ =>
    MatrixLinearNs1766.matrix_linear_prop_lem_2228 h (hL.convex_measure_eq_zero_lem_1016 β) (hL.convex_measure_eq_zero_lem_1016 γ)
  obtain ⟨b, hb⟩ := MatrixLinearNs1766.sum_exists_lem (π N) {a | WittSubspaceNs1048.matrixLinearDef_1512 p 1 a < N}
    (hd.surj N hN) (by
      rw [hd.ker N hN, WittSubspaceNs1048.IsSubmodulePrimeAbsLePred]
      congr 1
      ext a
      simp [not_lt])
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ : (fun β => μ (MvPolynomial.X β)) = ν) ▸ hL, b, hb⟩⟩
theorem TensorLiouvilleNs16.core_arithmetic_prop_lem_2 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
    {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}
    {X : CoreArithmeticNs1034 p Ω j κ} {P : ConvexMeasureNs1122} {D : ℕ} (m : TensorLiouvilleNs16 X P D) (h : P.R + P.Δ + 3 ≤ p)
    (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WittSubspaceNs1048.absDef_436 p I β) : m.a.T I = 0 := by
  refine MatrixLinearNs1766.matrix_linear_eq_zero_lem_1618 m.a.G fun d => ?_
  by_cases coeff_ne_zero_of_val_lem : m.a.G.π (d + WittSubspaceNs1048.absDef_436 p I) = 0
  · rw [m.a.prop_fld_918 I d, coeff_ne_zero_of_val_lem, zero_mul]
  have h1 := m.top _ coeff_ne_zero_of_val_lem β
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [IsConvexMeasureLePred102, div_le_iff₀ (pow_pos hp _)] at h1
  have h2 : (p : ℝ) ^ (D + j β + 1) ≤ (d + WittSubspaceNs1048.absDef_436 p I) β := by
    exact_mod_cast hI.trans (Nat.le_add_left _ _)
  rw [pow_succ] at h2
  nlinarith [pow_pos hp (D + j β)]
namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep)
abbrev IsConvexMeasureLePred102 (d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ :=
  ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β

private theorem card_le_lem_534 : S.P.ε ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := Nat.cast_nonneg _
  nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le]
private theorem convex_measure_lt_lem_372 : 0 < S.P.Δ := by
  by_contra h
  nlinarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134, S.ok.ε_pos]
private theorem convex_measure_lt_lem_2 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem convex_measure_le_lem_744 : 0 < S.P.N := by
  by_contra h
  nlinarith [S.ok.abelian_heights_eq_lem_1160, S.convex_measure_lt_lem_372, S.ok.ε_pos]
theorem convex_measure_le_lem_1602 : 8 ≤ S.P.Δ := by nlinarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134, S.card_le_lem_534, S.convex_measure_lt_lem_372]
theorem convex_measure_le_lem_1372 : S.P.N ≤ S.p := by linarith [S.ok.prop_fld_1190, S.cut, S.convex_measure_le_lem_744, S.convex_measure_lt_lem_372]
theorem convex_measure_le_lem_4058 : 0 < S.prodDef_138 := Finset.prod_pos fun _ _ => pow_pos S.convex_measure_lt_lem_2 _
theorem convex_measure_le_lem_1184 : S.X.CoreArithmeticNs98 S.P ≤ S.X.CoreArithmeticNs16 S.P := by
  refine S.X.C.convex_measure_le_of_measurable_lem_48 (S.P.measurable_eq_lem_112.diff S.P.measurable_abs_lt_lem) S.P.measurable_eq_lem_64
    (HasSubset.Subset.eventuallyLE ?_)
  rintro ω ⟨hM, hg⟩
  refine ⟨hM, ?_⟩
  by_cases core_arithmetic_eq_lem_15176 : ∃ β, S.P.A + S.P.Δ ≤ polynomial_rings_eq_lem_2610 ω β
  · exact Or.inl core_arithmetic_eq_lem_15176
  push_neg at core_arithmetic_eq_lem_15176
  obtain ⟨β, hβ⟩ := not_forall.1 fun (h' : ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.R) =>
    hg ⟨fun β => ⟨(hM β).1, core_arithmetic_eq_lem_15176 β⟩, h'⟩
  have := Finset.single_le_sum (fun γ _ => (hM γ).2) (Finset.mem_univ β)
  exact Or.inr (show S.P.N ≤ ∑ γ, (ω γ).2 by
    linarith [not_lt.1 (not_and.1 hβ (hM β).2), S.ok.prop_fld_1190, S.convex_measure_le_lem_744])
theorem convex_measure_le_lem_1320 : S.X.CoreArithmeticNs16 S.P ≤ S.X.M S.P :=
  S.X.C.convex_measure_le_of_measurable_lem_48 S.P.measurable_eq_lem_64 S.P.measurable_eq_lem_112
    (HasSubset.Subset.eventuallyLE Set.inter_subset_left)
private theorem convex_measure_eq_lem_2032 :
    S.P.CoreArithmeticNs918 \ S.P.IsAbsSumExistsPred4 = S.P.absDef_52 (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) := by
  ext ω
  simp [ConvexMeasureNs1122.CoreArithmeticNs918, ConvexMeasureNs1122.IsAbsSumExistsPred4, ConvexMeasureNs1122.absDef_52, ConvexMeasureNs1122.IsAbsLePred50, primeDef_218, MatrixLinearNs2330, forall_and]
  tauto
private theorem measurable_eq_lem_60 : MeasurableSet (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) := by
  simp only [primeDef_218, MatrixLinearNs2330, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.iInter fun β => measurableSet_le measurable_const
    (measurable_pi_apply β)).inter ((measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))
theorem convex_measure_eq_lem_1726 : S.X.convexMeasureDef_642 S.P =
    (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)) := by
  have hO := S.P.measurable_eq_lem_64 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)
  have hM := S.P.measurable_eq_lem_112 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)
  have hsub : (S.P.IsAbsSumExistsPred4 : Set (ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep))) ⊆ S.P.CoreArithmeticNs918 := Set.inter_subset_left
  rw [CoreArithmeticNs1034.convexMeasureDef_642, ConvexMeasureNs2062.rel, CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs16, ← S.X.C.measurable_eq_fld _ _ hM hO, Set.inter_eq_right.2 hsub,
    S.X.C.measurable_eq_fld_4 _ hM, S.X.C.measurable_eq_fld_4 _ hO, ← measureReal_sdiff hsub hO, convex_measure_eq_lem_2032, S.X.law]
private theorem convex_measure_le_lem_1340 {x : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ}
    (hx : x ∈ primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) (β) : 0 ≤ x β ∧ x β ≤ 4 * S.P.N :=
  ⟨hx.1 β, by
    linarith [Finset.single_le_sum (fun γ _ => hx.1 γ) (Finset.mem_univ β), hx.2.1, S.convex_measure_le_lem_744]⟩
theorem card_abs_le_lem_52 : |S.X.convexMeasureDef_642 S.P - S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)| ≤
    10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε *
      (S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)) := by
  rw [S.convex_measure_eq_lem_1726]
  exact S.ok.measurable_le_fld _ S.measurable_eq_lem_60 fun x hx => S.convex_measure_le_lem_1340 hx
private theorem polynomial_rings_le_lem_1534 :
    S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  have h0 : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := Nat.cast_nonneg _
  have hb : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.Δ < S.P.N := by
    rw [S.ok.abelian_heights_eq_lem_1160]
    nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos, S.convex_measure_le_lem_744, mul_nonneg h0 S.ok.ε_pos.le]
  have hG : Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) S.P.Δ) ⊆
      primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N := fun x hx => by
    simp at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (hx β).2.le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have core_arithmetic_eq_lem_15176 : volume.real (Set.pi Set.univ fun _ : WittSubspaceNs1048.ConvexMeasureNs106 dep => Set.Ico (0 : ℝ) S.P.Δ) =
      S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => S.convex_measure_lt_lem_372.le]
    simp
  have h := (abs_le.1 (S.ok.measurable_le_fld _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun x hx => S.convex_measure_le_lem_1340 (hG hx))).1
  rw [core_arithmetic_eq_lem_15176] at h
  have hm : (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) S.P.Δ)) ≤
      S.X.convexMeasureDef_642 S.P := by
    rw [S.convex_measure_eq_lem_1726]
    exact measureReal_mono (Set.inter_subset_inter_right _ fun ω h => hG h)
  nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le,
    mul_pos S.ok.r_pos (pow_pos S.convex_measure_lt_lem_372 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)))]
theorem convex_measure_lt_lem_122 : 0 < S.X.convexMeasureDef_642 S.P := by
  linarith [S.polynomial_rings_le_lem_1534,
    mul_pos S.ok.r_pos (pow_pos S.convex_measure_lt_lem_372 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)))]
theorem card_abs_le_lem_104 : S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ 2 * S.X.convexMeasureDef_642 S.P :=
  S.polynomial_rings_le_lem_1534
theorem convex_measure_iff_lem_52 {t d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} : d ∈ S.core_arithmetic_le_lem t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.IsConvexMeasureLePred102 d β ∧ S.IsConvexMeasureLePred102 d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  simp only [core_arithmetic_le_lem, Set.mem_setOf_eq, IsConvexMeasureLePred102, ConvexMeasureNs1770.IsConvexMeasureLePred102]
  refine forall_congr' fun β => ?_
  have hr : (0 : ℝ) < (S.p : ℝ) ^ β.1.2 := pow_pos S.convex_measure_lt_lem_2 _
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.floor_eq_iff (by positivity), pow_add, ← div_div,
    div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
  push_cast
  exact Iff.rfl
theorem convex_measure_iff_lem_68 {t d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    d + S.p ^ S.mvpoly_poly_det_exists_lem_2 • s ∈ S.core_arithmetic_le_lem (t + s) ↔ d ∈ S.core_arithmetic_le_lem t := by
  simp [core_arithmetic_le_lem, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos S.mvpoly_poly_det_exists_lem_2)]
theorem card_abs_sum_le_lem_16 : S.m.a.G.core_arithmetic_prop_lem_12 {d | S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (S.P.Δ + 2) ≤
      ∑ β, S.IsConvexMeasureLePred102 d β} ≤ S.m.lift (S.X.CoreArithmeticNs16 S.P) := by
  refine S.m.a.G.combinatorics_graph_le_lem_32 fun d hd => (S.m.abs_le_lem_954 d).trans (S.m.mono (S.X.C.convex_measure_le_of_measurable_lem_48
    (S.P.measurable_abs_lt_lem.inter ?_) S.P.measurable_eq_lem_64 (HasSubset.Subset.eventuallyLE ?_)))
  · simp only [ConvexMeasureNs1122.y, Set.setOf_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rintro ω ⟨⟨core_arithmetic_eq_lem_15176, hx⟩, hy⟩
  simp only [ConvexMeasureNs1122.y, ConvexMeasureNs1122.IsAbsLePred50, polynomial_rings_eq_lem_2610, abs_le, Set.mem_setOf_eq] at core_arithmetic_eq_lem_15176 hy
  refine ⟨fun β => ⟨(core_arithmetic_eq_lem_15176 β).1, (hx β).1⟩, Or.inr (show S.P.N ≤ _ from ?_)⟩
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β ≤ (ω β).2 + (S.P.Δ + 2) by linarith [(core_arithmetic_eq_lem_15176 β).1, (hy β).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hd' : _ ≤ ∑ β, ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β := hd
  linarith
theorem card_abs_sum_le_lem_26 : S.m.lift (S.X.CoreArithmeticNs16 S.P) ≤
    S.m.a.G.core_arithmetic_prop_lem_12 {d | S.P.N - 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ ∑ β, S.IsConvexMeasureLePred102 d β} := by
  refine (S.m.abs_exists_of_measurable_lem_4 _ S.P.measurable_eq_lem_64).trans
    (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d ⟨ω, ⟨⟨_, matrix_eq_of_mvpoly_poly_lem_14⟩, core_arithmetic_eq_lem_15176, _⟩, hy⟩ _ => ?_)
  simp only [ConvexMeasureNs1122.y, ConvexMeasureNs1122.IsAbsLePred50, polynomial_rings_eq_lem_2610, abs_le, Set.mem_setOf_eq] at core_arithmetic_eq_lem_15176 hy
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    (ω β).2 ≤ ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β + 2 by linarith [(core_arithmetic_eq_lem_15176 β).2, (hy β).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rcases matrix_eq_of_mvpoly_poly_lem_14 with ⟨β, hβ⟩ | h
  · exact absurd (core_arithmetic_eq_lem_15176 β).2 (not_lt.2 hβ)
  · show _ ≤ ∑ β, ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β
    have h' : S.P.N ≤ ∑ β, (ω β).2 := h
    linarith

variable {S}
theorem ConvexMeasureNs1152.mul {s s' : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f g} (h : S.ConvexMeasureNs1152 s f) (h' : S.ConvexMeasureNs1152 s' g) :
    S.ConvexMeasureNs1152 (s + s') (f * g) := fun d => by
  rw [mul_assoc, h' d, ← mul_assoc, h, smul_add, add_comm (S.p ^ S.mvpoly_poly_det_exists_lem_2 • s), add_assoc, mul_assoc]
theorem ConvexMeasureNs1152.abelianHeightsDef_4 {s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f} (h : S.ConvexMeasureNs1152 s f)
    (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58 f ≤ S.abelianHeightsDef_4 (t + s) :=
  MatrixLinearNs1766.matrix_linear_le_of_prime_supp_lem S.m.a.G h fun _ hi => (S.convex_measure_iff_lem_68 s).2 hi
theorem submodule_abs_eq_lem_18 {s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} {f}
    (h : f ∈ WittSubspaceNs1048.IsSubmoduleEqPred6 S.p (CoreArithmeticNs2718 S.p) S.mvpoly_poly_det_exists_lem_2 S.m.a.T s) : S.ConvexMeasureNs1152 s f := by
  refine Submodule.span_induction (fun x ⟨I, hI, e⟩ d => e ▸ (S.m.a.prop_fld_918 I d).trans
    (congrArg (fun x => S.m.a.G.π x * S.m.a.T I) (funext fun β => congrArg (d β + ·) (hI β))))
    (fun d => by simp) (fun x y _ _ hx hy d => by rw [add_mul, mul_add, hx, hy])
    (fun c x _ hx d => by rw [smul_mul_assoc, hx, mul_smul_comm]) h
private theorem convex_measure_eq_lem_1628 : S.ConvexMeasureNs1152 0 1 := fun d => by simp
private theorem ConvexMeasureNs1152.pow {s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f} (h : S.ConvexMeasureNs1152 s f) (n : ℕ) :
    S.ConvexMeasureNs1152 (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact convex_measure_eq_lem_1628
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem ConvexMeasureNs1152.convex_measure_eq_zero_lem_774 {s a : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f} (h : S.ConvexMeasureNs1152 s f) (coeff_ne_zero_of_val_lem : s ≠ a)
    (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a)) * f * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) = 0 :=
  MatrixLinearNs1766.matrix_linear_eq_zero_lem_10 S.m.a.G h fun _ hi hi' =>
    coeff_ne_zero_of_val_lem (add_left_cancel (funext fun β => (((S.convex_measure_iff_lem_68 s).2 hi) β).symm.trans (hi' β)))
variable (S)
theorem mvpoly_poly_abs_mem_lem_2 (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) : S.ConvexMeasureNs1152 a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, Finsupp.coe_zero]
    exact convex_measure_eq_lem_1628
  | add f g hf hg =>
    rw [← one_mul (1 : CoreArithmeticNs2718 S.p), ← MvPolynomial.monomial_mul_monomial, map_mul, Finsupp.coe_add]
    exact hf.mul hg
  | single β n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ← Finsupp.smul_single_one, Finsupp.coe_smul]
    exact (submodule_abs_eq_lem_18 (S.h.lift.convex_measure_eq_zero_lem_1016 β)).pow n
theorem abs_exists_lem_310 {Q : (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) → Prop} {f}
    (h : f ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T Q)
    (H : Set (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)) :
    (S.m.a.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f ≤ S.m.a.G.core_arithmetic_prop_lem_12 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  show f ∈ MatrixLinearNs1766.submoduleDef_12 _ _
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact MatrixLinearNs1766.matrix_linear_le_of_prime_supp_lem S.m.a.G (S.m.a.prop_fld_918 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) {U : Submodule (CoreArithmeticNs2718 S.p) S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hU : ∀ s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep,
      (∀ ω, WittSubspaceNs1048.matrixLinearDef_1512 S.p ω s = WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a) →
      WittSubspaceNs1048.affineHeight S.p a < WittSubspaceNs1048.affineHeight S.p s → ∀ f, S.ConvexMeasureNs1152 s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _)
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  beta_reduce at h
  rw [← MatrixLinearNs1766.matrix_linear_eq_lem_38] at h
  refine (iSup₂_le ?_ : _ ≤ U) h
  intro s hs f hf
  exact hU s (MatrixLinearNs1766.matrix_linear_eq_lem_8404 hs.1) hs.2 f (submodule_abs_eq_lem_18 hf)
theorem mvpoly_poly_abs_exists_lem_6 (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.core_arithmetic_prop_lem_12 {d | ∃ s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep,
      (∀ ω, WittSubspaceNs1048.matrixLinearDef_1512 S.p ω s = WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a) ∧ d ∈ S.core_arithmetic_le_lem (t + s)} := by
  show S.h.ϱ _ ∈ MatrixLinearNs1766.submoduleDef_12 (S.abelianHeightsDef_4 t) _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a 1))]
  refine add_mem (S.lead a fun s hs _ f hf => ?_) ?_
  · exact (hf.abelianHeightsDef_4 t).trans (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ⟨s, hs, hd⟩)
  · exact ((S.mvpoly_poly_abs_mem_lem_2 a).abelianHeightsDef_4 t).trans (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ⟨a, fun _ => rfl, hd⟩)
theorem mvpoly_poly_eq_lem_1968 (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) := by
  have h := S.lead a (U := MatrixLinearNs1766.wittPrimeDef_2 (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a))) (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t)))
    fun s _ hh f hf => MatrixLinearNs1766.matrix_linear_iff_lem_534.2 (hf.convex_measure_eq_zero_lem_774 (fun e =>
      hh.ne' (congrArg (WittSubspaceNs1048.affineHeight S.p) (DFunLike.coe_injective e))) t)
  rw [MatrixLinearNs1766.matrix_linear_iff_lem_534, mul_sub, sub_mul, sub_eq_zero] at h
  rw [h]
  exact MatrixLinearNs1766.matrix_linear_eq_zero_lem_400 S.m.a.G (S.mvpoly_poly_abs_mem_lem_2 a) fun _ hi => (S.convex_measure_iff_lem_68 a).2 hi
theorem mvpoly_poly_eq_zero_lem_204 {a a' : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} (coeff_ne_zero_of_val_lem : a' ≠ a)
    (h : WittSubspaceNs1048.affineHeight S.p a ≤ WittSubspaceNs1048.affineHeight S.p a') (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) = 0 := by
  show S.h.ϱ _ ∈ MatrixLinearNs1766.wittPrimeDef_2 _ _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a' 1))]
  exact add_mem (S.lead a' fun s _ hh f hf => hf.convex_measure_eq_zero_lem_774 (fun e => (h.trans_lt hh).ne'
    (congrArg (WittSubspaceNs1048.affineHeight S.p) (DFunLike.coe_injective e))) t)
    ((S.mvpoly_poly_abs_mem_lem_2 a').convex_measure_eq_zero_lem_774 (fun e => coeff_ne_zero_of_val_lem (DFunLike.coe_injective e)) t)
private def top : WittSubspaceNs1048.CombinatoricsGraphNs4 dep :=
  Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.CoreArithmeticNs3504
private theorem mvpoly_poly_le_lem : S.card_eq_lem_12 = Sub.IsMatrixLinearIffPred130 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [ConvexMeasureNs860.card_eq_lem_12, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [ConvexMeasureNs860.top, Finsupp.coe_equivFunOnFinite_symm]
theorem mvpoly_poly_le_lem_66 {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504) :
    Sub.IsMatrixLinearIffPred130 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.card_eq_lem_12 := by
  have matrix_linear_eq_lem_9940 : MvPolynomial.monomial S.top (1 : CoreArithmeticNs2718 S.p) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
    exact fun β => by simpa [ConvexMeasureNs860.top] using h β
  rw [S.mvpoly_poly_le_lem, matrix_linear_eq_lem_9940, map_mul, ← Sub.submodule_eq_lem_330, Sub.matrix_linear_eq_lem_2128]
  exact ((Sub.submodule_eq_lem_330 _).monotone_l ((Sub.submodule_eq_lem_330 _).l_u_le ⊥)).trans (Sub.submodule_eq_lem_330 _).l_bot.le
theorem convex_measure_eq_lem_4630 : S.m.a.G.MatrixLinearNs130 S.card_eq_lem_12 :=
  S.mvpoly_poly_le_lem ▸ S.m.a.G.convex_measure_eq_lem_4630 (S.mvpoly_poly_abs_mem_lem_2 S.top)
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
