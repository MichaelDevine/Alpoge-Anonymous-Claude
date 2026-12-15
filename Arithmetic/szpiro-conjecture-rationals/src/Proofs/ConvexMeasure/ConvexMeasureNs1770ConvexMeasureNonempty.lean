module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ArtinGalois1574
public import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableDisjointIff
public import Proofs.PolynomialRings.WittSubspaceNs1048CoreArithmetic16
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFac
public import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.MatrixLinear.MatrixLinearNs1766MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs1766ShiftMatrixLinearEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem convex_measure_nonempty_of_prime_lem {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A] {T : WittSubspaceNs1048.CombinatoricsGraphNs4 (WittSubspaceNs1048.convexMeasureDef_112 dep) →₀ A} {D : ℕ}
    (h : WittSubspaceNs1048.MatrixLinearCommNs p (CoreArithmeticNs2718 p) T) (h_eq_hyp_4572 : ∀ I (β : WittSubspaceNs1048.ConvexMeasureNs106 dep), p ^ (D + β.1.2 + 1) ≤ WittSubspaceNs1048.absDef_436 p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (PrimeStruct p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WittSubspaceNs1048.coreArithmeticDef_16 p dep (CoreArithmeticNs2718 p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h h_eq_hyp_4572
  obtain ⟨μ, hμ⟩ := MatrixLinearNs1766.mvpoly_poly_eq_lem_1032 (K := CoreArithmeticNs2718 p) ν fun β β' => MatrixLinearNs1766.matrix_linear_prop_lem_2228 h (hν.convex_measure_eq_zero_lem_1016 β) (hν.convex_measure_eq_zero_lem_1016 β')
  obtain ⟨b, hb⟩ := MatrixLinearNs1766.sum_exists_lem (π N) {a | WittSubspaceNs1048.matrixLinearDef_1512 p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem TensorLiouvilleNs16.core_arithmetic_prop_lem_2 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}
    {X : CoreArithmeticNs1034 p Ω j κ} {P : ConvexMeasureNs1122} {D : ℕ} (m : TensorLiouvilleNs16 X P D) (h : P.R + P.Δ + 3 ≤ p) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WittSubspaceNs1048.absDef_436 p I β) : m.a.T I = 0 := by
  refine MatrixLinearNs1766.matrix_linear_eq_zero_lem_1618 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + WittSubspaceNs1048.absDef_436 p I) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have top := m.top _ coeff_ne_zero_of_val_lem β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + WittSubspaceNs1048.absDef_436 p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [IsConvexMeasureLePred102, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.prop_fld_918, zero, zero_mul]

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep)
abbrev IsConvexMeasureLePred102 (d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ := ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β

private theorem card_le_lem_534 : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.card_le_lem_534]
private theorem convex_measure_lt_lem_372 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134]) S.ok.ε_pos.le
private theorem convex_measure_lt_lem_2 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem convex_measure_le_lem_744 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.abelian_heights_eq_lem_1160, S.convex_measure_lt_lem_372]) S.ok.ε_pos.le
theorem convex_measure_le_lem_1602 : 8 ≤ S.P.Δ := by nlinarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134, S.card_le_lem_534, S.convex_measure_lt_lem_372]
theorem convex_measure_le_lem_1372 : S.P.N ≤ S.p := by linarith [S.ok.prop_fld_1190, S.cut, S.convex_measure_lt_lem_372, S.convex_measure_le_lem_744]
theorem convex_measure_le_lem_4058 : 0 < S.prodDef_138 := Finset.prod_pos fun _ _ => pow_pos S.convex_measure_lt_lem_2 _

theorem convex_measure_le_lem_1184 : S.X.CoreArithmeticNs98 S.P ≤ S.X.CoreArithmeticNs16 S.P := by
  refine S.X.C.convex_measure_le_of_measurable_lem_48 (S.P.measurable_eq_lem_112.diff S.P.measurable_abs_lt_lem) S.P.measurable_eq_lem_64
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.prop_fld_1190, S.convex_measure_le_lem_744]
theorem convex_measure_le_lem_1320 : S.X.CoreArithmeticNs16 S.P ≤ S.X.M S.P :=
  S.X.C.convex_measure_le_of_measurable_lem_48 S.P.measurable_eq_lem_64 S.P.measurable_eq_lem_112 Set.inter_subset_left.eventuallyLE
private theorem convex_measure_eq_lem_2032 : S.P.CoreArithmeticNs918 \ S.P.IsAbsSumExistsPred4 = S.P.absDef_52 (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) := by
  ext ω
  simp only [ConvexMeasureNs1122.IsAbsSumExistsPred4, ConvexMeasureNs1122.CoreArithmeticNs918, ConvexMeasureNs1122.absDef_52, ConvexMeasureNs1122.IsAbsLePred50, primeDef_218, MatrixLinearNs2330, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have h_eq_hyp_4800 := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => h_eq_hyp_4800 (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => h_eq_hyp_4800 (.inr h)⟩
  · rintro ⟨core_arithmetic_eq_lem_15176, hx, hN⟩
    refine ⟨fun β => ⟨(core_arithmetic_eq_lem_15176 β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (core_arithmetic_eq_lem_15176 β).2.not_ge h
    · exact hN.not_ge h
theorem convex_measure_eq_lem_1726 : S.X.convexMeasureDef_642 S.P = (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)) := by
  rw [← S.convex_measure_eq_lem_2032, measureReal_sdiff (s₂ := S.P.IsAbsSumExistsPred4) Set.inter_subset_left S.P.measurable_eq_lem_64, CoreArithmeticNs1034.convexMeasureDef_642, ConvexMeasureNs2062.rel,
    inf_eq_right.2 S.convex_measure_le_lem_1320, CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs16, S.X.C.measurable_eq_fld_4 _ S.P.measurable_eq_lem_112,
    S.X.C.measurable_eq_fld_4 _ S.P.measurable_eq_lem_64, S.X.law]
theorem card_abs_le_lem_52 : |S.X.convexMeasureDef_642 S.P - S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)| ≤
    10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε * (S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)) := by
  rw [S.convex_measure_eq_lem_1726]
  refine S.ok.measurable_le_fld _ (measurable_abs_le_lem_32 _ _ _) fun x hx β => ⟨(convex_measure_ne_lem_108 _ _ _ x hx β).1, ?_⟩
  linarith [(convex_measure_ne_lem_108 _ _ _ x hx β).2, S.convex_measure_le_lem_744]
private theorem convex_measure_le_lem_4252 : S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  have h := (abs_le.1 S.card_abs_le_lem_52).1
  have core_arithmetic_eq_lem_15176 := (mul_pos S.ok.r_pos (card_abs_le_lem_118 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep) S.convex_measure_le_lem_744)).le
  have hε : 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.card_le_lem_534, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε core_arithmetic_eq_lem_15176]
theorem convex_measure_lt_lem_122 : 0 < S.X.convexMeasureDef_642 S.P := by
  linarith [S.convex_measure_le_lem_4252, mul_pos S.ok.r_pos (card_abs_le_lem_118 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep) S.convex_measure_le_lem_744)]
theorem card_abs_le_lem_104 : S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (card_le_lem_528 S.convex_measure_le_lem_744)) S.ok.r_pos.le).trans S.convex_measure_le_lem_4252
  rcases Nat.eq_zero_or_pos (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.convex_measure_lt_lem_372.le ?_ _
    have hε : S.P.ε * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ 1 := by nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.abelian_heights_eq_lem_1160]
    nlinarith [S.convex_measure_le_lem_744]

theorem convex_measure_iff_lem_52 {t d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} : d ∈ S.core_arithmetic_le_lem t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.IsConvexMeasureLePred102 d β ∧ S.IsConvexMeasureLePred102 d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.mvpoly_poly_det_exists_lem_2 := pow_pos S.convex_measure_lt_lem_2 _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.convex_measure_lt_lem_2 _
  have e : S.IsConvexMeasureLePred102 d β = d β / S.p ^ S.mvpoly_poly_det_exists_lem_2 / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem convex_measure_iff_lem_68 {t d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) : d + S.p ^ S.mvpoly_poly_det_exists_lem_2 • s ∈ S.core_arithmetic_le_lem (t + s) ↔ d ∈ S.core_arithmetic_le_lem t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem card_abs_sum_le_lem {t t' d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (h : d ∈ S.core_arithmetic_le_lem t) (h' : d ∈ S.core_arithmetic_le_lem t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem card_abs_sum_le_lem_16 : S.m.a.G.core_arithmetic_prop_lem_12 {d | S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (S.P.Δ + 2) ≤ ∑ β, S.IsConvexMeasureLePred102 d β} ≤
    S.m.lift (S.X.CoreArithmeticNs16 S.P) := by
  refine S.m.a.G.combinatorics_graph_le_lem_32 fun d hd => (S.m.abs_le_lem_954 d).trans (S.m.mono ?_)
  have measurable_exp_eq_of_cont_lem_2 : MeasurableSet {ω : ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep) | ∀ β, |S.P.y ω β - S.IsConvexMeasureLePred102 d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurable_eq_lem_226).sub_const _).abs) measurable_const
  refine S.X.C.convex_measure_le_of_measurable_lem_48 (S.P.measurable_abs_lt_lem.inter measurable_exp_eq_of_cont_lem_2) S.P.measurable_eq_lem_64 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨core_arithmetic_eq_lem_15176, hx⟩, hy⟩
  refine ⟨fun β => ⟨(core_arithmetic_eq_lem_15176 β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.IsConvexMeasureLePred102 d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (core_arithmetic_eq_lem_15176 β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.IsConvexMeasureLePred102 d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem card_abs_sum_le_lem_26 : S.m.lift (S.X.CoreArithmeticNs16 S.P) ≤ S.m.a.G.core_arithmetic_prop_lem_12 {d | S.P.N - 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ ∑ β, S.IsConvexMeasureLePred102 d β} := by
  refine (S.m.abs_exists_of_measurable_lem_4 _ S.P.measurable_eq_lem_64).trans (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, core_arithmetic_eq_lem_15176, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (core_arithmetic_eq_lem_15176 β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.IsConvexMeasureLePred102 d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (core_arithmetic_eq_lem_15176 β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.IsConvexMeasureLePred102 d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem ConvexMeasureNs1152.mul {s s' : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f g} (h : S.ConvexMeasureNs1152 s f) (h' : S.ConvexMeasureNs1152 s' g) : S.ConvexMeasureNs1152 (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem ConvexMeasureNs1152.abelianHeightsDef_4 {s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f} (h : S.ConvexMeasureNs1152 s f) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58 f ≤ S.abelianHeightsDef_4 (t + s) :=
  MatrixLinearNs1766.matrix_linear_le_of_prime_supp_lem _ h fun _ hd => (S.convex_measure_iff_lem_68 s).2 hd
theorem submodule_abs_eq_lem_18 {s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} {f} (h : f ∈ WittSubspaceNs1048.IsSubmoduleEqPred6 S.p (CoreArithmeticNs2718 S.p) S.mvpoly_poly_det_exists_lem_2 S.m.a.T s) : S.ConvexMeasureNs1152 s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show WittSubspaceNs1048.absDef_436 S.p I = S.p ^ S.mvpoly_poly_det_exists_lem_2 • (s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) from funext hI]
    exact S.m.a.prop_fld_918 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem convex_measure_eq_lem_1628 : S.ConvexMeasureNs1152 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem ConvexMeasureNs1152.pow {s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f} (h : S.ConvexMeasureNs1152 s f) (n : ℕ) : S.ConvexMeasureNs1152 (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact convex_measure_eq_lem_1628
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem ConvexMeasureNs1152.convex_measure_eq_zero_lem_774 {s a : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {f} (h : S.ConvexMeasureNs1152 s f) (coeff_ne_zero_of_val_lem : s ≠ a) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a)) * f * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) = 0 :=
  MatrixLinearNs1766.matrix_linear_eq_zero_lem_10 _ h fun _ hd hd' =>
    coeff_ne_zero_of_val_lem (add_left_cancel (S.card_abs_sum_le_lem ((S.convex_measure_iff_lem_68 s).2 hd) hd'))
variable (S)
theorem mvpoly_poly_abs_mem_lem_2 (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) : S.ConvexMeasureNs1152 a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ convex_measure_eq_lem_1628
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((submodule_abs_eq_lem_18 (S.h.lift.convex_measure_eq_zero_lem_1016 β)).pow n)
theorem abs_exists_lem_310 {Q : (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) → Prop} {f} (h : f ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T Q)
    (H : Set (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)) :
    (S.m.a.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f ≤ S.m.a.G.core_arithmetic_prop_lem_12 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := MatrixLinearNs1766.submoduleDef_12 _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact MatrixLinearNs1766.matrix_linear_le_of_prime_supp_lem _ (S.m.a.prop_fld_918 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) {U : Submodule (CoreArithmeticNs2718 S.p) S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hU : ∀ s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep, (∀ ω, WittSubspaceNs1048.matrixLinearDef_1512 S.p ω s = WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a) → WittSubspaceNs1048.affineHeight S.p a < WittSubspaceNs1048.affineHeight S.p s →
      ∀ f, S.ConvexMeasureNs1152 s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← MatrixLinearNs1766.matrix_linear_eq_lem_38] at h
  refine (iSup₂_le fun s hs f hf => hU s (MatrixLinearNs1766.matrix_linear_eq_lem_8404 hs.1) hs.2 f (submodule_abs_eq_lem_18 hf) : _ ≤ U) h

theorem mvpoly_poly_abs_exists_lem_6 (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) : (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.core_arithmetic_prop_lem_12 {d | ∃ s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep, (∀ ω, WittSubspaceNs1048.matrixLinearDef_1512 S.p ω s = WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a) ∧ d ∈ S.core_arithmetic_le_lem (t + s)} := by
  have one : ∀ s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep, (∀ ω, WittSubspaceNs1048.matrixLinearDef_1512 S.p ω s = WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a) → ∀ f, S.ConvexMeasureNs1152 s f → f ∈ MatrixLinearNs1766.submoduleDef_12 (S.abelianHeightsDef_4 t)
      (S.m.a.G.core_arithmetic_prop_lem_12 {d | ∃ s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep, (∀ ω, WittSubspaceNs1048.matrixLinearDef_1512 S.p ω s = WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a) ∧ d ∈ S.core_arithmetic_le_lem (t + s)}) :=
    fun s hs f hf => (hf.abelianHeightsDef_4 t).trans (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.mvpoly_poly_abs_mem_lem_2 a))).1 (S.lead a fun s hs _ => one s hs)
theorem mvpoly_poly_eq_lem_1968 (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) := by
  have h := S.lead a (U := MatrixLinearNs1766.wittPrimeDef_2 (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a))) (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t)))
    fun s _ hs f hf => hf.convex_measure_eq_zero_lem_774 (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [MatrixLinearNs1766.matrix_linear_iff_lem_534, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (MatrixLinearNs1766.matrix_linear_eq_zero_lem_400 _ (S.mvpoly_poly_abs_mem_lem_2 a) fun _ hd => (S.convex_measure_iff_lem_68 a).2 hd)
theorem mvpoly_poly_eq_zero_lem_204 {a a' : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} (coeff_ne_zero_of_val_lem : a' ≠ a) (h : WittSubspaceNs1048.affineHeight S.p a ≤ WittSubspaceNs1048.affineHeight S.p a') (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :
    S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t) = 0 := by
  have one : ∀ s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep, s ≠ a → ∀ f, S.ConvexMeasureNs1152 s f →
      f ∈ MatrixLinearNs1766.wittPrimeDef_2 (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a))) (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t)) :=
    fun s hs f hf => hf.convex_measure_eq_zero_lem_774 (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' coeff_ne_zero_of_val_lem _ (S.mvpoly_poly_abs_mem_lem_2 a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : WittSubspaceNs1048.CombinatoricsGraphNs4 dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.CoreArithmeticNs3504
private theorem mvpoly_poly_le_lem : S.card_eq_lem_12 = Sub.IsMatrixLinearIffPred130 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem mvpoly_poly_le_lem_66 {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504) :
    Sub.IsMatrixLinearIffPred130 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.card_eq_lem_12 := by
  have e : (MvPolynomial.monomial S.top 1 : WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.mvpoly_poly_le_lem, e, map_mul, ← (Sub.submodule_eq_lem_330 _).le_iff_le, Sub.matrix_linear_eq_lem_2128,
    le_bot_iff.1 ((Sub.submodule_eq_lem_330 _).l_u_le ⊥), Sub.core_arithmetic_le_lem_1906]
theorem convex_measure_eq_lem_4630 : S.m.a.G.MatrixLinearNs130 S.card_eq_lem_12 := S.mvpoly_poly_le_lem ▸ S.m.a.G.convex_measure_eq_lem_4630 (S.mvpoly_poly_abs_mem_lem_2 S.top)
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
