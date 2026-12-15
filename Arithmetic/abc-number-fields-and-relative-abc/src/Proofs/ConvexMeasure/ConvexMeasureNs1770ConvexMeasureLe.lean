module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureNonempty
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

private theorem convex_measure_le_lem_512 {L : Type*} [CoreArithmeticExtendNs4 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (IsConvexMeasureExistsPred82 : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left E IsConvexMeasureExistsPred82)
  have h₂ := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (Y ⊔ V') T
  have h₄ := CoreArithmeticExtendNs4.convex_measure_le_lem_4022 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section h_step_hyp_15074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem poly_eq_of_coeff_lem_2 {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.IsMatrixLinearIffPred130 (g ^ n) ⊥) : matrixLinearDef_900 (A.matrixLinearDef_58 (Polynomial.aeval g f) : M.Sub Unit) = matrixLinearDef_900 A := by
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := core_arithmetic_eq_of_prime_lem_4.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.IsMatrixLinearIffPred130 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.matrix_linear_eq_lem_11784 _).ge.trans ?_)
    rw [← one]
    refine (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.matrix_linear_eq_lem_2128] <;>
      refine (Sub.core_arithmetic_le_lem_2282 _ ((Sub.submodule_eq_lem_330 _).l_le ?_)).trans (Sub.core_arithmetic_le_lem_1906 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [convex_measure_eq_lem_1664 (Polynomial.aeval g f) A, bot, convex_measure_eq_zero_lem_754, add_zero]

private theorem poly_le_lem_34 {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.IsMatrixLinearIffPred130 (g ^ n) ⊥) (h : ∀ i ≤ n, A.matrixLinearDef_58 (g ^ i) ≤ B) : A.matrixLinearDef_58 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sum_le_lem_1514 fun i _ => (Sub.core_arithmetic_le_lem_1816 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.matrix_linear_eq_lem_2128]
    exact ((Sub.core_arithmetic_le_lem_2282 _ ((Sub.submodule_eq_lem_330 _).l_le hA)).trans (Sub.core_arithmetic_le_lem_1906 _).le).trans bot_le
end h_step_hyp_15074

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep)

private theorem convex_measure_le_lem_738 : (S.CoreArithmeticNs3504 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.convex_measure_le_lem_744.le

private theorem convex_measure_le_lem_1188 : 8 ≤ S.P.N := by
  have h₁ := S.convex_measure_le_lem_1602
  have h₂ := S.ok.card_le_lem_534
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := by positivity
  rw [S.ok.abelian_heights_eq_lem_1160] at h₁
  nlinarith [S.convex_measure_le_lem_744]

private theorem measurable_abs_le_lem_38 (c : ℝ) :
    MeasurableSet (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β' : WittSubspaceNs1048.ConvexMeasureNs106 dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurable_eq_lem_226 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)
  refine S.P.measurable_abs_lt_lem.inter ?_
  measurability

private theorem convex_measure_le_lem_360 {ω : ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep)} (h : ω ∈ S.P.PolynomialRingsNs1660) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [polynomial_rings_eq_lem_2610] at h₁
  exact ⟨(h.2 β).1, by simp only [ConvexMeasureNs1122.y]; linarith⟩

private theorem card_abs_le_lem_64 : (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  have hN := S.convex_measure_le_lem_1188
  have h_le_hyp_12796 := S.convex_measure_le_lem_738
  let G : Set (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2} ⊆ S.P.absDef_52 G := fun ω h =>
    ⟨h.1.1, fun β => (S.convex_measure_le_lem_360 h.1 β).1, fun β => by linarith [(S.convex_measure_le_lem_360 h.1 β).2, h.2 β]⟩
  have convex_measure_eq_lem_7024 : volume.real G = (3 * S.P.N) ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.measurable_le_fld G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [convex_measure_eq_lem_7024] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem card_abs_le_lem_132 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    matrixLinearDef_900 (S.X.C.cell (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.CoreArithmeticNs3504)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.CoreArithmeticNs3504 - 2) _ S.P.s (S.measurable_abs_le_lem_38 _) S.ok.prop_fld_844
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [ConvexMeasureNs1122.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.convex_measure_le_lem_360 h.1 β
    have abelian_heights_eq_lem_3072 := S.ok.abelian_heights_eq_lem_3072 β
    simp only [ConvexMeasureNs1122.y] at h₁
    have hj : (0 : ℝ) < (artinGaloisDef_1574 dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (artinGaloisDef_1574 dep β * (ω β).1 + (ω β).2) / (artinGaloisDef_1574 dep β + 1) + (S.P.A + S.P.Δ) / (artinGaloisDef_1574 dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (artinGaloisDef_1574 dep β)) (h₀.trans h₁.le)]
    linarith [S.convex_measure_le_lem_738, S.convex_measure_le_lem_744]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.card_abs_le_lem_64 (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem core_arithmetic_eq_lem_1588 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    matrixLinearDef_900 (S.m.lift (S.X.C.cell (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.CoreArithmeticNs3504))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  have meet := S.card_abs_le_lem_132 β
  set E := S.X.C.cell (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.CoreArithmeticNs3504) with hY
  let T : Set (ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurable_eq_lem_120 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)
  have hK : S.X.CoreArithmeticNs98 S.P ≤ S.X.C.cell S.P.IsAbsLePred50ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.measurable_eq_fld_2 _ _ hV.compl hT]
    refine S.X.C.convex_measure_le_of_measurable_lem_48 (S.P.measurable_eq_lem_112.diff S.P.measurable_abs_lt_lem) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.IsAbsLePred50 ⊔ Y ⊓ S.X.C.cell S.P.IsAbsLePred50ᶜ :=
    S.X.convex_measure_eq_of_measurable_lem_64 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have IsLogPrimeEqPred : matrixLinearDef_900 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.CoreArithmeticNs98 S.P)) ≤ matrixLinearDef_900 (E ⊓ Y) + val (S.X.C.cell T) :=
    convex_measure_le_lem_512 (S.X.C.measurable_eq_lem_244 hV) keep
      (S.X.C.convex_measure_le_of_measurable_lem_48 (S.measurable_abs_le_lem_38 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.measurable_eq_fld_4 T hT, S.X.law] at IsLogPrimeEqPred
  rw [← S.m.prop_fld_2162 Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.log_le_lem_776 _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [core_arithmetic_le_lem_1328 (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.CoreArithmeticNs98 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    matrix_le_lem_220 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.CoreArithmeticNs98 S.P) ⊓ S.X.CoreArithmeticNs98 S.P)]

private theorem mvpoly_poly_eq_lem_1708 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) (i : ℕ) :
    S.CoreArithmeticNs1070 β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [CoreArithmeticNs1070, ← pow_mul, map_pow]

private theorem convex_measure_le_lem_2380 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) (i : ℕ) {H H' : Set (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.IsConvexMeasureLePred102 d' β = S.IsConvexMeasureLePred102 d β + i → (∀ β' ≠ β, S.IsConvexMeasureLePred102 d' β' = S.IsConvexMeasureLePred102 d β') → d' ∈ H') :
    (S.m.a.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 (S.CoreArithmeticNs1070 β ^ i) ≤ S.m.a.G.core_arithmetic_prop_lem_12 H' := by
  have mv := S.mvpoly_poly_abs_mem_lem_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← mvpoly_poly_eq_lem_1708] at mv
  refine (S.m.a.G.matrix_linear_le_lem_1646 (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [ConvexMeasureNs1770.IsConvexMeasureLePred102, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [ConvexMeasureNs1770.IsConvexMeasureLePred102, Finsupp.single_eq_of_ne hβ]

private theorem abs_le_lem_2216 : S.m.a.G.core_arithmetic_prop_lem_12 {d | ∀ β', S.IsConvexMeasureLePred102 d β' ≤ 2 * S.CoreArithmeticNs3504} ≤
    S.m.lift (S.X.C.cell (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2})) := by
  refine S.m.a.G.combinatorics_graph_le_lem_32 fun d hd => (S.m.abs_le_lem_954 d).trans (S.m.mono (S.X.C.convex_measure_le_of_measurable_lem_48 ?_ (S.measurable_abs_le_lem_38 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurable_eq_lem_226 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)
    refine S.P.measurable_abs_lt_lem.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem convex_measure_prop_lem_1264 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) {J : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (matrix_eq_zero_lem_168 : J ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.core_arithmetic_prop_lem_12 {d | S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504}).matrixLinearDef_58
      (coreArithmeticDef_584 S.m.a.T (WittSubspaceNs1048.wittDef_82 S.p (CoreArithmeticNs2718 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.CoreArithmeticNs3504)) := by
  have polynomial_rings_eq_of_sum_lem_6 : polynomial_rings_prop_of_mvpoly_poly_lem_412 {β} = Pi.single β 1 := by
    funext β'
    simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, Pi.single_apply]
  rw [Sub.matrix_linear_eq_lem_2128, ← polynomial_rings_eq_of_sum_lem_6]
  refine (Sub.core_arithmetic_le_lem_2282 _ (S.abs_exists_lem_310 matrix_eq_zero_lem_168 _)).trans (S.m.a.G.matrix_linear_le_lem_1798 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.IsConvexMeasureLePred102 (d + w) β = S.IsConvexMeasureLePred102 d β + (w β : ℝ) / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) := by
    simp only [ConvexMeasureNs1770.IsConvexMeasureLePred102, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504 from hd]

theorem card_abs_le_lem_2 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    matrixLinearDef_900 (Sub.IsMatrixLinearIffPred130 (S.CoreArithmeticNs1070 β ^ S.CoreArithmeticNs3504) ⊥ ⊓ S.m.a.G.core_arithmetic_prop_lem_12 {d | S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504 ∧ ∀ β', S.IsConvexMeasureLePred102 d β' ≤ 2 * S.CoreArithmeticNs3504}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  obtain ⟨J, matrix_eq_zero_lem_168, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.CoreArithmeticNs1070 β) f := e
  rw [← poly_eq_of_coeff_lem_2 hf inf_le_left]
  refine (core_arithmetic_le_lem_1328 (le_inf ?_ ?_)).trans (S.core_arithmetic_eq_lem_1588 β)
  · refine (poly_le_lem_34 f inf_le_left fun i hi => ?_).trans S.abs_le_lem_2216
    refine (Sub.core_arithmetic_le_lem_2282 _ inf_le_right).trans (S.convex_measure_le_lem_2380 β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.core_arithmetic_le_lem_2282 _ (inf_le_right.trans (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => hd.1))).trans (S.convex_measure_prop_lem_1264 β matrix_eq_zero_lem_168)

private theorem mvpoly_poly_card_le_lem_10 (T : Finset (WittSubspaceNs1048.ConvexMeasureNs106 dep)) :
    matrixLinearDef_900 (Sub.IsMatrixLinearIffPred130 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.CoreArithmeticNs3504))) ⊥ ⊓
      S.m.a.G.core_arithmetic_prop_lem_12 {d | (∀ β ∈ T, S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504) ∧ ∀ β, S.IsConvexMeasureLePred102 d β ≤ 2 * S.CoreArithmeticNs3504}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.IsMatrixLinearIffPred130 (1 : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.matrix_linear_eq_lem_11784 _).ge.trans ((Sub.submodule_eq_lem_330 _).l_u_le _))
    simp [bot, convex_measure_eq_zero_lem_754]
  | insert β T hβ ih =>
    rw [convex_measure_eq_lem_1664 (S.CoreArithmeticNs1070 β ^ S.CoreArithmeticNs3504), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← mvpoly_poly_eq_lem_1708]
    refine add_le_add ((core_arithmetic_le_lem_1328 (le_inf ?_ ?_)).trans ih) ((core_arithmetic_le_lem_1328 (le_inf inf_le_right ?_)).trans (S.card_abs_le_lem_2 β))
    · refine (Sub.submodule_eq_lem_330 _).le_u ?_
      rw [← Sub.matrix_linear_eq_lem_2128]
      exact (Sub.submodule_eq_lem_330 _).l_le inf_le_left
    · refine (Sub.core_arithmetic_le_lem_2282 _ inf_le_right).trans
        (S.convex_measure_le_lem_2380 β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : matrixLinearDef_900 (S.card_eq_lem_12 ⊓ S.m.a.G.core_arithmetic_prop_lem_12 {d | ∀ β, S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504}) ≤
    5 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  refine le_trans (core_arithmetic_le_lem_1328 (inf_le_inf_left _ (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ?_)))
    ((S.mvpoly_poly_card_le_lem_10 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.CoreArithmeticNs3504]⟩
  · rw [Finset.card_univ]
    ring
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
