module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureNonemptyPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

private theorem convex_measure_le_lem_512 {L : Type*} [CoreArithmeticExtendNs4 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (IsConvexMeasureExistsPred82 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have h_le_hyp_1582 : V ⊓ (Y ⊔ V') ≤ Y :=
    (inf_le_inf_left V (sup_le (hY.le.trans (sup_le_sup_left inf_le_right _))
      le_sup_right)).trans (by
      rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm V', hV.inf_eq_bot, sup_bot_eq]
      exact inf_le_left)
  have e₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (E ⊓ (Y ⊔ V' ⊔ T)) (Y ⊔ V')
  rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)] at e₁
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (Y ⊔ V') T, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 ((Y ⊔ V') ⊓ T),
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left E IsConvexMeasureExistsPred82),
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans h_le_hyp_1582) : E ⊓ (Y ⊔ V') ≤ E ⊓ Y),
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (sup_le inf_le_right le_sup_left : E ⊓ (Y ⊔ V' ⊔ T) ⊔ (Y ⊔ V') ≤ Y ⊔ V' ⊔ T)]
section h_step_hyp_15074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem poly_eq_of_coeff_lem_2 {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} {f : Polynomial K} (hf : f.coeff 0 = 1)
    {n : ℕ} {A : M.Sub Unit} (hA : A ≤ Sub.IsMatrixLinearIffPred130 (g ^ n) ⊥) :
    matrixLinearDef_900 (A.matrixLinearDef_58 (Polynomial.aeval g f) : M.Sub Unit) = matrixLinearDef_900 A := by
  obtain ⟨Q, H, hp⟩ := ((Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd.2
    (by rw [Polynomial.X_dvd_iff, hf]; exact one_ne_zero)).pow_left (m := n)
  have e := congrArg (Polynomial.aeval g) hp
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X_pow] at e
  refine le_antisymm (ConvexMeasureNs826.core_arithmetic_le_lem_484 _ _)
    ((core_arithmetic_le_lem_1328 ?_).trans (ConvexMeasureNs826.core_arithmetic_le_lem_484 (Polynomial.aeval g H) _))
  rw [← Sub.matrix_linear_eq_lem_2128]
  nth_rw 1 [← Sub.matrix_linear_eq_lem_11784 A, ← e]
  refine (Sub.submodule_matrix_le_lem_6 _ _ A).trans (sup_le ?_ le_rfl)
  rw [Sub.matrix_linear_eq_lem_2128]
  exact ((Sub.core_arithmetic_le_lem_2282 _ ((Sub.submodule_eq_lem_330 _).l_le hA)).trans (Sub.core_arithmetic_le_lem_1906 _).le).trans bot_le
private theorem poly_le_lem_34 {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.IsMatrixLinearIffPred130 (g ^ n) ⊥) (h : ∀ i ≤ n, A.matrixLinearDef_58 (g ^ i) ≤ B) :
    A.matrixLinearDef_58 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sum_le_lem_1514 fun i _ => (Sub.core_arithmetic_le_lem_1816 _ _ _).trans ?_
  rcases le_or_gt i n with hi | hi
  · exact h i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm, pow_add, Sub.matrix_linear_eq_lem_2128]
  exact (Sub.core_arithmetic_le_lem_2282 _ ((Sub.submodule_eq_lem_330 _).l_le hA)).trans ((Sub.core_arithmetic_le_lem_1906 _).trans_le bot_le)
end h_step_hyp_15074

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep)

private theorem convex_measure_le_lem_738 : (S.CoreArithmeticNs3504 : ℝ) < S.P.N + 1 := by
  exact Nat.ceil_lt_add_one S.convex_measure_le_lem_744.le
private theorem convex_measure_le_lem_1188 : 8 ≤ S.P.N := by
  have := S.convex_measure_le_lem_1602
  rw [S.ok.abelian_heights_eq_lem_1160] at this
  nlinarith [S.ok.card_le_lem_534, S.convex_measure_le_lem_744,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))]
private theorem measurable_abs_le_lem_38 (c : ℝ) :
    MeasurableSet (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β' : WittSubspaceNs1048.ConvexMeasureNs106 dep, S.P.y ω β' ≤ c}) := by
  refine S.P.measurable_abs_lt_lem.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le ((measurable_pi_apply β).comp S.P.measurable_eq_lem_226) measurable_const
private theorem convex_measure_le_lem_360 {ω : ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep)} (h : ω ∈ S.P.PolynomialRingsNs1660)
    (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have := (h.1 β).2
  unfold polynomial_rings_eq_lem_2610 at this
  exact ⟨(h.2 β).1, by unfold ConvexMeasureNs1122.y; linarith⟩
private theorem card_abs_le_lem_132 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    matrixLinearDef_900 (S.X.C.cell (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.CoreArithmeticNs3504)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))) := by
  have hN := S.convex_measure_le_lem_1188
  have hn := S.convex_measure_le_lem_738
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.CoreArithmeticNs3504 - 2) _ S.P.s (S.measurable_abs_le_lem_38 _) S.ok.prop_fld_844
    fun ω h => ?_).trans ?_
  · obtain ⟨hR, hy⟩ := h
    have hx := S.convex_measure_le_lem_360 hR β
    have hk : (1 : ℝ) ≤ artinGaloisDef_1574 dep β + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have e : (artinGaloisDef_1574 dep β * (ω β).1 + (ω β).2 : ℝ) / (artinGaloisDef_1574 dep β + 1) +
        (S.P.A + S.P.Δ) / (artinGaloisDef_1574 dep β + 1) = (ω β).1 + ((ω β).2 + S.P.y ω β) / (artinGaloisDef_1574 dep β + 1) := by
      unfold ConvexMeasureNs1122.y
      field_simp
      ring
    have := div_le_self (a := (ω β).2 + S.P.y ω β) (by linarith) hk
    have h_step_hyp_37684 : S.P.y ω β = S.P.A + S.P.Δ - (ω β).1 := rfl
    exact ⟨by linarith [hy β], by linarith [hy β, S.ok.abelian_heights_eq_lem_3072 β]⟩
  have hf := (abs_le.1 (S.ok.measurable_le_fld (Set.Icc 0 fun _ => 3 * S.P.N) measurableSet_Icc fun x hx β =>
    ⟨hx.1 β, (hx.2 β).trans (by linarith : 3 * S.P.N ≤ 4 * S.P.N)⟩)).2
  rw [measureReal_def (μ := volume), Real.volume_Icc_pi_toReal fun _ => by simp; linarith] at hf
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ] at hf
  rw [S.X.law]
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₂ := S.P.absDef_52 (Set.Icc 0 fun _ => 3 * S.P.N)) fun ω h =>
      ⟨h.1.1, fun β => (S.convex_measure_le_lem_360 h.1 β).1, fun β => show (ω β).2 ≤ 3 * S.P.N by
        linarith [(S.convex_measure_le_lem_360 h.1 β).2, h.2 β]⟩) (Real.exp_pos _).le).trans ?_
  have hε : 10 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.ε ≤ 1 := by
    nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos]
  nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _ :
    0 ≤ (3 * S.P.N) ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))), S.ok.r_pos, S.ok.small,
    Real.exp_pos (-S.P.s ^ 2 / (4 * S.κ))]
theorem core_arithmetic_eq_lem_1588 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    matrixLinearDef_900 (S.m.lift (S.X.C.cell (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.CoreArithmeticNs3504))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  have hE := S.measurable_abs_le_lem_38 (2 * S.CoreArithmeticNs3504 + 2)
  have hT : MeasurableSet {ω : ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep) | ∃ β', S.P.R ≤ (ω β').2} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hG : MeasurableSet
      (Set.univ.pi fun _ : WittSubspaceNs1048.ConvexMeasureNs106 dep => Set.Ico S.P.A (S.P.A + S.P.Δ)) :=
    .univ_pi fun _ => measurableSet_Ico
  have hV := measurable_abs_eq_lem hG
  have hD := (S.P.measurable_eq_lem_112 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)).diff S.P.measurable_abs_lt_lem
  have h_step_hyp_51080 : S.X.C.cell _ ≤ S.X.M S.P := S.X.C.convex_measure_le_of_measurable_lem_48 hE S.P.measurable_eq_lem_112
    (HasSubset.Subset.eventuallyLE fun ω h β' => ⟨(h.1.1 β').1, (h.1.2 β').1⟩)
  have hK : S.X.CoreArithmeticNs98 S.P ≤ S.X.M S.P :=
    S.X.C.convex_measure_le_of_measurable_lem_48 hD S.P.measurable_eq_lem_112 Set.sdiff_subset.eventuallyLE
  rw [← S.m.prop_fld_2162 (S.X.C.cell _), inf_eq_left.2 h_step_hyp_51080, ← S.m.prop_fld_2162 (S.X.Y _ _ _ _),
    ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.log_le_lem_776 _).trans ?_
  rw [inf_eq_left.2 (inf_le_left.trans (sup_le h_step_hyp_51080 hK)),
    inf_eq_right.2 (le_inf le_sup_right le_sup_right), sup_comm (S.X.C.cell _),
    sup_inf_assoc_of_le _ le_sup_right, sub_add_eq_add_sub, sub_le_iff_le_add]
  refine (add_le_add ((core_arithmetic_le_lem_4348 _ _).trans (add_le_add le_rfl ((convex_measure_le_lem_512
    (S.X.C.measurable_eq_lem_244 hV) (S.X.convex_measure_eq_of_measurable_lem_64 β _ _ hG)
    (S.X.C.convex_measure_le_of_measurable_lem_48 hE hV (HasSubset.Subset.eventuallyLE fun ω h β' _ => h.1.1 β'))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      ((S.X.C.convex_measure_le_of_measurable_lem_48 hD (hV.compl.union hT) (HasSubset.Subset.eventuallyLE fun ω ⟨hM, hg⟩ =>
        (em _).elim Or.inr fun hR => Or.inl fun core_arithmetic_eq_lem_15176 => hg ⟨fun β' => core_arithmetic_eq_lem_15176 β' (Set.mem_univ _),
          fun β' => ⟨(hM β').2, not_le.1 fun h => hR ⟨β', h⟩⟩⟩)).trans
      ((S.X.C.measurable_eq_fld_2 _ _ hV.compl hT).trans_le
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))))).trans
    (add_le_add (S.card_abs_le_lem_132 β)
      ((S.X.C.measurable_eq_fld_4 _ hT).trans_le (S.X.law ▸ S.ok.tail)))))) le_rfl).trans ?_
  linarith [mul_nonneg (sq_nonneg S.P.ε) (mul_pos S.ok.r_pos
    (pow_pos (by linarith [S.convex_measure_le_lem_1602] : (0 : ℝ) < S.P.Δ) (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)))).le]

private theorem convex_measure_le_lem_2380 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) (i : ℕ)
    {H H' : Set (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.IsConvexMeasureLePred102 d' β = S.IsConvexMeasureLePred102 d β + i → (∀ β' ≠ β, S.IsConvexMeasureLePred102 d' β' = S.IsConvexMeasureLePred102 d β') → d' ∈ H') :
    (S.m.a.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 (S.CoreArithmeticNs1070 β ^ i) ≤ S.m.a.G.core_arithmetic_prop_lem_12 H' := by
  have hm := S.mvpoly_poly_abs_mem_lem_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [ConvexMeasureNs860.CoreArithmeticNs1070, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial]
  refine (S.m.a.G.matrix_linear_le_lem_1646
    (φ := fun d => d + S.p ^ S.mvpoly_poly_det_exists_lem_2 • ⇑(Finsupp.single β (S.p ^ β.1.2 * i)))
    (fun d => by rw [mul_assoc, hm d, ← mul_assoc, S.m.a.G.idem]) H).trans (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_)
  rintro _ ⟨d, hd, rfl⟩ -
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  refine h d hd _ ?_ fun β' hb => ?_
  · simp only [ConvexMeasureNs860.IsConvexMeasureLePred102, ConvexMeasureNs1770.IsConvexMeasureLePred102, artinGaloisDef_1574, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← mul_assoc, ← pow_add, mul_div_cancel_left₀ _ hp.ne']
  · simp [ConvexMeasureNs860.IsConvexMeasureLePred102, ConvexMeasureNs1770.IsConvexMeasureLePred102, Finsupp.single_apply, Ne.symm hb]
private theorem abs_le_lem_2216 : S.m.a.G.core_arithmetic_prop_lem_12 {d | ∀ β', S.IsConvexMeasureLePred102 d β' ≤ 2 * S.CoreArithmeticNs3504} ≤
    S.m.lift (S.X.C.cell (S.P.PolynomialRingsNs1660 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.CoreArithmeticNs3504 + 2})) := by
  refine S.m.a.G.combinatorics_graph_le_lem_32 fun d hd => (S.m.abs_le_lem_954 d).trans (S.m.mono (S.X.C.convex_measure_le_of_measurable_lem_48 ?_
    (S.measurable_abs_le_lem_38 _) (HasSubset.Subset.eventuallyLE fun ω ⟨h, hy⟩ =>
      ⟨h, fun β' => by linarith [(abs_le.1 (hy β')).2, hd β']⟩)))
  refine S.P.measurable_abs_lt_lem.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp S.P.measurable_eq_lem_226).sub_const _).abs) measurable_const
private theorem convex_measure_prop_lem_1264 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) {J : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (matrix_eq_zero_lem_168 : J ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.core_arithmetic_prop_lem_12 {d | S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504}).matrixLinearDef_58
      (coreArithmeticDef_584 S.m.a.T (WittSubspaceNs1048.wittDef_82 S.p (CoreArithmeticNs2718 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0
        (S.P.A + S.P.Δ - 5 - S.CoreArithmeticNs3504)) := by
  have hc : polynomial_rings_prop_of_mvpoly_poly_lem_412 {β} = (Pi.single β 1 : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ≥0) := by
    ext β'
    by_cases h : β' = β <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, Pi.single_apply, h]
  rw [Sub.matrix_linear_eq_lem_2128, ← hc]
  refine (Sub.core_arithmetic_le_lem_2282 _ (S.abs_exists_lem_310 matrix_eq_zero_lem_168 _)).trans (S.m.a.G.matrix_linear_le_lem_1798 fun d hd => ?_)
  obtain ⟨d', hd', w, ⟨hw, -⟩, rfl⟩ := hd
  refine S.m.move _ {β} _ _ ?_
  simp only [Finset.sum_singleton, Set.mem_ofPred_eq, ConvexMeasureNs860.IsConvexMeasureLePred102, ConvexMeasureNs1770.IsConvexMeasureLePred102, artinGaloisDef_1574, Pi.add_apply,
    Nat.cast_add, add_div] at hd' ⊢
  linarith [(div_le_iff₀ (pow_pos (Nat.cast_pos.2 S.hp.out.pos) (S.mvpoly_poly_det_exists_lem_2 + β.1.2))).2
    (by exact_mod_cast hw : (w β : ℝ) ≤ 2 * _)]
theorem card_abs_le_lem_2 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    matrixLinearDef_900 (Sub.IsMatrixLinearIffPred130 (S.CoreArithmeticNs1070 β ^ S.CoreArithmeticNs3504) ⊥ ⊓
      S.m.a.G.core_arithmetic_prop_lem_12 {d | S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504 ∧ ∀ β', S.IsConvexMeasureLePred102 d β' ≤ 2 * S.CoreArithmeticNs3504}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  obtain ⟨J, matrix_eq_zero_lem_168, f, hf, e⟩ := S.h.lift.top β
  rw [← poly_eq_of_coeff_lem_2 hf inf_le_left]
  refine le_trans (core_arithmetic_le_lem_1328 (le_inf (poly_le_lem_34 f inf_le_left fun i hi =>
    ((Sub.core_arithmetic_le_lem_2282 _ inf_le_right).trans (S.convex_measure_le_lem_2380 β i
      (H' := {d | ∀ β', S.IsConvexMeasureLePred102 d β' ≤ 2 * S.CoreArithmeticNs3504}) fun d hd d' e₁ e₂ β' => ?_)).trans S.abs_le_lem_2216)
    ?_)) (S.core_arithmetic_eq_lem_1588 β)
  · by_cases hb : β' = β
    · subst hb
      linarith [hd.1, (Nat.cast_le.2 hi : (i : ℝ) ≤ S.CoreArithmeticNs3504)]
    · exact (e₂ β' hb).trans_le (hd.2 β')
  · erw [← e]
    exact (Sub.core_arithmetic_le_lem_2282 _ (inf_le_right.trans (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => hd.1))).trans
      (S.convex_measure_prop_lem_1264 β matrix_eq_zero_lem_168)
private theorem mvpoly_poly_card_le_lem_10 (T : Finset (WittSubspaceNs1048.ConvexMeasureNs106 dep)) :
    matrixLinearDef_900 (Sub.IsMatrixLinearIffPred130 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.CoreArithmeticNs3504))) ⊥ ⊓
      S.m.a.G.core_arithmetic_prop_lem_12 {d | (∀ β ∈ T, S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504) ∧ ∀ β, S.IsConvexMeasureLePred102 d β ≤ 2 * S.CoreArithmeticNs3504}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact (core_arithmetic_le_lem_1328 ((Sub.matrix_linear_eq_lem_11784 _).symm.trans_le ((Sub.submodule_eq_lem_330 1).l_le inf_le_left))).trans
      convex_measure_eq_zero_lem_754.le
  | insert β T hβ ih =>
    rw [Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul, convex_measure_eq_lem_1664 (S.CoreArithmeticNs1070 β ^ S.CoreArithmeticNs3504)]
    refine add_le_add (ih.trans' (core_arithmetic_le_lem_1328 (le_inf ((Sub.submodule_eq_lem_330 _).le_u ?_)
      ((Sub.core_arithmetic_le_lem_2282 _ inf_le_right).trans
        (S.convex_measure_le_lem_2380 β S.CoreArithmeticNs3504 fun d hd d' e₁ e₂ => ⟨fun β' hb' => ?_, fun β' => ?_⟩)))))
      ((S.card_abs_le_lem_2 β).trans' (core_arithmetic_le_lem_1328 (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))))))
    · rw [← Sub.matrix_linear_eq_lem_2128, ConvexMeasureNs860.CoreArithmeticNs1070, ← pow_mul, ← map_pow, ← map_mul,
        ← mul_comm (MvPolynomial.X β ^ _),
        ← Finset.prod_insert (f := fun β' => MvPolynomial.X β' ^ (S.p ^ β'.1.2 * S.CoreArithmeticNs3504)) hβ]
      exact (Sub.submodule_eq_lem_330 _).l_le inf_le_left
    · rw [e₂ β' (ne_of_mem_of_not_mem hb' hβ)]
      exact hd.1 β' (Finset.mem_insert_of_mem hb')
    · by_cases hb : β' = β
      · subst hb
        linarith [hd.1 β' (Finset.mem_insert_self _ _)]
      · exact (e₂ β' hb).trans_le (hd.2 β')
theorem kernel : matrixLinearDef_900 (S.card_eq_lem_12 ⊓ S.m.a.G.core_arithmetic_prop_lem_12 {d | ∀ β, S.IsConvexMeasureLePred102 d β ≤ S.CoreArithmeticNs3504}) ≤
    5 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  refine le_trans ?_ ((S.mvpoly_poly_card_le_lem_10 Finset.univ).trans_eq (by rw [Finset.card_univ]; ring))
  exact core_arithmetic_le_lem_1328 (inf_le_inf_left _ (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ =>
    ⟨fun β _ => hd β, fun β => by linarith [hd β, (Nat.cast_nonneg S.CoreArithmeticNs3504 : (0 : ℝ) ≤ S.CoreArithmeticNs3504)]⟩))
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
