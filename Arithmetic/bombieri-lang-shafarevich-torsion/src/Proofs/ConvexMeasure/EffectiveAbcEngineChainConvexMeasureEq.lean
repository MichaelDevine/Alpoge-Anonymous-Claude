import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 ConvexMeasureNs1122 CoreArithmeticNs1034 artinGaloisDef_1574 convexMeasureDef_662)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (ConvexMeasureNs106)

section Chain
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {κ : Type} [DecidableEq κ]

private theorem convex_measure_eq_of_abs_lem_2 (V : Finset κ → M.Sub Unit) (f : κ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (c : ℝ)
    (short : ∀ I β, β ∉ I → matrixLinearDef_900 (V I ⊓ Sub.IsMatrixLinearIffPred130 (f β) ⊥) ≤ c)
    (core_arithmetic_exists_lem_1016 : ∀ I β, β ∉ I → (V I).matrixLinearDef_58 (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      matrixLinearDef_900 (V I ⊓ Sub.IsMatrixLinearIffPred130 (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).matrixLinearDef_58 (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.IsMatrixLinearIffPred130 (1 : M.toCoreArithmeticNs170.matrixLinearDef_1282) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.matrix_linear_eq_lem_11784 _).ge.trans ((Sub.submodule_eq_lem_330 _).l_u_le _))
    simp [bot, convex_measure_eq_zero_lem_754, Sub.matrix_linear_eq_lem_11784]
  | β :: l, hl, I, hI => by
    obtain ⟨h_integrable_hyp_10, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      convex_measure_eq_of_abs_lem_2 V f c short core_arithmetic_exists_lem_1016 l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, h_integrable_hyp_10⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [convex_measure_eq_lem_1664 (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((core_arithmetic_le_lem_1328 (le_inf ?_ ?_)).trans (short _ β hβ))
        ((core_arithmetic_le_lem_1328 (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.core_arithmetic_le_lem_2282 _ inf_le_left).trans ih₂
      · refine (Sub.submodule_eq_lem_330 _).le_u ?_
        rw [← Sub.matrix_linear_eq_lem_2128]
        exact (Sub.submodule_eq_lem_330 _).l_le inf_le_right
    · rw [Sub.matrix_linear_eq_lem_2128, List.toFinset_cons, Finset.union_insert]
      exact (Sub.core_arithmetic_le_lem_2282 _ ih₂).trans (core_arithmetic_exists_lem_1016 _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem convex_measure_eq_lem_7448 (Z : ConvexMeasureBlocksNs2 p dep) (β : ConvexMeasureNs106 dep) (k : ℕ) (t : ConvexMeasureNs106 dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.core_arithmetic_exists_lem_1016, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem abs_le_lem_1354 (Z : ConvexMeasureBlocksNs2 p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (ConvexMeasureNs106 dep)) (β : ConvexMeasureNs106 dep) (hβ : β ∉ I) :
    (Z.G.core_arithmetic_prop_lem_12 {t | ∀ β', convexMeasureDef_572 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).matrixLinearDef_58
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.core_arithmetic_prop_lem_12 {t | ∀ β',
        convexMeasureDef_572 p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.matrix_linear_le_lem_1646 (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.matrix_linear_eq_zero_lem_30 ?_)
  · rw [convex_measure_eq_lem_7448, mul_assoc, convex_measure_eq_lem_7448, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | coeff_ne_zero_of_val_lem
    · have e : convexMeasureDef_572 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = convexMeasureDef_572 p t β' + h := by
        simp only [convexMeasureDef_572, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : convexMeasureDef_572 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change convexMeasureDef_572 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : convexMeasureDef_572 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = convexMeasureDef_572 p t β' := by
        simp [convexMeasureDef_572, Pi.single_eq_of_ne coeff_ne_zero_of_val_lem]
      change convexMeasureDef_572 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, coeff_ne_zero_of_val_lem, false_or]
      exact ht β'
end Shift

theorem convex_measure_eq_lem_6388 : PolynomialRingsNs2204 := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_le_hyp_5604, h_supp_mem_hyp_32, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ core_arithmetic_eq_lem_15176
    have : 0 ≤ expCardProdDef dep n a e := by
      unfold expCardProdDef
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.PolynomialRingsNs1660 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurable_eq_lem_226 (B := ConvexMeasureNs106 dep)
    refine P.measurable_abs_lt_lem.inter ?_
    measurability
  have h_le_hyp_11768 : (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real E ≤ matrixLinearDef_900 (S.Z.L.lift (S.X.C.cell E)) := by
    have matrixLinearDef_862 : E ∩ P.CoreArithmeticNs918 = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have h_step_hyp_29470 : E ∩ (P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : matrixLinearDef_900 (S.X.C.cell E) = (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.measurable_eq_fld_4 E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs98, ← S.X.C.measurable_eq_fld _ _ hE P.measurable_eq_lem_112,
      ← S.X.C.measurable_eq_fld _ _ hE (P.measurable_eq_lem_112.diff P.measurable_abs_lt_lem), matrixLinearDef_862, h_step_hyp_29470,
      S.X.C.measurable_le_lem_26, convex_measure_eq_zero_lem_754, sub_zero, cell] at len
    linarith
  have prop_fld_1504 : v ≤ matrixLinearDef_900 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine h_le_hyp_5604.trans (h_le_hyp_11768.trans (core_arithmetic_le_lem_1328 ((S.Z.L.lift_le _ hE).trans (S.Z.G.matrix_linear_eq_zero_lem_30 ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have sum_ne_zero_of_abs_lem := abs_le.1 (hd β)
    have h_eq_hyp_6748 := hω β
    constructor <;> linarith
  let V : Finset (ConvexMeasureNs106 dep) → S.Z.N.Sub Unit := fun I => S.Z.G.core_arithmetic_prop_lem_12 {t | ∀ β',
    convexMeasureDef_572 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      matrixLinearDef_900 (V I ⊓ Sub.IsMatrixLinearIffPred130 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (h_supp_mem_hyp_32 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (convex_measure_eq_of_abs_lem_2 V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => abs_le_lem_1354 S.Z.toConvexMeasureBlocksNs2 _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have zeta_lseries_le_lem_12 : matrixLinearDef_900 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (ConvexMeasureNs106 dep) * c := by
    have core_arithmetic_prop_lem_852 : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.matrix_linear_eq_zero_lem_30 fun t ht _ β' => ?_
      simpa using ht β'
    refine (core_arithmetic_le_lem_1328 (inf_le_inf_right _ core_arithmetic_prop_lem_852)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (ConvexMeasureNs106 dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (ConvexMeasureNs106 dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (ConvexMeasureNs106 dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (ConvexMeasureNs106 dep) : ℝ) *
      (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (ConvexMeasureNs106 dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (ConvexMeasureNs106 dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (ConvexMeasureNs106 dep) : ℝ) * (1 / σ) = Fintype.card (ConvexMeasureNs106 dep) / σ := by ring
    have e₂ : (Fintype.card (ConvexMeasureNs106 dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (ConvexMeasureNs106 dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (ConvexMeasureNs106 dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end Arithmetic2.EffectiveAbcEngine
