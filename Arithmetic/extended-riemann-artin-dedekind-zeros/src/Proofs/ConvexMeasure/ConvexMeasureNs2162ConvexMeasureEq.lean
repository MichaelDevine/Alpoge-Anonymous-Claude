module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs960ConvexMeasureExp
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.CoreArithmetic.ConvexMeasureNs1320MvpolyPoly60
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1086ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2162

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

private theorem convex_measure_eq_lem_6126 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : towerBound → ∀ α, Γ α} {X : towerBound → ∀ α, Δ α} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) :
    (∀ α, MatrixLinearNs1134 fun o => (A o α, X o α)) ∧ CombinatoricsGraphNs454 fun α o => (A o α, X o α) := by
  have hu : MatrixLinearNs1134 (fun o (α : σ) => (A o α, X o α)) :=
    MatrixLinearNs1134.comp h (f := fun p α => (p.1 α, p.2 α))
      (convex_measure_eq_lem_4216
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact convex_measure_iff_lem_316.1 hu

theorem convex_measure_le_lem_758 (hS : IsExpGaloisExistsPred) (c₂ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : CoreArithmeticNs3364) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.ConvexMeasureNs1206 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ∀ c' : ℕ, c₀ ≤ c' → ConvexMeasureNs326 c' sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      IsConvexMeasureLePred28 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N) (D : towerBound → Box Q₂), MatrixLinearNs1134 (fun o => (B' o, Z o, D o)) →
      dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
        ((IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y
            (fun o => IsZmodZmodEqPred20 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤ (sc.T ^ c₂)⁻¹ := by
  classical
  refine ⟨8 * c₂ + 40, ?_⟩
  intro c hc w sc g hR h_mem_hyp_1618 Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ c' hc' hR₂ hQ₂ h_log_hyp_436 val_fld_2332 B' Z D hU
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have h_step_hyp_45072 : 1 ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := inv_le_one_of_one_le₀ h_step_hyp_45072
  obtain ⟨hB', h_mvpoly_poly_eq_hyp_4, h_step_hyp_61870⟩ := (convex_measure_iff_lem_102 (E := B') (E' := fun o => (Z o, D o))).1 hU
  obtain ⟨IsConvexMeasureExistsPred82, hD, h_step_hyp_14536⟩ := (convex_measure_iff_lem_102 (E := Z) (E' := D)).1 h_mvpoly_poly_eq_hyp_4
  have hind : Indep (mvpoly_poly_eq_lem_28 B' Z) D := (Indep.convex_measure_eq_lem_18 h_step_hyp_61870 h_step_hyp_14536).1
  have h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) := convex_measure_iff_lem_102.2 ⟨hB', IsConvexMeasureExistsPred82,
    h_step_hyp_61870.mono (fun _ _ h => h) (fun o o' h => congrArg Prod.fst h)⟩
  set X₁ : towerBound → Box Q := fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) with hX₁
  set D' : towerBound → Box Q₂ := fun o => e.wittSubspaceDef_454 u (D o) with hD'
  set X₂ : towerBound → Box Q₂ := fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o))
    with hX₂
  have h_step_hyp_34198 : MatrixLinearNs1134 X₁ := MatrixLinearNs1134.comp (MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780) (e.core_arithmetic_prop_lem_1088 u)
  have h_step_hyp_58212 : MatrixLinearNs1134 D' := MatrixLinearNs1134.comp hD (e.core_arithmetic_prop_lem_1088 u)
  have h_step_hyp_58874 : IsConvexMeasureEqPred184 X₁ (mvpoly_poly_eq_lem_28 B' Z) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : Z o = Z o' := congrArg Prod.snd h
    show e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) = e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o') (Z o'))
    rw [h1, h2]
  have h_finite_hyp_200 : IsConvexMeasureEqPred184 D' D := fun o o' h => by
    show e.wittSubspaceDef_454 u (D o) = e.wittSubspaceDef_454 u (D o')
    rw [h]
  have h_finite_hyp_38 : IsConvexMeasureEqPred184 D D' := fun o o' h => (e.wittSubspaceDef_454 u).injective h
  have h_step_hyp_14358 : Indep X₁ D' := hind.mono h_step_hyp_58874 h_finite_hyp_200
  have hDX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D' X₁) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_58212, h_step_hyp_34198, h_step_hyp_14358.symm⟩
  obtain ⟨hcu, hci⟩ := convex_measure_eq_lem_6126 hDX
  have h_eq_hyp_9738 := (convex_measure_iff_lem_316 (E := fun α o => D' o α)).1 h_step_hyp_58212
  have h_eq_hyp_6 := (convex_measure_iff_lem_316 (E := fun α o => X₁ o α)).1 h_step_hyp_34198
  have h_step_hyp_17394 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B' Z)) := convex_measure_iff_lem_102.2 ⟨hD, h_step_hyp_11636, hind.symm⟩
  have h_step_hyp_24634 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => D o + fun β => ((B' o β).val : ZMod (Q₂ β))) Z) := by
    obtain ⟨h_le_hyp_15102, -, hi⟩ := convex_measure_iff_lem_102.1
      (MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_17394 (fun p : Box Q × Box N => fun β => ((p.1 β).val : ZMod (Q₂ β))))
    exact convex_measure_iff_lem_102.2 ⟨h_le_hyp_15102, IsConvexMeasureExistsPred82, hi.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_step_hyp_54862 : MatrixLinearNs1134 X₂ := MatrixLinearNs1134.comp (MatrixLinearNs1134.comp h_step_hyp_24634 convex_measure_eq_lem_6780) (e.core_arithmetic_prop_lem_1088 u)
  have h_eq_hyp_8296 := (convex_measure_iff_lem_316 (E := fun α o => X₂ o α)).1 h_step_hyp_54862
  have hT₂ : sc.T ≤ sc₂.T := hT
  have h_ne_zero_hyp_1110 : 100 ≤ min (2 * sc.T) sc₂.T := le_min (by linarith) (by linarith)
  have h_step_hyp_10848 : min (2 * sc.T) sc₂.T ≤ sc₂.T := min_le_right _ _
  let sc₃ : CoreArithmeticNs3364 :=
    { ω := sc₂.ω, n := sc₂.n, T := min (2 * sc.T) sc₂.T, e := sc₂.e, τ := sc₂.τ, G := sc₂.G, lo := sc₂.lo,
      Y := sc₂.Y, computable_exists_lem_38 := sc₂.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc₂.core_arithmetic_le_lem_838,
      log_le_fld_60 := le_min (by rw [hn, hY]; linarith [sc.log_le_fld_60]) sc₂.log_le_fld_60,
      artin_galois_le_lem_1846 := h_ne_zero_hyp_1110, polynomial_rings_le_lem_1844 := h_step_hyp_10848.trans sc₂.polynomial_rings_le_lem_1844, polynomial_rings_lt_lem_40 := sc₂.polynomial_rings_lt_lem_40,
      tot_deg_le_lem_36 := sc₂.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by linarith) h_step_hyp_10848),
      core_arithmetic_lt_lem_244 := sc₂.core_arithmetic_lt_lem_244,
      prop_fld_2020 := sc₂.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc₂.polynomial_rings_lt_lem_40.le (by linarith))
        (div_le_div_of_nonneg_left sc₂.polynomial_rings_lt_lem_40.le (by linarith) h_step_hyp_10848) 4),
      prop_fld_1558 := sc₂.prop_fld_1558 }
  let h_step_hyp_52432 : ∀ α, w.ConvexMeasureNs1206 sc₃ (Q₂ α) (st α) := fun α =>
    { toArtinGaloisNs814 := (J₂ α).toArtinGaloisNs814, convex_measure_eq_lem_2594 := (J₂ α).convex_measure_eq_lem_2594, le_one := (J₂ α).le_one, supp := (J₂ α).supp,
      hat := (J₂ α).hat, log_le_fld_12 := le_min (h_log_hyp_436 α) (J₂ α).log_le_fld_12 }
  have h_step_hyp_23186 : sc₃.τ = sc.τ := hτ
  have h_le_hyp_3706 : sc.τ ≤ t := by
    have h1 : sc.e ≤ t := hR.1.1
    have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; linarith)
    have h2 : sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (h2.trans he1) (by norm_num)
    linarith [sc.prop_fld_2020]
  have hres : ∀ α, ∃ J' : w.ConvexMeasureNs1206 sc₃ (Q α) (st α), J'.Y = (J α).Y := fun α =>
    AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (J α) hω hn hlo hY (le_min (by linarith) hT₂) he (le_of_eq hG₂.symm) (le_of_eq hτ)
      (by show 10 * sc₂.Y ^ sc₂.n ≤ sc₂.τ * Q α; rw [hY, hn, hτ]; exact (J α).hat)
  choose tensorLiouvilleDef_34 h_le_hyp_962 using hres
  set W : ∀ α, towerBound → ZMod (Q₂ α) := fun α => mvpolyPolyDef_12 (fun o => D' o α) (core_arithmetic_iff_lem_206 fun o => X₁ o α) with hW
  have h_le_hyp_8298 : ∀ α, MatrixLinearNs1134 (W α) := fun α => by
    have hi : Indep (fun o => D' o α) (core_arithmetic_iff_lem_206 fun o => X₁ o α) :=
      ((convex_measure_iff_lem_102 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [core_arithmetic_iff_lem_206, h])
    exact PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eq_lem_600 (h_eq_hyp_9738.1 α) hi
  have hA : ∀ α, dist ((h_step_hyp_52432 α).Y (W α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => D' o α))
      ((tensorLiouvilleDef_34 α).Y (fun o => X₁ o α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => D' o α)) ≤
      50 * sc₃.e + 4 * coreArithmeticDef_620 (t + sc₃.τ) sc₃.T := fun α => by
    have hXD : Indep (fun o => X₁ o α) (fun o => D' o α) :=
      ((convex_measure_iff_lem_102 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.symm
    have hDiv : Indep (fun o => D' o α) (core_arithmetic_iff_lem_206 fun o => X₁ o α) :=
      hXD.symm.mono (fun o o' h => h) (fun o o' h => by simp only [core_arithmetic_iff_lem_206, h])
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_lt_hyp_440 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hcard : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc₃.T := by
      rw [ZMod.card]
      calc (Q₂ α : ℝ) = Real.exp (Real.log (Q₂ α)) := (Real.exp_log h_lt_hyp_440).symm
        _ ≤ Real.exp sc₃.T := Real.exp_le_exp.2 ((h_step_hyp_52432 α).log_le_fld_12)
    have h_step_hyp_15398 : t + sc₃.τ ≤ 1 / 2 := by
      have : t ≤ 1 / 100 := by
        rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_le_hyp_13692 (le_self_pow₀ val_fld_5822 (by omega)))).trans
          (by norm_num)
      rw [h_step_hyp_23186]; linarith
    refine ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs960.convex_measure_prop_of_exp_card_lem_2 w (h_step_hyp_52432 α) (tensorLiouvilleDef_34 α) (c := fun o => D' o α)
      (h_eq_hyp_9738.1 α).1 hcard (h_eq_hyp_6.1 α) hXD (fun d => ((d.val : ℕ) : ℤ)) (h_le_hyp_8298 α) h_step_hyp_15398 ?_
    have h_eq_hyp_636 := convex_measure_ne_lem_50 (X := fun o => D' o α) (V := core_arithmetic_iff_lem_206 fun o => X₁ o α) (h_eq_hyp_9738.1 α) hDiv (m := Q α)
      (fun o => by
        have h1 : ((X₁ o α).val : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (X₁ o α)
        simp only [core_arithmetic_iff_lem_206]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ t := by
      rw [div_le_iff₀ h_lt_hyp_440, ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hQ₂ α
    exact h_eq_hyp_636.trans hle
  have h_le_hyp_2972 : 1 ≤ g.β := h_step_hyp_45072.trans hR.2.2.2.1
  have hN' : ∀ α, (N α : ℝ) ≤ t * Q α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h_closed_hyp_32.prop_fld_278 α
  have hQ' : ∀ α, (Q α : ℝ) ≤ t * Q₂ α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hQ₂ α
  have h_step_hyp_27264 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π) := fun π => by
    have h1 := h_closed_hyp_32.val_fld_5682 π
    have h_mem_hyp_3552 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972) c
    have hQl : (0 : ℝ) ≤ Q (e.lo π) := Nat.cast_nonneg _
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_ne_zero_hyp_280 : 0 ≤ H := by linarith [h_closed_hyp_32.convex_measure_eq_zero_lem_708]
    calc |(u : ℝ)| * Q (e.lo π) * sc.T ^ c ≤ H * Q (e.lo π) * (g.β * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hQl) h_mem_hyp_3552 (by positivity) (mul_nonneg h_ne_zero_hyp_280 hQl)
      _ = H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) := by ring
      _ ≤ Q (e.up π) := h1
  have h_step_hyp_27308 : 4 * t ≤ 1 / 4 := by
    have : t ≤ 1 / 100 := by
      rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_le_hyp_13692 (le_self_pow₀ val_fld_5822 (by omega)))).trans
        (by norm_num)
    linarith
  have hB : ∀ α, dist ((h_step_hyp_52432 α).Y (W α)) ((h_step_hyp_52432 α).Y (fun o => X₂ o α)) ≤
      20 * sc₃.e + 20 * coreArithmeticDef_620 (2 * (4 * t) + 2 * sc₃.τ) sc₃.T := fun α =>
    AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w (h_step_hyp_52432 α) (h_step_hyp_52432 α) (h_le_hyp_8298 α) (h_eq_hyp_8296.1 α) h_step_hyp_27308
      (ArtinDedekindLSeries.ConvexMeasureNs1086.convex_measure_eq_of_abs_lem_6 e u matrix_linear_exists_lem_1318 hN' hQ' h_step_hyp_27264 hU α)
  have hF : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => D' o α := by
    rw [AnalyticZeroFree.ConvexMeasureNs1320.core_arithmetic_eq_lem_4158 h_finite_hyp_38 h_finite_hyp_200]
    exact (artin_galois_eq_lem_10080 w.A h_eq_hyp_9738.2 fun α => (h_eq_hyp_9738.1 α).1).symm
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => X₁ o α with hx
  set y : σ → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : σ → w.A.M.F := fun α => (J₂ α).Y fun o => X₂ o α with hz
  set f : σ → w.A.M.F := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => D' o α with hf
  have hgoal : dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
      ((IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y
          (fun o => IsZmodZmodEqPred20 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) =
      dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) := by
    rw [hF]; rfl
  rw [hgoal]
  set h_eq_hyp_9606 : ∀ α, towerBound → ZMod (Q₂ α) × ZMod (Q α) := fun α o => (D' o α, X₁ o α) with h_step_hyp_7792
  have hmem : ∀ α, x α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧ y α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧
      f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (h_eq_hyp_6.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (h_eq_hyp_6.1 α)⟩,
      ⟨((J₂ α).fix _ (h_le_hyp_8298 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_le_hyp_8298 α)⟩,
      ⟨(convex_measure_eq_lem_6708 (h_eq_hyp_9738.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D' o α = D' o' α := congrArg Prod.fst h
      have h2 : X₁ o α = X₁ o' α := congrArg Prod.snd h
      simp only [hW, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
    · simpa using ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) (1 : ℝ≥0) _ (h_eq_hyp_9738.1 α)
  have hxf : ∀ α, x α ⊞₂ f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (sum_eq_lem_1954 w.A hci hxf hyf).1
  rw [← (sum_eq_lem_1954 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (sum_eq_lem_1954 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  set M : ℝ := (Fintype.card σ : ℝ) with hM
  set b₁ : ℝ := 50 * sc₃.e + 4 * coreArithmeticDef_620 (t + sc₃.τ) sc₃.T with hb₁
  set b₂ : ℝ := 20 * sc₃.e + 20 * coreArithmeticDef_620 (2 * (4 * t) + 2 * sc₃.τ) sc₃.T with hb₂
  have h_le_hyp_4470 : 0 ≤ b₁ := by
    have := sc₂.polynomial_rings_lt_lem_40
    have : 0 ≤ coreArithmeticDef_620 (t + sc₃.τ) sc₃.T := Real.sqrt_nonneg _
    show 0 ≤ 50 * sc₂.e + 4 * coreArithmeticDef_620 (t + sc₃.τ) sc₃.T
    positivity
  have core_arithmetic_eq_lem_3242 : dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) ≤
      √M * b₁ := by
    have hsq : dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) ^ 2 ≤
        (√M * b₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ f α) (y α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, b₁ ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              have h := hA α
              rw [h_le_hyp_962 α] at h
              rw [dist_comm]
              exact h
        _ = M * b₁ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have has_deriv_eq_lem_62 : dist (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) ≤
      M * b₂ := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : σ, b₂ := Finset.sum_le_sum fun α _ => hB α
      _ = M * b₂ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_hyp_29554 : M ≤ sc.T := by
    have h1 := h_closed_hyp_32.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have he₂ : sc₂.e ≤ (sc.T ^ c')⁻¹ :=
    hR₂.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ val_fld_2864.le hT₂ c'))
  have hnum := ArtinDedekindLSeries.ConvexMeasureNs1086.convex_measure_le_lem_1818 (T := sc.T) (T₃ := sc₃.T) (M := M) (e₂ := sc₂.e) (τ := sc.τ) c c₂ c' hc hc' h_le_hyp_13692
    (by show (0 : ℝ) ≤ min (2 * sc.T) sc₂.T; linarith) (min_le_left _ _) h_step_hyp_29554
    sc₂.polynomial_rings_lt_lem_40.le he₂ sc.core_arithmetic_lt_lem_244.le h_le_hyp_3706
  have hb : √M * b₁ + M * b₂ = √M * (50 * sc₂.e + 4 * coreArithmeticDef_620 ((sc.T ^ c)⁻¹ + sc.τ) sc₃.T) +
      M * (20 * sc₂.e + 20 * coreArithmeticDef_620 (2 * (4 * (sc.T ^ c)⁻¹) + 2 * sc.τ) sc₃.T) := by
    rw [hb₁, hb₂, h_step_hyp_23186]
  calc dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f)
      ≤ dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) +
        dist (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ f) :=
        dist_triangle _ _ _
    _ ≤ √M * b₁ + M * b₂ := add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62
    _ ≤ (sc.T ^ c₂)⁻¹ := by rw [hb]; exact hnum

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2162
