module
public import Proofs.ConvexMeasure.ConvexMeasureNs1182ArtinGaloisLt
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1182

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section Blocks

variable {Pl h_step_hyp_49496 σ : Type}

def core_arithmetic_eq_lem_17920 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (α : σ) : Pl ⊕ h_step_hyp_49496 :=
  match e.symm α with
  | .inl (π, _) => .inl π
  | .inr i => .inr i

theorem convex_measure_eq_lem_1612 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (π : Pl) (i : Fin 2) : core_arithmetic_eq_lem_17920 e (e (.inl (π, i))) = .inl π := by
  simp [core_arithmetic_eq_lem_17920]

theorem convex_measure_iff_lem_202 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (j : h_step_hyp_49496) : core_arithmetic_eq_lem_17920 e (e (.inr j)) = .inr j := by
  simp [core_arithmetic_eq_lem_17920]

theorem convex_measure_iff_lem_212 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (α : σ) (π : Pl) :
    core_arithmetic_eq_lem_17920 e α = .inl π ↔ α = e.up π ∨ α = e.lo π := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j
  · rw [convex_measure_eq_lem_1612]
    simp only [Sum.inl.injEq, CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo, e.injective.eq_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  · rw [convex_measure_iff_lem_202]
    simp [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo, e.injective.eq_iff]

theorem convex_measure_iff_lem_122 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (α : σ) (j : h_step_hyp_49496) : core_arithmetic_eq_lem_17920 e α = .inr j ↔ α = e (.inr j) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j'
  · rw [convex_measure_eq_lem_1612]
    simp [e.injective.eq_iff]
  · rw [convex_measure_iff_lem_202]
    simp [e.injective.eq_iff]

theorem convex_measure_ne_lem_64 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (π : Pl) : e.up π ≠ e.lo π := by
  intro h
  have := e.injective h
  simp at this

theorem convex_measure_eq_lem_6248 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (π : Pl) : ¬ e.IsSchemesCurvesEqPred360 (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem convex_measure_eq_lem_4528 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (j : h_step_hyp_49496) : ¬ e.IsSchemesCurvesEqPred360 (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem convex_measure_eq_lem_4474 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} (u : ℤ) (X X' : Box Q) (α : σ)
    (h : ∀ β, core_arithmetic_eq_lem_17920 e β = core_arithmetic_eq_lem_17920 e α → X β = X' β) : e.wittSubspaceDef_454 u X α = e.wittSubspaceDef_454 u X' α := by
  by_cases mvpoly_poly_ideal_exists_lem_42 : e.IsSchemesCurvesEqPred360 α
  · obtain ⟨π, rfl⟩ := mvpoly_poly_ideal_exists_lem_42
    have hlo : core_arithmetic_eq_lem_17920 e (e.lo π) = core_arithmetic_eq_lem_17920 e (e.up π) := by
      rw [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo, convex_measure_eq_lem_1612, convex_measure_eq_lem_1612]
    rw [e.zmod_eq_lem_522, e.zmod_eq_lem_522, h (e.up π) rfl, h (e.lo π) hlo]
  · rw [e.core_arithmetic_eq_lem_1172 u X α mvpoly_poly_ideal_exists_lem_42, e.core_arithmetic_eq_lem_1172 u X' α mvpoly_poly_ideal_exists_lem_42]
    exact h α rfl

end Blocks

section SumStruct62

variable {Pl h_step_hyp_49496 σ : Type}

def IsAbsZmodPropPred (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (Q : σ → ℕ) : Pl ⊕ h_step_hyp_49496 → Type
  | .inl π => Box fun i : Fin 2 => Q (injDef_22 e π i)
  | .inr j => ZMod (Q (e (.inr j)))

instance h_step_hyp_34604 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (Q : σ → ℕ) [∀ α, NeZero (Q α)] :
    ∀ x, Fintype (IsAbsZmodPropPred e Q x)
  | .inl π => (inferInstance : Fintype (Box fun i : Fin 2 => Q (injDef_22 e π i)))
  | .inr j => (inferInstance : Fintype (ZMod (Q (e (.inr j)))))

def IsMvpolyPolyEqPred34 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (Q : σ → ℕ) (X : Box Q) : ∀ x, IsAbsZmodPropPred e Q x
  | .inl π => fun i => X (injDef_22 e π i)
  | .inr j => X (e (.inr j))

def unblock (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (Q : σ → ℕ) (Y : ∀ x, IsAbsZmodPropPred e Q x) :
    ∀ y : (Pl × Fin 2) ⊕ h_step_hyp_49496, ZMod (Q (e y))
  | .inl (π, i) => Y (.inl π) i
  | .inr j => Y (.inr j)

def IsConvexMeasurePropPred22 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (Q : σ → ℕ) : Box Q ≃ ∀ x, IsAbsZmodPropPred e Q x where
  toFun := IsMvpolyPolyEqPred34 e Q
  invFun Y := Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)
  left_inv X := by
    funext α
    obtain ⟨y, rfl⟩ := e.surjective α
    show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q (IsMvpolyPolyEqPred34 e Q X))) (e y) = X (e y)
    rw [Equiv.piCongrLeft_apply_apply]
    rcases y with ⟨π, i⟩ | j <;> rfl
  right_inv Y := by
    funext x
    rcases x with π | j
    · funext i
      show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inl (π, i))) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inr j)) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl

theorem convex_measure_eq_lem_2242 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [Fintype h_step_hyp_49496] [DecidableEq Pl] [DecidableEq h_step_hyp_49496] {X : towerBound → Box Q} (hX : MatrixLinearNs1134 X) : MatrixLinearNs1134 fun o => IsMvpolyPolyEqPred34 e Q (X o) :=
  PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsConvexMeasurePropPred22 e Q)) X hX

def IsAbsZmodZmodEqPred (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ) :
    ∀ x, ConvexMeasureNs1988 w (IsAbsZmodPropPred e Q x)
  | .inl π => IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => J (injDef_22 e π i)) u
  | .inr j => J (e (.inr j))

end SumStruct62

section h_step_hyp_25166

variable {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [DecidableEq Pl] [DecidableEq h_step_hyp_49496] [Fintype σ]
  [DecidableEq σ]

theorem convex_measure_eq_of_zmod_lem_474 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ)
    (X : towerBound → Box Q) (hX : MatrixLinearNs1134 X) :
    (IsZmodZmodEqPred6 e J u).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 (IsAbsZmodZmodEqPred e J u)).Y (fun o => IsMvpolyPolyEqPred34 e Q (X o)) := by
  set p : σ → w.A.M.F := fun α => (J α).Y (fun o => e.wittSubspaceDef_454 u (X o) α) with hp
  have hU : ∀ α, MatrixLinearNs1134 (fun o => e.wittSubspaceDef_454 u (X o) α) := fun α =>
    (convex_measure_iff_lem_316.mp (PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) X hX)).1 α
  have hL : (IsZmodZmodEqPred6 e J u).Y X = artin_galois_lt_of_sum_lem (Finset.univ : Finset σ).toList p := rfl
  have hR : (ConvexMeasureNs1988.coreArithmeticDef_34 (IsAbsZmodZmodEqPred e J u)).Y (fun o => IsMvpolyPolyEqPred34 e Q (X o)) =
      artin_galois_lt_of_sum_lem (Finset.univ : Finset (Pl ⊕ h_step_hyp_49496)).toList
        (fun k => (IsAbsZmodZmodEqPred e J u k).Y (fun o => IsMvpolyPolyEqPred34 e Q (X o) k)) := rfl
  have hind : ∀ k, Indep (fun o (β : {β // core_arithmetic_eq_lem_17920 e β = k}) => X o β) (fun o (β : {β // ¬ core_arithmetic_eq_lem_17920 e β = k}) => X o β) :=
    fun k => MatrixLinearNs1134.mvpoly_poly_val_le_lem (PolynomialRingsNs52.convex_measure_eq_lem_5558
      (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.piEquivPiSubtypeProd (fun β => core_arithmetic_eq_lem_17920 e β = k) fun α => ZMod (Q α))) X hX)
  have hm : ∀ α, (p α).integrable_integral_eq_of_tendsto_lem = 0 := fun α => (J α).mean _ (hU α)
  have core_arithmetic_prop_lem_2620 : ∀ k α, core_arithmetic_eq_lem_17920 e α = k → ConvexMeasureConeNs2 (fun o (β : {β // core_arithmetic_eq_lem_17920 e β = k}) => X o β) (p α) := fun k α hk =>
    ConvexMeasureConeNs2.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      convex_measure_eq_lem_4474 e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, hβ.trans hk⟩
  have hout : ∀ k α, core_arithmetic_eq_lem_17920 e α ≠ k → ConvexMeasureConeNs2 (fun o (β : {β // ¬ core_arithmetic_eq_lem_17920 e β = k}) => X o β) (p α) := fun k α hk =>
    ConvexMeasureConeNs2.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      convex_measure_eq_lem_4474 e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, by rw [hβ]; exact hk⟩
  rw [hL, hR, convex_measure_mem_lem_84 p (core_arithmetic_eq_lem_17920 e) _ _ hind hm core_arithmetic_prop_lem_2620 hout _ (Finset.nodup_toList _) _
    (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  apply convex_measure_eq_zero_lem_440
  intro k _
  have hnd : ((Finset.univ : Finset σ).toList.filter fun i => decide (core_arithmetic_eq_lem_17920 e i = k)).Nodup :=
    (Finset.nodup_toList _).filter _
  rcases k with π | j
  · rw [convex_measure_eq_lem_5470 hnd (convex_measure_ne_lem_64 e π) (fun i => by simp [convex_measure_iff_lem_212]) p]
    show _ = core_arithmetic_prop_lem_1546 Finset.univ (fun i : Fin 2 => (J (injDef_22 e π i)).Y
      (fun o => abelianHeightsDef_530.wittSubspaceDef_454 u (fun i => X o (injDef_22 e π i)) i))
    rw [core_arithmetic_eq_lem_11726]
    congr 1
    · show (J (e.up π)).Y _ = (J (e.up π)).Y _
      congr 1
      funext o
      have h1 := abelianHeightsDef_530.zmod_eq_lem_522 u (fun i => X o (injDef_22 e π i)) ()
      rw [e.zmod_eq_lem_522]
      exact h1.symm
    · show (J (e.lo π)).Y _ = (J (e.lo π)).Y _
      congr 1
      funext o
      have h1 := abelianHeightsDef_530.core_arithmetic_eq_lem_1172 u (fun i => X o (injDef_22 e π i)) 1 (by
        rintro ⟨x, h⟩
        cases x
        have h0 : (abelianHeightsDef_530.up () : Fin 2) = 0 := rfl
        rw [h0] at h
        exact absurd h (by decide))
      rw [e.core_arithmetic_eq_lem_1172 u (X o) _ (convex_measure_eq_lem_6248 e π)]
      exact h1.symm
  · rw [convex_measure_eq_lem_772 hnd (a := e (.inr j)) (fun i => by simp [convex_measure_iff_lem_122]) p]
    show (J (e (.inr j))).Y _ = (J (e (.inr j))).Y _
    congr 1
    funext o
    exact e.core_arithmetic_eq_lem_1172 u (X o) _ (convex_measure_eq_lem_4528 e j)

theorem convex_measure_eq_of_inj_zmod_lem_2 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (X : towerBound → Box Q)
    (hX : MatrixLinearNs1134 X) :
    (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => IsZmodZmodEqPred6 e J (ν v)).Y X =
      (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (IsAbsZmodZmodEqPred e J (ν v))).Y (fun o => IsMvpolyPolyEqPred34 e Q (X o)) := by
  show PolynomialRingsNs52.injDef_54 hν pt t R _ X = PolynomialRingsNs52.injDef_54 hν pt t R _ _
  unfold PolynomialRingsNs52.injDef_54 PolynomialRingsNs52.injDef_34
  simp only [convex_measure_eq_of_zmod_lem_474 e J _ X hX]

end h_step_hyp_25166

section Range

theorem matrix_linear_prop_lem_2504 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} {R R'' : ℝ} (hx : ConvexMeasureExactNs x R) (hR : R ≤ R'') :
    ConvexMeasureExactNs x R'' := by
  refine ⟨eq_top_iff.mpr ?_, fun a ha => hx.2 a (by linarith)⟩
  rw [← hx.1]
  exact x.anti (by linarith)

theorem convex_measure_prop_lem_802 {L : Type} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} {R R' : ℝ} (hx : ConvexMeasureExactNs x R) (hy : ConvexMeasureExactNs y R') :
    ConvexMeasureExactNs (x ⊞₂ y) (R + R') := by
  refine ⟨?_, ?_⟩
  · rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine eq_top_iff.mpr (le_iInf₂ fun c' hc' => ?_)
    refine le_trans ?_ (le_iSup _ (-R))
    rw [hx.1, top_inf_eq]
    have hc : c' - -R ≤ -R' := by
      simp only [Set.mem_Iio] at hc'
      linarith
    have h1 : y.step (-R') ≤ y.step (c' - -R) := y.anti hc
    rw [hy.1] at h1
    exact h1
  · intro a ha
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine eq_bot_iff.mpr ((iInf₂_le ((R + R' + a) / 2) (by simp only [Set.mem_Iio]; linarith)).trans ?_)
    refine iSup_le fun b => ?_
    by_cases hb : R < b
    · rw [hx.2 b hb, bot_inf_eq]
    · rw [not_lt] at hb
      rw [hy.2 _ (by linarith), inf_bot_eq]

end Range

section ConvexMeasureNs544

theorem convex_measure_prop_lem_838 {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) {ρ : ℝ}
    (hρ : sc.G ≤ ρ) : PolynomialRingsNs52.WittSubspaceNs982 J.toArtinGaloisNs814.toConvexMeasureNs1988 ρ (2 * sc.e) := by
  intro Y hY
  obtain ⟨y, hy, hd⟩ := J.toArtinGaloisNs814.approx Y hY
  exact ⟨y, matrix_linear_prop_lem_2504 hy.range hρ, hd.trans (by linarith [sc.polynomial_rings_lt_lem_40])⟩

theorem convex_measure_eq_lem_1610 {sc : CoreArithmeticNs3364} {Q : Fin 2 → ℕ} [∀ i, NeZero (Q i)] {a : Fin 2 → ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) (a i)) (u : ℤ) {ρ : ℝ} (hρ : 2 * sc.G ≤ ρ) :
    PolynomialRingsNs52.WittSubspaceNs982 (IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988) u) ρ (2 * sc.e) := by
  intro Y hY
  have hU : ∀ i, MatrixLinearNs1134 (fun o => abelianHeightsDef_530.wittSubspaceDef_454 u (Y o) i) := fun i =>
    (convex_measure_iff_lem_316.mp (PolynomialRingsNs52.convex_measure_eq_lem_5558 (abelianHeightsDef_530.core_arithmetic_prop_lem_1088 u) Y hY)).1 i
  choose y hy hd using fun i => (J i).toArtinGaloisNs814.approx _ (hU i)
  refine ⟨core_arithmetic_prop_lem_1546 Finset.univ y, ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_11726]
    exact matrix_linear_prop_lem_2504 (convex_measure_prop_lem_802 (hy 0).range (hy 1).range) (by linarith)
  · show dist (core_arithmetic_prop_lem_1546 Finset.univ y)
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => (J i).toArtinGaloisNs814.Y fun o => abelianHeightsDef_530.wittSubspaceDef_454 u (Y o) i) ≤ _
    refine (sum_le_lem_206 _ _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hd 0, hd 1]

end ConvexMeasureNs544

theorem convex_measure_le_lem_1686 (T : ℝ) (hT : 100 ≤ T) {c₁ c : ℕ} (hc : c₁ + 4 ≤ c) : 12 * T * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : T ^ (c₁ + 4) ≤ T ^ c := pow_le_pow_right₀ (by linarith) hc
  have val_fld_6406 : 100 * T ≤ T ^ 2 := by nlinarith
  have val_fld_1524 : T ^ 2 ≤ T ^ 4 := by
    rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
    nlinarith
  have h12 : 12 * T ≤ T ^ 4 := by linarith
  have mvpoly_poly_tot_deg_le_lem_206 : T ^ c₁ * (12 * T) ≤ T ^ c := by
    calc T ^ c₁ * (12 * T) ≤ T ^ c₁ * T ^ 4 := by gcongr
      _ = T ^ (c₁ + 4) := by ring
      _ ≤ T ^ c := deriv_coeff_nat_deg_le_lem_6
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1182
