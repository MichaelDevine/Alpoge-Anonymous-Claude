module
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

section CoreArithmeticNs2976

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def CoreArithmeticNs230 (q : σ → ℕ) : Pl ⊕ h_step_hyp_49496 → Type
  | Sum.inl π => Box fun i : Fin 2 => q (injDef_22 e π i)
  | Sum.inr i => ZMod (q (e (Sum.inr i)))

instance CoreArithmeticNs230.val_fld_4 (q : σ → ℕ) [∀ α, NeZero (q α)] : ∀ x, Fintype (CoreArithmeticNs230 e q x)
  | Sum.inl _ => inferInstanceAs (Fintype (Box _))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod _))

def split (q : σ → ℕ) (X : Box q) : ∀ x, CoreArithmeticNs230 e q x
  | Sum.inl π => fun i => X (injDef_22 e π i)
  | Sum.inr i => X (e (Sum.inr i))

private theorem inj_eq_lem_466 (q : σ → ℕ) : Function.Injective (split e q) := by
  intro X X' h
  funext α
  obtain ⟨y, rfl⟩ := e.surjective α
  rcases y with ⟨π, i⟩ | i
  · have h1 : (fun i => X (injDef_22 e π i)) = fun i => X' (injDef_22 e π i) := congrFun h (Sum.inl π)
    exact congrFun h1 i
  · exact congrFun h (Sum.inr i)

private theorem card_prod_eq_lem_14 (q : σ → ℕ) [∀ α, NeZero (q α)] (x : Pl ⊕ h_step_hyp_49496) :
    Fintype.card (CoreArithmeticNs230 e q x) =
      Sum.elim (fun π => ∏ i : Fin 2, q (injDef_22 e π i)) (fun i => q (e (Sum.inr i))) x := by
  rcases x with π | i
  · show Fintype.card (Box fun i : Fin 2 => q (injDef_22 e π i)) = _
    simp [Fintype.card_pi, ZMod.card]
  · show Fintype.card (ZMod (q (e (Sum.inr i)))) = _
    simp [ZMod.card]

theorem bij_eq_lem_4 [Fintype σ] [Fintype Pl] [Fintype h_step_hyp_49496] [DecidableEq (Pl ⊕ h_step_hyp_49496)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] : Function.Bijective (split e q) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨inj_eq_lem_466 e q, ?_⟩
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [card_prod_eq_lem_14, ZMod.card]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem convex_measure_eq_lem_2132 [Fintype σ] [DecidableEq σ] [Fintype Pl] [Fintype h_step_hyp_49496] [DecidableEq (Pl ⊕ h_step_hyp_49496)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] {X : towerBound → Box q} (hX : MatrixLinearNs1134 X) : MatrixLinearNs1134 fun o => split e q (X o) :=
  PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.ofBijective _ (bij_eq_lem_4 e q))

end CoreArithmeticNs2976

section SumStruct62

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

private theorem convex_measure_eq_lem_6670 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {A B : w.A.M.F} (hA : tensorLiouvilleDef_126 A A = tensorLiouvilleDef_126 A B) (hB : tensorLiouvilleDef_126 B A = tensorLiouvilleDef_126 B B) :
    A = B := by
  have h1 : tensorLiouvilleDef_126 A B = tensorLiouvilleDef_126 B A := by unfold tensorLiouvilleDef_126; rw [dist_comm]; ring
  have h_step_hyp_46682 : tensorLiouvilleDef_126 A A = norm_integral_eq_of_measurable_lem A ^ 2 := by unfold tensorLiouvilleDef_126; simp
  have h_nat_deg_eq_hyp_30 : tensorLiouvilleDef_126 B B = norm_integral_eq_of_measurable_lem B ^ 2 := by unfold tensorLiouvilleDef_126; simp
  have hAB : tensorLiouvilleDef_126 A B = (norm_integral_eq_of_measurable_lem A ^ 2 + norm_integral_eq_of_measurable_lem B ^ 2 - dist A B ^ 2) / 2 := rfl
  have hd : dist A B ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)

private theorem core_arithmetic_mem_lem_430 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {K : Set w.A.M.F} (hK : CoreArithmeticNs488 K) {ι : Type} (s : Finset ι)
    (u : ι → w.A.M.F) (hu : ∀ i ∈ s, u i ∈ K) : core_arithmetic_prop_lem_1546 s u ∈ K := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List ι, (∀ i ∈ l, u i ∈ K) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact hK.zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact hK.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.mp hi)

private theorem zmod_eq_lem_156 {Q : σ → ℕ} (u : ℤ) (Y : Box Q) (π : Pl) (i : Fin 2) :
    (abelianHeightsDef_530.wittSubspaceDef_454 u (fun i => Y (injDef_22 e π i)) i : ZMod (Q (injDef_22 e π i))) =
      e.wittSubspaceDef_454 u Y (injDef_22 e π i) := by
  show abelianHeightsDef_530.absZmodDef u (fun i => Y (injDef_22 e π i)) i = e.absZmodDef u Y (e (Sum.inl (π, i)))
  unfold CombinatoricsGraphPairNs.absZmodDef
  rw [e.symm_apply_apply]
  fin_cases i
  · rfl
  · rfl

private theorem convex_measure_eq_lem_2548 (i : h_step_hyp_49496) : ¬ e.IsSchemesCurvesEqPred360 (e (Sum.inr i)) := by
  rintro ⟨π, h⟩
  have := e.injective h
  simp at this

end SumStruct62

section h_step_hyp_58164


variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_step_hyp_49496)] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]

def core_arithmetic_eq_lem_304 (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ) : ∀ x, ConvexMeasureNs1988 w (CoreArithmeticNs230 e Q x)
  | Sum.inl π => IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => J (injDef_22 e π i)) u
  | Sum.inr i => J (e (Sum.inr i))

theorem convex_measure_eq_of_zmod_lem_570 (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ) (X : towerBound → Box Q) (hX : MatrixLinearNs1134 X) :
    (IsZmodZmodEqPred6 e J u).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J u)).Y fun o => split e Q (X o) := by
  set S : towerBound → Box Q := fun o => e.wittSubspaceDef_454 u (X o) with h_step_hyp_43226
  have hS : MatrixLinearNs1134 S := PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) X hX
  have hSc := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := fun α o => S o α)).mp hS
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => S o α with h_step_hyp_6264
  have hN : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (fun o => S o α) (x α) := fun α =>
    ⟨convex_measure_eq_lem_3976 ((J α).mean _ (hSc.1 α)), (J α).fix _ (hSc.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_mem_lem_294 hSc.2 hN
  set g : Pl ⊕ h_step_hyp_49496 → w.A.M.F :=
    Sum.elim (fun π => core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin 2 => x (injDef_22 e π i)) (fun i => x (e (Sum.inr i)))
    with h_step_hyp_50890
  have hL : (IsZmodZmodEqPred6 e J u).Y X = core_arithmetic_prop_lem_1546 Finset.univ x := rfl
  have hR : (ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J u)).Y (fun o => split e Q (X o)) = core_arithmetic_prop_lem_1546 Finset.univ g := by
    show core_arithmetic_prop_lem_1546 _ _ = core_arithmetic_prop_lem_1546 _ _
    apply PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5068
    intro y _
    rcases y with π | i
    · show core_arithmetic_prop_lem_1546 Finset.univ (fun i : Fin 2 =>
          (J (injDef_22 e π i)).Y fun o => abelianHeightsDef_530.wittSubspaceDef_454 u (fun i => X o (injDef_22 e π i)) i) = _
      apply PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5068
      intro i _
      show (J (injDef_22 e π i)).Y _ = (J (injDef_22 e π i)).Y _
      congr 1
      funext o
      exact zmod_eq_lem_156 e u (X o) π i
    · show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y _
      congr 1
      funext o
      exact (e.core_arithmetic_eq_lem_1172 u (X o) _ (convex_measure_eq_lem_2548 e i)).symm
  rw [hL, hR]
  have h_step_hyp_21130 : ∀ y, g y ∈ K := by
    intro y
    rcases y with π | i
    · exact core_arithmetic_mem_lem_430 hK _ _ fun i _ => hxK _
    · exact hxK _
  have hAK : core_arithmetic_prop_lem_1546 Finset.univ x ∈ K := core_arithmetic_mem_lem_430 hK _ _ fun i _ => hxK i
  have hBK : core_arithmetic_prop_lem_1546 Finset.univ g ∈ K := core_arithmetic_mem_lem_430 hK _ _ fun y _ => h_step_hyp_21130 y
  have key : ∀ z ∈ K, tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 Finset.univ x) = tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 Finset.univ g) := by
    intro z hz
    rw [PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz (fun i _ => hxK i),
      PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz (fun y _ => h_step_hyp_21130 y)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    show _ = tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin 2 => x (injDef_22 e π i))
    rw [PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz (fun i _ => hxK _)]
    rfl
  exact convex_measure_eq_lem_6670 (key _ hAK) (key _ hBK)

theorem convex_measure_eq_of_inj_zmod_lem_6 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (X : towerBound → Box Q) (hX : MatrixLinearNs1134 X) :
    (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => IsZmodZmodEqPred6 e J (ν v)).Y X =
      (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (core_arithmetic_eq_lem_304 e J (ν v))).Y fun o => split e Q (X o) := by
  show PolynomialRingsNs52.injDef_54 hν pt t R _ X = PolynomialRingsNs52.injDef_54 hν pt t R _ _
  unfold PolynomialRingsNs52.injDef_54 PolynomialRingsNs52.injDef_34
  simp only [convex_measure_eq_of_zmod_lem_570 e J _ X hX]

theorem convex_measure_eq_lem_316 {sc : CoreArithmeticNs3364} {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ)
    (x : Pl ⊕ h_step_hyp_49496) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : 2 * ((t : ℝ) * sc.G + 2) ≤ R) :
    PolynomialRingsNs52.WittSubspaceNs982 (core_arithmetic_eq_lem_304 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u x) (R / t) (2 * sc.e) := by
  have he : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  rcases x with π | i
  · have h := ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs128.card_eq_lem_632 (fun i : Fin 2 => J (injDef_22 e π i))
      (abelianHeightsDef_530.wittSubspaceDef_454 u) (abelianHeightsDef_530.core_arithmetic_prop_lem_1088 u) ht (R := R) (by simpa using hR)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  · have hG : 0 ≤ (t : ℝ) * sc.G := mul_nonneg t.2 (by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844])
    let g : ZMod (Q (e (Sum.inr i))) → Box fun _ : Unit => Q (e (Sum.inr i)) := fun z _ => z
    have hg : CoreArithmeticNs118 g := PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.funUnique Unit _).symm
    have h := ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs128.card_eq_lem_632 (fun _ : Unit => J (e (Sum.inr i))) g hg ht (R := R)
      (by simp; linarith)
    intro X hX
    obtain ⟨v, core_arithmetic_eq_lem_15176, hd⟩ := h X hX
    refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    have hY : (PolynomialRingsNs52.tensorLiouvilleDef_10 g hg (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit => (J (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
        (J (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y X := by
      show core_arithmetic_prop_lem_1546 Finset.univ _ = _
      rw [Finset.univ_unique, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_mem_lem_64]
    rw [hY] at hd
    show dist v ((J (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y X) ≤ 2 * sc.e
    simp at hd
    linarith

end h_step_hyp_58164

end ArtinDedekindLSeries.ConvexMeasureNs1060
