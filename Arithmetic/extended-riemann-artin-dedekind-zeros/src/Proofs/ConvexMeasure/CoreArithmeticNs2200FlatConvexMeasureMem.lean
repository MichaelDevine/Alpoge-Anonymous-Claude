module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart7
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

section Flat

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : Set X}

theorem convex_measure_mem_lem_210 (hK : CoreArithmeticNs488 K) {l : List X} (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons a l ih =>
    exact hK.box _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem convex_measure_eq_lem_1094 (hK : CoreArithmeticNs488 K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    simp only [List.foldr_cons]
    have hf : l.foldr (· ⊞₂ ·) 0 ∈ K := convex_measure_mem_lem_210 hK fun x hx => hl x (by simp [hx])
    rw [← hK.convex_measure_eq_lem_18 (hl b (by simp)) (hl a (by simp)) hf, ← hK.convex_measure_eq_lem_18 (hl a (by simp)) (hl b (by simp)) hf,
      convex_measure_eq_lem_5090 a b]
  | trans e₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

theorem convex_measure_eq_lem_910 (hK : CoreArithmeticNs488 K) {l l' : List X} (hl : ∀ x ∈ l, x ∈ K)
    (hl' : ∀ x ∈ l', x ∈ K) :
    (l ++ l').foldr (· ⊞₂ ·) 0 = l.foldr (· ⊞₂ ·) 0 ⊞₂ l'.foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx]), hK.convex_measure_eq_lem_18 (hl a (by simp))
      (convex_measure_mem_lem_210 hK fun x hx => hl x (by simp [hx])) (convex_measure_mem_lem_210 hK hl')]

theorem convex_measure_eq_lem_1984 {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] (hK : CoreArithmeticNs488 K)
    (d : σ' ⊕ σ'' ≃ σ) {u : σ → X} (hu : ∀ α, u α ∈ K) :
    core_arithmetic_prop_lem_1546 Finset.univ u =
      core_arithmetic_prop_lem_1546 Finset.univ (fun a => u (d (Sum.inl a))) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun b => u (d (Sum.inr b))) := by
  unfold core_arithmetic_prop_lem_1546
  have e₁ : (Finset.univ : Finset σ').toList.map (fun a => u (d (Sum.inl a))) =
      ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).map u := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (Finset.univ : Finset σ'').toList.map (fun b => u (d (Sum.inr b))) =
      ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).map u := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂, ← convex_measure_eq_lem_910 hK (by simp [hu]) (by simp [hu]), ← List.map_append]
  refine convex_measure_eq_lem_1094 hK (List.Perm.map u ?_) (by simp [hu])
  have hn₁ : ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inl_injective)
  have hn₂ : ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inr_injective)
  have hn : (((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))) ++
      (Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup := by
    refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn]
  intro α
  simp only [Finset.mem_toList, Finset.mem_univ, true_iff, List.mem_append, List.mem_map]
  rcases hα : d.symm α with a | b
  · exact Or.inl ⟨a, by simp, by rw [← hα]; simp⟩
  · exact Or.inr ⟨b, by simp, by rw [← hα]; simp⟩

end Flat

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_1022 {Γ : Type} {Z : towerBound → Γ} {u : w.A.M.F} (hu : MatrixLinearNs370.ConvexMeasureConeNs2 Z u) : absDef_484 Z u = u := by
  unfold absDef_484
  exact CoreArithmeticNs176.convex_measure_mem_lem_500 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2) hu

section Drop

variable {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ'']
  [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem convex_measure_eq_lem_3792 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (a : σ') : convexMeasureDef_778 d V (d (Sum.inl a)) = V.1 a := by
  simp [convexMeasureDef_778]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem convex_measure_eq_lem_1012 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (b : σ'') : convexMeasureDef_778 d V (d (Sum.inr b)) = V.2 b := by
  simp [convexMeasureDef_778]

theorem convex_measure_eq_of_zmod_lem_182 (F : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))) (X : towerBound → Box fun a : σ' => q (d (Sum.inl a)))
    (hX : MatrixLinearNs1134 X) : (IsZmodZmodPropPred18 d (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU, hUX⟩ := sum_eq_zero_of_submodule_card_lem (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hUX.symm⟩
  have hV : MatrixLinearNs1134 fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) := convex_measure_eq_lem_5558 (convex_measure_prop_lem_436 d) _ h_le_hyp_10292
  have IsConvexMeasureExistsPred82 := convex_measure_iff_lem_316 (E := fun α o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) α) |>.1 hV
  have h_step_hyp_16150 : ∀ α, ConvexMeasureConeNs14 ((F α).Y fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) α) ∧
      MatrixLinearNs370.ConvexMeasureConeNs2 (fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) α) ((F α).Y fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) α) :=
    fun α => ⟨convex_measure_eq_lem_3976 ((F α).mean _ (IsConvexMeasureExistsPred82.1 α)), (F α).fix _ (IsConvexMeasureExistsPred82.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82.2 h_step_hyp_16150
  have h_witt_le_hyp : (fun a => (F (d (Sum.inl a))).Y fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) (d (Sum.inl a))) =
      fun a => (F (d (Sum.inl a))).Y fun o => X o a := by
    funext a
    congr 1
    funext o
    exact convex_measure_eq_lem_3792 d _ a
  have h_step_hyp_35236 : (fun b => (F (d (Sum.inr b))).Y fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) (d (Sum.inr b))) =
      fun b => (F (d (Sum.inr b))).Y fun o => U o b := by
    funext b
    congr 1
    funext o
    exact convex_measure_eq_lem_1012 d _ b
  have hfix : MatrixLinearNs370.ConvexMeasureConeNs2 X ((ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d (Sum.inl a))).Y X) :=
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d (Sum.inl a))).fix X hX
  have h_step_hyp_11654 : MatrixLinearNs370.ConvexMeasureConeNs2 U ((ConvexMeasureNs1988.coreArithmeticDef_34 fun b => F (d (Sum.inr b))).Y U) :=
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun b => F (d (Sum.inr b))).fix U hU
  have h_step_hyp_43338 : ConvexMeasureConeNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun b => F (d (Sum.inr b))).Y U) :=
    convex_measure_eq_lem_3976 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun b => F (d (Sum.inr b))).mean U hU)
  rw [IsZmodZmodPropPred18, matrix_linear_eq_lem_12342 _ X U h_le_hyp_10292]
  change absDef_484 X (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) α) = _
  rw [convex_measure_eq_lem_1984 hK d hxK, h_witt_le_hyp, h_step_hyp_35236, convex_measure_eq_lem_5090]
  change absDef_484 X ((ConvexMeasureNs1988.coreArithmeticDef_34 fun b => F (d (Sum.inr b))).Y U ⊞₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d (Sum.inl a))).Y X) = _
  rw [convex_measure_eq_lem_982 hUX (fun _ _ e => e) h_step_hyp_43338 h_step_hyp_11654 hfix, convex_measure_eq_lem_1022 hfix]

theorem convex_measure_eq_lem_5442 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f g : Γ' → Γ} (hfg : f = g)
    (hf : MatrixLinearNs370.CoreArithmeticNs118 f) (hg : MatrixLinearNs370.CoreArithmeticNs118 g) (y : ConvexMeasureNs1988 w Γ) : tensorLiouvilleDef_10 f hf y = tensorLiouvilleDef_10 g hg y := by
  subst hfg
  rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem convex_measure_eq_lem_1668 : (convexMeasureDef_778 d (q := q)) = fun V => (ConvexMeasureNs1482.IsZmodPropPred4 d.symm q).symm V := by
  funext V α
  obtain ⟨s, rfl⟩ := d.surjective α
  rcases s with a | b
  · rw [convex_measure_eq_lem_3792]
    show V.1 a = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inl a))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [convex_measure_eq_lem_1012]
    show V.2 b = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inr b))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

theorem zmod_le_lem_120 (y : ConvexMeasureNs1988 w (Box q)) : IsZmodZmodPropPred18 d y = ConvexMeasureNs1482.IsZmodZmodPropPred42 d.symm y := by
  unfold IsZmodZmodPropPred18 ConvexMeasureNs1482.IsZmodZmodPropPred42
  congr 1
  exact convex_measure_eq_lem_5442 (convex_measure_eq_lem_1668 d) _ _ _

end Drop

theorem convex_measure_prop_of_zmod_lem_184 {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {lo U U' δ δ' : ℝ} (hy : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U δ)
    (hU : U' ≤ U) (hδ : δ ≤ δ') : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U' δ' := by
  intro Q _ hQ hQl J
  obtain ⟨hb, hd⟩ := hy Q hQ (fun α => ⟨(hQl α).1, (hQl α).2.trans hU⟩) J
  exact ⟨hb, fun A X h_log_hyp_334 => (hd A X h_log_hyp_334).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

theorem log_le_lem_246 {q : ℕ} (hq : 1 ≤ q) {T lo U : ℝ} (hT : 100 ≤ T)
    (h_mem_hyp_3974 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h_step_hyp_19836 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ val_fld_5822
  have ha : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set M := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM1 : 1 ≤ M := ha.trans (le_max_left _ _)
  have h_step_hyp_5328 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_le_hyp_2852 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    linarith
  have h_lt_hyp_742 : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast h_lt_hyp_742, (le_max_left _ _).trans h_step_hyp_5328, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos lo) ((le_max_right _ _).trans h_step_hyp_5328)
  · have h_log_height_hyp_12 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have h_log_le_hyp_614 : 0 ≤ Real.log T := Real.log_nonneg val_fld_5822
    have h_le_hyp_3986 : Real.log M ≤ max (Real.log q + 10 * Real.log T) lo := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp lo) with hle | hle
      · rw [hM, max_eq_right hle, Real.log_exp]
        exact le_max_right _ _
      · rw [hM, max_eq_left hle, Real.log_mul (by linarith : (0 : ℝ) < q).ne'
          (pow_pos (by linarith : (0 : ℝ) < T) 10).ne', Real.log_pow]
        push_cast
        exact le_max_left _ _
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log h_lt_hyp_742 h_le_hyp_2852
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ U := by
        rcases le_total (Real.log q + 10 * Real.log T) lo with hle | hle
        · rw [max_eq_right hle] at h_le_hyp_3986
          linarith
        · rw [max_eq_left hle] at h_le_hyp_3986
          linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200
