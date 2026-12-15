module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesExpIntegralLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBoxCoreArithmeticIff
public import Proofs.CoreArithmetic.CoreArithmeticNs162CoreArithmetic154
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasure508
public import Proofs.ConvexMeasure.CoreArithmeticNs3244ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs3244CoreArithmeticEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1060LogExpLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs162 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def combinatoricsGraphDef_344 (σ : Type) (q q₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => q₂) (fun _ => q)

instance h_step_hyp_46406 {σ : Type} {q q₂ : ℕ} [NeZero q] [NeZero q₂] (α : σ ⊕ σ) : NeZero (combinatoricsGraphDef_344 σ q q₂ α) := by
  cases α <;> simp only [combinatoricsGraphDef_344, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def IsZmodEqPred28 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (combinatoricsGraphDef_344 σ q q₂ k.1)) ≃
      (Fin N → (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) where
  toFun X i := (fun α => X (Sum.inr α, i), fun α => X (Sum.inl α, i))
  invFun Y k := match k with
    | (Sum.inl α, i) => (Y i).2 α
    | (Sum.inr α, i) => (Y i).1 α
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv _ := rfl

def combinatoricsGraphDef_390 (σ : Type) (eq eq₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => eq₂) (fun _ => eq)

theorem combinatorics_graph_lt_lem_266 {σ : Type} (eq eq₂ : ℕ) (α : σ ⊕ σ) : combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) α = 2 ^ combinatoricsGraphDef_390 σ eq eq₂ α := by
  cases α <;> rfl

def coreArithmeticDef_1222 {σ : Type} (a : σ → AbelianHeightsNs136) : σ ⊕ σ → AbelianHeightsNs136 :=
  Sum.elim (fun α => coreArithmeticDef_1882 (a α) (1 / 2)) fun α => coreArithmeticDef_464 (a α) (1 / 2)

def combinatoricsGraphDef_110 {σ : Type} (h η : ℝ) (a : σ → AbelianHeightsNs136) : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun α => (coreArithmeticDef_1222 a α).convex_measure_eq_lem_2594 h η

theorem combinatorics_graph_eq_lem_3954 {σ : Type} (h η : ℝ) (a : σ → AbelianHeightsNs136) :
    combinatoricsGraphDef_110 h η a = Sum.elim (fun α => (coreArithmeticDef_1882 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η) fun α => (coreArithmeticDef_464 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η := by
  funext α
  cases α <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ : ℕ} [NeZero q] [NeZero q₂]

def convexMeasureDef_450 (N : ℕ) (y : ConvexMeasureNs1988 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))) :
    ConvexMeasureNs1988 w (∀ k : (σ ⊕ σ) × Fin N, ZMod (combinatoricsGraphDef_344 σ q q₂ k.1)) :=
  tensorLiouvilleDef_10 (IsZmodEqPred28 σ q q₂ N) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y)

def absZmodDef_12 (F₁ : σ → ConvexMeasureNs1988 w (ZMod q)) (F₂ : σ → ConvexMeasureNs1988 w (ZMod q₂)) (N : ℕ) :
    ∀ k : (σ ⊕ σ) × Fin N, ConvexMeasureNs1988 w (ZMod (combinatoricsGraphDef_344 σ q q₂ k.1))
  | (Sum.inl α, _) => F₂ α
  | (Sum.inr α, _) => F₁ α

def core_arithmetic_le_lem_1264 (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) → σ × Fin N → ℤ :=
  fun d k => ((d k).val : ℤ)

theorem sqrt_card_sum_eq_lem_2 (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

def IsConvexMeasureEqPred198 {N : ℕ} (Γ Δ : Fin N → Type) : ((∀ i, Γ i) × ∀ i, Δ i) ≃ ∀ i, Γ i × Δ i where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sqrt_prop_lem_10 {N : ℕ} {Γ : Fin N → Type} [∀ i, Fintype (Γ i)] {F F' : ∀ i, ConvexMeasureNs1988 w (Γ i)} {e : ℝ}
    (h : ∀ i, MatrixLinearExpansionNs (F i) (F' i) e) : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 F') (Real.sqrt N * e) := by
  intro X hX
  have h2 := MatrixLinearExpansionNs.coreArithmeticDef_34 h X hX
  by_cases he : 0 ≤ e
  · exact h2.trans_eq (sqrt_card_sum_eq_lem_2 N he)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hi := ((convex_measure_iff_lem_316 (E := fun i o => X o i)).mp hX).1 ⟨0, hN⟩
      have h3 := h ⟨0, hN⟩ _ hi
      exact he (le_trans dist_nonneg h3)

theorem sqrt_eq_lem_20 {N : ℕ} {Γ Δ : Fin N → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]
    {act : ∀ i, Γ i → Δ i → Γ i} {F : ∀ i, ConvexMeasureNs1988 w (Γ i)} {G : ∀ i, ConvexMeasureNs1988 w (Δ i)} {d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Le (act i) (F i) (G i) (d * Real.sqrt c)) :
    Le (fun a x i => act i (a i) (x i)) (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 G) (d * Real.sqrt (c * N)) := by
  have hp := sqrt_sum_eq_lem (act := act) h
  refine ⟨hp.1, fun A X h_log_hyp_334 => ?_⟩
  have h2 := hp.2 A X h_log_hyp_334
  by_cases h0 : 0 ≤ d * Real.sqrt c
  · refine h2.trans_eq ?_
    rw [sqrt_card_sum_eq_lem_2 N h0, Real.sqrt_mul hc]
    ring
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o i => (A o i, X o i) :=
        PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsConvexMeasureEqPred198 Γ Δ)) _ h_log_hyp_334
      have hi := ((convex_measure_iff_lem_316 (E := fun i o => (A o i, X o i))).mp IsConvexMeasureExistsPred82).1 ⟨0, hN⟩
      have h3 := (h ⟨0, hN⟩).2 (fun o => A o ⟨0, hN⟩) (fun o => X o ⟨0, hN⟩) hi
      exact h0 (le_trans dist_nonneg h3)

theorem combinatorics_graph_eq_of_bij_lem {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : CoreArithmeticNs118 fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem combinatorics_graph_prop_lem_1054 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ val_fld_48 : ConvexMeasureNs1988 w Γ}
    {y y' : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, MatrixLinearNs1134 X → val_fld_48.Y X = ξ.Y X)
    (hy : ∀ X, MatrixLinearNs1134 X → y'.Y X = y.Y X) : Le act val_fld_48 y' δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have hA : MatrixLinearNs1134 A := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ h_log_hyp_334
  have hX : MatrixLinearNs1134 X := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ h_log_hyp_334
  have hB : MatrixLinearNs1134 fun o => act (A o) (X o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 (combinatorics_graph_eq_of_bij_lem h.1) _ h_log_hyp_334
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_log_hyp_334

theorem combinatorics_graph_prop_lem_1158 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hact : ∀ a d, act a d = act' a d) : Le act' ξ y δ := by
  have h_zmod_eq_hyp_14 : act = act' := funext fun a => funext fun d => hact a d
  subst h_zmod_eq_hyp_14
  exact h

def wittSubspaceDef_1050 (σ : Type) (N : ℕ) : Fin N × (σ ⊕ σ) ≃ (σ ⊕ σ) × Fin N where
  toFun p := (p.2.swap, p.1)
  invFun k := (k.2, k.1.swap)
  left_inv p := by
    rcases p with ⟨i, s⟩
    simp
  right_inv k := by
    rcases k with ⟨s, i⟩
    simp

def combinatoricsGraphDef_542 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (wittSubspaceDef_1050 σ N p) where
  toFun X p := X (wittSubspaceDef_1050 σ N p)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y (i, Sum.inr α)
    | (Sum.inr α, i) => Y (i, Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext p
    rcases p with ⟨i, α | α⟩ <;> rfl

def IsCombinatoricsGraphPropPred2 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ (i : Fin N) (s : σ ⊕ σ), Γ (s.swap, i) where
  toFun X i s := X (s.swap, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

theorem combinatorics_graph_eq_lem_3190 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, ConvexMeasureNs1988 w (Γ k))
    (X : towerBound → ∀ k, Γ k) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 G).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun s : σ ⊕ σ => G (s.swap, i)).Y
      fun o i s => X o (s.swap, i) := by
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o p => X o (wittSubspaceDef_1050 σ N p) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (combinatoricsGraphDef_542 (Γ := Γ))) X hX
  rw [ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.core_arithmetic_eq_lem_1460 (wittSubspaceDef_1050 σ N) G X hX]
  exact ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.convex_measure_eq_lem_5058 (fun p => G (wittSubspaceDef_1050 σ N p)) _ IsConvexMeasureExistsPred82

def IsCombinatoricsGraphPropPred12 {N : ℕ} {Γ : σ × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (Equiv.prodComm (Fin N) σ p) where
  toFun X p := X (Equiv.prodComm (Fin N) σ p)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem combinatorics_graph_eq_lem_3150 {N : ℕ} {Γ : σ × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, ConvexMeasureNs1988 w (Γ k))
    (X : towerBound → ∀ k, Γ k) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 G).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α : σ => G (α, i)).Y fun o i α => X o (α, i) := by
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o p => X o (Equiv.prodComm (Fin N) σ p) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsCombinatoricsGraphPropPred12 (Γ := Γ))) X hX
  rw [ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.core_arithmetic_eq_lem_1460 (Equiv.prodComm (Fin N) σ) G X hX]
  exact ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.convex_measure_eq_lem_5058 (fun p => G (Equiv.prodComm (Fin N) σ p)) _ IsConvexMeasureExistsPred82

def IsZmodEqPred42 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (combinatoricsGraphDef_344 σ q q₂ k.1)) ≃
      (Fin N → ∀ s : σ ⊕ σ, ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s)) where
  toFun X i s := match s with
    | Sum.inl α => X (Sum.inr α, i)
    | Sum.inr α => X (Sum.inl α, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

def combinatoricsGraphDef_150 (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) ≃ (Fin N → Box fun _ : σ => q₃) where
  toFun d i α := d (α, i)
  invFun e k := e k.2 k.1
  left_inv _ := rfl
  right_inv _ := rfl

def IsAbsLePred140 {sc : CoreArithmeticNs3364} {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {N : ℕ} {Q : (σ ⊕ σ) × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (J : ∀ k : (σ ⊕ σ) × Fin N, w.ConvexMeasureNs1206 sc (Q k) (Sum.elim p₂ p₁ k.1)) (i : Fin N) :
    ∀ s : σ ⊕ σ, w.ConvexMeasureNs1206 sc (Q (s.swap, i)) (Sum.elim p₁ p₂ s)
  | Sum.inl α => J (Sum.inr α, i)
  | Sum.inr α => J (Sum.inl α, i)

theorem log_sqrt_prop_lem {S S₁ h_step_hyp_30626 : ℝ} (hr : ConvexMeasureStruct30 S S₁ h_step_hyp_30626) {y : ConvexMeasureNs1988 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {R D o ν : ℝ} {N : ℕ} (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o)
    (hν : coreArithmeticDef_414 y ≤ ν) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    WittSubspaceNs42 (convexMeasureDef_450 N y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁) (N * D + S₁ ^ 5 * Real.log S)
      (Real.sqrt N * o + 1 / S₁) :=
  convex_measure_prop_lem_496 _ (log_sqrt_eq_lem_2 hr hR hN₁ hD h hν hN h1)

theorem combinatorics_graph_prop_lem_588 {y : ConvexMeasureNs1988 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} {S Λ e : ℝ} (N : ℕ)
    (h : TensorLiouvilleNs16 y S Λ e) : TensorLiouvilleNs16 (convexMeasureDef_450 N y) S (N * Λ) (N * e) := by
  exact convex_measure_prop_lem_1650 _ (ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584.convex_measure_prop_lem_508 fun _ => h)

theorem combinatorics_graph_prop_of_sqrt_card_lem_2 {y : ConvexMeasureNs1988 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} (F₁ : σ → ConvexMeasureNs1988 w (ZMod q))
    (F₂ : σ → ConvexMeasureNs1988 w (ZMod q₂)) {e : ℝ} (N : ℕ) (h : MatrixLinearExpansionNs y (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 F₁) (ConvexMeasureNs1988.coreArithmeticDef_34 F₂)) e) :
    MatrixLinearExpansionNs (convexMeasureDef_450 N y) (ConvexMeasureNs1988.coreArithmeticDef_34 (absZmodDef_12 F₁ F₂ N)) (Real.sqrt N * e) := by
  intro X hX
  have h2 := MatrixLinearExpansionNs.tensorLiouvilleDef_10 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodEqPred28 σ q q₂ N)) (sqrt_prop_lem_10 fun _ : Fin N => h) X hX
  have key : (tensorLiouvilleDef_10 (IsZmodEqPred28 σ q q₂ N) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 F₁) (ConvexMeasureNs1988.coreArithmeticDef_34 F₂))).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 (absZmodDef_12 F₁ F₂ N)).Y X := by
    rw [combinatorics_graph_eq_lem_3190 (absZmodDef_12 F₁ F₂ N) X hX]
    show core_arithmetic_prop_lem_1546 Finset.univ (fun i => (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 F₁) (ConvexMeasureNs1988.coreArithmeticDef_34 F₂)).Y fun o => IsZmodEqPred28 σ q q₂ N (X o) i) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun i => (ConvexMeasureNs1988.coreArithmeticDef_34 fun s : σ ⊕ σ => absZmodDef_12 F₁ F₂ N (s.swap, i)).Y
        fun o s => X o (s.swap, i))
    congr 1
    funext i
    have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => IsZmodEqPred42 σ q q₂ N (X o) i :=
      ((convex_measure_iff_lem_316 (E := fun i o => IsZmodEqPred42 σ q q₂ N (X o) i)).mp
        (PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodEqPred42 σ q q₂ N)) X hX)).1 i
    have e0 := ArtinDedekindLSeries.ConvexMeasureNs1060.zmod_eq_lem_548 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) F₁ F₂ _ IsConvexMeasureExistsPred82
    calc (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 F₁) (ConvexMeasureNs1988.coreArithmeticDef_34 F₂)).Y (fun o => IsZmodEqPred28 σ q q₂ N (X o) i)
        = (ConvexMeasureNs1988.coreArithmeticDef_34 fun s => Sum.rec (motive := fun s => ConvexMeasureNs1988 w (ZMod (Sum.elim (fun _ : σ => q)
            (fun _ : σ => q₂) s))) F₁ F₂ s).Y (fun o => IsZmodEqPred42 σ q q₂ N (X o) i) := dist_le_zero.mp e0
      _ = _ := by
        show core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
        congr 1
        funext s
        cases s <;> rfl
  rw [← key]
  exact h2

theorem combinatorics_graph_eq_of_zmod_lem_44 {sc : CoreArithmeticNs3364} {y : ConvexMeasureNs1988 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} (N : ℕ)
    (h : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (Sum.elim p₁ p₂)
      (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (MatrixLinearNs370.convex_measure_eq_lem_4216 _) y) lo U δ) :
    ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun k : (σ ⊕ σ) × Fin N => Sum.elim p₂ p₁ k.1) (convexMeasureDef_450 N y) lo U δ := by
  intro Q _ hQq hlo J
  have hi := fun i : Fin N => h (fun s => Q (s.swap, i)) (fun s => by
      cases s with
      | inl α => exact hQq (Sum.inr α, i)
      | inr α => exact hQq (Sum.inl α, i))
    (fun s => hlo _) (IsAbsLePred140 J i)
  have h2 := sqrt_eq_lem_20 (Nat.cast_nonneg _) hi
  have h3 := convex_measure_eq_lem_6596 h2 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodEqPred42 σ q q₂ N))
  have h4 := convex_measure_eq_lem_4032 h3 (IsCombinatoricsGraphPropPred2 (Γ := fun k => ZMod (Q k)))
  have sumDef_588 : (fun i : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun s : σ ⊕ σ => (J (s.swap, i)).toArtinGaloisNs814.toConvexMeasureNs1988) =
      fun i => ConvexMeasureNs1988.coreArithmeticDef_34 fun s => (IsAbsLePred140 J i s).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    funext i
    exact congrArg ConvexMeasureNs1988.coreArithmeticDef_34 (funext fun s => by cases s <;> rfl)
  have h5 := combinatorics_graph_prop_lem_1054 (val_fld_48 := ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) (y' := convexMeasureDef_450 N y) h4
    (fun A hA => by
      rw [combinatorics_graph_eq_lem_3190 _ A hA]
      exact congrArg (fun G : ∀ i : Fin N, ConvexMeasureNs1988 w (∀ s : σ ⊕ σ, ZMod (Q (s.swap, i))) =>
        (ConvexMeasureNs1988.coreArithmeticDef_34 G).Y fun o i s => A o (s.swap, i)) sumDef_588)
    (fun _ _ => rfl)
  have hcard : ((Fintype.card ((σ ⊕ σ) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ ⊕ σ) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine combinatorics_graph_prop_lem_1158 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩ <;> rfl

theorem combinatorics_graph_prop_of_sqrt_card_lem {sc : CoreArithmeticNs3364} {h η : ℝ} {q₃ : ℕ} [NeZero q₃] {b : σ → AbelianHeightsNs136} {c : ℝ≥0} {δ₁ : ℝ}
    {y : ConvexMeasureNs1988 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    (hU : ∀ ζ : ∀ α, ZmodLogZmodStruct w sc q₃ ((b α).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le coreArithmeticDef_1552 y (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (δ₁ * Real.sqrt (Fintype.card σ))) (N : ℕ) :
    ∀ ζ : ∀ k : σ × Fin N, ZmodLogZmodStruct w sc q₃ ((b k.1).convex_measure_eq_lem_2594 h η), (∀ k, ConvexMeasureNs1482.AbsZmodStruct2 (ζ k)) →
      Le (IsCoreArithmeticIffPred66 (polynomialRingsDef_384 (σ₀ := σ) (core_arithmetic_le_lem_1264 σ q₃ N))) (convexMeasureDef_450 N y) (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ k).toConvexMeasureNs1988))
        (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  intro ζ hG
  have hi := fun i : Fin N => hU (fun α => ζ (α, i)) fun α => hG (α, i)
  have h2 := sqrt_eq_lem_20 (Nat.cast_nonneg _) hi
  have h3 := convex_measure_eq_lem_6596 h2 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (combinatoricsGraphDef_150 σ q₃ N))
  have h4 := convex_measure_eq_lem_4032 h3 (IsZmodEqPred28 σ q q₂ N)
  have h5 := combinatorics_graph_prop_lem_1054 (val_fld_48 := convexMeasureDef_450 N y) (y' := ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ k).toConvexMeasureNs1988)) h4
    (fun _ _ => rfl)
    (fun D hD => by
      show c • (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ k).toConvexMeasureNs1988).Y D =
        core_arithmetic_prop_lem_1546 Finset.univ fun i => c • (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ (α, i)).toConvexMeasureNs1988).Y fun o => combinatoricsGraphDef_150 σ q₃ N (D o) i
      rw [combinatorics_graph_eq_lem_3150 _ D hD]
      show c • core_arithmetic_prop_lem_1546 Finset.univ (fun i => (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ (α, i)).toConvexMeasureNs1988).Y fun o α => D o (α, i)) = _
      rw [PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.convex_measure_eq_lem_336]
      rfl)
  have hcard : ((Fintype.card (σ × Fin N) : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine combinatorics_graph_prop_lem_1158 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩
  · exact congrArg (fun t => a (Sum.inl α, i) + t)
      (Int.cast_natCast (R := ZMod (combinatoricsGraphDef_344 σ q q₂ (Sum.inl α, i).1)) (x (α, i)).val).symm
  · exact (add_zero (a (Sum.inr α, i))).symm.trans
      (congrArg (fun t => a (Sum.inr α, i) + t) (Int.cast_zero (R := ZMod (combinatoricsGraphDef_344 σ q q₂ (Sum.inr α, i).1))).symm)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

