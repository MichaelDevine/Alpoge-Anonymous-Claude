module

public import Proofs.ConvexMeasure.ConvexMeasureNs194ConvexMeasure146
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1464

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem combinatorics_graph_eq_lem_3424 {Γ : Type} [Fintype Γ] {ξ val_fld_48 : ConvexMeasureNs1988 w Γ} (h : ∀ X, ξ.Y X = val_fld_48.Y X) : ξ = val_fld_48 := by
  obtain ⟨Y, _, _, _⟩ := ξ
  obtain ⟨Y', _, _, _⟩ := val_fld_48
  obtain rfl : Y = Y' := funext h
  rfl

theorem convex_measure_eq_lem_224 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] (ρ : ℝ≥0) (φ : Γ → Θ) (ξ : ConvexMeasureNs1988 w Γ) :
    convex_measure_prop_lem_130 ρ φ ξ = add ξ (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)) :=
  combinatorics_graph_eq_lem_3424 fun X => by
    show ξ.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => φ (X o)) =
      ξ.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => φ (X o)))
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2438]

theorem convex_measure_prop_of_inj_lem_22 {Γ Δ Θ witt_fld : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype witt_fld] {act : Γ → Δ → Γ}
    {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → witt_fld)
    (b : witt_fld → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (convex_measure_prop_lem_130 ρ φ ξ) (convex_measure_prop_lem_130 ρ ψ y) δ := by
  rw [convex_measure_eq_lem_224 ρ φ ξ, convex_measure_eq_lem_224 ρ ψ y]
  have h' := core_arithmetic_le_lem_86 h (convex_measure_prop_of_inj_bij_lem h.1 ρ φ ψ b hb hφ)
  rwa [add_zero] at h'

theorem zmod_eq_of_bij_lem_22 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 a d := by
  have e : (fun a : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := rfl
  rw [e]
  exact (Equiv.addRight fun α => ((d α).val : ZMod (Q α))).bijective

theorem convex_measure_eq_of_bij_lem_8 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : α × β => (s p.1, p.2 + k p.1) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h1
    exact Prod.ext rfl (add_right_cancel h2)
  · rintro ⟨a, b⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(a₀, b - k a₀), by simp⟩

theorem convex_measure_eq_of_bij_lem_6 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : β × α => (p.1 + k p.2, s p.2) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h2
    exact Prod.ext (add_right_cancel h1) rfl
  · rintro ⟨b, a⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(b - k a₀, a₀), by simp⟩

theorem zmod_eq_lem_450 {n : ℕ} [NeZero n] (x : ZMod n) (d : ℕ) (h : x.val + d < n) :
    (x + (d : ZMod n)).val = x.val + d := by
  have hd : d < n := by omega
  have core_arithmetic_eq_lem_15176 : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt hd
  rw [ZMod.val_add_of_lt (by rw [core_arithmetic_eq_lem_15176]; exact h), core_arithmetic_eq_lem_15176]

theorem matrix_linear_prop_lem_1360 {Γ' Γ Δ : Type} [Fintype Γ'] [Fintype Γ] [Fintype Δ] (e : Γ' ≃ Γ)
    {f : Γ → Δ} (hf : CoreArithmeticNs118 f) : CoreArithmeticNs118 fun a => f (e a) := by
  intro c
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem convex_measure_prop_of_bij_zmod_lem {σ Γ' Δ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ'] [Fintype Δ'] [DecidableEq Γ'] {q q₁ : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) {f : Γ' → ∀ α, ZMod (q α)} (hf : CoreArithmeticNs118 f)
    {g : Δ' → ∀ α, ZMod (q₁ α)} (hg : CoreArithmeticNs118 g) {act' h_step_hyp_36516 : Γ' → Δ' → Γ'}
    (h' : ∀ d, Function.Bijective fun a => act' a d) (h'' : ∀ d, Function.Bijective fun a => h_step_hyp_36516 a d)
    (hcomm : ∀ a d, f (act' a d) = IsZmodZmodEqPred20 (f a) (g d)) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ' × Δ' => h_step_hyp_36516 p.1 p.2 ≠ act' p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ' * Fintype.card Δ')) :
    Le h_step_hyp_36516 (PolynomialRingsNs52.tensorLiouvilleDef_10 f hf y) (PolynomialRingsNs52.tensorLiouvilleDef_10 g hg η) (δ + e + Λ * artinGaloisDef_72 τ S) := by
  have h1 := convex_measure_eq_lem_6596 h hg
  have h2 := ConvexMeasureNs194.convex_measure_prop_of_bij_lem_8 h1 hf h' hcomm
  exact convex_measure_prop_of_bij_card_lem_4 h2 h'' h_step_hyp_15398 hτ₁ (by convert hτ) (convex_measure_prop_lem_1650 hf absDef_164)

section MatrixLinearNs726

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def IsZmodZmodPropPred12 (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((IsZmodZmodEqPred20 d.2 d.1 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((IsZmodZmodEqPred20 x d.1 α).val : ZMod (q α))

def IsZmodZmodPropPred6 (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) :
    (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (IsZmodZmodEqPred20 a.1 d.1, a.2 + IsZmodZmodPropPred12 d a.1)

def IsZmodZmodPropPred4 (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((IsZmodZmodEqPred20 d.1 d.2 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((IsZmodZmodEqPred20 x d.2 α).val : ZMod (q α))

def IsZmodZmodPropPred20 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) :
    (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (a.1 + IsZmodZmodPropPred4 d a.2, IsZmodZmodEqPred20 a.2 d.2)

theorem zmod_eq_lem_474 :
    CoreArithmeticNs118 fun v : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred20 v.2 v.1 :=
  matrix_linear_prop_lem_1360 (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))
    matrix_linear_eq_lem_9380

theorem zmod_eq_lem_960 :
    CoreArithmeticNs118 fun v : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => IsZmodZmodEqPred20 v.1 v.2 :=
  matrix_linear_prop_lem_1360 ((Equiv.prodComm _ _).trans
    (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))) matrix_linear_eq_lem_9380

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_card_zmod_lem_26 {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le (fun (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
        (IsZmodZmodEqPred20 a.1 d.1, IsZmodZmodEqPred20 a.2 d.2))
      (IsZmodZmodPropPred32 1 q' y) (IsZmodZmodPropPred32 1 q₁' η) (δ + e + Λ * artinGaloisDef_72 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodPropPred6 a d :=
    fun d => convex_measure_eq_of_bij_lem_8 (zmod_eq_of_bij_lem_22 d.1) (IsZmodZmodPropPred12 d)
  have h_eq_hyp_5382 : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => (IsZmodZmodEqPred20 a.1 d.1, IsZmodZmodEqPred20 a.2 d.2) :=
    fun d => (zmod_eq_of_bij_lem_22 d.1).prodMap (zmod_eq_of_bij_lem_22 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))), IsZmodZmodEqPred20 (IsZmodZmodPropPred6 a d).2 (IsZmodZmodPropPred6 a d).1 = IsZmodZmodEqPred20 (IsZmodZmodEqPred20 a.2 a.1) (IsZmodZmodEqPred20 d.2 d.1) := by
    intro a d
    funext α
    simp only [IsZmodZmodPropPred6, IsZmodZmodPropPred12, IsZmodZmodEqPred20, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      (IsZmodZmodEqPred20 p.1.1 p.2.1, IsZmodZmodEqPred20 p.1.2 p.2.2) ≠ IsZmodZmodPropPred6 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext rfl (funext fun α => ?_)
      simp only [IsZmodZmodPropPred6, IsZmodZmodPropPred12, IsZmodZmodEqPred20, Pi.add_apply]
      rw [zmod_eq_lem_450 _ _ (hno α).2, zmod_eq_lem_450 _ _ (hno α).1]
      push_cast
      ring)
  have hc := convex_measure_prop_of_bij_zmod_lem h absDef_164 (zmod_eq_lem_474 (q := q) (q' := q')) (zmod_eq_lem_474 (q := q₁) (q' := q₁')) hb' h_eq_hyp_5382 hcomm
    h_step_hyp_15398 hτ₁ hsub
  rw [show IsZmodZmodPropPred32 1 q' y = convex_measure_prop_lem_130 1 Prod.snd (PolynomialRingsNs52.tensorLiouvilleDef_10 _ (zmod_eq_lem_474 (q := q) (q' := q')) y) from
      combinatorics_graph_eq_lem_3424 fun _ => rfl,
    show IsZmodZmodPropPred32 1 q₁' η = convex_measure_prop_lem_130 1 Prod.snd (PolynomialRingsNs52.tensorLiouvilleDef_10 _ (zmod_eq_lem_474 (q := q₁) (q' := q₁')) η) from
      combinatorics_graph_eq_lem_3424 fun _ => rfl]
  exact convex_measure_prop_of_inj_lem_22 hc 1 Prod.snd Prod.snd (fun e a => IsZmodZmodEqPred20 a e) (fun e => (zmod_eq_of_bij_lem_22 e).1) fun _ _ => rfl

theorem convex_measure_prop_of_card_zmod_lem_30 {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le IsZmodZmodEqPred20 (core_arithmetic_prop_of_inj_lem 1 q' y) (core_arithmetic_prop_of_inj_lem 1 q₁' η) (δ + e + Λ * artinGaloisDef_72 τ S) :=
  convex_measure_prop_of_bij_lem_14 (fun d => zmod_eq_of_bij_lem_22 d) (fun _ _ => rfl) (convex_measure_prop_of_card_zmod_lem_26 h absDef_164 h_step_hyp_15398 hτ₁ hτ)

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_card_zmod_lem_22 (θ : ℝ≥0) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (IsZmodZmodEqPred20 a.1 d.1, IsZmodZmodEqPred20 a.2 d.2))
      (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y)) (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q₁' η))
      (δ + e + Λ * artinGaloisDef_72 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => IsZmodZmodPropPred20 a d :=
    fun d => convex_measure_eq_of_bij_lem_6 (zmod_eq_of_bij_lem_22 d.2) (IsZmodZmodPropPred4 d)
  have h_eq_hyp_5382 : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (IsZmodZmodEqPred20 a.1 d.1, IsZmodZmodEqPred20 a.2 d.2) :=
    fun d => (zmod_eq_of_bij_lem_22 d.1).prodMap (zmod_eq_of_bij_lem_22 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))), IsZmodZmodEqPred20 (IsZmodZmodPropPred20 a d).1 (IsZmodZmodPropPred20 a d).2 = IsZmodZmodEqPred20 (IsZmodZmodEqPred20 a.1 a.2) (IsZmodZmodEqPred20 d.1 d.2) := by
    intro a d
    funext α
    simp only [IsZmodZmodPropPred20, IsZmodZmodPropPred4, IsZmodZmodEqPred20, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) × ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      (IsZmodZmodEqPred20 p.1.1 p.2.1, IsZmodZmodEqPred20 p.1.2 p.2.2) ≠ IsZmodZmodPropPred20 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) * Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext (funext fun α => ?_) rfl
      simp only [IsZmodZmodPropPred20, IsZmodZmodPropPred4, IsZmodZmodEqPred20, Pi.add_apply]
      rw [zmod_eq_lem_450 _ _ (hno α).2, zmod_eq_lem_450 _ _ (hno α).1]
      push_cast
      ring)
  have hc := convex_measure_prop_of_bij_zmod_lem h absDef_164 (zmod_eq_lem_960 (q := q) (q' := q')) (zmod_eq_lem_960 (q := q₁) (q' := q₁')) hb' h_eq_hyp_5382 hcomm
    h_step_hyp_15398 hτ₁ hsub
  rw [show IsZmodZmodPropPred26 θ q' y = convex_measure_prop_lem_130 θ Prod.snd (PolynomialRingsNs52.tensorLiouvilleDef_10 _ (zmod_eq_lem_960 (q := q) (q' := q')) y) from
      combinatorics_graph_eq_lem_3424 fun _ => rfl,
    show IsZmodZmodPropPred26 θ q₁' η = convex_measure_prop_lem_130 θ Prod.snd (PolynomialRingsNs52.tensorLiouvilleDef_10 _ (zmod_eq_lem_960 (q := q₁) (q' := q₁')) η) from
      combinatorics_graph_eq_lem_3424 fun _ => rfl]
  have hb : ∀ {Q Q₁ : σ → ℕ} (e : ∀ α, ZMod (Q₁ α)), Function.Injective fun a : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 a e :=
    fun e => (zmod_eq_of_bij_lem_22 e).1
  have h1 := convex_measure_prop_of_inj_lem_22 hc θ Prod.snd Prod.snd (fun e a => IsZmodZmodEqPred20 a e) hb fun _ _ => rfl
  have h2 := convex_measure_prop_of_inj_lem_22 h1 2 Prod.fst Prod.fst (fun e a => IsZmodZmodEqPred20 a e) hb fun _ _ => rfl
  have h3 := convex_measure_prop_of_inj_lem_22 h2 2 Prod.snd Prod.snd (fun e a => IsZmodZmodEqPred20 a e) hb fun _ _ => rfl
  exact convex_measure_prop_lem_1688 h3 2

theorem convex_measure_prop_of_card_zmod_lem (θ : ℝ≥0) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le IsZmodZmodEqPred20 (IsZmodZmodPropPred38 θ q' y) (IsZmodZmodPropPred38 θ q₁' η) (δ + e + Λ * artinGaloisDef_72 τ S) :=
  convex_measure_prop_of_bij_lem_14 (fun d => zmod_eq_of_bij_lem_22 d) (fun _ _ => rfl) (convex_measure_prop_of_card_zmod_lem_22 θ h absDef_164 h_step_hyp_15398 hτ₁ hτ)

theorem convex_measure_prop_of_card_zmod_lem_56 (θ : ℝ≥0) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (IsZmodZmodEqPred20 a.1 d.1, IsZmodZmodEqPred20 a.2 d.2))
      (ConvexMeasureNs1482.IsZmodZmodPropPred24 θ q' y) (ConvexMeasureNs1482.IsZmodZmodPropPred24 θ q₁' η) (δ + e + Λ * artinGaloisDef_72 τ S) :=
  convex_measure_prop_lem_1688 (convex_measure_prop_of_inj_lem_22 (convex_measure_prop_of_card_zmod_lem_22 θ h absDef_164 h_step_hyp_15398 hτ₁ hτ) θ Prod.fst Prod.fst (fun e a => IsZmodZmodEqPred20 a e)
    (fun e => (zmod_eq_of_bij_lem_22 e).1) fun _ _ => rfl) θ

end MatrixLinearNs726

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1464
