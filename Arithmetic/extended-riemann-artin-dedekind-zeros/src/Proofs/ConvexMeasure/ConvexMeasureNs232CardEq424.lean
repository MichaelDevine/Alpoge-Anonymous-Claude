module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure214
public import Proofs.ConvexMeasure.ConvexMeasureNs2118ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasureExpPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs232

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.ConvexMeasureNs2118

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]

open Classical in
private theorem card_eq_lem_424 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : CoreArithmeticNs118 f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem convex_measure_prop_lem_590 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : CoreArithmeticNs118 f) (hg : CoreArithmeticNs118 g) : CoreArithmeticNs118 (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := card_eq_lem_424 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem convex_measure_prop_lem_754 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Γ'} {g : Δ → Δ'} (hf : CoreArithmeticNs118 f) (hg : CoreArithmeticNs118 g) : CoreArithmeticNs118 (Prod.map f g) := by
  intro c
  have e : {x : Γ × Δ // Prod.map f g x = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), by ext <;> simp [y.1.2, y.2.2]⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod]
  have := hf c.1; have := hg c.2
  calc Nat.card {a // f a = c.1} * Nat.card {b // g b = c.2} * (Fintype.card Γ' * Fintype.card Δ')
      = (Nat.card {a // f a = c.1} * Fintype.card Γ') * (Nat.card {b // g b = c.2} * Fintype.card Δ') := by ring
    _ = _ := by rw [hf c.1, hg c.2]

private theorem convex_measure_eq_lem_6382 {Γ : σ → Type} [∀ α, Fintype (Γ α)] (α : σ) :
    CoreArithmeticNs118 (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

open Classical in
private theorem card_abs_zmod_ne_lem (n m : ℕ) [NeZero n] [NeZero m] (hnm : n ≤ m) :
    (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val).card ≤ n * n := by
  have hsub : (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val) ⊆
      (Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
    have := ZMod.val_lt z.1
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, ZMod.card]
  refine Nat.mul_le_mul_left _ ?_
  have hinj : Set.InjOn (fun a : ZMod m => a.val - (m - n))
      (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val : Finset (ZMod m)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    exact ZMod.val_injective m (by omega)
  have := Finset.card_le_card_of_injOn (fun a : ZMod m => a.val - (m - n)) (t := Finset.range n)
    (fun a ha => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_range, Set.mem_Iio]
      have := ZMod.val_lt a
      omega) hinj
  simpa using this

private theorem convex_measure_prop_of_matrix_sum_lem {c s n m N : ℝ} (hn : 0 < n) (hm : 0 < m) (h : c * (n * m) = s * N)
    (hs : s ≤ n * n) (hN : 0 ≤ N) : c ≤ n / m * N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have : n * (c * m) ≤ n * (n * N) := by nlinarith
  exact le_of_mul_le_mul_left this hn


omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_eq_of_zmod_lem_248 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (B : ∀ α, ZMod (Q₀ α)) (B' : ∀ α, ZMod (Q α)) (Z : ∀ α, ZMod (q α)) (X : ∀ α, ZMod (q' α)) (α : σ)
    (h1 : (Z α).val + (X α).val < q α) (h2 : (B' α).val + (X α).val < Q α) :
    IsZmodZmodEqPred20 (IsZmodZmodEqPred20 B B') (IsZmodZmodEqPred20 Z X) α = IsZmodZmodEqPred20 (IsZmodZmodEqPred20 B Z) (IsZmodZmodEqPred20 B' X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (Z α + (((X α).val : ℕ) : ZMod (q α))).val = (Z α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (B' α + (((X α).val : ℕ) : ZMod (Q α))).val = (B' α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [IsZmodZmodEqPred20, e1, e2]
  push_cast
  ring

open Classical in
theorem zmod_ne_lem_60 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) ×
        ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.2.1.1 p.2.1.2) (IsZmodZmodEqPred20 p.2.2.1 p.2.2.2) ≠
          IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.2.1.1 p.2.2.1) (IsZmodZmodEqPred20 p.2.1.2 p.2.2.2)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card Unit *
        Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
        Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) := by
  set Ω := Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  set N : ℝ := Fintype.card Unit * Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
    Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  have hN : (Fintype.card Ω : ℝ) = N := by
    simp only [Ω, N, Fintype.card_prod]; push_cast; ring
  let abelianHeightsDef_260 : σ → Finset Ω := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.1 α).val + (p.2.2.2 α).val
  let complexAnalyticDef_38 : σ → Finset Ω := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1.2 α).val + (p.2.2.2 α).val
  have hsub : (Finset.univ.filter fun p : Ω =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.2.1.1 p.2.1.2) (IsZmodZmodEqPred20 p.2.2.1 p.2.2.2) ≠
          IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.2.1.1 p.2.2.1) (IsZmodZmodEqPred20 p.2.1.2 p.2.2.2)) ⊆
      Finset.univ.biUnion fun α => abelianHeightsDef_260 α ∪ complexAnalyticDef_38 α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, abelianHeightsDef_260, complexAnalyticDef_38,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact convex_measure_eq_of_zmod_lem_248 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
  have val_fld_4070 : 0 ≤ N := by positivity
  have h_step_hyp_62604 : ∀ α, q' α ≤ q α := fun α => by
    have h := hq α
    have : (q' α : ℝ) ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have h_step_hyp_4534 : ∀ α, q' α ≤ Q α := fun α => by
    have h := hQ α
    have : (q' α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have hw1 : ∀ α, ((abelianHeightsDef_260 α).card : ℝ) ≤ (q' α / q α) * N := by
    intro α
    let f : Ω → ZMod (q' α) × ZMod (q α) := fun p => (p.2.2.2 α, p.2.2.1 α)
    have hb : CoreArithmeticNs118 f :=
      convex_measure_prop_lem_590 (convex_measure_prop_lem_590 (convex_measure_prop_lem_590 (matrix_linear_eq_lem_9380 (Φ := Unit)) matrix_linear_eq_lem_9380)
        (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodComm (∀ β, ZMod (q β)) (∀ β, ZMod (q' β)))))
        (convex_measure_prop_lem_754 (convex_measure_eq_lem_6382 (Γ := fun β => ZMod (q' β)) α)
          (convex_measure_eq_lem_6382 (Γ := fun β => ZMod (q β)) α))
    have hc := card_eq_lem_424 hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := card_abs_zmod_ne_lem (q' α) (q α) (h_step_hyp_62604 α)
    have norm_le_lem_26 : ((abelianHeightsDef_260 α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [abelianHeightsDef_260, f])
    exact convex_measure_prop_of_matrix_sum_lem (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) norm_le_lem_26 (by exact_mod_cast hw) val_fld_4070
  have core_arithmetic_exists_lem_718 : ∀ α, ((complexAnalyticDef_38 α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    let f : Ω → ZMod (q' α) × ZMod (Q α) := fun p => (p.2.2.2 α, p.2.1.2 α)
    have hb : CoreArithmeticNs118 f :=
      convex_measure_prop_lem_590 (convex_measure_prop_lem_590 (convex_measure_prop_lem_590 (matrix_linear_eq_lem_9380 (Φ := Unit))
          (convex_measure_prop_lem_754 (matrix_linear_eq_lem_9380 (Φ := ∀ β, ZMod (Q₀ β))) (matrix_linear_eq_lem_9380 (Φ := ∀ β, ZMod (q β)))))
        (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β)))))
        (convex_measure_prop_lem_754 (convex_measure_eq_lem_6382 (Γ := fun β => ZMod (q' β)) α)
          (convex_measure_eq_lem_6382 (Γ := fun β => ZMod (Q β)) α))
    have hc := card_eq_lem_424 hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := card_abs_zmod_ne_lem (q' α) (Q α) (h_step_hyp_4534 α)
    have norm_le_lem_26 : ((complexAnalyticDef_38 α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [complexAnalyticDef_38, f])
    exact convex_measure_prop_of_matrix_sum_lem (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) norm_le_lem_26 (by exact_mod_cast hw) val_fld_4070
  have val_fld_1524 : (0 : ℝ) < T ^ 4 := by positivity
  have hr : ∀ α, (q' α : ℝ) / q α + q' α / Q α ≤ 2 * (T ^ 4)⁻¹ := by
    intro α
    have h1 : (q' α : ℝ) / q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ val_fld_1524]
      exact hq α
    have h2 : (q' α : ℝ) / Q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ val_fld_1524]
      exact hQ α
    linarith
  calc _ ≤ ((Finset.univ.biUnion fun α => abelianHeightsDef_260 α ∪ complexAnalyticDef_38 α).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((abelianHeightsDef_260 α).card + (complexAnalyticDef_38 α).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun α _ => Finset.card_union_le _ _)
    _ ≤ ∑ α : σ, (2 * (T ^ 4)⁻¹ * N) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have := hr α
        nlinarith [hw1 α, core_arithmetic_exists_lem_718 α]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem convex_measure_prop_lem_1130 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ val_fld_48 : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = val_fld_48.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act val_fld_48 y' δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_log_hyp_334

private theorem convex_measure_prop_of_inj_lem_22 {Γ Δ Θ witt_fld : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype witt_fld]
    {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → witt_fld) (b : witt_fld → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (convex_measure_prop_lem_130 ρ φ ξ) (convex_measure_prop_lem_130 ρ ψ y) δ := by
  have h' := core_arithmetic_le_lem_86 h (convex_measure_prop_of_inj_bij_lem h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine convex_measure_prop_lem_1130 h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [convex_measure_eq_lem_2438]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [convex_measure_eq_lem_2438]
    rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem zmod_eq_of_inj_lem_8 {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => IsZmodZmodEqPred20 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [IsZmodZmodEqPred20] at h'
  exact add_right_cancel h'

omit [DecidableEq σ] in
private theorem zmod_eq_of_bij_lem_2 {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : ∀ α, ZMod (Q α) => IsZmodZmodEqPred20 a d := by
  rw [← Finite.injective_iff_bijective]
  exact zmod_eq_of_inj_lem_8 d

omit [DecidableEq σ] in
private theorem zmod_eq_of_bij_lem_14 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (zmod_eq_of_inj_lem_8 d.1 h.1) (zmod_eq_of_inj_lem_8 d.2 h.2)

theorem convex_measure_prop_of_log_card_lem_30 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q Q₀ Q' q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    [∀ α, NeZero (q' α)] {a : σ → ℕ → ℝ → ℝ≥0} (h_step_hyp_55370 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (a α)) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {δ₁ S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) (hτ1 : 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ ≤ 1)
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α) (θ : ℝ≥0)
    (matrix_eq_zero_lem_168 : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) y δ₁) :
    Le IsZmodZmodEqPred20 (IsZmodZmodPropPred38 θ Q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)) (IsZmodZmodPropPred38 θ q' y)
      (δ₁ + Fintype.card σ * sc.T ^ (-10 : ℝ) +
        100 * Fintype.card σ * √sc.T * artinGaloisDef_72 (2 * Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h1 := convex_measure_eq_lem_6596 matrix_eq_zero_lem_168 (zmod_eq_lem_842 (Q₀ := q) (Q := q'))
  have hj : CoreArithmeticNs118 (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => IsZmodZmodEqPred20 p.2.1 p.2.2) :=
    convex_measure_prop_lem_590 (matrix_linear_eq_lem_9380 (Φ := Unit)) (zmod_eq_lem_842 (Q₀ := Q₀) (Q := Q'))
  have hn : MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 _ hj (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380
        (tensorLiouvilleDef_10 _ (zmod_eq_lem_842 (Q₀ := Q₀) (Q := Q')) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := zmod_ne_lem_60 (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') val_fld_5822 hq hQ
  have h2 := PolynomialRingsNs52.computable_abs_le_lem (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2))
    zmod_eq_of_bij_lem_14 hj 1 hn (card_eq_of_log_lem_4 hT hσ h_step_hyp_55370 J₀ hS) (by positivity) hτ1
    (by convert hc using 4) h1
  have h3 := convex_measure_prop_of_inj_lem_22 h2 θ Prod.snd Prod.snd (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_8 e)
    (fun _ _ => rfl)
  have h4 := convex_measure_prop_of_inj_lem_22 h3 2 Prod.fst Prod.fst (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_8 e)
    (fun _ _ => rfl)
  have h5 := convex_measure_prop_of_inj_lem_22 h4 2 Prod.snd Prod.snd (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_8 e)
    (fun _ _ => rfl)
  have core_arithmetic_eq_lem_23628 := convex_measure_prop_lem_1688 h5 2
  have h7 := convex_measure_prop_of_bij_lem_14 (h_step_hyp_41042 := IsZmodZmodEqPred20) (fun d => zmod_eq_of_bij_lem_2 d) (fun _ _ => rfl) core_arithmetic_eq_lem_23628
  refine polynomial_rings_prop_lem_1776 (convex_measure_prop_lem_1130 h7 (fun A => rfl) (fun X => rfl)) (le_of_eq ?_)
  ring

end ArtinDedekindLSeries.ConvexMeasureNs232
