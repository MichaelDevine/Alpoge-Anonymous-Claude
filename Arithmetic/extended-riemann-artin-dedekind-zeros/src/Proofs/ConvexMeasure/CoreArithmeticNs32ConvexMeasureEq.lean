module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1510ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2084ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1828ConvexMeasureMem
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

section h_step_hyp_8602

private theorem convex_measure_eq_lem_2760 {Ψ : Type} {n : ℕ} (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) : IsConvexMeasureLePred98 none i x p = x (p.1, Fin.rev p.2.1) := rfl

private theorem convex_measure_eq_lem_3112 {Ψ : Type} {n : ℕ} (a : ℤ) (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) :
    IsConvexMeasureLePred98 (some a) i x p = sumDef_528 a (fun l => x (p.1, l)) p.2.1 := rfl

private theorem artin_galois_eq_lem_2822 {Δ Δ' : Type} (X : towerBound → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ γ γ', f γ = f γ' ↔ f' γ = f' γ') :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f' (X o)) :=
  convex_measure_eq_lem_5488 (fun _ _ e => (h _ _).mpr e) (fun _ _ e => (h _ _).mp e)

private theorem convex_measure_eq_zero_lem_712 {m : ℕ} (a : ℤ) (Z : Fin (r + 1) → ℤ) (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0)
    (l : Fin (r + 1)) (hl : m < (l : ℕ)) : sumDef_528 a Z l = 0 := by
  rw [ConvexMeasureNs188.sum_lt_lem_106]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < l
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rw [hz k (by omega)]; simp

private theorem artin_galois_eq_lem_3512 (a : ℤ) (Z : Fin (r + 1) → ℤ) : sumDef_528 (-a) (sumDef_528 a Z) = Z := by
  unfold sumDef_528
  rw [Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, neg_add_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

private theorem convex_measure_eq_lem_1752 {m : ℕ} (hm : m ≤ r) (a : ℤ) (Z : Fin (r + 1) → ℤ)
    (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0) (l' : Fin (m + 1)) :
    sumDef_528 a (fun l => Z (Fin.castLE (Nat.succ_le_succ hm) l)) l' =
      sumDef_528 a Z (Fin.castLE (Nat.succ_le_succ hm) l') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k =
      if h : k < r + 1 then ((k.choose (l' : ℕ) : ℤ) * a ^ (k - (l' : ℕ)) * Z ⟨k, h⟩) else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [ConvexMeasureNs188.sum_lt_lem_106]
  trans ∑ k : Fin (m + 1), g k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < r + 1 := by have := k.2; omega
    rw [hg, dif_pos hk]; rfl
  trans ∑ k : Fin (r + 1), g k
  · rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [hg, dif_pos hk, hz ⟨k, hk⟩ (by show m < k; omega), mul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, dif_pos k.2]; rfl

variable {m : ℕ}

private theorem convex_measure_iff_lem_120 (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    T γ = T γ' ↔ convexMeasureDef_808 hm T γ = convexMeasureDef_808 hm T γ' := by
  constructor
  · intro h; funext p; simp only [convexMeasureDef_808, h]
  · intro h
    funext ⟨φ, l⟩
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have := congrFun h (φ, ⟨l, by omega⟩)
      simp only [convexMeasureDef_808] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this

private theorem convex_measure_eq_lem_2876 {i : ℕ} (hi : i + m < r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ : Γ) :
    IsConvexMeasureLePred98 none i (T γ) = fun _ => 0 := by
  funext p
  rw [convex_measure_eq_lem_2760]
  apply hz
  have := p.2.2
  rw [Fin.val_rev]; omega

private theorem convex_measure_iff_lem_178 (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    IsConvexMeasureLePred98 none (j + (r - m)) (T γ) = IsConvexMeasureLePred98 none (j + (r - m)) (T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev l : Fin (r + 1)) : ℕ) ≤ j + (r - m) := by rw [Fin.val_rev]; omega
      have := congrFun h (φ, ⟨Fin.rev l, hp⟩)
      simpa only [convex_measure_eq_lem_2760, Fin.rev_rev] using this
  · intro h
    funext p
    rw [convex_measure_eq_lem_2760, convex_measure_eq_lem_2760]
    apply h
    have := p.2.2
    rw [Fin.val_rev]; omega

private theorem convex_measure_iff_lem_62 (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    IsConvexMeasureLePred98 none j (convexMeasureDef_808 hm T γ) = IsConvexMeasureLePred98 none j (convexMeasureDef_808 hm T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev (⟨l, by omega⟩ : Fin (m + 1)) : Fin (m + 1)) : ℕ) ≤ j := by
        rw [Fin.val_rev]; show m + 1 - ((l : ℕ) + 1) ≤ j; omega
      have := congrFun h (φ, ⟨Fin.rev ⟨l, by omega⟩, hp⟩)
      simp only [convex_measure_eq_lem_2760, Fin.rev_rev, convexMeasureDef_808] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this
  · intro h
    funext p
    rw [convex_measure_eq_lem_2760, convex_measure_eq_lem_2760]
    simp only [convexMeasureDef_808]
    apply h
    have := p.2.2
    simp only [Fin.coe_castLE, Fin.val_rev]; omega

private theorem convex_measure_iff_lem_60 (hm : m ≤ r) {i : ℕ} (hi : i < m) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    IsConvexMeasureLePred98 (some a) i (T γ) = IsConvexMeasureLePred98 (some a) i (T γ') ↔
      IsConvexMeasureLePred98 (some a) i (convexMeasureDef_808 hm T γ) = IsConvexMeasureLePred98 (some a) i (convexMeasureDef_808 hm T γ') := by
  have key : ∀ γ φ (l' : Fin (m + 1)), sumDef_528 a (fun l => convexMeasureDef_808 hm T γ (φ, l)) l' =
      sumDef_528 a (fun l => T γ (φ, l)) (Fin.castLE (Nat.succ_le_succ hm) l') :=
    fun γ φ l' => convex_measure_eq_lem_1752 hm a (fun l => T γ (φ, l)) (fun l h => hz γ φ l h) l'
  constructor
  · intro h
    funext ⟨φ, ⟨l', hl'⟩⟩
    simp only [convex_measure_eq_lem_3112]
    rw [key, key]
    have := congrFun h (φ, ⟨Fin.castLE (Nat.succ_le_succ hm) l', by simpa using hl'⟩)
    simpa only [convex_measure_eq_lem_3112] using this
  · intro h
    funext ⟨φ, ⟨l, hl⟩⟩
    have := congrFun h (φ, ⟨⟨l, by omega⟩, hl⟩)
    simp only [convex_measure_eq_lem_3112] at this ⊢
    rw [key, key] at this
    have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
    rwa [hl'] at this

private theorem convex_measure_iff_lem_200 {i : ℕ} (hi : m ≤ i) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    IsConvexMeasureLePred98 (some a) i (T γ) = IsConvexMeasureLePred98 (some a) i (T γ') ↔ T γ = T γ' := by
  constructor
  · intro h
    have ht : ∀ φ, sumDef_528 a (fun l => T γ (φ, l)) = sumDef_528 a (fun l => T γ' (φ, l)) := by
      intro φ; funext l
      by_cases hl : (l : ℕ) ≤ i
      · have := congrFun h (φ, ⟨l, hl⟩)
        simpa only [convex_measure_eq_lem_3112] using this
      · rw [convex_measure_eq_zero_lem_712 (m := m) a _ (fun l' h' => hz γ φ l' h') l (by omega),
          convex_measure_eq_zero_lem_712 (m := m) a _ (fun l' h' => hz γ' φ l' h') l (by omega)]
    funext ⟨φ, l⟩
    have := congrFun (congrArg (sumDef_528 (-a)) (ht φ)) l
    simpa only [artin_galois_eq_lem_3512] using this
  · intro h; rw [h]

private theorem convex_measure_lt_lem_338 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    ∃ 𝒦 : Set w.A.M.F, CoreArithmeticNs488 𝒦 ∧
      (∀ i, i < r → IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 v i (T (X o))) ∈ 𝒦) ∧
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => T (X o)) ∈ 𝒦 := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Γ → (Φ × Fin (r + 1) → ℤ) ⊕ (Φ × Fin (r + 1) → ℤ), ∀ i γ, g i γ =
      if i < r then Sum.inl (fun p => if (p.2 : ℕ) ≤ i then IsAbsLePred v (fun l => T γ (p.1, l)) p.2 else 0)
      else Sum.inr (T γ) := ⟨_, fun _ _ => rfl⟩
  have hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b := by
    intro i j hij a b h
    rw [hgd, hgd] at h
    rw [hgd, hgd]
    by_cases hj : j < r
    · have hi : i < r := by omega
      simp only [hj, hi, ↓reduceIte, Sum.inl.injEq] at h ⊢
      funext p
      by_cases hp : (p.2 : ℕ) ≤ i
      · have := congrFun h p
        simp only [hp, show (p.2 : ℕ) ≤ j by omega, ↓reduceIte] at this ⊢
        exact this
      · simp only [hp, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Sum.inr.injEq] at h
      rw [h]
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := ConvexMeasureNs1828.convex_measure_mem_lem_30 (w := w) X hX g hg
  refine ⟨𝒦, h_step_hyp_13302, fun i hi => ?_, ?_⟩
  · have e : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 v i (T (X o))) =
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => g i (X o)) := by
      refine artin_galois_eq_lem_2822 (w := w) X (fun γ => IsConvexMeasureLePred98 v i (T γ)) (fun γ => g i γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [hi, ↓reduceIte, Sum.inl.injEq]
      constructor
      · intro h; funext p
        by_cases hp : (p.2 : ℕ) ≤ i
        · simp only [hp, ↓reduceIte]; exact congrFun h (p.1, ⟨p.2, hp⟩)
        · simp only [hp, ↓reduceIte]
      · intro h; funext p
        have := congrFun h (p.1, p.2.1)
        simp only [p.2.2, ↓reduceIte] at this
        exact this
    rw [e]; exact hmem i
  · have e : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => T (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => g r (X o)) := by
      refine artin_galois_eq_lem_2822 (w := w) X (fun γ => T γ) (fun γ => g r γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [lt_irrefl, ↓reduceIte, Sum.inr.injEq]
    rw [e]; exact hmem r

end h_step_hyp_8602

theorem convex_measure_eq_of_log_card_lem_12 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => IsZmodZmodEqPred2 Z (T γ)) (wittSubspaceDef_20 q' v ρ₀ Y) (convexMeasureDef_520 r v ρ₀ T) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  exact ConvexMeasureNs1510.convex_measure_eq_of_log_card_lem_16 mvpoly_poly_supp_mem_lem_114 v ρ₀ hρ Y T hT hq hΓ hnm

theorem convex_measure_eq_of_log_card_lem_8 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => IsZmodZmodEqPred2 Z (T γ)) (wittSubspaceDef_20 q' v ρ₀ Y) (convexMeasureDef_880 ((r : ℝ≥0) + ρ₀) T) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  exact ConvexMeasureNs2084.convex_measure_eq_of_log_card_lem_2 mvpoly_poly_supp_mem_lem_114 v ρ₀ hρ Y T hT hq hΓ hnm

theorem convex_measure_prop_of_inj_lem_26 {m : ℕ} (hm : m ≤ r) (a : ℤ) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    MatrixLinearExpansionNs (convexMeasureDef_520 (w := w) r (some a) ρ₀ T)
      (convexMeasureDef_520 m (some a) (((r - m : ℕ) : ℝ≥0) + ρ₀) (convexMeasureDef_808 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, h_step_hyp_13302, h_mem_hyp_3358, h_step_hyp_8946⟩ := convex_measure_lt_lem_338 (w := w) (some a) T X hX
  have hP : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => T (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => convexMeasureDef_808 hm T (X o)) :=
    artin_galois_eq_lem_2822 (w := w) X _ _ (convex_measure_iff_lem_120 hm T hz)
  have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range m) (Finset.Ico m r) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hk'; omega
  have hlo : core_arithmetic_prop_lem_1546 (Finset.range m) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 (some a) i (T (X o))) =
      core_arithmetic_prop_lem_1546 (Finset.range m)
        (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 (some a) j (convexMeasureDef_808 hm T (X o))) := by
    refine PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact artin_galois_eq_lem_2822 (w := w) X _ _ (convex_measure_iff_lem_60 hm hj a T hz)
  have hhi : core_arithmetic_prop_lem_1546 (Finset.Ico m r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 (some a) i (T (X o))) =
      ((r - m : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => T (X o)) := by
    rw [PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.convex_measure_eq_lem_5068
        (v := fun _ => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => T (X o))) fun i hi => ?_,
      PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.card_eq_lem_654 h_step_hyp_13302 h_step_hyp_8946, Nat.card_Ico]
    simp only [Finset.mem_Ico] at hi
    exact artin_galois_eq_lem_2822 (w := w) X _ _ (convex_measure_iff_lem_200 hi.1 a T hz)
  have h_step_hyp_38102 : core_arithmetic_prop_lem_1546 (Finset.range m)
      (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 (some a) i (T (X o))) ∈ 𝒦 :=
    AnalyticZeroFree.core_arithmetic_mem_lem_690 h_step_hyp_13302 _ fun i hi => h_mem_hyp_3358 i (by simp only [Finset.mem_range] at hi; omega)
  simp only [convexMeasureDef_520, convexMeasureDef_784, convexMeasureDef_10, convexMeasureDef_194]
  rw [hsplit, AnalyticZeroFree.core_arithmetic_eq_of_disjoint_lem_2 h_step_hyp_13302 hd fun i hi => h_mem_hyp_3358 i (by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega), hhi,
    CoreArithmeticNs3666.CoreArithmeticNs488.convex_measure_eq_lem_18 h_step_hyp_13302 h_step_hyp_38102 (h_step_hyp_13302.smul _ _ h_step_hyp_8946) (h_step_hyp_13302.smul _ _ h_step_hyp_8946), CoreArithmeticNs3666.convex_measure_mem_lem_142, hlo, hP]
  exact (dist_self _).le

theorem convex_measure_prop_of_inj_lem_12 {m : ℕ} (hm : m ≤ r) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    MatrixLinearExpansionNs (convexMeasureDef_520 (w := w) r none ρ₀ T) (convexMeasureDef_520 m none ρ₀ (convexMeasureDef_808 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, h_step_hyp_13302, h_mem_hyp_3358, -⟩ := convex_measure_lt_lem_338 (w := w) none T X hX
  have hP : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => T (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => convexMeasureDef_808 hm T (X o)) :=
    artin_galois_eq_lem_2822 (w := w) X _ _ (convex_measure_iff_lem_120 hm T hz)
  have hsplit : Finset.range r =
      Finset.range (r - m) ∪ (Finset.range m).map (addRightEmbedding (r - m)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hk
      by_cases hk' : k < r - m
      · exact Or.inl hk'
      · exact Or.inr ⟨k - (r - m), by omega, by omega⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Finset.range (r - m)) ((Finset.range m).map (addRightEmbedding (r - m))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_map, addRightEmbedding_apply] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    omega
  have mvpoly_poly_coeff_eq_lem_106 : core_arithmetic_prop_lem_1546 ((Finset.range m).map (addRightEmbedding (r - m)))
      (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 none i (T (X o))) =
      core_arithmetic_prop_lem_1546 (Finset.range m) (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 none (j + (r - m)) (T (X o))) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h_step_hyp_13302 (addRightEmbedding (r - m)) fun i hi => h_mem_hyp_3358 _ (by
      simp only [Finset.mem_range] at hi; simp only [addRightEmbedding_apply]; omega)
  have witt_subspace_eq_zero_lem_174 : core_arithmetic_prop_lem_1546 (Finset.range (r - m)) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 none i (T (X o))) = 0 :=
    PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_840 fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [convex_measure_eq_lem_2876 (m := m) (i := i) (by omega) T hz]
      exact convex_measure_eq_zero_lem_312 _
  have hA : core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 none i (T (X o))) =
      core_arithmetic_prop_lem_1546 (Finset.range m) (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 none j (convexMeasureDef_808 hm T (X o))) := by
    rw [hsplit, AnalyticZeroFree.core_arithmetic_eq_of_disjoint_lem_2 h_step_hyp_13302 hd fun i hi => h_mem_hyp_3358 i (by
        rw [← hsplit] at hi; simpa only [Finset.mem_range] using hi), witt_subspace_eq_zero_lem_174, CoreArithmeticNs3666.convex_measure_eq_lem_2438, mvpoly_poly_coeff_eq_lem_106]
    refine PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact artin_galois_eq_lem_2822 (w := w) X (fun γ => IsConvexMeasureLePred98 none (j + (r - m)) (T γ))
      (fun γ => IsConvexMeasureLePred98 none j (convexMeasureDef_808 hm T γ))
      fun γ γ' => (convex_measure_iff_lem_178 hm hj T hz γ γ').trans (convex_measure_iff_lem_62 hm hj T hz γ γ').symm
  simp only [convexMeasureDef_520, convexMeasureDef_784, convexMeasureDef_10, convexMeasureDef_194]
  rw [hA, hP]
  exact (dist_self _).le

end ArtinDedekindLSeries.CoreArithmeticNs32
