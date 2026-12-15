module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeZmod10
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CoreArithmetic.ConvexMeasureNs1320MvpolyPoly60
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCardLe100
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart25
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem zmod_eq_lem_428 {q CoreArithmeticNs3504 q' P Ω : ℕ} [NeZero q] [NeZero CoreArithmeticNs3504] [NeZero q'] (x₁ : ZMod q) (e : ZMod CoreArithmeticNs3504)
    (x' : ZMod q') (hP : P ∣ CoreArithmeticNs3504) (h_step_hyp_61992 : Ω ∣ q) (h_step_hyp_58940 : ¬ Ω ≤ x₁.val % Ω + CoreArithmeticNs3504 * q') :
    (((x₁ + (e.val : ZMod q) + ((CoreArithmeticNs3504 * x'.val : ℕ) : ZMod q)).val : ZMod P),
        (x₁ + (e.val : ZMod q) + ((CoreArithmeticNs3504 * x'.val : ℕ) : ZMod q)).val / Ω) =
      ((((x₁.val + e.val : ℕ)) : ZMod P), x₁.val / Ω) := by
  have he : e.val < CoreArithmeticNs3504 := ZMod.val_lt e
  have hx' : x'.val < q' := ZMod.val_lt x'
  have hx₁ : x₁.val < q := ZMod.val_lt x₁
  have hs : e.val + CoreArithmeticNs3504 * x'.val < CoreArithmeticNs3504 * q' := by
    have : CoreArithmeticNs3504 * x'.val + CoreArithmeticNs3504 ≤ CoreArithmeticNs3504 * q' := by
      calc CoreArithmeticNs3504 * x'.val + CoreArithmeticNs3504 = CoreArithmeticNs3504 * (x'.val + 1) := by ring
        _ ≤ CoreArithmeticNs3504 * q' := Nat.mul_le_mul_left _ hx'
    omega
  have h_card_lt_hyp_16 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · subst h; simp at h_step_hyp_58940
    · exact h
  have absDef_164 := Nat.div_add_mod' x₁.val Ω
  have hr := Nat.mod_lt x₁.val h_card_lt_hyp_16
  have ha : x₁.val / Ω < q / Ω := Nat.div_lt_div_of_lt_of_dvd h_step_hyp_61992 hx₁
  have hq : q / Ω * Ω = q := Nat.div_mul_cancel h_step_hyp_61992
  have hle : (x₁.val / Ω + 1) * Ω ≤ q := by
    calc (x₁.val / Ω + 1) * Ω ≤ q / Ω * Ω := Nat.mul_le_mul_right _ ha
      _ = q := hq
  have hsum : x₁.val + (e.val + CoreArithmeticNs3504 * x'.val) < q := by
    have : (x₁.val / Ω + 1) * Ω = x₁.val / Ω * Ω + Ω := by ring
    omega
  have hcast : x₁ + (e.val : ZMod q) + ((CoreArithmeticNs3504 * x'.val : ℕ) : ZMod q) =
      ((x₁.val + (e.val + CoreArithmeticNs3504 * x'.val) : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have zmodDef_48 : (x₁ + (e.val : ZMod q) + ((CoreArithmeticNs3504 * x'.val : ℕ) : ZMod q)).val = x₁.val + (e.val + CoreArithmeticNs3504 * x'.val) := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  rw [zmodDef_48]
  refine Prod.ext ?_ ?_
  · have h0 : ((CoreArithmeticNs3504 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff CoreArithmeticNs3504 P).2 hP
    simp only
    push_cast
    rw [h0]; ring
  · simp only
    have hx : x₁.val + (e.val + CoreArithmeticNs3504 * x'.val) = (x₁.val % Ω + (e.val + CoreArithmeticNs3504 * x'.val)) + Ω * (x₁.val / Ω) := by
      have := Nat.mod_add_div x₁.val Ω
      omega
    rw [hx, Nat.add_mul_div_left _ _ h_card_lt_hyp_16, Nat.div_eq_of_lt (by omega), zero_add]

private theorem card_ne_of_abs_lem {q Ω L : ℕ} [NeZero q] (h_step_hyp_61992 : Ω ∣ q) (h_card_lt_hyp_16 : 0 < Ω) :
    (((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℕ) : ℝ) / (Fintype.card (ZMod q) : ℝ) ≤
      (L : ℝ) / Ω := by
  classical
  set f : Fin (q / Ω) × Fin L → ZMod q := fun p => ((p.1.val * Ω + (Ω - L) + p.2.val : ℕ) : ZMod q)
  have hsub : (Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hxq : x.val < q := ZMod.val_lt x
    have hr := Nat.mod_lt x.val h_card_lt_hyp_16
    refine ⟨(⟨x.val / Ω, Nat.div_lt_div_of_lt_of_dvd h_step_hyp_61992 hxq⟩, ⟨x.val % Ω - (Ω - L), by omega⟩), ?_⟩
    simp only [f]
    have absDef_164 := Nat.div_add_mod' x.val Ω
    have : x.val / Ω * Ω + (Ω - L) + (x.val % Ω - (Ω - L)) = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ZMod.card, div_le_div_iff₀ polynomial_rings_eq_lem_1442 (by exact_mod_cast h_card_lt_hyp_16)]
  have h1 : ((q / Ω : ℕ) : ℝ) * Ω = q := by exact_mod_cast Nat.div_mul_cancel h_step_hyp_61992
  calc ((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℝ) * Ω
      ≤ ((q / Ω * L : ℕ) : ℝ) * Ω := by gcongr
    _ = L * q := by rw [← h1]; push_cast; ring_nf

private theorem convex_measure_eq_lem_3646 {Γ Δ : Type} {V : towerBound → Γ} (hV : Loc V) (f : Γ → Δ) : Loc (fun ω => f (V ω)) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun ω ω' h => congrArg f (hI h)⟩

private theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono (fun ω hω => h ω hω)

private theorem convex_measure_le_of_log_zmod_lem_16 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {P q Ω : ℕ} [NeZero P] [NeZero q]
    {V : towerBound → ((ZMod P × ZMod q) × (ZMod P × ZMod q))} (hV : Loc V) {τ T : ℝ}
    (hpr : card_abs_prod_le_lem (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω) ≠ ((V ω).2.1, (V ω).2.2.val / Ω)) ≤ τ)
    (hτ : τ ≤ 1 / 2) (hT : Real.log ((P : ℝ) * q) ≤ T) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) (IsMvpolyPolyIdealEqZeroPred12 W fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) ≤
      2 * coreArithmeticDef_620 τ T := by
  let g : ZMod P × ZMod q → ZMod P × Fin q := fun p =>
    (p.1, ⟨p.2.val / Ω, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt p.2)⟩)
  have e1 : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) = IsMvpolyPolyIdealEqZeroPred12 W (fun ω => g (V ω).1) :=
    ConvexMeasureNs1320.core_arithmetic_eq_lem_4158 (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  have e2 : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) = IsMvpolyPolyIdealEqZeroPred12 W (fun ω => g (V ω).2) :=
    ConvexMeasureNs1320.core_arithmetic_eq_lem_4158 (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  rw [e1, e2]
  refine convex_measure_le_of_log_card_lem_4 W (convex_measure_eq_lem_3646 hV (fun v => g v.1)) (convex_measure_eq_lem_3646 hV (fun v => g v.2)) ?_ hτ ?_
  · refine le_trans (convex_measure_le_lem_3416 fun ω h => ?_) hpr
    intro h'; apply h
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h' ⊢; exact h'
  · simpa [Fintype.card_prod, ZMod.card] using hT

private theorem convex_measure_eq_lem_3944 {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    Loc (fun ω => (Z ω, Z' ω)) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨I ∪ I', fun ω ω' hh => ?_⟩
  exact Prod.ext (hI fun i hi => hh i (by simp [hi])) (hI' fun i hi => hh i (by simp [hi]))

private theorem convex_measure_eq_of_zmod_lem_274 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' CoreArithmeticNs3504 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (CoreArithmeticNs3504 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
    (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)) (hU : MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    MatrixLinearNs1134 (fun ω k => zmodZmodDef_180 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_eq_lem_4042 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (zmodZmodDef_180 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, zmodZmodDef_180]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact convex_measure_eq_lem_4390 h1

private theorem convex_measure_le_lem_1134 {T β Ω L Q : ℝ} {c' : ℕ} (hc : 40 ≤ c') (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_step_hyp_61992 : 0 < Ω)
    (hL : 0 ≤ L) (h1 : L * (β * T) ^ (2 * c') ≤ Q) (h2 : Q ≤ 2 * T ^ c' * Ω) :
    L / Ω ≤ ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_mem_hyp_1064 : (0 : ℝ) < T ^ c' := by positivity
  have hA : T ^ (2 * c') ≤ (β * T) ^ (2 * c') :=
    pow_le_pow_left₀ val_fld_2864.le (by nlinarith) _
  have h_ne_zero_hyp_832 : L * (T ^ c' * T ^ c') ≤ 2 * T ^ c' * Ω := by
    calc L * (T ^ c' * T ^ c') = L * T ^ (2 * c') := by rw [two_mul, pow_add]
      _ ≤ L * (β * T) ^ (2 * c') := mul_le_mul_of_nonneg_left hA hL
      _ ≤ Q := h1
      _ ≤ 2 * T ^ c' * Ω := h2
  have h_le_hyp_14796 : L * T ^ c' ≤ 2 * Ω := by
    have : T ^ c' * (L * T ^ c') ≤ T ^ c' * (2 * Ω) := by nlinarith
    exact le_of_mul_le_mul_left this h_mem_hyp_1064
  have h_le_hyp_12202 : (2 : ℝ) ^ 17 ≤ T ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
  have h_eq_hyp_6070 : 2 * (2 * T) ^ 16 ≤ T ^ c' := by
    calc 2 * (2 * T) ^ 16 = 2 ^ 17 * T ^ 16 := by ring
      _ ≤ T ^ 24 * T ^ 16 := by gcongr
      _ = T ^ 40 := by ring
      _ ≤ T ^ c' := pow_le_pow_right₀ val_fld_5822 hc
  rw [div_le_iff₀ h_step_hyp_61992, show ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 * Ω = Ω / (2 * T) ^ 16 by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_6070 hL]

private theorem exp_le_lem_592 {T S z β M : ℝ} (hT : 100 ≤ T) (hS : 1 ≤ S) (hz : 0 ≤ z) (h_step_hyp_3496 : z ≤ S)
    (val_fld_1558 : S ^ 4 ≤ T) (hβ : 0 < β) (prop_fld_1538 : 0 ≤ M) (hM : M ≤ S * T) :
    2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) ≤ M * β / (2 * S ^ 2) := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have hsq : √T ≤ T := by
    rw [Real.sqrt_le_left val_fld_2864.le]; nlinarith
  have h_le_hyp_7788 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_eq_hyp_322 : √T * M * z * (2 * S ^ 2) ≤ T ^ 4 := by
    calc √T * M * z * (2 * S ^ 2) ≤ T * (S * T) * S * (2 * S ^ 2) := by gcongr
      _ = 2 * S ^ 4 * T ^ 2 := by ring
      _ ≤ 2 * T * T ^ 2 := by gcongr
      _ ≤ T ^ 4 := by nlinarith [pow_pos val_fld_2864 2, pow_pos val_fld_2864 3]
  have hL : 2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) =
      M * β * (√T * M * z / T ^ 4) := by
    field_simp
  have h1 : √T * M * z / T ^ 4 ≤ 1 / (2 * S ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hL]
  calc M * β * (√T * M * z / T ^ 4) ≤ M * β * (1 / (2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * β / (2 * S ^ 2) := by ring

theorem prime_inj_le_lem_2 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (ch : Finset σ) (q' CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (CoreArithmeticNs3504 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
      (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)), MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X'))
        (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω (Q j) (A j) (zmodZmodDef_180 ch X₁ E X')) ≤
      w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X')) (w.primeZmodDef_10 (expDef_66 sc g) Ω (Q j) (A j) X₁ E) +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
  refine ⟨40, fun c' hc' w _ sc g S z hM σ _ _ N a q Ω _ hF J ch q' CoreArithmeticNs3504 _ _ m Q A _ h_step_hyp_55370 h_subset_hyp_48 h_le_hyp_12796 hq'
    X₁ E X' hU j => ?_⟩
  have : NeZero ((Q j : ℕ)) := ⟨(Q j).2.ne_zero⟩
  set X := zmodZmodDef_180 ch X₁ E X' with h_step_hyp_53260
  set W := w.A.toConvexMeasureNs210 with hW
  set t := expDef_66 sc g with ht
  set s := Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A j with hs
  set MatrixLinearNs352 : ℝ := 2 * sc.T with val_fld_6406
  set e0 : ℝ := 1 / MatrixLinearNs352 ^ 3 with he0
  set τ₀ : ℝ := (e0 / MatrixLinearNs352) ^ 4 with h_step_hyp_15398
  have h_le_hyp_10292 : MatrixLinearNs1134 (fun ω k => X k ω) := convex_measure_eq_of_zmod_lem_274 ch X₁ E X' hU
  have h_step_hyp_904 : ∀ k, MatrixLinearNs1134 (X₁ k) := fun k => convex_measure_prop_of_zmod_lem_206 (convex_measure_eq_lem_4390 hU) k
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c' := by omega
  have h_mem_hyp_3552 : sc.T ^ c' ≤ g.β := hM.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_mem_hyp_3552
  have hS1 : 1 ≤ S := by linarith [hM.prop_fld_696, hM.core_arithmetic_le_lem_4808]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by omega)) hM.prop_fld_548
  have val_fld_1558 : S ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.prop_fld_548
  have h_card_lt_hyp_16 : ∀ α, 0 < Ω α := by
    intro α
    rcases Nat.eq_zero_or_pos (Ω α) with h | h
    · have := hF.prop_fld_1414 α
      rw [h, zero_dvd_iff] at this
      exact absurd this (NeZero.ne (q α))
    · exact h
  have hτ : ∀ α ∈ ch, (CoreArithmeticNs3504 α * q' α : ℝ) / Ω α ≤ τ₀ := by
    intro α hα
    exact convex_measure_le_lem_1134 (Q := (q α : ℝ)) hc' hT h_le_hyp_2972 (by exact_mod_cast h_card_lt_hyp_16 α) (by positivity) (hq' α hα)
      (hF.exp_le_fld_12 α)
  have h_le_hyp_13480 : τ₀ ≤ 1 / 2 := by
    have hu0 : 0 ≤ e0 / MatrixLinearNs352 := by positivity
    have hu : e0 / MatrixLinearNs352 ≤ 1 / 2 := by
      rw [he0, val_fld_6406, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ 2 * sc.T by linarith) 3]
    calc τ₀ = (e0 / MatrixLinearNs352) ^ 4 := rfl
      _ ≤ e0 / MatrixLinearNs352 := pow_le_of_le_one hu0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := hu
  have diff_on_diff_exists_lem_8 : ∀ α, Real.log (((Q j : ℕ) : ℝ) * q α) ≤ MatrixLinearNs352 := by
    intro α
    have hP0 : (0 : ℝ) < ((Q j : ℕ) : ℝ) := by exact_mod_cast (Q j).2.pos
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (q α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [Real.log_mul hP0.ne' polynomial_rings_eq_lem_1442.ne']
    have h1 : Real.log ((Q j : ℕ) : ℝ) ≤ sc.T :=
      (Real.log_le_log hP0 (h_step_hyp_55370 j).2).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : Real.log (q α) ≤ sc.T := (hF.log_le_fld_12 α).trans (hM.core_arithmetic_le_lem_4808.trans hST)
    rw [val_fld_6406]; linarith
  have hk : ∀ k ∈ s, dist (IsMvpolyPolyIdealEqZeroPred12 W fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1))
      (IsMvpolyPolyIdealEqZeroPred12 W fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) ≤
      2 * coreArithmeticDef_620 τ₀ MatrixLinearNs352 := by
    intro k hk
    have h_step_hyp_62032 : k.1 ∈ A j := (Finset.mem_filter.1 hk).2
    have h_mem_hyp_1940 : k.1 ∈ ch := h_subset_hyp_48 j h_step_hyp_62032
    have hdvd : (Q j : ℕ) ∣ CoreArithmeticNs3504 k.1 := by
      rw [h_le_hyp_12796 _ h_mem_hyp_1940, primeProdPrimeDef_2]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_step_hyp_62032⟩)
    refine convex_measure_le_of_log_zmod_lem_16 (V := fun ω => ((((X k ω).val : ZMod (Q j : ℕ)), X k ω),
      ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), X₁ k ω))) W ?_ ?_ h_le_hyp_13480 (diff_on_diff_exists_lem_8 k.1)
    · exact convex_measure_eq_lem_3646 (convex_measure_eq_lem_3944 h_le_hyp_10292.1 hU.1) (fun p => ((((p.1 k).val : ZMod (Q j : ℕ)), p.1 k),
        ((((p.2 k).1.val + (p.2 k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (p.2 k).1)))
    · refine le_trans (convex_measure_le_lem_3416 (B := fun ω => X₁ k ω ∈
        (Finset.univ.filter fun x : ZMod (q k.1) => Ω k.1 ≤ x.val % Ω k.1 + CoreArithmeticNs3504 k.1 * q' k.1)) fun ω coeff_ne_zero_of_val_lem => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra h_step_hyp_58940
        apply coeff_ne_zero_of_val_lem
        have := zmod_eq_lem_428 (X₁ k ω) (E k ω) (X' k ω) hdvd (hF.prop_fld_1414 k.1) h_step_hyp_58940
        simp only [X, zmodZmodDef_180, h_mem_hyp_1940, ↓reduceIte]
        exact this
      · refine (PlacedTensorLiouville.Heights.ConvexMeasureNs320.card_le_lem_1070 (h_step_hyp_904 k) _).trans ?_
        refine (card_ne_of_abs_lem (hF.prop_fld_1414 k.1) (h_card_lt_hyp_16 k.1)).trans ?_
        have := hτ k.1 h_mem_hyp_1940
        push_cast at this ⊢
        exact this
  have h_step_hyp_35754 : ∀ k, Loc (fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1)) := fun k =>
    convex_measure_eq_lem_3646 h_le_hyp_10292.1 (fun v => (((v k).val : ZMod (Q j : ℕ)), (v k).val / Ω k.1))
  have h_step_hyp_15234 : ∀ k, Loc (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) :=
    fun k => convex_measure_eq_lem_3646 hU.1 (fun v => ((((v k).1.val + (v k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (v k).1.val / Ω k.1))
  have hx0 : (w.core_arithmetic_eq_lem_2 N t Ω (Q j) (A j) X).integrable_integral_eq_of_tendsto_lem = 0 :=
    w.artin_galois_eq_zero_lem_582 s (fun _ => t.toNNReal) _ (fun k _ => combinatorics_graph_eq_zero_lem_344 W (h_step_hyp_35754 k))
  have h_log_height_le_hyp_4 : (w.primeZmodDef_10 t Ω (Q j) (A j) X₁ E).integrable_integral_eq_of_tendsto_lem = 0 :=
    w.artin_galois_eq_zero_lem_582 s (fun _ => t.toNNReal) _ (fun k _ => combinatorics_graph_eq_zero_lem_344 W (h_step_hyp_15234 k))
  have hy0 : (w.zmodDef_132 N J X).integrable_integral_eq_of_tendsto_lem = 0 := by
    have : w.zmodDef_132 N J X = w.IsZmodZmodEqPred12 (fun k : σ × Fin N => J k.1) (fun _ => 1) X := by
      simp only [CombinatoricsGraphNs232.zmodDef_132, CombinatoricsGraphNs232.IsZmodZmodEqPred12, CombinatoricsGraphNs232.IsZmodEqPred2, one_smul]
    rw [this]
    exact w.combinatorics_graph_eq_zero_of_zmod_lem_8 _ _ h_le_hyp_10292
  have h_step_hyp_33700 : norm_integral_eq_of_measurable_lem (w.zmodDef_132 N J X) ≤ 2 * √sc.T * (Fintype.card (σ × Fin N) : ℝ) :=
    card_le_lem_100 w sc (fun k : σ × Fin N => J k.1) X h_le_hyp_10292
  have h_le_hyp_176 : 0 ≤ coreArithmeticDef_620 τ₀ MatrixLinearNs352 := Real.sqrt_nonneg _
  have hdist : dist (w.core_arithmetic_eq_lem_2 N t Ω (Q j) (A j) X) (w.primeZmodDef_10 t Ω (Q j) (A j) X₁ E) ≤
      (Fintype.card (σ × Fin N) : ℝ) * ((t.toNNReal : ℝ) * (2 * coreArithmeticDef_620 τ₀ MatrixLinearNs352)) := by
    unfold CombinatoricsGraphNs232.core_arithmetic_eq_lem_2 CombinatoricsGraphNs232.primeZmodDef_10
    refine (sum_le_lem_206 _ _ _).trans ((Finset.sum_le_sum (g := fun _ => (t.toNNReal : ℝ) * (2 * coreArithmeticDef_620 τ₀ MatrixLinearNs352)) fun k matrix_linear_exists_of_surj_lem => ?_).trans ?_)
    · exact (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _).le.trans (mul_le_mul_of_nonneg_left (hk k matrix_linear_exists_of_surj_lem) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_univ _
  have h_step_hyp_30140 : coreArithmeticDef_620 τ₀ MatrixLinearNs352 ≤ 2 * e0 / MatrixLinearNs352 :=
    convex_measure_le_lem_2466 (by rw [val_fld_6406]; linarith) (by positivity)
      (by rw [he0]; exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by rw [val_fld_6406]; linarith) (by norm_num))) (by positivity) le_rfl
  have hl := abs_le_lem_1186 (w.A.pl (Q j)) hy0 hy0 hx0 h_log_height_le_hyp_4
  rw [dist_self, zero_mul, add_zero] at hl
  have hlt := (abs_le.1 hl).2
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [ht, expDef_66]; have := g.val_fld_5168; positivity
  have h_norm_le_hyp_118 : (t.toNNReal : ℝ) ≤ 2 * z * g.β := by
    rw [Real.coe_toNNReal _ matrix_linear_exists_lem_1318, ht, expDef_66]
    have hn : (sc.n : ℝ) ≤ z := hM.inj_le_lem_42
    have := g.val_fld_5168
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn this.le) hM.exp_le_of_log_lem_10 (Real.exp_pos _).le
            (mul_nonneg (by linarith [hM.prop_fld_696]) this.le)
      _ = 2 * z * g.β := by ring
  have prop_fld_1538 : (Fintype.card (σ × Fin N) : ℝ) = ((Fintype.card σ * N : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_step_hyp_39898 : ((Fintype.card σ * N : ℕ) : ℝ) ≤ S * sc.T := by
    push_cast
    have hN : (N : ℝ) ≤ sc.T := hF.exp_le_lem_612.trans (by
      calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    exact mul_le_mul hF.card_le hN (by positivity) (by linarith)
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (w.zmodDef_132 N J X) * dist (w.core_arithmetic_eq_lem_2 N t Ω (Q j) (A j) X) (w.primeZmodDef_10 t Ω (Q j) (A j) X₁ E) ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
    rw [prop_fld_1538] at h_step_hyp_33700 hdist
    refine (mul_le_mul h_step_hyp_33700 hdist dist_nonneg (by positivity)).trans ?_
    refine le_trans ?_ (exp_le_lem_592 hT hS1 (by linarith [hM.prop_fld_696]) hM.core_arithmetic_le_lem_4808 val_fld_1558 g.val_fld_5168 (by positivity) h_step_hyp_39898)
    have hf2 : 2 * coreArithmeticDef_620 τ₀ MatrixLinearNs352 ≤ 2 * (2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T)) := by
      have : 2 * e0 / MatrixLinearNs352 = 2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T) := by rw [he0, val_fld_6406]
      linarith
    gcongr
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM.prop_fld_696])) g.val_fld_5168.le
  unfold CombinatoricsGraphNs232.IsZmodPrimeEqPred at hlt ⊢
  linarith

end ArtinDedekindLSeries
