module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs1602

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem convex_measure_le_lem_4132 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem convex_measure_le_lem_3920 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_union_le _ _

private theorem convex_measure_eq_of_zmod_lem_614 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : towerBound → ∀ α, ZMod (q α)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (α : τ) : MatrixLinearNs1134 fun o => Z o α := by
  have hb : CoreArithmeticNs118 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    convex_measure_prop_of_surj_lem_8 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact IsConvexMeasureExistsPred82.comp hb

private theorem card_le_of_zmod_lem_36 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ComplexAnalyticNs196.card_abs_prod_le_lem P ≤ (s.card : ℝ) / n := by
  classical
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem convex_measure_le_lem_2800 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    artinGaloisDef_72 (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have prop_fld_1538 : 0 < M := by linarith
  unfold artinGaloisDef_72
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul prop_fld_1538.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have matrix_linear_eq_lem_9940 : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one prop_fld_1538]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have matrix_linear_eq_lem_662 : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [matrix_linear_eq_lem_662]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem convex_measure_ne_of_abs_lem {σ : Type} [Fintype σ] [DecidableEq σ] {Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (π : Pl) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo π) ≤ Q (e.up π)) {B : towerBound → Box Q} (hB : MatrixLinearNs1134 B) :
    card_abs_prod_le_lem (fun o => ((e.wittSubspaceDef_454 u (B o) (e.up π)).val : ℤ) ≠
      ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_mem_hyp_1758 : MatrixLinearNs1134 fun o => B o (e.up π) := convex_measure_eq_of_zmod_lem_614 hB _
  have h_eq_hyp_3954 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) ≤ K⁻¹ := by
    push_cast
    have h_eq_hyp_1326 : (u.natAbs : ℝ) * Q (e.lo π) * K ≤ Q (e.up π) := by
      calc (u.natAbs : ℝ) * Q (e.lo π) * K ≤ H * Q (e.lo π) * K := by gcongr
        _ = H * K * Q (e.lo π) := by ring
        _ ≤ Q (e.up π) := hQ
    rw [div_le_iff₀ h_eq_hyp_3954]
    have := mul_le_mul_of_nonneg_right h_eq_hyp_1326 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up π) ≤ (Z (e.up π)).val + m * Q (e.lo π)) →
        ((e.wittSubspaceDef_454 (m : ℤ) Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by
      intro Z IsConvexMeasureExistsPred82
      rw [not_le] at IsConvexMeasureExistsPred82
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_step_hyp_62116 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up π)).val + m * (Z (e.lo π)).val < Q (e.up π) := by linarith
      rw [e.zmod_eq_lem_522]
      have hc : Z (e.up π) + ((((m : ℤ) * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val + m * (Z (e.lo π)).val : ℕ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ card_abs_prod_le_lem (fun o => Q (e.up π) ≤ (B o (e.up π)).val + m * Q (e.lo π)) :=
          convex_measure_le_lem_4132 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ComplexAnalyticNs196.card_abs_prod_le_lem (fun y : ZMod (Q (e.up π)) => Q (e.up π) ≤ y.val + m * Q (e.lo π)) :=
          CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_mem_hyp_1758 (fun y => Q (e.up π) ≤ y.val + m * Q (e.lo π))
      _ ≤ ((Finset.Ico (Q (e.up π) - m * Q (e.lo π)) (Q (e.up π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          card_le_of_zmod_lem_36 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up π)).val < m * Q (e.lo π)) →
        ((e.wittSubspaceDef_454 u Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
      intro Z IsConvexMeasureExistsPred82
      rw [not_lt] at IsConvexMeasureExistsPred82
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_step_hyp_62116 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have polynomial_rings_eq_lem_3176 : (Z (e.up π)).val < Q (e.up π) := ZMod.val_lt _
      rw [e.zmod_eq_lem_522]
      have hc : Z (e.up π) + (((u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo π)).val : ℕ) : ℤ) ≤ ((Z (e.up π)).val : ℤ) := by exact_mod_cast h_step_hyp_62116.trans IsConvexMeasureExistsPred82
        push_cast at this
        linarith
      have hhi : ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) < (Q (e.up π) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by positivity
        have h2 : ((Z (e.up π)).val : ℤ) < (Q (e.up π) : ℤ) := by exact_mod_cast polynomial_rings_eq_lem_3176
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_eq_hyp_9392 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ card_abs_prod_le_lem (fun o => (B o (e.up π)).val < m * Q (e.lo π)) :=
          convex_measure_le_lem_4132 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ComplexAnalyticNs196.card_abs_prod_le_lem (fun y : ZMod (Q (e.up π)) => y.val < m * Q (e.lo π)) :=
          CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_mem_hyp_1758 (fun y => y.val < m * Q (e.lo π))
      _ ≤ ((Finset.range (m * Q (e.lo π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          card_le_of_zmod_lem_36 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Finset.card_range, h_eq_hyp_9392]
      _ ≤ K⁻¹ := hfin

theorem convex_measure_eq_of_zmod_lem_98 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : towerBound → ∀ α, ZMod (q α)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (α : τ) : MatrixLinearNs1134 fun o => Z o α :=
  convex_measure_eq_of_zmod_lem_614 IsConvexMeasureExistsPred82 α

variable {Pl h_step_hyp_49496 σ : Type}

theorem convex_measure_eq_lem_3108 [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (u : ℤ) {B : towerBound → Box Q} (hB : MatrixLinearNs1134 B) (α : σ) : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (B o) α :=
  convex_measure_eq_of_zmod_lem_614 (PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) B hB) α

theorem convex_measure_eq_lem_6248 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (π : Pl) : ¬ e.IsSchemesCurvesEqPred360 (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem convex_measure_eq_lem_4528 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (j : h_step_hyp_49496) : ¬ e.IsSchemesCurvesEqPred360 (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem convex_measure_prop_of_zmod_lem_272 {m : ℕ} [NeZero m] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (u : ℤ) (X : σ → ZMod m) (π : Pl) :
    e.wittSubspaceDef_454 (q := fun _ => m) u X (e.up π) = X (e.up π) + (u : ZMod m) * X (e.lo π) := by
  rw [e.zmod_eq_lem_522]
  push_cast
  simp

theorem convex_measure_eq_of_abs_zmod_lem [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hu : (|u| : ℝ) ≤ H)
    (hQ : ∀ π, H * K * Q (e.lo π) ≤ Q (e.up π)) {B : towerBound → Box Q} (hB : MatrixLinearNs1134 B) {E : σ → towerBound → ZMod m}
    (hE : CombinatoricsGraphNs150 τ E (fun α => core_arithmetic_iff_lem_206 fun o => B o α)) :
    MatrixLinearNs1134 (fun o α => e.wittSubspaceDef_454 (q := fun _ => m) u (fun β => E β o) α) ∧
      ∀ α, card_abs_prod_le_lem (fun o => e.wittSubspaceDef_454 (q := fun _ => m) u (fun β => E β o) α ≠
        matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => e.wittSubspaceDef_454 u (B o) α) o) ≤ 2 * τ + K⁻¹ := by
  classical
  refine ⟨PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 (q := fun _ => m) u) (fun o β => E β o) hE.1,
    fun α => ?_⟩
  have hK' : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  by_cases mvpoly_poly_ideal_exists_lem_42 : e.IsSchemesCurvesEqPred360 α
  · obtain ⟨π, rfl⟩ := mvpoly_poly_ideal_exists_lem_42
    calc _ ≤ card_abs_prod_le_lem (fun o => (E (e.up π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.up π)) o ∨
              E (e.lo π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.lo π)) o) ∨
              ((e.wittSubspaceDef_454 u (B o) (e.up π)).val : ℤ) ≠
                ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) := by
          refine convex_measure_le_lem_4132 fun o h => ?_
          by_contra hn
          simp only [not_or, not_not] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          apply h
          rw [convex_measure_prop_of_zmod_lem_272]
          simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206] at h1 h2 ⊢
          rw [h1, h2, h3]
          push_cast
          ring
      _ ≤ (τ + τ) + K⁻¹ :=
          (convex_measure_le_lem_3920 _ _).trans (add_le_add ((convex_measure_le_lem_3920 _ _).trans (add_le_add (hE.2 _) (hE.2 _)))
            (convex_measure_ne_of_abs_lem e π hK hu (hQ π) hB))
      _ = 2 * τ + K⁻¹ := by ring
  · have h1 : ∀ o, e.wittSubspaceDef_454 (q := fun _ => m) u (fun β => E β o) α = E α o := fun o =>
      e.core_arithmetic_eq_lem_1172 u _ α mvpoly_poly_ideal_exists_lem_42
    have h2 : (fun o => e.wittSubspaceDef_454 u (B o) α) = fun o => B o α :=
      funext fun o => e.core_arithmetic_eq_lem_1172 u _ α mvpoly_poly_ideal_exists_lem_42
    simp only [h1, h2]
    linarith [hE.2 α]

theorem sum_le_lem_600 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

section Flat

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {𝒦 : Set W.M.F}

theorem convex_measure_eq_lem_4322 (h : CoreArithmeticNs488 𝒦) {A C : Type} [Fintype A] [Fintype C] (g : A ⊕ C → W.M.F)
    (hg : ∀ x, g x ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ g = core_arithmetic_prop_lem_1546 Finset.univ (fun a => g (Sum.inl a)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun c => g (Sum.inr c)) := by
  classical
  have hU : (Finset.univ : Finset (A ⊕ C)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : A ↪ A ⊕ C))
      (Finset.univ.map (Function.Embedding.inr : C ↪ A ⊕ C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hx'
    exact Sum.inr_ne_inl hc
  rw [hU, AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_of_disjoint_lem_16 h hd (fun x _ => hg x),
    CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h _ (fun x _ => hg _), CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h _ (fun x _ => hg _)]
  rfl

theorem convex_measure_eq_lem_4488 (h : CoreArithmeticNs488 𝒦) (u : Fin 2 → W.M.F) (hu : ∀ i, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [hU, AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_1934 h (by decide) (fun i _ => hu i)]
  congr 1
  unfold core_arithmetic_prop_lem_1546
  simp

theorem convex_measure_eq_lem_5668 (h : CoreArithmeticNs488 𝒦) {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (f : σ → W.M.F) (hf : ∀ α, f α ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ f =
      core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i)))) := by
  classical
  have h1 : core_arithmetic_prop_lem_1546 Finset.univ f = core_arithmetic_prop_lem_1546 Finset.univ (fun x => f (e x)) := by
    rw [← Finset.map_univ_equiv e, CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h e.toEmbedding (fun i _ => hf _)]
    rfl
  have hmem : ∀ x, Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i))) x ∈ 𝒦 := by
    intro x
    cases x with
    | inl π => exact h.box _ (hf _) _ (hf _)
    | inr i => exact hf _
  rw [h1, convex_measure_eq_lem_4322 h _ (fun x => hf _), convex_measure_eq_lem_4322 h _ hmem]
  congr 1
  rw [← Finset.univ_product_univ, AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_6858 h _ _ (fun q => hf _)]
  refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun π _ => ?_
  rw [convex_measure_eq_lem_4488 h _ (fun i => hf _)]
  rfl

end Flat

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs1602
