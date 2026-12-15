module
public import Proofs.CoreArithmetic.CoreArithmeticNs980CoreArithmetic200
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
open NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Fintype (card)

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

private theorem polynomial_rings_prop_lem_1960 {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : CoreArithmeticNs62 K F} {e e' : ℕ}
    (h : e ≤ e') (hz : IsWittSubspaceMemPred14 e' y z) : IsWittSubspaceMemPred14 e y z := fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [CoreArithmeticNs62.val, hx]

private theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]; exact map_zero z.φ

private theorem matrix_linear_ne_zero_lem_568 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K}
    (h : z.val x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (artin_galois_eq_zero_lem_6 z)

private theorem abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, artin_galois_eq_zero_lem_6, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hx', ← map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : z.A) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [h1, map_one]

private theorem core_arithmetic_eq_lem_23532 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {M N : ℕ} (hM : w (M.factorial : F) = 1) (hN : 0 < N) (hNM : N ≤ M) : w (N : F) = 1 := by
  have hle : ∀ n : ℕ, w (n : F) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
  have hmul : w (N : F) * w (k : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, ← hk, hM]
  refine le_antisymm (hle N) ?_
  nlinarith [hle k, w.nonneg (k : F), w.nonneg (N : F)]

private theorem polynomial_rings_le_lem_1194 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : 0 ≤ matrixLinearDef_886 w n := by
  unfold matrixLinearDef_886; split_ifs <;> positivity

private theorem core_arithmetic_le_lem_1970 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {m n : ℕ} (h : m ≤ n) :
    matrixLinearDef_886 w m ≤ matrixLinearDef_886 w n := by
  unfold matrixLinearDef_886; split_ifs
  · exact le_rfl
  · exact_mod_cast h

private theorem core_arithmetic_prop_lem_2416 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (matrix_eq_zero_lem_168 : CoreArithmeticNs1744 G^[4]) {E : ArtinGaloisNs758}
    {g s : ℕ} {D : Fin s → Derivation ℚ E.K E.K} {τ : Fin s → E.K} (b : Fin s) {f : E.K} (h_le_hyp_5570 : card E.τ ≤ g)
    (hs : s ≤ g) (hD : ∀ a i, AlgOfSize g E.y (D a (E.y i))) (hτ : ∀ a, AlgOfSize (G g) E.y (τ a))
    (hf : AlgOfSize (G g) E.y f) :
    AlgOfSize (G^[6] g) E.y (coreArithmeticDef_200 D τ b f) ∧ AlgOfSize (G^[7] g) E.y (coreArithmeticDef_200 D τ b f)⁻¹ := by
  have hg : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have h_step_hyp_5298 : ∀ u : Fin s → E.K, (∀ a, AlgOfSize (G g) E.y (u a)) →
      AlgOfSize (G^[5] g) E.y (abelianHeightsDef_608 D u) ∧ AlgOfSize (G^[5] g) E.y (abelianHeightsDef_608 D u)⁻¹ := fun u hu =>
    matrix_eq_zero_lem_168 E (G g) s D u (h_le_hyp_5570.trans hg) (hs.trans hg) (fun a i => artin_galois_prop_lem_3028 hg (hD a i)) hu
  have mvpoly_poly_ideal_exists_lem_42 : ∀ a, AlgOfSize (G g) E.y (Function.update τ b f a) := by
    intro a
    rcases eq_or_ne a b with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hτ a
  have core_arithmetic_eq_lem_18972 : G^[6] g = G (G^[5] g) := Function.iterate_succ_apply' G 5 g
  have h_eq_hyp_5750 : G^[7] g = G (G^[6] g) := Function.iterate_succ_apply' G 6 g
  have hρ : AlgOfSize (G^[6] g) E.y (coreArithmeticDef_200 D τ b f) := by
    rw [coreArithmeticDef_200, div_eq_mul_inv, core_arithmetic_eq_lem_18972]
    exact (hL.1 E (G^[5] g) _ _ (h_step_hyp_5298 _ mvpoly_poly_ideal_exists_lem_42).1 (h_step_hyp_5298 τ hτ).2).2.1
  exact ⟨hρ, by rw [h_eq_hyp_5750]; exact (hL.1 E _ _ _ hρ hρ).2.2.2.1⟩

theorem core_arithmetic_le_lem_2264 : IsCoreArithmeticEqPred1586 := by
  intro G hG hL hC h_mem_hyp_3372 h_step_hyp_58062 matrix_eq_zero_lem_168 E g s γ _ c D τ b hc hs hD hτ h_mem_hyp_3202 F _ _ z w hz hzJ h_step_hyp_7160 x h_eq_hyp_1800 hx
  have hg : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have hA : ∀ {i : ℕ} {f : E.K}, i ≤ 12 → AlgOfSize (G^[i] g) E.y f → f ∈ z.A := fun hi hf =>
    hz _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 hi le_rfl) hf)
  have hsize := fun f (hf : AlgOfSize (G g) E.y f) =>
    core_arithmetic_prop_lem_2416 hG hL matrix_eq_zero_lem_168 b hc.1 hs hD (fun a => (hτ a).2) hf
  obtain ⟨hρ, h_integrable_hyp_104⟩ := hsize x (artin_galois_prop_lem_3028 hg hx)
  have h_le_hyp_9082 : coreArithmeticDef_200 D τ b x ∈ z.A := hA (by norm_num) hρ
  have h_mem_hyp_790 : (coreArithmeticDef_200 D τ b x)⁻¹ ∈ z.A := hA (by norm_num) h_integrable_hyp_104
  let S : Set E.K := {f | f ∈ gen c ∧ AlgOfSize (G g) E.y f}
  have hS : ∀ f : S, f.1 ∈ gen c ∧ AlgOfSize (G g) E.y f.1 := fun f => f.2
  have h_eq_hyp_1094 := hC E (G g) (hc.1.trans hg)
  have h_finite_hyp_166 : S.Finite := h_eq_hyp_1094.1.subset fun f hf => hf.2
  let _ : Fintype S := h_finite_hyp_166.fintype
  have h_card_le_hyp_104 : card S ≤ G^[2] g := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun f hf => hf.2) h_eq_hyp_1094.1).trans h_eq_hyp_1094.2
  have h7 : ∀ {i : ℕ}, i ≤ 7 → G^[i] g ≤ G^[7] g := fun hi => hG.core_arithmetic_le_lem_2330 hi le_rfl
  have h_le_hyp_5570 : card E.τ ≤ G^[7] g := hc.1.trans (hG.core_arithmetic_le_lem_262 7 g)
  have h_eq_hyp_4880 : ∀ f : S, AlgOfSize (G^[7] g) E.y (coreArithmeticDef_200 D τ b f) := fun f =>
    artin_galois_prop_lem_3028 (h7 (by norm_num)) (hsize f.1 (hS f).2).1
  have witt_subspace_eq_lem_2668 : G^[8] g = G (G^[7] g) := Function.iterate_succ_apply' G 7 g
  have hgen : IsWittSubspaceMemPred14 (G (G^[7] g)) E.y z := by
    rw [← witt_subspace_eq_lem_2668]; exact polynomial_rings_prop_lem_1960 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) hz
  have h_abs_le_hyp_192 : ∀ {N : ℕ}, N ≤ G (G^[7] g) → N ≤ G^[12] g := fun h =>
    h.trans (by rw [← witt_subspace_eq_lem_2668]; exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have zmodDef_48 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      ∀ strict : Prop, (∀ f : S, IsValLePred16 O strict (algebraMap E.K _ (coreArithmeticDef_200 D τ b f)) (algebraMap E.K _ f)) →
        IsValLePred16 O strict (algebraMap E.K _ (coreArithmeticDef_200 D τ b x)) (algebraMap E.K _ x) :=
    fun O hO strict h => h_step_hyp_58062 E g s γ c D τ b hc h_mem_hyp_3202 O hO strict
      (fun f hf matrix_eq_lem_1888 => h ⟨f, (⟨hf, matrix_eq_lem_1888⟩ : f ∈ gen c ∧ AlgOfSize (G g) E.y f)⟩) x h_eq_hyp_1800 hx
  have finrank_card_le_lem_54 : ∃ N : ℕ, 0 < N ∧ N ≤ G^[12] g ∧
      w (N : F) * w (z.val (coreArithmeticDef_200 D τ b x)) ≤ matrixLinearDef_886 w (G^[12] g) := by
    by_cases h0 : z.val (coreArithmeticDef_200 D τ b x) = 0
    · refine ⟨1, one_pos, by have := hG.artin_galois_le_lem_3310 12 g; omega, ?_⟩
      rw [h0, map_zero, mul_zero]; exact polynomial_rings_le_lem_1194 w _
    have coeff_ne_zero_of_val_lem : coreArithmeticDef_200 D τ b x ≠ 0 := matrix_linear_ne_zero_lem_568 z h0
    have hr0 : algebraMap E.K (AlgebraicClosure E.K) (coreArithmeticDef_200 D τ b x) ≠ 0 := (map_ne_zero _).2 coeff_ne_zero_of_val_lem
    obtain ⟨N, hN, val_fld_4070, k, hk⟩ := h_mem_hyp_3372 E (G^[7] g) S Unit (fun f => coreArithmeticDef_200 D τ b f)
      (fun _ => (coreArithmeticDef_200 D τ b x)⁻¹)
      ⟨h_le_hyp_5570, h_card_le_hyp_104.trans (h7 (by norm_num)), h_eq_hyp_4880⟩
      ⟨h_le_hyp_5570, by rw [Fintype.card_unit]; have := hG.artin_galois_le_lem_3310 7 g; omega, fun _ => h_integrable_hyp_104⟩
      (fun O hO ha => ⟨(), by
        have hr := (zmodDef_48 O hO False fun f => ⟨(O.valuation_le_one_iff _).2 (ha f), fun h => h.elim⟩).1
        rw [map_inv₀]
        exact (O.valuation.one_le_val_iff (inv_ne_zero hr0)).2 (by rwa [inv_inv])⟩)
      F z w hgen (fun f => (h_step_hyp_7160 f.1 (hS f).1 (hS f).2).1)
    rw [abs_ne_zero_lem z h_le_hyp_9082 h_mem_hyp_790, map_inv₀] at hk
    have hpos : 0 < w (z.val (coreArithmeticDef_200 D τ b x)) := w.pos h0
    refine ⟨N, val_fld_4070, h_abs_le_hyp_192 hN, ?_⟩
    calc w (N : F) * w (z.val (coreArithmeticDef_200 D τ b x))
        ≤ matrixLinearDef_886 w (G (G^[7] g)) * (w (z.val (coreArithmeticDef_200 D τ b x)))⁻¹ * w (z.val (coreArithmeticDef_200 D τ b x)) :=
          mul_le_mul_of_nonneg_right hk hpos.le
      _ = matrixLinearDef_886 w (G (G^[7] g)) := inv_mul_cancel_right₀ hpos.ne' _
      _ ≤ matrixLinearDef_886 w (G^[12] g) := core_arithmetic_le_lem_1970 w (h_abs_le_hyp_192 le_rfl)
  refine ⟨finrank_card_le_lem_54, fun hna hfac hx1 hτ1 => ?_⟩
  have hs1 : ∀ n : ℝ, matrixLinearDef_886 w n = 1 := fun n => by simp [matrixLinearDef_886, hna]
  obtain ⟨N, val_fld_4070, hNM, h_deg_tot_deg_le_hyp⟩ := finrank_card_le_lem_54
  rw [hs1, core_arithmetic_eq_lem_23532 w hna hfac val_fld_4070 hNM, one_mul] at h_deg_tot_deg_le_hyp
  refine lt_of_le_of_ne h_deg_tot_deg_le_hyp fun h_le_hyp_10326 => ?_
  have coeff_ne_zero_of_val_lem : coreArithmeticDef_200 D τ b x ≠ 0 :=
    matrix_linear_ne_zero_lem_568 z fun h => by rw [h, map_zero] at h_le_hyp_10326; exact zero_ne_one h_le_hyp_10326
  have h_step_hyp_18298 : x ≠ 0 := matrix_linear_ne_zero_lem_568 z fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hxA : x ∈ z.A := hA (i := 0) (by norm_num) hx
  have hxi : AlgOfSize (G g) E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have h_mem_hyp_786 : x⁻¹ ∈ z.A := hA (i := 1) (by norm_num) hxi
  have hfi : ∀ f : S, AlgOfSize (G^[2] g) E.y (f : E.K)⁻¹ := fun f =>
    (hL.1 E (G g) f f (hS f).2 (hS f).2).2.2.2.1
  let a : S ⊕ Unit ⊕ Unit ⊕ Unit → E.K := Sum.elim (fun f => coreArithmeticDef_200 D τ b f)
    (Sum.elim (fun _ => x) (Sum.elim (fun _ => x⁻¹) fun _ => (coreArithmeticDef_200 D τ b x)⁻¹))
  let small : S → E.K := fun f =>
    if w (z.val f) = 1 then coreArithmeticDef_200 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹
  have hFa : E.ConvexMeasureNs1988 (G^[7] g) a := by
    refine ⟨h_le_hyp_5570, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit]
      have h3 := hG.artin_galois_le_lem_3310 3 g
      have := hG.log_le_lem_14 (i := 3) (x := card S) (y := 3) (h_card_le_hyp_104.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
        (by omega)
      have h4 : G^[3 + 1] g ≤ G^[7] g := h7 (by norm_num)
      omega
    · rintro (f | _ | _ | _)
      · exact h_eq_hyp_4880 f
      · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 7 g) hx
      · exact artin_galois_prop_lem_3028 (h7 (i := 1) (by norm_num)) hxi
      · exact h_integrable_hyp_104
  have h_step_hyp_11026 : E.ConvexMeasureNs1988 (G^[7] g) small := by
    refine ⟨h_le_hyp_5570, h_card_le_hyp_104.trans (h7 (by norm_num)), fun f => ?_⟩
    show AlgOfSize (G^[7] g) E.y
      (if w (z.val f) = 1 then coreArithmeticDef_200 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)
    split_ifs
    · exact h_eq_hyp_4880 f
    · exact artin_galois_prop_lem_3028 (h7 (i := 1) (by norm_num)) (hS f).2
    · exact artin_galois_prop_lem_3028 (h7 (by norm_num)) (hfi f)
  have h_step_hyp_28564 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (small k)) := by
    intro O hO ha
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have hmem : ∀ i, O.valuation (algebraMap E.K _ (a i)) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (ha i)
    have hxv : O.valuation (algebraMap E.K _ x) = 1 := by
      refine le_antisymm (hmem (.inr (.inl ()))) ((O.valuation.one_le_val_iff ((map_ne_zero _).2 h_step_hyp_18298)).2 ?_)
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inl ())))
    have h_eq_hyp_736 : 1 ≤ O.valuation (algebraMap E.K _ (coreArithmeticDef_200 D τ b x)) := by
      refine (O.valuation.one_le_val_iff ((map_ne_zero _).2 coeff_ne_zero_of_val_lem)).2 ?_
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inr ())))
    have hunit : ∀ f : S, IsValLePred16 O True (algebraMap E.K _ (coreArithmeticDef_200 D τ b f)) (algebraMap E.K _ f) := by
      intro f
      refine ⟨hmem (.inl f), fun _ hf1 => ?_⟩
      have hk : O.valuation (algebraMap E.K _
          (if w (z.val f) = 1 then coreArithmeticDef_200 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)) < 1 :=
        core_arithmetic_eq_lem_7230 f
      split_ifs at hk
      · exact hk
      · exact absurd hf1 hk.ne
      · rw [map_inv₀, map_inv₀, hf1, inv_one] at hk; exact absurd hk (lt_irrefl 1)
    exact absurd h_eq_hyp_736 (not_le.2 ((zmodDef_48 O hO True hunit).2 trivial hxv))
  have hwa : ∀ i, w (z.val (a i)) ≤ 1 := by
    rintro (f | _ | _ | _)
    · exact (h_step_hyp_7160 f.1 (hS f).1 (hS f).2).1
    · exact hx1.le
    · show w (z.val x⁻¹) ≤ 1
      rw [abs_ne_zero_lem z hxA h_mem_hyp_786, map_inv₀, hx1, inv_one]
    · show w (z.val (coreArithmeticDef_200 D τ b x)⁻¹) ≤ 1
      rw [abs_ne_zero_lem z h_le_hyp_9082 h_mem_hyp_790, map_inv₀, h_le_hyp_10326, inv_one]
  obtain ⟨N', hN', h_step_hyp_43518, k, hk⟩ := h_mem_hyp_3372 E (G^[7] g) _ S a small hFa h_step_hyp_11026 h_step_hyp_28564 F z w hgen hwa
  rw [hs1, core_arithmetic_eq_lem_23532 w hna hfac h_step_hyp_43518 (h_abs_le_hyp_192 hN'), one_mul] at hk
  have hlt : w (z.val (small k)) < 1 := by
    show w (z.val
      (if w (z.val k) = 1 then coreArithmeticDef_200 D τ b k else if w (z.val k) < 1 then k else (k : E.K)⁻¹)) < 1
    split_ifs with h1 h2
    · exact (h_step_hyp_7160 k.1 (hS k).1 (hS k).2).2 h1 hτ1
    · exact h2
    · rw [abs_ne_zero_lem z (hA (i := 1) (by norm_num) (hS k).2) (hA (by norm_num) (hfi k)), map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))
  exact absurd hk (not_le.2 hlt)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
