import Proofs.WittSubspace.WittSubspaceNs696Kappa3
import Proofs.WittSubspace.WittSubspaceNs696DiscrAbsLe
import Proofs.WittSubspace.WittSubspaceNs696LogExpSqrt
import Proofs.WittSubspace.WittSubspaceNs696FinPlaceLe

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2

namespace WittSubspaceNs116

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_le_of_inf_place_lem_18 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem inf_place_exp_le_lem (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem exp_le_of_inf_place_lem_6 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (WittSubspaceNs70.logHeightFinrankDef_2 x) := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (inf_place_exp_le_lem w _).trans (le_max_right _ _)

theorem witt_subspace_le_of_inf_place_exp_lem (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : WittSubspaceNs70.logHeightFinrankDef_2 x ≤ A := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  have hh := witt_subspace_le_of_inf_place_lem_18 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

theorem schemes_curves_le_lem_34 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem inf_place_le_lem_14 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
theorem padic_norm_ideal_eq_of_fin_place_ideal_norm_lem (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
theorem witt_subspace_eq_zero_of_inf_place_lem_2 {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem witt_subspace_not_of_inf_place_lem (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have has_deriv_eq_lem_62 : (0 : ℝ) < 2 * d + 2 := by positivity
  have matrix_linear_iff_lem_194 : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have polynomial_rings_eq_lem_1442 : 0 < q := div_pos hm has_deriv_eq_lem_62
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, padic_norm_ideal_eq_of_fin_place_ideal_norm_lem]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := inf_place_le_lem_14 w _ _
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have h_le_hyp_8348 : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have h_eq_hyp_6180 : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := inf_place_le_lem_14 w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, padic_norm_ideal_eq_of_fin_place_ideal_norm_lem]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem log_sum_ne_zero_lem (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ combinatoricsGraphDef_306 : ℕ, combinatoricsGraphDef_306 ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + combinatoricsGraphDef_306 * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (witt_subspace_not_of_inf_place_lem w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (witt_subspace_not_of_inf_place_lem w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have h_card_hyp_8 : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨combinatoricsGraphDef_306, h_le_hyp_10940, h_lt_hyp_728⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨combinatoricsGraphDef_306, by simpa [Nat.lt_succ_iff] using h_le_hyp_10940, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact h_lt_hyp_728 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_le_hyp_10940, hlt⟩⟩)

theorem witt_subspace_le_of_inf_place_finrank_lem (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (h_log_height_hyp_38 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) core_arithmetic_exists_lem_828) (sub_nonneg.2 h_log_height_hyp_38)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
theorem witt_subspace_lt_of_inf_place_lem_14 (w : InfinitePlace F) (x : Fin 2 → F) : infiniteNorm w x = max (w (x 0)) (w (x 1)) := by
  unfold infiniteNorm
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem core_arithmetic_exists_lem_1188 (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F
            : ℝ)|))) ∧
      (d : ℝ) * affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with h_step_hyp_53260
  have h_eq_hyp_3212 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => h_eq_hyp_3212 (by simpa [h_step_hyp_53260] using congrFun h 0)
  obtain ⟨μ, hμ, hint, mvpoly_poly_ideal_exists_lem_42, hfin⟩ := witt_subspace_eq_lem_1466 2 d F hd X hX
  have hC : ((kappa36 d : ℕ) : ℝ) = 2 * d + 2 := by simp [kappa36]
  rw [hC] at mvpoly_poly_ideal_exists_lem_42 hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have h_ne_zero_hyp_1816 : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have h_mem_hyp_2608 : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ h_eq_hyp_3212 h1
  have mvpoly_poly_tot_deg_le_lem_206 := NumberField.absNorm_mul_finprod_finitePlace_eq_one h_mem_hyp_2608
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with h_step_hyp_57466
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finiteNorm v (μ • X) with h_step_hyp_50862
  have h_eq_hyp_7744 : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [h_step_hyp_50862]
    congr 1
    funext v
    unfold finiteNorm
    rw [← hY]
  rw [h_eq_hyp_7744] at mvpoly_poly_tot_deg_le_lem_206
  have hP0 : 0 ≤ P := finprod_nonneg fun v => WittSubspaceNs202.inf_place_le_of_fin_place_lem_6 v _
  have val_fld_4070 : N ≠ 0 := by
    intro h
    rw [h] at mvpoly_poly_tot_deg_le_lem_206
    simp at mvpoly_poly_tot_deg_le_lem_206
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 val_fld_4070
  have h_le_hyp_12636 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_finrank_exp_le_hyp : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← mvpoly_poly_tot_deg_le_lem_206]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have h_log_le_hyp_632 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) h_finrank_exp_le_hyp
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_12636 hP0]
  have h_lt_hyp_200 : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at mvpoly_poly_tot_deg_le_lem_206; simp at mvpoly_poly_tot_deg_le_lem_206)
  have hrel := (log_height_eq_lem_8.2.2.1 F 2 (μ • X) h_ne_zero_hyp_1816).1
  have infPlaceFinPlaceDiscrDef := (log_height_eq_lem_8.2.2.1 F 2 X hX).2
  have h_eq_hyp_1360 := log_height_eq_lem_8.1 F 2 X μ hμ
  have h_lt_hyp_842 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h_log_hyp_378 : Real.log (relativeLogHeight (μ • X)) = d * affineHeight X := by
    rw [← h_eq_hyp_1360]
    unfold affineHeight
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infiniteNorm w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [witt_subspace_lt_of_inf_place_lem_14]
    rfl
  have h_lt_hyp_344 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact WittSubspaceNs202.witt_subspace_lt_of_inf_place_lem_6 w _ h_ne_zero_hyp_1816
  have h_step_hyp_44332 : relativeLogHeight (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^
      w.mult) * P := by
    unfold relativeLogHeight
    rw [h_step_hyp_50862]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, h_log_le_hyp_632, infPlaceFinPlaceDiscrDef, fun w => by
      rw [← hm]; exact mvpoly_poly_ideal_exists_lem_42 w, ?_⟩
  have h_prod_lt_hyp : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (h_lt_hyp_344 w) _
  have hsplit : Real.log (relativeLogHeight (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' :
          F)))) + Real.log P := by
    rw [h_step_hyp_44332, Real.log_mul h_prod_lt_hyp.ne' h_lt_hyp_200.ne',
      Real.log_prod (fun w _ => (pow_pos (h_lt_hyp_344 w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have h_log_le_hyp_12 : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end WittSubspaceNs116

set_option maxHeartbeats 1000000 in
open WittSubspaceNs116 in
theorem witt_subspace_eq_lem_912 : IsFinrankExistsPred194 := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, h_log_le_hyp_632, infPlaceFinPlaceDiscrDef, mvpoly_poly_ideal_exists_lem_42, hsum⟩ :=
    core_arithmetic_exists_lem_1188 d hd ξ₁ ξ₂ hξ
  set h := affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with h_step_hyp_46598
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have h_step_hyp_26216 : 1 ≤ s0 := by
    have := Real.log_nonneg (WittSubspaceNs202.discr_abs_le_lem_36 (K := F))
    linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : discrLogAbsDef_10 F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [discrLogAbsDef_10, kappa3]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with h_step_hyp_33144
  have h_lt_hyp_366 : 0 < C := by positivity
  have h_le_hyp_12636 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_finrank_exp_le_hyp : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 h_log_le_hyp_632
  have h_eq_hyp_3212 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have h_ne_zero_hyp_1930 : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ h_eq_hyp_3212
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with h_step_hyp_22732
  have h_lt_hyp_2154 : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 h_ne_zero_hyp_1930) (le_max_left _ _)
  have h_lt_hyp_1186 : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have h_step_hyp_40770 : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have h_le_hyp_1182 : ∀ w, M w ≤ Real.exp (h + C * s0) := mvpoly_poly_ideal_exists_lem_42
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := witt_subspace_le_of_inf_place_finrank_lem d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (h_lt_hyp_2154 w) (h_le_hyp_1182 w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have h_le_hyp_11660 : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (h_lt_hyp_2154 w)]
    exact Real.exp_le_exp.2 (polynomial_rings_le_of_mvpoly_poly_lem_152 w)
  obtain ⟨combinatoricsGraphDef_306, h_step_hyp_38906, h_step_hyp_58940⟩ := log_sum_ne_zero_lem d hd (a : F) (a' : F) h_lt_hyp_2154
  set cc : 𝓞 F := a' + (combinatoricsGraphDef_306 : 𝓞 F) * a with h_step_hyp_51028
  have h_eq_hyp_1738 : (cc : F) = a' + (combinatoricsGraphDef_306 : F) * a := by rw [h_step_hyp_51028]; push_cast; ring
  have h_step_hyp_594 : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [h_eq_hyp_1738]; exact h_step_hyp_58940 w
  have h_step_hyp_2164 : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (h_lt_hyp_2154
      w) h_lt_hyp_366) (h_step_hyp_594 w)
  have h_ne_zero_hyp_1582 : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (h_step_hyp_2164 w)
  have h_step_hyp_42596 : cc ≠ 0 := fun h => h_ne_zero_hyp_1582 (by rw [h]; simp)
  have h_le_hyp_1084 : (combinatoricsGraphDef_306 : ℝ) ≤ d := by exact_mod_cast h_step_hyp_38906
  have h_step_hyp_14758 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [h_eq_hyp_1738]
    calc w ((a' : F) + combinatoricsGraphDef_306 * a) ≤ w (a' : F) + w ((combinatoricsGraphDef_306 : F) * a) := schemes_curves_le_lem_34 w _ _
      _ = w (a' : F) + combinatoricsGraphDef_306 * w (a : F) := by rw [map_mul, padic_norm_ideal_eq_of_fin_place_ideal_norm_lem]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), h_lt_hyp_1186 w, h_step_hyp_40770 w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * combinatoricsGraphDef_306, c₁, by rw [← hc, h_step_hyp_51028]; ring⟩
  have h_eq_hyp_8072 : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, h_step_hyp_13420, hβ⟩ := witt_subspace_eq_lem_2674 d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => witt_subspace_eq_zero_of_inf_place_lem_2 hw _)
  have hK : ((kappa32 d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [kappa32]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with h_step_hyp_26958
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, h_step_hyp_13420⟩, rfl⟩
  have h_step_hyp_26672 : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, constantH⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * combinatoricsGraphDef_306) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * combinatoricsGraphDef_306) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [constantH]
    rw [h_eq_hyp_1738, ha, ha'] at h_eq_hyp_8072
    linear_combination h_eq_hyp_8072
  have h_ne_zero_hyp_1890 : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ h_ne_zero_hyp_1582]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination h_eq_hyp_8072
  have h_eq_hyp_202 : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have h_exp_le_hyp_118 : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have h_le_hyp_9792 : C * s0 ≤ discrLogAbsDef_10 F d := by rw [hS, h_step_hyp_33144]; nlinarith
  have h_le_hyp_9740 : C * s0 + d ≤ discrLogAbsDef_10 F d := by rw [hS, h_step_hyp_33144]; nlinarith
  have h_le_hyp_994 : K * s0 + d + C * s0 ≤ discrLogAbsDef_10 F d := by rw [hS, h_step_hyp_33144, h_step_hyp_26958]; nlinarith
  have h_le_hyp_6718 : (K + C) * s0 + (2 * d + 2) ≤ discrLogAbsDef_10 F d := by rw [hS, h_step_hyp_33144, h_step_hyp_26958]; nlinarith
  have h_le_hyp_14898 : (d : ℝ) * (C * s0) ≤ discrLogAbsDef_10 F d := by rw [hS, h_step_hyp_33144]; nlinarith
  have hS0 : 0 ≤ discrLogAbsDef_10 F d := le_trans (by positivity) h_le_hyp_9792
  have hA : 0 ≤ h + discrLogAbsDef_10 F d := by linarith
  have h_step_hyp_58692 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := h_step_hyp_14758 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul h_exp_le_hyp_118 (h_le_hyp_1182 w) (h_lt_hyp_2154 w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have h_eq_hyp_6070 : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], WittSubspaceNs70.logHeightFinrankDef_2 x ≤ h + discrLogAbsDef_10 F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine witt_subspace_le_of_inf_place_exp_lem _ hA fun w => ?_
      exact (h_lt_hyp_1186 w).trans ((h_le_hyp_1182 w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine witt_subspace_le_of_inf_place_exp_lem _ hA fun w => ?_
      exact (h_step_hyp_58692 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine witt_subspace_le_of_inf_place_exp_lem _ hA fun w => ?_
      rw [h_ne_zero_hyp_1890, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (h_step_hyp_26672 w) (h_step_hyp_58692 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + discrLogAbsDef_10 F d) := Real.exp_le_exp.2 (by linarith)
    · refine witt_subspace_le_of_inf_place_exp_lem _ hA fun w => ?_
      rw [h_eq_hyp_202]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have val_fld_6406 : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (h_step_hyp_26672 w) ((h_lt_hyp_1186 w).trans (h_le_hyp_1182 w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have val_fld_5822 : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, padic_norm_ideal_eq_of_fin_place_ideal_norm_lem, div_le_iff₀ (h_step_hyp_2164 w)]
        have val_fld_5610 : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [h_step_hyp_33144]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul val_fld_5610 h_finrank_exp_le_hyp (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [h_step_hyp_26958, h_step_hyp_33144]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := h_step_hyp_594 w
          rw [div_le_iff₀ h_lt_hyp_366] at this
          linarith [h_le_hyp_11660 w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 h_lt_hyp_366
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) *
             a) :=
            inf_place_le_lem_14 w _ _
        _ ≤ E + E := add_le_add val_fld_5822 val_fld_6406
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + discrLogAbsDef_10 F d) := Real.exp_le_exp.2 (by linarith)
  have h_step_hyp_3412 : WittSubspaceNs70.logHeightFinrankDef_2 g ≤ max (WittSubspaceNs70.logHeightFinrankDef_2 ξ₁) (WittSubspaceNs70.logHeightFinrankDef_2 ξ₂) + discrLogAbsDef_10 F d := by
    set L := max (WittSubspaceNs70.logHeightFinrankDef_2 ξ₁) (WittSubspaceNs70.logHeightFinrankDef_2 ξ₂) with hL
    have h_le_hyp_4022 : 0 ≤ L := le_trans (log_height_ne_zero_lem_4 ξ₁) (le_max_left _ _)
    refine witt_subspace_le_of_inf_place_exp_lem _ (by linarith) fun w => ?_
    have h_step_hyp_60608 : 0 < w μ := w.pos_iff.2 hμ
    have h_step_hyp_61416 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((exp_le_of_inf_place_lem_6 w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((exp_le_of_inf_place_lem_6 w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have h_eq_hyp_8578 : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [h_step_hyp_22732, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ h_step_hyp_60608.le).symm
    have h_step_hyp_46626 : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [h_eq_hyp_8578, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, padic_norm_ideal_eq_of_fin_place_ideal_norm_lem]
      rw [e]
      exact mul_le_mul h_finrank_exp_le_hyp h_step_hyp_61416 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have h_step_hyp_8770 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (h_le_hyp_11660 w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(h_lt_hyp_2154 w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) h_step_hyp_46626 (Real.exp_pos _) h_step_hyp_8770
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + discrLogAbsDef_10 F d) := Real.exp_le_exp.2 (by linarith)
  have h_log_abs_le_hyp_22 : (d : ℝ) * h - discrLogAbsDef_10 F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have h_prod_hyp_8 : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← h_prod_hyp_8, Real.log_prod (fun w _ => (pow_pos (h_step_hyp_2164 w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (h_lt_hyp_2154 w).ne' h_lt_hyp_366.ne']
      exact Real.log_le_log (div_pos (h_lt_hyp_2154 w) h_lt_hyp_366) (h_step_hyp_594 w)
    have h_step_hyp_57186 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_57186]
    have h_log_hyp_572 : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos h_lt_hyp_366
      rw [h_step_hyp_33144] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ discrLogAbsDef_10 F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left h_log_hyp_572 (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), combinatoricsGraphDef_306, h_step_hyp_38906, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, h_step_hyp_42596, h_eq_hyp_6070, h_step_hyp_3412, h_log_abs_le_hyp_22⟩
  · unfold Arithmetic2.artinGaloisDef
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right h_le_hyp_12636]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + combinatoricsGraphDef_306 * ξ₁) = (g : F) * cc := by
      rw [h_eq_hyp_1738, ha, ha']
      linear_combination (-((ξ₂ : F) + combinatoricsGraphDef_306 * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end ExplicitBounds.WittSubspaceNs696
