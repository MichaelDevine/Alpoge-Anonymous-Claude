module
public import Proofs.WittSubspace.LogCotangentIntegralAt
public import Proofs.AbelianHeights.WittSubspaceNs494AbsNeZero
public import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height MvPolynomial AbcStatement Arithmetic2.V IsDedekindDomain Module

namespace WittSubspaceNs494

theorem mvpoly_poly_fin_place_le_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := w.maximalIdeal) (n := R)

open Classical in
theorem InfPlaceFinPlaceStruct {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) :
    ∃ K₁ : ℝ, ∀ {B κ η : Type} [Finite B] [Finite κ] [Finite η] (y : η → F) (i₀ : η), y i₀ ≠ 0 →
      ∀ (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
        (∀ v, j (a v) ≠ 0) → (∀ w, j (b w) ≠ 0) → (∀ w t, u (b w) t ≠ 0) →
        (∀ (v : InfinitePlace F) i, v (y i) ≤ R * v (j (a v))) →
        (∀ (w : FinitePlace F) i, w (R * y i) ≤ w (j (b w))) →
        (∀ w : FinitePlace F, w (R : F) = 1 → ∀ t, w (u (b w) t) = 1) →
        logHeight y ≤ infPlaceFinPlaceDef_4 j u a b + K₁ := by
  have h_step_hyp_53930 : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (R : F)).Finite :=
    FinitePlace.hasFiniteMulSupport h_step_hyp_53930
  refine ⟨∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log R + ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ +
    ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal), ?_⟩
  intro B κ η _ _ _ y i₀ hy j u a b h_ne_hyp_46 h_step_hyp_15650 hu0 hinf h_prod_hyp_16 hunit
  have h_step_hyp_28538 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 h_step_hyp_53930
  have hle := PolynomialRingsNs1850.witt_subspace_prop_of_inf_place_fin_place_lem_34 y i₀ hy j u a b h_ne_hyp_46 h_step_hyp_15650 hu0 (fun _ => (R : ℝ))
    (fun _ => by exact_mod_cast hR) (fun v i => hinf v i) (fun w => (w (R : F))⁻¹)
    (fun w => (one_le_inv₀ (h_step_hyp_28538 w)).2 (mvpoly_poly_fin_place_le_lem w R))
    (hfin.subset fun w hw h => hw (by simp [h])) (fun w i => by
      have h := h_prod_hyp_16 w i
      rw [map_mul] at h
      rw [inv_mul_eq_div, le_div_iff₀ (h_step_hyp_28538 w), mul_comm]
      exact h)
  beta_reduce at hle
  have hc : (∑ᶠ w : FinitePlace F,
      if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun w hw => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
      intro h
      exact hw (by simp [hunit w h]))]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  linarith

def Frames2 (P : Pair) (U : Finset P.K) : Type :=
  {t : Fin P.n → U // (∀ i, (t i : P.K) ≠ 0) ∧ P.matrixDetDef_90 (fun i => (t i : P.K)) ≠ 0}

noncomputable instance (P : Pair) (U : Finset P.K) : Fintype (Frames2 P U) := by
  classical
  unfold Frames2
  infer_instance

theorem witt_subspace_ne_zero_lem_210 (P : Pair) {u : Fin P.n → P.K} (h : P.matrixDetDef_90 u ≠ 0) (i : Fin P.n) :
    u i ≠ 0 := by
  intro hi
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp [hi]

end WittSubspaceNs494

open WittSubspaceNs494 in
theorem witt_subspace_eq_lem_2348 : WittSubspaceNs494 := by
  intro h_mem_hyp_2840 P f hn hind U R hR F _ _
  classical
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with h_step_hyp_49854
  set j₀ : Fin P.n := ⟨0, hn⟩
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := fun h => by
    have := hind.transcendental j₀
    rw [show ρ j₀ = 0 by simp [h_step_hyp_49854, h]] at this
    exact this isAlgebraic_zero
  obtain ⟨G₀, E, C₃, hE, h_step_hyp_46074⟩ := log_height_le_lem_32 P hind F
  obtain ⟨K₁, hK₁⟩ := InfPlaceFinPlaceStruct (F := F) R hR
  set h_eq_hyp_9048 : Frames2 P U → Fin P.n → P.K := fun β i => (β.1 i : P.K)
  set ε : ℝ := 1 / (2 * (E + 1)) with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  have h_step_hyp_29292 : ε * E ≤ 1 / 2 := by
    rw [h_step_hyp_16728, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₁, hG₁⟩ := h_mem_hyp_2840 (finrank ℚ F) P (Frames2 P U) h_eq_hyp_9048 (fun β => β.2.1) (fun β => β.2.2) ε hε
  obtain ⟨C₁, hC₁⟩ := hG₁ (finrank ℚ F) (Set.mem_singleton _)
  set H₀ : ℝ := 2 * (K₁ + C₁ * (1 + Real.log |(discr F : ℝ)|) + ε * C₃) with h_step_hyp_12166
  have hS := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set h_le_hyp_13644 : MvPolynomial (Fin P.n) ℚ := ∏ a ∈ hS.toFinset, Polynomial.aeval (X j₀) (minpoly ℚ a)
  have hqv : ∀ (L : Type) [Field L] [Algebra ℚ L] (x : Fin P.n → L),
      aeval x h_le_hyp_13644 = ∏ a ∈ hS.toFinset, Polynomial.aeval (x j₀) (minpoly ℚ a) := fun L _ _ x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hq : aeval ρ h_le_hyp_13644 ≠ 0 := by
    rw [hqv]
    exact Finset.prod_ne_zero_iff.2 fun a _ h => hind.transcendental j₀
      ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  refine ⟨G₀ ∪ G₁ ∪ Finset.univ.image f ∪ Finset.univ.image ρ ∪ U ∪ U.image (·⁻¹) ∪
    {(f 0)⁻¹, (aeval ρ h_le_hyp_13644)⁻¹}, fun z h_step_hyp_24340 h_step_hyp_31988 hinf core_arithmetic_eq_lem_7230 => ?_⟩
  have hfA : ∀ i, f i ∈ z.A := fun i => h_step_hyp_24340 _ (by simp)
  have h_le_hyp_9082 : ∀ i, ρ i ∈ z.A := fun i => h_step_hyp_24340 _ (by simp)
  have h_mem_hyp_1444 : (f 0)⁻¹ ∈ z.A := h_step_hyp_24340 _ (by simp)
  have h_mem_hyp_3324 : ∀ c ∈ U, c ∈ z.A := fun c hc => h_step_hyp_24340 _ (by simp [hc])
  have h_mem_hyp_2194 : ∀ c ∈ U, c⁻¹ ∈ z.A := fun c hc => h_step_hyp_24340 _ (by simp [hc])
  have h_step_hyp_22326 : z.val (f 0) ≠ 0 := (abs_ne_zero_lem z (hfA 0) h_mem_hyp_1444 core_arithmetic_eq_zero_lem_46).1
  have hcons : (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      (z.val (f 0))⁻¹ • fun i => z.val (f i) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [h_step_hyp_22326]
    | succ k =>
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      show z.val (f k.succ / f 0) = (z.val (f 0))⁻¹ * z.val (f k.succ)
      rw [div_eq_mul_inv, z.artin_galois_mem_lem_24 (hfA _) h_mem_hyp_1444, (abs_ne_zero_lem z (hfA 0) h_mem_hyp_1444 core_arithmetic_eq_zero_lem_46).2, mul_comm]
  have h_log_height_hyp_64 : logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      logHeight fun i => z.val (f i) := by
    rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero h_step_hyp_22326)]
  choose ta core_arithmetic_prop_lem_2528 using hinf
  choose tb val_prod_le_lem_4 using core_arithmetic_eq_lem_7230
  have hframe : ∀ u : Fin P.n → P.K, z.val (P.matrixDetDef_90 u) ≠ 0 →
      (∀ i, u i ≠ 0) ∧ P.matrixDetDef_90 u ≠ 0 := fun u hu => by
    have matrix_eq_zero_lem_168 : P.matrixDetDef_90 u ≠ 0 := fun h => hu (by rw [h, z.artin_galois_eq_zero_lem_6])
    exact ⟨witt_subspace_ne_zero_lem_210 P matrix_eq_zero_lem_168, matrix_eq_zero_lem_168⟩
  have hva : ∀ v, z.val (P.matrixDetDef_90 (ta v)) ≠ 0 := fun v h => by
    have h' := (core_arithmetic_prop_lem_2528 v).2 0
    rw [h, map_zero, mul_zero] at h'
    exact (not_le.2 ((InfinitePlace.pos_iff (w := v)).2 h_step_hyp_22326)) h'
  have hwb : ∀ w, z.val (P.matrixDetDef_90 (tb w)) ≠ 0 := fun w h => by
    have h' := (val_prod_le_lem_4 w).2.1 0
    rw [h, map_zero] at h'
    exact (not_le.2 ((FinitePlace.pos_iff (w := w)).2
      (mul_ne_zero (Nat.cast_ne_zero.2 hR.ne') h_step_hyp_22326))) h'
  let a : InfinitePlace F → Frames2 P U := fun v => ⟨fun i => ⟨ta v i, (core_arithmetic_prop_lem_2528 v).1 i⟩, hframe _ (hva v)⟩
  let b : FinitePlace F → Frames2 P U := fun w => ⟨fun i => ⟨tb w i, (val_prod_le_lem_4 w).1 i⟩, hframe _ (hwb w)⟩
  have hu0 : ∀ w t, z.val (h_eq_hyp_9048 (b w) t) ≠ 0 := fun w t =>
    (abs_ne_zero_lem z (h_mem_hyp_3324 _ ((val_prod_le_lem_4 w).1 t)) (h_mem_hyp_2194 _ ((val_prod_le_lem_4 w).1 t)) ((hframe _ (hwb w)).1 t)).1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hK₁ (fun i => z.val (f i)) 0 h_step_hyp_22326 (fun β => z.val (P.matrixDetDef_90 (h_eq_hyp_9048 β)))
    (fun β t => z.val (h_eq_hyp_9048 β t)) a b hva hwb hu0 (fun v i => (core_arithmetic_prop_lem_2528 v).2 i) (fun w i => (val_prod_le_lem_4 w).2.1 i)
    (fun w h t => (val_prod_le_lem_4 w).2.2 h t)
  have mvpoly_poly_ideal_exists_lem_42 := hC₁ F rfl z (fun g hg => h_step_hyp_24340 g (by simp [hg])) h_step_hyp_31988 a b
  beta_reduce at mvpoly_poly_ideal_exists_lem_42
  have hx := h_step_hyp_46074 z (fun g hg => h_step_hyp_24340 g (by simp [hg])) h_step_hyp_31988 h_le_hyp_9082
  rw [h_log_height_hyp_64] at hx
  have infPlaceFinPlaceDiscrDef := logHeight_nonneg fun i => z.val (f i)
  have h_le_hyp_7406 := mul_le_mul_of_nonneg_left hx hε.le
  have h_log_height_hyp_56 : ε * E * logHeight (fun i => z.val (f i)) ≤ 1 / 2 * logHeight (fun i => z.val (f i)) :=
    mul_le_mul_of_nonneg_right h_step_hyp_29292 infPlaceFinPlaceDiscrDef
  have hH : logHeight (fun i => z.val (f i)) ≤ H₀ := by
    rw [h_step_hyp_12166]
    nlinarith
  have hmem : z.val (ρ j₀) ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have h := PolynomialRingsNs496.log_height_le_lem_38 (fun i => z.val (ρ i)) j₀
    rw [h_log_height_hyp_64] at h
    exact h.trans hH
  have h_mem_hyp_18 := abelian_heights_mem_of_mvpoly_poly_lem_2 z h_step_hyp_31988 ρ h_le_hyp_9082 h_le_hyp_13644
  refine (abs_ne_zero_lem z h_mem_hyp_18.1 (h_step_hyp_24340 _ (by simp)) hq).1 ?_
  rw [h_mem_hyp_18.2, hqv]
  exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ _)

end Corollaries.LogCotangent
