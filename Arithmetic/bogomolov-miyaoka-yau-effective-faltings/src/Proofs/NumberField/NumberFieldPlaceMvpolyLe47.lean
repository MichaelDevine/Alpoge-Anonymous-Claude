module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace69
public import Proofs.NumberField.NumberFieldMvpolyPolyNeZero5
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height MvPolynomial aux_sym_4157 aux_sym_5167.V IsDedekindDomain Module

namespace AuxNs3048

theorem aux_sym_5597 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := w.maximalIdeal) (n := R)

open Classical in
theorem place_ne_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) :
    ∃ K₁ : ℝ, ∀ {B κ η : Type} [Finite B] [Finite κ] [Finite η] (y : η → F) (i₀ : η), y i₀ ≠ 0 →
      ∀ (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
        (∀ v, j (a v) ≠ 0) → (∀ w, j (b w) ≠ 0) → (∀ w t, u (b w) t ≠ 0) →
        (∀ (v : InfinitePlace F) i, v (y i) ≤ R * v (j (a v))) →
        (∀ (w : FinitePlace F) i, w (R * y i) ≤ w (j (b w))) →
        (∀ w : FinitePlace F, w (R : F) = 1 → ∀ t, w (u (b w) t) = 1) →
        logHeight y ≤ aux_sym_5267 j u a b + K₁ := by
  have h_step_47733 : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (R : F)).Finite :=
    FinitePlace.hasFiniteMulSupport h_step_47733
  refine ⟨∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log R + ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ +
    ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal), ?_⟩
  intro B κ η _ _ _ y i₀ hy j u a b h_step_6138 h_step_13812 hu0 hinf h_step_30417 hunit
  have h_step_25227 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 h_step_47733
  have hle := AuxNs5524.place_ideal_le_of_number_field_lem_7 y i₀ hy j u a b h_step_6138 h_step_13812 hu0 (fun _ => (R : ℝ))
    (fun _ => by exact_mod_cast hR) (fun v i => hinf v i) (fun w => (w (R : F))⁻¹)
    (fun w => (one_le_inv₀ (h_step_25227 w)).2 (aux_sym_5597 w R))
    (hfin.subset fun w hw h => hw (by simp [h])) (fun w i => by
      have h := h_step_30417 w i
      rw [map_mul] at h
      rw [inv_mul_eq_div, le_div_iff₀ (h_step_25227 w), mul_comm]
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

def AuxNs100 (P : Pair) (U : Finset P.K) : Type :=
  {t : Fin P.n → U // (∀ i, (t i : P.K) ≠ 0) ∧ P.aux_sym_10671 (fun i => (t i : P.K)) ≠ 0}

noncomputable instance (P : Pair) (U : Finset P.K) : Fintype (AuxNs100 P U) := by
  classical
  unfold AuxNs100
  infer_instance

theorem aux_ne_zero_lem_829 (P : Pair) {u : Fin P.n → P.K} (h : P.aux_sym_10671 u ≠ 0) (i : Fin P.n) :
    u i ≠ 0 := by
  intro hi
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp [hi]

end AuxNs3048

open AuxNs3048 in
theorem aux_lem_21875 : AuxNs3048 := by
  intro h_step_36822 P f hn hind U R hR F _ _
  classical
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with h_step_44124
  set j₀ : Fin P.n := ⟨0, hn⟩
  have aux_sym_706 : f 0 ≠ 0 := fun h => by
    have := hind.transcendental j₀
    rw [show ρ j₀ = 0 by simp [h_step_44124, h]] at this
    exact this isAlgebraic_zero
  obtain ⟨G₀, E, C₃, hE, h_step_40667⟩ := finset_le_of_number_field_lem P hind F
  obtain ⟨K₁, hK₁⟩ := place_ne_zero_of_number_field_lem (F := F) R hR
  set h_step_51756 : AuxNs100 P U → Fin P.n → P.K := fun β i => (β.1 i : P.K)
  set ε : ℝ := 1 / (2 * (E + 1)) with h_step_14735
  have hε : 0 < ε := by positivity
  have h_step_25871 : ε * E ≤ 1 / 2 := by
    rw [h_step_14735, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₁, hG₁⟩ := h_step_36822 (finrank ℚ F) P (AuxNs100 P U) h_step_51756 (fun β => β.2.1) (fun β => β.2.2) ε hε
  obtain ⟨C₁, hC₁⟩ := hG₁ (finrank ℚ F) (Set.mem_singleton _)
  set H₀ : ℝ := 2 * (K₁ + C₁ * (1 + Real.log |(discr F : ℝ)|) + ε * C₃) with h_step_10727
  have hS := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set h_step_49388 : MvPolynomial (Fin P.n) ℚ := ∏ a ∈ hS.toFinset, Polynomial.aeval (X j₀) (minpoly ℚ a)
  have hqv : ∀ (L : Type) [Field L] [Algebra ℚ L] (x : Fin P.n → L),
      aeval x h_step_49388 = ∏ a ∈ hS.toFinset, Polynomial.aeval (x j₀) (minpoly ℚ a) := fun L _ _ x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hq : aeval ρ h_step_49388 ≠ 0 := by
    rw [hqv]
    exact Finset.prod_ne_zero_iff.2 fun a _ h => hind.transcendental j₀
      ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  refine ⟨G₀ ∪ G₁ ∪ Finset.univ.image f ∪ Finset.univ.image ρ ∪ U ∪ U.image (·⁻¹) ∪
    {(f 0)⁻¹, (aeval ρ h_step_49388)⁻¹}, fun z h_step_21571 h_step_28206 hinf aux_sym_3246 => ?_⟩
  have hfA : ∀ i, f i ∈ z.A := fun i => h_step_21571 _ (by simp)
  have h_step_32397 : ∀ i, ρ i ∈ z.A := fun i => h_step_21571 _ (by simp)
  have h_step_17869 : (f 0)⁻¹ ∈ z.A := h_step_21571 _ (by simp)
  have h_step_43301 : ∀ c ∈ U, c ∈ z.A := fun c hc => h_step_21571 _ (by simp [hc])
  have h_step_28565 : ∀ c ∈ U, c⁻¹ ∈ z.A := fun c hc => h_step_21571 _ (by simp [hc])
  have h_step_19741 : z.val (f 0) ≠ 0 := (aux_sym_63 z (hfA 0) h_step_17869 aux_sym_706).1
  have hcons : (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      (z.val (f 0))⁻¹ • fun i => z.val (f i) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [h_step_19741]
    | succ k =>
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      show z.val (f k.succ / f 0) = (z.val (f 0))⁻¹ * z.val (f k.succ)
      rw [div_eq_mul_inv, z.aux_lem_585 (hfA _) h_step_17869, (aux_sym_63 z (hfA 0) h_step_17869 aux_sym_706).2, mul_comm]
  have h_step_42577 : logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      logHeight fun i => z.val (f i) := by
    rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero h_step_19741)]
  choose ta aux_sym_7163 using hinf
  choose tb aux_sym_8993 using aux_sym_3246
  have hframe : ∀ u : Fin P.n → P.K, z.val (P.aux_sym_10671 u) ≠ 0 →
      (∀ i, u i ≠ 0) ∧ P.aux_sym_10671 u ≠ 0 := fun u hu => by
    have aux_sym_5952 : P.aux_sym_10671 u ≠ 0 := fun h => hu (by rw [h, z.aux_sym_290])
    exact ⟨aux_ne_zero_lem_829 P aux_sym_5952, aux_sym_5952⟩
  have hva : ∀ v, z.val (P.aux_sym_10671 (ta v)) ≠ 0 := fun v h => by
    have h' := (aux_sym_7163 v).2 0
    rw [h, map_zero, mul_zero] at h'
    exact (not_le.2 ((InfinitePlace.pos_iff (w := v)).2 h_step_19741)) h'
  have hwb : ∀ w, z.val (P.aux_sym_10671 (tb w)) ≠ 0 := fun w h => by
    have h' := (aux_sym_8993 w).2.1 0
    rw [h, map_zero] at h'
    exact (not_le.2 ((FinitePlace.pos_iff (w := w)).2
      (mul_ne_zero (Nat.cast_ne_zero.2 hR.ne') h_step_19741))) h'
  let a : InfinitePlace F → AuxNs100 P U := fun v => ⟨fun i => ⟨ta v i, (aux_sym_7163 v).1 i⟩, hframe _ (hva v)⟩
  let b : FinitePlace F → AuxNs100 P U := fun w => ⟨fun i => ⟨tb w i, (aux_sym_8993 w).1 i⟩, hframe _ (hwb w)⟩
  have hu0 : ∀ w t, z.val (h_step_51756 (b w) t) ≠ 0 := fun w t =>
    (aux_sym_63 z (h_step_43301 _ ((aux_sym_8993 w).1 t)) (h_step_28565 _ ((aux_sym_8993 w).1 t)) ((hframe _ (hwb w)).1 t)).1
  have aux_sym_8976 := hK₁ (fun i => z.val (f i)) 0 h_step_19741 (fun β => z.val (P.aux_sym_10671 (h_step_51756 β)))
    (fun β t => z.val (h_step_51756 β t)) a b hva hwb hu0 (fun v i => (aux_sym_7163 v).2 i) (fun w i => (aux_sym_8993 w).2.1 i)
    (fun w h t => (aux_sym_8993 w).2.2 h t)
  have aux_sym_10764 := hC₁ F rfl z (fun g hg => h_step_21571 g (by simp [hg])) h_step_28206 a b
  beta_reduce at aux_sym_10764
  have hx := h_step_40667 z (fun g hg => h_step_21571 g (by simp [hg])) h_step_28206 h_step_32397
  rw [h_step_42577] at hx
  have aux_sym_8602 := logHeight_nonneg fun i => z.val (f i)
  have h_step_26519 := mul_le_mul_of_nonneg_left hx hε.le
  have h_step_32824 : ε * E * logHeight (fun i => z.val (f i)) ≤ 1 / 2 * logHeight (fun i => z.val (f i)) :=
    mul_le_mul_of_nonneg_right h_step_25871 aux_sym_8602
  have hH : logHeight (fun i => z.val (f i)) ≤ H₀ := by
    rw [h_step_10727]
    nlinarith
  have hmem : z.val (ρ j₀) ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have h := AuxNs1561.aux_le_lem_2708 (fun i => z.val (ρ i)) j₀
    rw [h_step_42577] at h
    exact h.trans hH
  have h_step_290 := aeval_eq_of_mvpoly_lem_42 z h_step_28206 ρ h_step_32397 h_step_49388
  refine (aux_sym_63 z h_step_290.1 (h_step_21571 _ (by simp)) hq).1 ?_
  rw [h_step_290.2, hqv]
  exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ _)

end AuxNs3019.AuxNs3294
