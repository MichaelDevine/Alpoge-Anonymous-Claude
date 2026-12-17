import Proofs.WittVector.WittNumberFieldPlace22
import Proofs.NumberField.NumberFieldMvpolyPoly126

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs409 AuxNs1135 aux_sym_311 auxDef_230 AuxNs5676)
open Fintype (card)

open aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs3555 aux_sym_5167.V.aux_sym_309.AuxNs5739 in
theorem aux_lem_18432 : wittNumberFieldPlaceDef := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    h_step_55518 h_step_54469 h_step_17317 h_step_2738 hquot hB' hBB' h_step_2960 hkk' h_step_22238 h_step_45326 h_step_2543 h_step_16934 h_step_22640 h_step_36804 h_step_2917 h_step_7176
  classical
  have house := aux_sym_5167.V.aux_sym_309.aux_lem_23513
  intro F _ _ J c t ϑ a b h_step_19785 hI hc h_step_36891 aux_sym_4395 hD aux_sym_5102 hβ hfin hinf horder
  have hs1 : 1 ≤ numberFieldFinrankLogDef_10 B' F := ((scale F).2 B').1
  have hfE : aux_sym_7889 F ≤ numberFieldFinrankLogDef_10 B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : numberFieldFinrankLogDef_10 B F ≤ numberFieldFinrankLogDef_10 B' F := ((scale F).2 B).2.2 _ hBB'
  have h_step_35628 : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_22640.le (not_lt.mp h)
    linarith only [this, h_step_19785, hs1]
  have h_step_16697 : ρ * J ≤ J := mul_le_of_le_one_left h_step_35628.le h_step_36804
  have hJ1 : 1 ≤ J := by linarith only [h_step_16697, h_step_19785, hs1]
  have h_step_25641 : aux_sym_7889 F ≤ ρ * J := hfE.trans h_step_19785
  have h_step_45943 : aux_sym_7889 F ≤ J := h_step_25641.trans h_step_16697
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have aux_sym_6142 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have h_step_44239 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast h_step_2543
  have h_step_42370 : (N : ℝ) ≤ k' := by exact_mod_cast h_step_22238
  have h_step_19899 : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [h_step_2917, this]
  have h_step_48850 : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ aux_sym_6142 two_pos]
    nlinarith only [h_step_16934]
  obtain ⟨hz, h_step_51269⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans h_step_16697) h_step_36891 aux_sym_4395
  have h_step_17477 : ∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, h_step_51269 f⟩
  obtain ⟨aux_sym_9701, aux_sym_3429, h_step_50380, h_step_45883, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, aux_sym_6810, h_step_4016, h_step_51083, aux_sym_5826⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => h_step_36891 l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_30259 : ∑ g ∈ Finset.univ, ht (c g) + 2 * aux_sym_7889 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right h_step_2917 h_step_35628.le
    nlinarith only [hSc, h_step_25641, this]
  have h_step_31434 : ∑ g ∈ Finset.univ, ht (c g) + 2 * aux_sym_7889 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right h_step_44239 h_step_35628.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left h_step_16697 (Nat.cast_nonneg _)
    nlinarith only [hSc, h_step_45943, h1, h2]
  have h_step_20935 : ∑ l ∈ Finset.univ, ht (t l) + 2 * aux_sym_7889 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right h_step_45326 h_step_35628.le
    nlinarith only [hSt, h_step_45943, this]
  obtain ⟨nn, ww, aux_sym_6666, gg, U, M, μ, h_step_43627, h_step_39372, h_step_36821, hyg, h_step_20257, h_step_55386, h_step_23455, h_step_19085, aux_sym_7333, h_step_29749, h_step_27654, hS0, aux_sym_8526,
      hnorm⟩ :=
    h_step_17317 F J (fun f i => mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D)
      (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b h_step_45943 hz h_step_17477 hfin hinf
  obtain ⟨aux_sym_1305, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_step_40677 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => ((house F).2 x 0).2.2.2.1
  have h_step_12390 : 0 ≤ h_step_43627 := (h_step_40677 _).trans (h_step_36821 aux_sym_1305 true).2.1
  let x : aux_sym_311 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt aux_sym_6810)
    (Sum.elim (fun q => if q.2 = 2 then aux_sym_6666 q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : auxDef_230 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let aux_sym_5578 : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim aux_sym_9701 aux_sym_3429
  let τ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_39372 / J else if q.2 = 3 then (k' : ℝ) else h_step_43627 / J)
        (fun j => if j = 0 then (k' : ℝ) else aux_sym_2211 M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => h_step_43627 / J)
  have hxd : ∀ f s, x (aux_sym_311.aux_decl_360 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = aux_sym_6666 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (aux_sym_5826 l (Finset.mem_univ _)).1) aux_sym_5102
  dsimp only at hP
  obtain ⟨h_step_13888, -, h_step_16068⟩ := hP
  have h_step_18403 := fun j s => sum_prod_lem_33 (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (aux_sym_636 c t 𝒜.D) (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f true)) ^ (n * k) /
        (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (aux_sym_6666 f : F) * nn f true ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have aux_sym_6639 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f false)) ^ (n * k) /
        (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have aux_sym_8200 : ∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have aux_sym_8036 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_13888.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_50380)
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_4016)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (h_step_36821 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_23455)
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 aux_sym_7333)
    · rw [h_step_18403, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero aux_sym_8200 hS0)
  have hden : algebraMap (𝓞 F) F (aux_sym_636 c' x den) =
      aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    alg_hom_of_number_field_mvpoly_lem _ _ _
  have hrel := (h_step_16068 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change aux_sym_636 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) := ((h_step_36821 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_18403, h_step_18403, hS, aux_sym_6639]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) * aux_sym_8526⟩
  have h_step_1326 : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right h_step_42370 h_step_35628.le
  have aux_sym_2202 : NumberFieldMvpolyStruct den num k' B ρ' J c' aux_sym_5578 τ aux_sym_9701 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (h_step_19785.trans (mul_le_mul_of_nonneg_right h_step_19899 h_step_35628.le))
    · intro o
      cases o with
      | none => exact h_step_45883.trans h_step_30259
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_step_30259
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨h_step_51083.trans h_step_20935, le_rfl⟩
        | some l => exact ⟨(aux_sym_5826 l (Finset.mem_univ _)).2.trans h_step_20935, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (nn f false) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f false).2.1
          · change h_step_43627 / J ≤ k'
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (nn f true) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f true).2.1
          · change h_step_43627 / J ≤ k'
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (aux_sym_6666 f) ≤ h_step_39372 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (hyg f).1
          · change h_step_39372 / J ≤ k'
            rw [div_le_iff₀ h_step_35628]; exact h_step_55386.trans h_step_1326
        · refine ⟨?_, le_rfl⟩
          change aux_sym_2211 (gg f) ≤ k' * J
          exact (hyg f).2.trans h_step_1326
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change aux_sym_2211 U ≤ k' * J
          exact h_step_19085.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 M ≤ aux_sym_2211 M / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']
          · change aux_sym_2211 M / J ≤ k'
            rw [div_le_iff₀ h_step_35628]
            exact (h_step_29749.trans (mul_le_mul_of_nonneg_left h_step_45943 (Nat.cast_nonneg N))).trans h_step_1326
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change aux_sym_2211 μ ≤ k' * J
          exact h_step_27654.trans h_step_1326
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change aux_sym_2211 (ww f s i) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact ((h_step_36821 f s).2.2 i).2
          · change h_step_43627 / J ≤ k'
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
    · intro h0
      have h_step_51736 : aux_sym_636 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_step_51736, map_zero])
    · intro l
      change aux_sym_636 c' x den * w' l = aux_sym_636 c' x (num l)
      apply inj
      rw [map_mul, hden, alg_hom_of_number_field_mvpoly_lem]
      exact hrel l
    · exact ⟨h_step_50380, (aux_le_lem_10065 aux_sym_9701).trans (h_step_45883.trans h_step_31434)⟩
  have h_step_53492 : 0 ≤ aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) := by
    have := h_step_40677 M
    have := (h_step_40677 _).trans (hyg aux_sym_1305).1
    positivity
  have h_step_32336 : (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) + 1 / k') * J ≤
      aux_sym_4393 (aux_sym_5578 (.inl (.inr (.inr 0)))) := by
    change _ ≤ aux_sym_4393 U
    have expand : (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) + 1 / k') * J =
        aux_sym_2211 M + (h_step_39372 + ((n * k : ℕ) : ℝ) * h_step_43627) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have aux_sym_1338 : δ * J ≤
        numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ aux_sym_6653]; linarith only [horder]
    have h_a : (N : ℝ) * aux_sym_7889 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left h_step_25641 (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right h_step_7176 h_step_35628.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_48850 h_step_35628.le
    nlinarith only [hnorm, aux_sym_1338, h_step_29749, h_a, h_c, h_e]
  have aux_sym_9871 : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k' < p → IsUnit (s aux_sym_9701) →
      AuxNs409 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) aux_sym_311.aux_sym_167
        (.inr (.inr 0)) τ (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) e k' := by
    intro p _ s hp hsN
    have hu : s aux_sym_9701 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_step_32556 := of_number_field_mvpoly_lem_18 hI aux_sym_9701 aux_sym_3429 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := h_step_55518 p (by omega) _ h_step_32556
    have h_step_37944 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (aux_sym_3429 g)) := fun g => by
      change s (aux_sym_3429 g) = s aux_sym_9701 * (↑hsN.unit⁻¹ * s (aux_sym_3429 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (aux_sym_311.aux_decl_360 f true)) ≤ h_step_43627 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_39372 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_step_43627 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact h_step_54469 ⟨aux_sym_1305⟩ p (s ∘ c') _ h_step_37944 himp τ (h_step_43627 / J) (h_step_39372 / J) (div_nonneg h_step_12390 h_step_35628.le) hτ k' h_step_2960
  have aux_sym_4336 := h_step_2738 F J _ c' aux_sym_5578 τ aux_sym_9701 aux_sym_2202 h_step_53492 h_step_32336 aux_sym_9871
  exact of_number_field_alg_hom_lem_3 house _ mt h_step_4016 (fun l => aux_sym_6810 (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (aux_sym_5826 (.inl l) (Finset.mem_univ _)).1) aux_sym_4336

end aux_sym_5167.AuxNs108

end

namespace aux_sym_5167.AuxNs108
open aux_sym_5167.V.AuxNs391

section auxDef_2810
variable {M x y i j : ℕ}

private theorem aux_le_lem_7807 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem aux_le_lem_3342 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem aux_le_lem_4216 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end auxDef_2810

section AuxNs896
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem aux_le_lem_22 (hG : AuxNs6762 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_step_40367 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_step_40367)
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_9850 (hG : AuxNs6762 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_22 hG hE hx

private theorem aux_lem_7427 (hG : AuxNs6762 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => aux_le_lem_9850 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem aux_le_lem_2720 (hG : AuxNs6762 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_7051 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem aux_le_lem_8231 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem aux_le_lem_4541 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem aux_le_lem_9570 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem aux_le_lem_9634 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end AuxNs896

theorem aux_lem_10979 : auxDef_12658 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : AuxNs6762 a G := hS.1
  have mono := aux_lem_7427 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have aux_sym_6142 : k ≤ G^[0] s := hk
  have h_step_32916 : s + a ≤ G^[1] s :=
    aux_le_lem_9850 hG 0 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 hs0) (aux_le_lem_4541 le_rfl))
  have h_step_9514 : s + n * k ≤ G^[1] s :=
    aux_le_lem_9850 hG 0 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 hs0)
      (aux_le_lem_3342 (aux_le_lem_4541 hn) (aux_le_lem_7051 aux_sym_6142)))
  have h_step_18046 : G (s + a) ≤ G^[2] s := aux_le_lem_2720 hG h_step_32916
  have h_step_12071 : G (s + n * k) ≤ G^[2] s := aux_le_lem_2720 hG h_step_9514
  have h_step_40575 : s + a ≤ G^[2] s := h_step_32916.trans (mono (by norm_num))
  have aux_sym_969 : k ≤ G^[2] s := aux_sym_6142.trans (mono (by norm_num))
  have aux_sym_7296 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := aux_le_lem_7051 (a := a) h_step_40575
  have h_step_26904 := aux_le_lem_8231 (a := a) h_step_40575
  have aux_sym_1208 := aux_le_lem_7051 (a := a) h_step_18046
  have ta := aux_le_lem_3342 aux_sym_1208 (aux_le_lem_4216 h_step_26904 2)
  have aux_sym_6077 := aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7807 aux_sym_7296 p1 ta) (aux_le_lem_3342 pS h_step_26904)
  have aux_sym_7413 := aux_le_lem_7807 aux_sym_7296 (aux_le_lem_3342 h_step_26904 aux_sym_6077) ta
  have hq3 : V.aux_sym_7037.AuxNs207.AuxNs3555.auxDef_3738 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    aux_le_lem_9850 hG 2 (by norm_num) (aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7807 aux_sym_7296 aux_sym_7413 pS)
      (aux_le_lem_3342 (aux_le_lem_4541 hn) (aux_le_lem_7051 aux_sym_969)))
  have h_step_33395 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    aux_le_lem_9850 hG 2 (by norm_num) (aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7051 h_step_12071) pS)
  have aux_sym_9796 : N ≤ G^[4] s := hN.trans (aux_le_lem_2720 hG hq3)
  have h_step_28170 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := aux_le_lem_2720 hG h_step_33395
  have h_step_1035 : s + a ≤ G^[4] s := h_step_32916.trans (mono (by norm_num))
  have h_step_25279 : G (s + n * k) ≤ G^[4] s := h_step_12071.trans (mono (by norm_num))
  have h_step_6837 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_step_8279 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have aux_sym_6115 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have h_step_52390 := aux_le_lem_8231 (a := a) h_step_1035
  have aux_sym_9056 := aux_le_lem_7051 (a := a) aux_sym_9796
  have h_step_27404 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    aux_le_lem_9850 hG 4 (by norm_num) (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115
      (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7051 h_step_28170) aux_sym_9056) (aux_le_lem_4216 h_step_52390 4)) (aux_le_lem_7051 h_step_25279))
      (aux_le_lem_3342 aux_le_lem_9634 (aux_le_lem_4216 h_step_52390 2)))
  have h_step_32850 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    aux_le_lem_9850 hG 4 (by norm_num) (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7051 h_step_8279)
      (aux_le_lem_9570 (by norm_num))) (aux_le_lem_3342 (aux_le_lem_7807 aux_sym_6115
        (aux_le_lem_3342 (aux_le_lem_9570 (by norm_num)) aux_sym_9056) r1) (aux_le_lem_7051 h_step_6837))) r1)
  have h_step_45785 := aux_le_lem_2720 hG h_step_27404
  have h_step_31488 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := h_step_32850.trans (mono (by norm_num))
  have h7 := aux_le_lem_9850 hG 6 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 h_step_45785) (aux_le_lem_7051 h_step_31488))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end aux_sym_5167.AuxNs108
