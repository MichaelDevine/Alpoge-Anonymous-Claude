module
public import Proofs.NumberField.NumberFieldMvpolyPolyLt

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 Height
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

open AuxNs5739 in
theorem aux_lem_9081 : auxDef_7236 := by
  intro aux_sym_8186 aux_sym_8214 merge aux_sym_2690 input denominator h_step_30627
  intro γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d hW hn h_step_39163 h_step_39156 δ hδ C0
  classical
  obtain ⟨den, cof, num, hpres⟩ := aux_sym_2690 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e hW
  obtain ⟨k', hk'⟩ := input γ σ ν ζ φ 𝒜 n k e den cof num hn hW hpres
  choose h_step_10951 h_step_40614 h_step_15700 using fun f i => number_field_le_of_mvpoly_poly_lem (𝒜.z f i)
  choose h_step_1881 h_step_55983 h_step_34401 using fun f => number_field_le_of_mvpoly_poly_lem (𝒜.β f)
  obtain ⟨aux_sym_3344, h_step_9472, hAD⟩ := number_field_le_of_mvpoly_lem 𝒜.D
  have h_step_19094 : 0 ≤ ∑ f, ∑ i, h_step_10951 f i := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => h_step_40614 f i
  have h_step_19674 : 0 ≤ ∑ f, h_step_1881 f := Finset.sum_nonneg fun f _ => h_step_55983 f
  obtain ⟨aux_sym_3535, h_step_30659⟩ : ∃ aux_sym_3535 : ℝ, aux_sym_3535 = (∑ f, ∑ i, h_step_10951 f i + ∑ f, h_step_1881 f + aux_sym_3344) * (|C0| + 2) := ⟨_, rfl⟩
  obtain ⟨AuxStruct196, h_step_10881⟩ := merge ζ φ d (n * k) aux_sym_3535
  obtain ⟨km, aux_sym_9143⟩ : ∃ km : ℕ, km = max k' (max (k + 1) (max AuxStruct196 (max ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊
      (max (d * Fintype.card γ) ⌈2 / δ⌉₊)))) := ⟨_, rfl⟩
  have hkk' : k' ≤ km := by omega
  have h_step_3248 : k + 1 ≤ km := by omega
  have h_step_18379 : 0 < km := by omega
  have h_step_47642 : (AuxStruct196 : ℝ) ≤ km := by exact_mod_cast (show AuxStruct196 ≤ km by omega)
  have aux_sym_7198 : 2 * d * Fintype.card (σ ⊕ ν) * |C0| ≤ (km : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊ ≤ km by omega))
  have h_step_54714 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_step_21612 : 2 / δ ≤ (km : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / δ⌉₊ ≤ km by omega))
  have h_step_47240 : (0 : ℝ) < km := by exact_mod_cast h_step_18379
  have h_step_48850 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_step_47240 two_pos]
    have := (div_le_iff₀ hδ).mp h_step_21612
    linarith
  intro r hr
  obtain ⟨h_step_31073, h_step_33031, h_step_2738⟩ := aux_sym_8214 (Option γ) (aux_sym_311 (σ ⊕ ν) φ) (auxDef_230 ζ φ) (Option σ) den num
    aux_sym_311.aux_sym_167 (.inr (.inr 0)) n km d e hn h_step_18379 r hr
  obtain ⟨aux_sym_9724, h_step_22640⟩ : ∃ aux_sym_9724 : ℝ,
      aux_sym_9724 = min 1 (min (h_step_31073 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * AuxStruct196 + 1))) := ⟨_, rfl⟩
  have h_step_23957 : 0 < aux_sym_9724 := by rw [h_step_22640]; positivity
  have h_step_50593 : aux_sym_9724 ≤ 1 := by rw [h_step_22640]; exact min_le_left _ _
  have h_step_1137 : aux_sym_9724 ≤ h_step_31073 / (2 * d * Fintype.card γ + 1) := by
    rw [h_step_22640]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_step_21548 : aux_sym_9724 ≤ δ / (2 * (d + 1) * AuxStruct196 + 1) := by
    rw [h_step_22640]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_step_2666 : 2 * d * Fintype.card γ * aux_sym_9724 ≤ h_step_31073 := by
    have := (le_div_iff₀ (by positivity)).mp h_step_1137
    linear_combination this + h_step_23957.le
  have h_step_733 : ((d : ℝ) + 1) * AuxStruct196 * aux_sym_9724 ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp h_step_21548
    linear_combination this / 2 + h_step_23957.le / 2
  refine ⟨aux_sym_9724, h_step_23957, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_step_36891 aux_sym_4395 hD aux_sym_5102 hβ hfin hinf horder
  have h_step_18584 : aux_sym_7133 F ≤ aux_sym_9724 * J := hdisc
  have h_step_8284 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have h_step_35628 : 0 < J := by
    by_contra h
    have : aux_sym_9724 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_23957.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_step_35628.le h_step_50593
    linarith
  have h_step_2009 : aux_sym_7133 F ≤ J := h_step_18584.trans (mul_le_of_le_one_left h_step_35628.le h_step_50593)
  have h_step_40677 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => ((aux_sym_8186 F).2 x 0).2.2.2.1
  have h_step_28746 : ∀ m : ℤ, aux_sym_2211 (m : 𝓞 F) = aux_sym_17 m := fun m => ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (|C0| + 1) * J := ⟨_, rfl⟩
  have h_step_14704 : 0 ≤ L := by rw [hL]; positivity
  have aux_sym_9303 : L + 1 ≤ (|C0| + 2) * J := by rw [hL]; linear_combination hJ1
  have aux_sym_10160 : ∀ g, ht (c g) ≤ L := fun g => (hc g).trans (by
    rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) h_step_35628.le)
  have h_step_23322 : C0 * J ≤ |C0| * J := mul_le_mul_of_nonneg_right (le_abs_self C0) h_step_35628.le
  have aux_sym_7773 : |C0| * J ≤ L := by rw [hL]; linear_combination h_step_35628.le
  have h_step_14728 : ∀ l, ht (t l) ≤ L := fun l => ((h_step_36891 l).trans h_step_23322).trans aux_sym_7773
  have h_step_43734 : ht ϑ ≤ L := (aux_sym_4395.trans h_step_23322).trans aux_sym_7773
  have h_step_39816 := hAD F c t L h_step_14704 aux_sym_10160 h_step_14728
  have h_step_34892 : ∀ A : ℝ, 0 ≤ A → A ≤ ∑ f, ∑ i, h_step_10951 f i + ∑ f, h_step_1881 f → (A + aux_sym_3344) * (L + 1) ≤ aux_sym_3535 * J := by
    intro A h_step_37854 hA
    rw [h_step_30659]
    calc (A + aux_sym_3344) * (L + 1) ≤ (∑ f, ∑ i, h_step_10951 f i + ∑ f, h_step_1881 f + aux_sym_3344) * ((|C0| + 2) * J) :=
          mul_le_mul (by linarith) aux_sym_9303 (by linarith) (by positivity)
      _ = _ := by ring
  have hz : ∀ f i, ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) ≤ aux_sym_3535 * J := by
    intro f i
    have h1 := h_step_15700 f i F c t ϑ L h_step_14704 aux_sym_10160 h_step_14728 h_step_43734
    have h2 := aux_le_lem_9477 (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i)) (aux_sym_636 c t 𝒜.D)
    have h3 : h_step_10951 f i ≤ ∑ f, ∑ i, h_step_10951 f i :=
      (Finset.single_le_sum (fun i _ => h_step_40614 f i) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun f => ∑ i, h_step_10951 f i) (fun f _ => Finset.sum_nonneg fun i _ => h_step_40614 f i)
          (Finset.mem_univ f))
    have h4 := h_step_34892 (h_step_10951 f i) (h_step_40614 f i) (by linarith)
    linear_combination h2 + h1 + h_step_39816 + h4
  have h_step_17477 : ∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) ≤ aux_sym_3535 * J := by
    intro f
    refine ⟨div_ne_zero (hβ f) hD, ?_⟩
    have h1 := h_step_34401 f F c t ϑ L h_step_14704 aux_sym_10160 h_step_14728 h_step_43734
    have h2 := aux_le_lem_9477 (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) (aux_sym_636 c t 𝒜.D)
    have h3 : h_step_1881 f ≤ ∑ f, h_step_1881 f := Finset.single_le_sum (fun f _ => h_step_55983 f) (Finset.mem_univ f)
    have h4 := h_step_34892 (h_step_1881 f) (h_step_55983 f) (by linarith)
    linear_combination h2 + h1 + h_step_39816 + h4
  obtain ⟨AuxStruct65, aux_sym_3429, h_step_49703, h_step_21718, hyc⟩ := denominator F γ c
  obtain ⟨aux_sym_4937, aux_sym_6810, h_step_42068, h_step_13953, aux_sym_5826⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (aux_sym_9724 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, aux_sym_9724 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (|C0| * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, |C0| * J := Finset.sum_le_sum fun l _ => (h_step_36891 l).trans h_step_23322
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_20616 : Real.log AuxStruct65 ≤ d * (Fintype.card γ * (aux_sym_9724 * J)) := by
    rw [← hdR]; exact h_step_21718.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_step_24299 : ∀ g, aux_sym_2211 (aux_sym_3429 g) ≤ 2 * d * (Fintype.card γ * (aux_sym_9724 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_step_43343 : Real.log aux_sym_4937 ≤ d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by
    rw [← hdR]; exact h_step_13953.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_step_36007 : ∀ l, aux_sym_2211 (aux_sym_6810 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := fun l => by
    rw [← hdR]; exact (aux_sym_5826 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_step_14652 : aux_sym_2211 (AuxStruct65 : 𝓞 F) = Real.log AuxStruct65 := by
    rw [← log_eq_lem_24 AuxStruct65 h_step_49703, ← h_step_28746]; norm_cast
  have h_step_48505 : aux_sym_2211 (aux_sym_4937 : 𝓞 F) = Real.log aux_sym_4937 := by
    rw [← log_eq_lem_24 aux_sym_4937 h_step_42068, ← h_step_28746]; norm_cast
  have h_step_40346 : 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right aux_sym_7198 h_step_35628.le
    linarith
  obtain ⟨nn, ww, aux_sym_6666, gg, U, M, μ, h_step_43627, h_step_39372, h_step_36821, hyg, h_step_20257, h_step_55386, h_step_23455, h_step_19085, aux_sym_7333, h_step_29749, h_step_27654, hS0, aux_sym_8526, hnorm⟩ :=
    h_step_10881 F hd J (fun f i => mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D)
      (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b h_step_2009 hz h_step_17477 hfin hinf
  obtain ⟨aux_sym_1305, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_step_12390 : 0 ≤ h_step_43627 := (h_step_40677 _).trans (h_step_36821 aux_sym_1305 true).2.1
  have h_step_48164 : 0 ≤ h_step_39372 := (h_step_40677 _).trans (hyg aux_sym_1305).1
  let x : aux_sym_311 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (aux_sym_4937 : 𝓞 F) aux_sym_6810)
    (Sum.elim (fun q => if q.2 = 2 then aux_sym_6666 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : auxDef_230 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let aux_sym_5578 : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (AuxStruct65 : 𝓞 F) aux_sym_3429
  let τ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_39372 / J else if q.2 = 3 then (km : ℝ) else h_step_43627 / J)
        (fun j => if j = 0 then (km : ℝ) else aux_sym_2211 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_step_43627 / J)
  have hxd : ∀ f s, x (aux_sym_311.aux_decl_360 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = aux_sym_6666 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (aux_sym_3429 g) = algebraMap (𝓞 F) F (AuxStruct65 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (aux_sym_6810 l) = algebraMap (𝓞 F) F (aux_sym_4937 : 𝓞 F) * t l
      rw [map_natCast]; exact (aux_sym_5826 l).1) aux_sym_5102
  dsimp only at hP
  obtain ⟨h_step_13888, -, h_step_16068⟩ := hP
  have h_step_18403 := fun j s => sum_prod_lem_33 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (aux_sym_636 c t 𝒜.D)
    (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f true)) ^ (n * k)
      / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (aux_sym_6666 f : F) * nn f true ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have aux_sym_6639 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f false)) ^ (n * k)
      / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have aux_sym_8200 : ∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have aux_sym_8036 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_13888.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (Nat.cast_ne_zero.mpr h_step_49703.ne'))
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (Nat.cast_ne_zero.mpr h_step_42068.ne'))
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
      aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := alg_hom_of_number_field_mvpoly_lem _ _ _
  have hrel := (h_step_16068 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show aux_sym_636 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) := ((h_step_36821 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_18403, h_step_18403, hS, aux_sym_6639]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) * aux_sym_8526⟩
  have h_step_1326 : (AuxStruct196 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_step_47642 h_step_35628.le
  have h_step_15598 : 2 * ((d : ℝ) * (Fintype.card γ * (aux_sym_9724 * J))) ≤ h_step_31073 * J := by
    have := mul_le_mul_of_nonneg_right h_step_2666 h_step_35628.le
    linear_combination this
  have h_step_32429 : 0 ≤ (d : ℝ) * (Fintype.card γ * (aux_sym_9724 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by positivity
  have aux_sym_2202 : AuxNs6790 den num km h_step_31073 J c' aux_sym_5578 τ (AuxStruct65 : ℤ) := by
    refine ⟨h_step_18584.trans (mul_le_mul_of_nonneg_right ?_ h_step_35628.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : aux_sym_9724 ≤ h_step_31073 := h_step_1137.trans (div_le_self h_step_33031.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show aux_sym_2211 (AuxStruct65 : 𝓞 F) ≤ h_step_31073 * J
        rw [h_step_14652]
        linear_combination h_step_20616 + h_step_32429 + h_step_15598
      | some g =>
        show aux_sym_2211 (aux_sym_3429 g) ≤ h_step_31073 * J
        linear_combination h_step_24299 g + h_step_15598
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show aux_sym_2211 (aux_sym_4937 : 𝓞 F) ≤ km * J
          rw [h_step_48505]
          linear_combination h_step_43343 + hpost + h_step_40346
        | some l =>
          exact ⟨(h_step_36007 l).trans h_step_40346, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (nn f false) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f false).2.1
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (nn f true) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f true).2.1
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (aux_sym_6666 f) ≤ h_step_39372 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (hyg f).1
          · show h_step_39372 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_55386.trans h_step_1326
        · refine ⟨?_, le_rfl⟩
          show aux_sym_2211 (gg f) ≤ km * J
          exact (hyg f).2.trans h_step_1326
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show aux_sym_2211 U ≤ km * J
          exact h_step_19085.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 M ≤ aux_sym_2211 M / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']
          · show aux_sym_2211 M / J ≤ km
            rw [div_le_iff₀ h_step_35628]
            exact (h_step_29749.trans (mul_le_mul_of_nonneg_left h_step_2009 (Nat.cast_nonneg AuxStruct196))).trans h_step_1326
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show aux_sym_2211 μ ≤ km * J
          exact h_step_27654.trans h_step_1326
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show aux_sym_2211 (ww f s i) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact ((h_step_36821 f s).2.2 i).2
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
    · intro h0
      have h_step_51736 : aux_sym_636 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_step_51736, map_zero])
    · intro l
      show aux_sym_636 c' x den * w' l = aux_sym_636 c' x (num l)
      apply inj
      rw [map_mul, hden, alg_hom_of_number_field_mvpoly_lem]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_step_49703.ne', ?_⟩
      rw [log_eq_lem_24 AuxStruct65 h_step_49703]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_step_35628.le h_step_50593)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_step_54714 h_step_35628.le
      linear_combination h_step_20616 + h1 + h2
  have h_step_53492 : 0 ≤ aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) := by
    have := h_step_40677 M
    positivity
  have h_step_32336 : ((d : ℝ) * (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) + 1 / km) * J ≤
      aux_sym_17 (Algebra.norm ℤ (aux_sym_5578 (.inl (.inr (.inr 0))))) := by
    show _ ≤ aux_sym_17 (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) + 1 / km) * J =
        d * aux_sym_2211 M + d * (h_step_39372 + ((n * k : ℕ) : ℝ) * h_step_43627) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * aux_sym_2211 M ≤ d * (AuxStruct196 * aux_sym_7133 F) := mul_le_mul_of_nonneg_left h_step_29749 (Nat.cast_nonneg d)
    have h_step_54995 : ((d : ℝ) + 1) * AuxStruct196 * aux_sym_7133 F ≤ ((d : ℝ) + 1) * AuxStruct196 * (aux_sym_9724 * J) :=
      mul_le_mul_of_nonneg_left h_step_18584 (by positivity)
    have h_c : ((d : ℝ) + 1) * AuxStruct196 * aux_sym_9724 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_733 h_step_35628.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_48850 h_step_35628.le
    linear_combination hnorm + horder + h_a + h_step_54995 + h_c + h_e
  have aux_sym_9871 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (AuxStruct65 : ℤ) → ∀ s : 𝓞 F →+* WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
      AuxNs409 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) aux_sym_311.aux_sym_167 (.inr (.inr 0)) τ
        (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) e km := by
    intro p _ hp h_step_13302 s
    have h_step_24050 : ¬ p ∣ AuxStruct65 := fun h => h_step_13302 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (AuxStruct65 : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (AuxStruct65 : WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).coeff 0 =
          WittVector.constantCoeff (AuxStruct65 : WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_step_24050 ((CharP.cast_eq_zero_iff (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p AuxStruct65).mp h0)
    have hu : s (AuxStruct65 : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_step_32556 := of_number_field_mvpoly_lem_3 hI AuxStruct65 aux_sym_3429 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, aux_sym_8602, h_step_43335, h_step_47082, hQ⟩ := h_step_39156 p (by omega) _ h_step_32556
    have h_step_37944 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (aux_sym_3429 g)) := fun g => by
      show s (aux_sym_3429 g) = s (AuxStruct65 : 𝓞 F) * (↑hsN.unit⁻¹ * s (aux_sym_3429 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (aux_sym_311.aux_decl_360 f true)) ≤ h_step_43627 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_39372 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_step_43627 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_step_37944 m Q A R h aux_sym_8602 h_step_43335 h_step_47082 hQ τ (h_step_43627 / J) (h_step_39372 / J) (div_nonneg h_step_12390 h_step_35628.le) hτ km hkk'
  have aux_sym_4336 := h_step_2738 F hd J _ c' aux_sym_5578 τ (AuxStruct65 : ℤ) aux_sym_2202 h_step_53492 h_step_32336 aux_sym_9871
  exact of_number_field_alg_hom_lem_3 aux_sym_8186 _ (aux_sym_4937 : 𝓞 F) (Nat.cast_ne_zero.mpr h_step_42068.ne') (fun l => aux_sym_6810 (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (aux_sym_5826 (.inl l)).1) aux_sym_4336

end aux_sym_5167.V.aux_sym_309
