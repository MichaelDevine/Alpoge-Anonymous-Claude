import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.NumberField.NumberFieldMvpolyPolyLe54
import Proofs.NumberField.NumberFieldMvpolyPoly118
import Proofs.NumberField.NumberFieldPlaceMvpolyEq36

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module _root_.aux_sym_4157
  Height aux_sym_5167.V.aux_sym_7037
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

theorem aux_lem_18748 : auxDef_1733 := by
  intro a G G' hS aux_sym_8214 merge aux_sym_2690 input h_step_12901 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn h_step_5371 h_step_39163 h_step_39156 hsize hcover h_step_32629 h_step_21196 h_step_36931
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have denominator := aux_sym_5681.aux_sym_309.aux_lem_19784
  have aux_sym_8186 := aux_sym_5681.aux_sym_309.aux_lem_23513
  have h_step_25411 : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at h_step_32629; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have h_step_33377 : card γ ≤ sz := by omega
  obtain ⟨aux_sym_6198, hsa⟩ : ∃ aux_sym_6198 : ℕ, aux_sym_6198 = sz + a := ⟨_, rfl⟩
  have h_step_32266 : sz ≤ aux_sym_6198 := by omega
  have h_step_2489 : card γ ≤ aux_sym_6198 := by omega
  have h_step_49639 : card (σ ⊕ ν) ≤ aux_sym_6198 := by rw [Fintype.card_sum]; omega
  obtain ⟨aux_sym_3946, h_step_2469⟩ : ∃ aux_sym_3946 : ℕ, aux_sym_3946 = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, h_step_5863, h_step_26664, hnum, hpres⟩ :=
    aux_sym_2690 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e aux_sym_3946 hW (by omega) (aux_lem_11972 hcover (by omega))
  obtain ⟨h_step_857, h_step_13974⟩ : ∃ h_step_857 : ℕ, h_step_857 = G aux_sym_3946 + aux_sym_6198 := ⟨_, rfl⟩
  obtain ⟨Hc, h_step_3871⟩ : ∃ Hc : ℕ, Hc = aux_sym_9190.aux_sym_183.AuxNs239.auxDef_12796 G aux_sym_6198 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + aux_sym_6198 + n * k := ⟨_, rfl⟩
  obtain ⟨AuxStruct196, h_step_3486, h_step_10881⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, aux_sym_9143⟩ : ∃ km : ℕ, km = G h_step_857 + AuxStruct196 + 2 * d * aux_sym_6198 * aux_sym_6198 + d * aux_sym_6198 + 2 * aux_sym_6198 + k + 1 :=
    ⟨_, rfl⟩
  have h_step_515 : G h_step_857 ≤ km := by omega
  have h_step_3248 : k + 1 ≤ km := by omega
  have h_step_18379 : 0 < km := by omega
  have h_step_47642 : (AuxStruct196 : ℝ) ≤ km := by exact_mod_cast (show AuxStruct196 ≤ km by omega)
  have aux_sym_7198 : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * aux_sym_6198 * aux_sym_6198 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h_step_49639) h_step_32266
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have h_step_54714 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * aux_sym_6198 := Nat.mul_le_mul_left _ h_step_2489
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_step_47240 : (0 : ℝ) < km := by exact_mod_cast h_step_18379
  have h_step_48850 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ h_step_47240 two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨aux_sym_8244, hg3⟩ : ∃ aux_sym_8244 : ℕ, aux_sym_8244 = km + G aux_sym_3946 + 8 * (aux_sym_6198 * aux_sym_6198) + 8 * aux_sym_6198 + 8 := ⟨_, rfl⟩
  have h_step_37089 : n + km + d + e + card (Option γ) + card (aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ) + card
      (aux_sym_5681.aux_sym_309.optionDef_102 ζ φ) +
      card (Option σ) ≤ aux_sym_8244 := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (aux_sym_6198 * aux_sym_6198) := by
      have := Nat.mul_le_mul (show card φ ≤ aux_sym_6198 by omega) (show card ζ ≤ aux_sym_6198 by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (aux_sym_6198 * aux_sym_6198) := by omega
    omega
  have h_step_15412 : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨h_step_31073, h_step_22679, h_step_2738⟩ := aux_sym_8214 (Option γ) (aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ)
      (aux_sym_5681.aux_sym_309.optionDef_102 ζ φ) (Option σ) den
    num aux_sym_5681.aux_sym_309.aux_sym_758.aux_sym_167 (.inr (.inr 0)) n km d e aux_sym_8244 Q r h_step_15412 hn h_step_18379 h_step_37089
    (aux_sym_6714 h_step_5863 (by omega)) (fun l => aux_sym_6714 (hnum l) (by omega)) h_step_36931
  have hE := aux_lem_33159 hS (h_step_16219 := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) h_step_33377 hsa h_step_2469 h_step_3871 hg1 h_step_3486 h_step_13974 aux_sym_9143 hg3
  have h_step_27561 : (Q + 2) ^ G aux_sym_8244 * (2 * d * card γ + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact aux_le_lem_9196 hE
  have h_step_34978 : 1 ≤ (((Q + 2) ^ G aux_sym_8244 : ℕ) : ℝ) * h_step_31073 := by push_cast; exact h_step_22679
  obtain ⟨aux_sym_9724, h_step_20200, h_step_23957, h_step_50593, h_step_1137, h_step_2666, h_step_733⟩ :=
    aux_le_lem_5878 (Nat.one_le_pow _ _ (by omega)) h_step_25411 h_step_32629 h_step_34978 h_step_27561
  refine ⟨aux_sym_9724, by push_cast at h_step_20200; exact h_step_20200, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc h_step_36891 aux_sym_4395 hD aux_sym_5102 hβ hfin hinf horder
  have h_step_18584 : aux_sym_7133 F ≤ aux_sym_9724 * J := hdisc
  have h_step_8284 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have h_step_35628 : 0 < J := pos_of_mul_pos_right (by linarith) h_step_23957.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_step_35628.le h_step_50593
    linarith
  have h_step_2009 : aux_sym_7133 F ≤ J := h_step_18584.trans (mul_le_of_le_one_left h_step_35628.le h_step_50593)
  have h_step_40677 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => ((aux_sym_8186 F).2 x 0).2.2.2.1
  have h_step_28746 : ∀ m : ℤ, aux_sym_2211 (m : 𝓞 F) = aux_sym_5167.aux_sym_17 m := fun m => ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_step_23322 : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right h_step_21196 h_step_35628.le
  have h_step_19814 : (sz : ℝ) * J ≤ aux_sym_6198 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_32266) h_step_35628.le
  have h_step_15598 : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left h_step_35628.le h_step_50593)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (h_step_36891 l).trans h_step_23322
  have h_step_31274 : ht ϑ ≤ sz * J := aux_sym_4395.trans h_step_23322
  have hquot : ∀ P, AuxNs4315 sz P → ht (mvpolyPolyEvalDef_8 c t ϑ P / aux_sym_416 c t 𝒜.D) ≤ Hc
      * J :=
    fun P hP => h_step_3871 ▸ aux_sym_9190.aux_sym_183.AuxNs239.le_of_number_field_mvpoly_lem_3 quot
        (aux_sym_6714 hcover.1 h_step_32266)
      (of_mvpoly_poly_lem_7 hP h_step_32266) h_step_2489 h_step_49639 c t ϑ J hJ1 h_step_15598 (fun l => (htJ l).trans h_step_19814)
      (h_step_31274.trans h_step_19814)
  have hz : ∀ f i, ht (mvpolyPolyEvalDef_8 c t ϑ (𝒜.z f i) / aux_sym_416 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have h_step_17477 : ∀ f, mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨AuxStruct65, aux_sym_3429, h_step_49703, h_step_21718, hyc⟩ := denominator F γ c
  obtain ⟨aux_sym_4937, aux_sym_6810, h_step_42068, h_step_13953, aux_sym_5826⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (aux_sym_9724 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, aux_sym_9724 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (h_step_36891 l).trans h_step_23322
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_20616 : Real.log AuxStruct65 ≤ d * (Fintype.card γ * (aux_sym_9724 * J)) := by
    rw [← hdR]; exact h_step_21718.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_step_24299 : ∀ g, aux_sym_2211 (aux_sym_3429 g) ≤ 2 * d * (Fintype.card γ * (aux_sym_9724 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_step_43343 : Real.log aux_sym_4937 ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact h_step_13953.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_step_36007 : ∀ l, aux_sym_2211 (aux_sym_6810 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (aux_sym_5826 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_step_14652 : aux_sym_2211 (AuxStruct65 : 𝓞 F) = Real.log AuxStruct65 := by
    rw [← aux_sym_5681.aux_sym_309.log_eq_lem_24 h_step_49703, ← h_step_28746]; norm_cast
  have h_step_48505 : aux_sym_2211 (aux_sym_4937 : 𝓞 F) = Real.log aux_sym_4937 := by
    rw [← aux_sym_5681.aux_sym_309.log_eq_lem_24 h_step_42068, ← h_step_28746]; norm_cast
  have h_step_40346 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right aux_sym_7198 h_step_35628.le
    linarith
  obtain ⟨nn, ww, aux_sym_6666, gg, U, M, μ, h_step_43627, h_step_39372, h_step_36821, hyg, h_step_20257, h_step_55386, h_step_23455, h_step_19085, aux_sym_7333, h_step_29749, h_step_27654, hS0, aux_sym_8526,
    hnorm⟩ :=
    h_step_10881 F hd J (fun f i => mvpolyPolyEvalDef_8 c t ϑ (𝒜.z f i) / aux_sym_416 c t 𝒜.D)
      (fun f => mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D) pa pb h_step_2009 hz h_step_17477
          hfin hinf
  obtain ⟨aux_sym_1305, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_step_12390 : 0 ≤ h_step_43627 := (h_step_40677 _).trans (h_step_36821 aux_sym_1305 true).2.1
  have h_step_48164 : 0 ≤ h_step_39372 := (h_step_40677 _).trans (hyg aux_sym_1305).1
  let x : aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (aux_sym_4937 : 𝓞 F) aux_sym_6810)
    (Sum.elim
      (fun q => if q.2 = 2 then aux_sym_6666 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : aux_sym_5681.aux_sym_309.optionDef_102 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let aux_sym_5578 : aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ ⊕ aux_sym_5681.aux_sym_309.optionDef_102 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (AuxStruct65 : 𝓞 F) aux_sym_3429
  let τ : aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ ⊕ aux_sym_5681.aux_sym_309.optionDef_102 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_39372 / J else if q.2 = 3 then (km : ℝ) else h_step_43627 / J)
        (fun j => if j = 0 then (km : ℝ) else aux_sym_2211 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_step_43627 / J)
  have hxd : ∀ f s, x (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f s) = nn f s :=
      by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = aux_sym_6666 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (aux_sym_3429 g) = algebraMap (𝓞 F) F (AuxStruct65 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (aux_sym_6810 l) = algebraMap (𝓞 F) F (aux_sym_4937 : 𝓞 F) * t l
      rw [map_natCast]; exact (aux_sym_5826 l).1) aux_sym_5102
  dsimp only at hP
  obtain ⟨h_step_13888, -, h_step_16068⟩ := hP
  have h_step_18403 :=
      fun j s => aux_sym_5681.aux_sym_309.sum_prod_lem_33 (n * k) (fun v => algebraMap (𝓞 F) F (x v))
          (aux_sym_416 c t 𝒜.D)
    (fun f => mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) ^ (n * k) /
        (mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D) =
      ∑ f, (aux_sym_6666 f : F) * nn f true ^ (n * k) / (mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t
          𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have aux_sym_6639 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false)) ^ (n * k) /
        (mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c
          t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have aux_sym_8200 : ∏ f, mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun f _ => hβ f
  have aux_sym_8036 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (aux_sym_416 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_13888.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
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
  have hden : algebraMap (𝓞 F) F (aux_sym_416 c' x den) =
      aux_sym_416 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    aux_sym_5681.aux_sym_309.alg_hom_of_number_field_mvpoly_lem _ _ _
  have hrel := (h_step_16068 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change aux_sym_416 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyEvalDef_8 c t ϑ (𝒜.z f i) / aux_sym_416 c t 𝒜.D) := ((h_step_36821 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_18403, h_step_18403, hS, aux_sym_6639]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f)) * aux_sym_8526⟩
  have h_step_1326 : (AuxStruct196 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_step_47642 h_step_35628.le
  have h_step_15598 : 2 * ((d : ℝ) * (Fintype.card γ * (aux_sym_9724 * J))) ≤ h_step_31073 * J := by
    have := mul_le_mul_of_nonneg_right h_step_2666 h_step_35628.le
    linear_combination this
  have h_step_32429 : 0 ≤ (d : ℝ) * (Fintype.card γ * (aux_sym_9724 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have aux_sym_2202 : aux_sym_5681.aux_sym_309.AuxNs6790 den num km h_step_31073 J c' aux_sym_5578 τ (AuxStruct65 : ℤ) := by
    refine ⟨h_step_18584.trans (mul_le_mul_of_nonneg_right ?_ h_step_35628.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact h_step_1137
    · intro o
      cases o with
      | none =>
        change aux_sym_2211 (AuxStruct65 : 𝓞 F) ≤ h_step_31073 * J
        rw [h_step_14652]
        linear_combination h_step_20616 + h_step_32429 + h_step_15598
      | some g =>
        change aux_sym_2211 (aux_sym_3429 g) ≤ h_step_31073 * J
        linear_combination h_step_24299 g + h_step_15598
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change aux_sym_2211 (aux_sym_4937 : 𝓞 F) ≤ km * J
          rw [h_step_48505]
          linear_combination h_step_43343 + hpost + h_step_40346
        | some l =>
          exact ⟨(h_step_36007 l).trans h_step_40346, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (nn f false) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f false).2.1
          · change h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (nn f true) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f true).2.1
          · change h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (aux_sym_6666 f) ≤ h_step_39372 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (hyg f).1
          · change h_step_39372 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_55386.trans h_step_1326
        · refine ⟨?_, le_rfl⟩
          change aux_sym_2211 (gg f) ≤ km * J
          exact (hyg f).2.trans h_step_1326
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change aux_sym_2211 U ≤ km * J
          exact h_step_19085.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 M ≤ aux_sym_2211 M / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']
          · change aux_sym_2211 M / J ≤ km
            rw [div_le_iff₀ h_step_35628]
            exact (h_step_29749.trans (mul_le_mul_of_nonneg_left h_step_2009 (Nat.cast_nonneg AuxStruct196))).trans h_step_1326
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change aux_sym_2211 μ ≤ km * J
          exact h_step_27654.trans h_step_1326
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change aux_sym_2211 (ww f s i) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact ((h_step_36821 f s).2.2 i).2
          · change h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
    · intro h0
      have h_step_51736 : aux_sym_416 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_step_51736, map_zero])
    · intro l
      change aux_sym_416 c' x den * w' l = aux_sym_416 c' x (num l)
      apply inj
      rw [map_mul, hden, aux_sym_5681.aux_sym_309.alg_hom_of_number_field_mvpoly_lem]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_step_49703.ne', ?_⟩
      rw [aux_sym_5681.aux_sym_309.log_eq_lem_24 h_step_49703]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_step_35628.le h_step_50593)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_step_54714 h_step_35628.le
      linear_combination h_step_20616 + h1 + h2
  have h_step_53492 : 0 ≤ aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) := by
    have := h_step_40677 M
    positivity
  have h_step_32336 : ((d : ℝ) * (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) + 1 / km) * J ≤
      aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (aux_sym_5578 (.inl (.inr (.inr 0))))) := by
    change _ ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U)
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
  have aux_sym_9871 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (AuxStruct65 : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p), aux_sym_5681.aux_sym_309.auxDef_2253 p _ n
          (aux_sym_5681.aux_sym_309.specialize (s ∘ c') den)
        (fun l => aux_sym_5681.aux_sym_309.specialize (s ∘ c') (num l)) aux_sym_5681.aux_sym_309.aux_sym_758.aux_sym_167
            (.inr (.inr 0)) τ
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
    have h_step_32556 := aux_sym_5681.aux_sym_309.of_number_field_mvpoly_lem_3 hI AuxStruct65 aux_sym_3429 (fun g => (hyc g).1) s _ hu
    have himp := h_step_39156 p (by omega) _ h_step_32556
    have h_step_37944 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (aux_sym_3429 g)) := fun g => by
      change s (aux_sym_3429 g) = s (AuxStruct65 : 𝓞 F) * (↑hsN.unit⁻¹ * s (aux_sym_3429 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) ≤ h_step_43627 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_39372 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_step_43627 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨aux_sym_1305⟩
    exact input γ σ ν ζ φ 𝒜 n k e h_step_857 den cof num hn hW hpres (by omega)
      (aux_lem_11972 hcover (by omega)) (aux_sym_6714 h_step_5863 (by omega))
      (aux_sym_6714 h_step_26664 (by omega)) (fun l => aux_sym_6714 (hnum l) (by omega)) p (s ∘ c') _
      h_step_37944 himp τ (h_step_43627 / J) (h_step_39372 / J) (div_nonneg h_step_12390 h_step_35628.le) hτ km h_step_515
  have aux_sym_4336 := h_step_2738 F hd J _ c' aux_sym_5578 τ (AuxStruct65 : ℤ) aux_sym_2202 h_step_53492 h_step_32336 aux_sym_9871
  exact aux_sym_5681.aux_sym_309.of_number_field_alg_hom_lem _ (aux_sym_4937 : 𝓞 F) (Nat.cast_ne_zero.mpr h_step_42068.ne')
    (fun l => aux_sym_6810 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (aux_sym_5826 (.inl l)).1) aux_sym_4336

end aux_sym_4781.aux_sym_9190.AuxNs896
