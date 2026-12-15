import Proofs.MatrixLinear.MatrixLinearNs1114IdealSubmoduleAbs
noncomputable section
namespace Arithmetic2.EffectiveForm.MatrixLinearNs1114
open CoreArithmeticNs3662
set_option linter.unusedSectionVars false

theorem core_arithmetic_exists_lem_1376 {P : Type} [PolynomialRingsNs10 P] {g : P → ℕ} (tg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun π => 2 * g π + 1 :=
  ((ArtinGaloisNs2378.const 2).mul tg).add (.const 1)

theorem core_arithmetic_exists_lem_1062 (pb : MatrixLinearStruct74) {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
    {R : ∀ π x, Place ℂ (C π x).K → Prop} (hc : ConvexMeasureNs1422 Γ C)
    (hR : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q, ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) Q →
      PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : PolynomialRingsNs30 Γ fun π x => ∃ Q, R π x Q := by
  refine PolynomialRingsNs30.congr (pb.ex (W := fun _ => Unit) (R := fun π x Q => R π x (Q ())) hc (FewOptimal.const Unit)
    fun Γ' ρ Q hQ => hR Γ' ρ _ (hQ.core_arithmetic_exists_lem_24 (Hom.core_arithmetic_eq_lem_114 Γ') fun _ => ())) fun π x => ?_
  exact ⟨fun ⟨Q, h⟩ => ⟨fun _ => Q, h⟩, fun ⟨Q, h⟩ => ⟨_, h⟩⟩

theorem core_arithmetic_eq_lem_920 (dl : ArtinGaloisStruct68) (pb : MatrixLinearStruct74) {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
    {R : ∀ π x, Place ℂ (C π x).K → Prop} (hc : ConvexMeasureNs1422 Γ C)
    (hR : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q, ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) Q →
      PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : PolynomialRingsNs30 Γ fun π x => ∀ Q, R π x Q :=
  PolynomialRingsNs30.congr (dl.not (core_arithmetic_exists_lem_1062 pb (R := fun π x Q => ¬R π x Q) hc fun Γ' ρ Q hQ => dl.not (hR Γ' ρ Q hQ)))
    fun _ _ => not_exists_not.symm

theorem core_arithmetic_eq_lem_4430 (fd : IsMatrixLinearEqPred118) (dl : ArtinGaloisStruct68) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) {Γ : ComplexAnalyticNs64}
    {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {Q Q' : ∀ π x, Place ℂ (C π x).K} (hc : ConvexMeasureNs1422 Γ C) (hQ : ArtinGaloisNs1704 Γ C Q)
    (hQ' : ArtinGaloisNs1704 Γ C Q') : PolynomialRingsNs30 Γ fun π x => Q π x = Q' π x := by
  obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
  refine PolynomialRingsNs30.congr (kl.prop_fld_2034 (R := fun π x f => (Q π x).suppSumProdDef 1 f → (Q' π x).suppSumProdDef 1 f) (fun π => g π + 1) hc
    (tg.add (.const 1)) ?_ fun Γ' ρ f hf => dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (pb.zero (hc.pull ρ) (hQ'.pull ρ) hf)) fun π x => ?_
  · intro π x h
    obtain ⟨linear_recurrence_eq_lem_96, h_step_hyp_51310, core_arithmetic_eq_zero_lem_46⟩ := (fd ℂ (C π x).K).single (Q π x)
    have e : Q' π x = Q π x :=
      (core_arithmetic_eq_zero_lem_46 _).1 (h linear_recurrence_eq_lem_96 (h_step_hyp_51310.trans (Nat.add_le_add_right (hg π x) 1)) ((core_arithmetic_eq_zero_lem_46 _).2 rfl))
    exact fun f hf => e ▸ hf
  · constructor
    · intro e f hf
      exact e ▸ hf
    · intro h
      obtain ⟨linear_recurrence_eq_lem_96, -, core_arithmetic_eq_zero_lem_46⟩ := (fd ℂ (C π x).K).single (Q π x)
      exact ((core_arithmetic_eq_zero_lem_46 _).1 (h linear_recurrence_eq_lem_96 ((core_arithmetic_eq_zero_lem_46 _).2 rfl))).symm

section
variable {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K]

theorem core_arithmetic_prop_lem_3680 (L : LinearRecurrenceNs64) (P : Place ℂ K) (f : K) :
    P.suppSumProdDef 0 f ↔ ∃ c : ℂ, P.suppSumProdDef 1 (f - algebraMap ℂ K c) := by
  constructor
  · intro h
    exact ⟨_, L.val_fld_4816 ℂ K P f h⟩
  · rintro ⟨c, hc⟩
    have h1 : P.suppSumProdDef 0 (algebraMap ℂ K c) := by
      by_cases c0 : c = 0
      · left
        simp [c0]
      · exact Or.inr (artin_galois_ne_zero_lem_566 L P c0).ge
    have := matrix_linear_eq_lem_11100 L P (sum_mem_lem_1812 P (by norm_num) hc) h1
    rwa [sub_add_cancel] at this

theorem core_arithmetic_iff_lem_898 (L : LinearRecurrenceNs64) (P : Place ℂ K) (f : K) (a : ℂ) :
    a = P.val f ↔ P.suppSumProdDef 1 (f - algebraMap ℂ K a) ∨ (¬P.suppSumProdDef 0 f ∧ a = 0) := by
  constructor
  · rintro rfl
    by_cases h : P.suppSumProdDef 0 f
    · exact Or.inl (L.val_fld_4816 ℂ K P f h)
    · refine Or.inr ⟨h, ?_⟩
      unfold Place.val
      rw [dif_neg]
      exact fun hc => h ((core_arithmetic_prop_lem_3680 L P f).2 hc)
  · rintro (h | ⟨h, rfl⟩)
    · have h0 : P.suppSumProdDef 0 f := (core_arithmetic_prop_lem_3680 L P f).2 ⟨a, h⟩
      have core_arithmetic_eq_lem_15176 := L.val_fld_4816 ℂ K P f h0
      have := matrix_linear_eq_lem_4472 L P core_arithmetic_eq_lem_15176 h
      rw [sub_sub_sub_cancel_left, ← map_sub] at this
      by_contra coeff_ne_zero_of_val_lem
      exact matrix_linear_not_lem_26 L P (sub_ne_zero.2 coeff_ne_zero_of_val_lem) this
    · unfold Place.val
      rw [dif_neg]
      exact fun hc => h ((core_arithmetic_prop_lem_3680 L P f).2 hc)

theorem core_arithmetic_le_lem_1150 (L : LinearRecurrenceNs64) (P : Place ℂ K) {u t : K} (hu : u ≠ 0) (ht : P.nat_deg_exists_lem t = 1)
    (h : P.suppSumProdDef 1 t → P.suppSumProdDef 0 (t / u)) : P.nat_deg_exists_lem u ≤ 1 := by
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_744 P ht
  have h1 := h (Or.inr ht.ge)
  rw [artin_galois_iff_lem_16 P (div_ne_zero matrix_linear_exists_lem_1318 hu), sum_prod_ne_zero_lem_10 L P matrix_linear_exists_lem_1318 hu, ht] at h1
  omega

theorem core_arithmetic_prop_lem_1542 (L : LinearRecurrenceNs64) (P : Place ℂ K) {u : K} (hu : u ≠ 0) (h : P.nat_deg_exists_lem u ≤ 1) (f : K)
    (hf : P.suppSumProdDef 1 f) : P.suppSumProdDef 0 (f / u) := by
  by_cases linear_recurrence_eq_lem_96 : f = 0
  · left
    simp [linear_recurrence_eq_lem_96]
  · rw [artin_galois_iff_lem_16 P linear_recurrence_eq_lem_96] at hf
    rw [artin_galois_iff_lem_16 P (div_ne_zero linear_recurrence_eq_lem_96 hu), sum_prod_ne_zero_lem_10 L P linear_recurrence_eq_lem_96 hu]
    omega

theorem core_arithmetic_iff_lem_180 (L : LinearRecurrenceNs64) (P : Place ℂ K) (u : K) :
    P.nat_deg_exists_lem u = 1 ↔ u ≠ 0 ∧ P.suppSumProdDef 1 u ∧ ∀ f, P.suppSumProdDef 1 f → P.suppSumProdDef 0 (f / u) := by
  constructor
  · intro h
    have hu := matrix_linear_ne_zero_lem_744 P h
    exact ⟨hu, Or.inr h.ge, core_arithmetic_prop_lem_1542 L P hu h.le⟩
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨t, ht⟩ := L.val_fld_3306 ℂ K P
    have := core_arithmetic_le_lem_1150 L P hu ht (h2 t)
    rw [artin_galois_iff_lem_16 P hu] at h1
    omega

theorem core_arithmetic_iff_lem_762 (L : LinearRecurrenceNs64) (P : Place ℂ K) {t : K} (ht : P.nat_deg_exists_lem t = 1) (n : ℤ) (f : K) :
    P.suppSumProdDef n f ↔ P.suppSumProdDef 0 (f / t ^ n) := by
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_744 P ht
  by_cases linear_recurrence_eq_lem_96 : f = 0
  · simp [linear_recurrence_eq_lem_96, Place.suppSumProdDef]
  · have hp : t ^ n ≠ 0 := zpow_ne_zero _ matrix_linear_exists_lem_1318
    rw [artin_galois_iff_lem_16 P linear_recurrence_eq_lem_96, artin_galois_iff_lem_16 P (div_ne_zero linear_recurrence_eq_lem_96 hp), sum_prod_ne_zero_lem_10 L P linear_recurrence_eq_lem_96 hp, artin_galois_eq_zero_lem_668 L P matrix_linear_exists_lem_1318, ht]
    omega

theorem artin_galois_iff_lem_442 (L : LinearRecurrenceNs64) (P : Place ℂ K) (n : ℤ) (f : K) :
    P.suppSumProdDef n f ↔ ∃ t, P.nat_deg_exists_lem t = 1 ∧ P.suppSumProdDef 0 (f / t ^ n) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := L.val_fld_3306 ℂ K P
    exact ⟨t, ht, (core_arithmetic_iff_lem_762 L P ht n f).1 h⟩
  · rintro ⟨t, ht, h⟩
    exact (core_arithmetic_iff_lem_762 L P ht n f).2 h

theorem core_arithmetic_iff_lem_1000 (P : Place ℂ K) (f : K) : P.nat_deg_exists_lem f = 0 ↔ f = 0 ∨ (P.suppSumProdDef 0 f ∧ ¬P.suppSumProdDef 1 f) := by
  by_cases linear_recurrence_eq_lem_96 : f = 0
  · simp [linear_recurrence_eq_lem_96, artin_galois_eq_zero_lem_4]
  · rw [artin_galois_iff_lem_16 P linear_recurrence_eq_lem_96, artin_galois_iff_lem_16 P linear_recurrence_eq_lem_96]
    simp only [linear_recurrence_eq_lem_96, false_or]
    constructor <;> intro h <;> omega

theorem discr_iff_of_prime_lem (L : LinearRecurrenceNs64) (X : Frame ℂ K) (P : Place ℂ K) :
    X.K P = 0 ↔ ∃ u, P.nat_deg_exists_lem u = 1 ∧ P.nat_deg_exists_lem (X.D u) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := L.val_fld_3306 ℂ K P
    have := L.val_fld_2682 ℂ K X P u hu
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, h⟩
    rw [L.val_fld_2682 ℂ K X P u hu, h, neg_zero]

end

variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {Q : ∀ π x, Place ℂ (C π x).K} {φ : ∀ π x, (C π x).K}

theorem core_arithmetic_eq_lem_13548 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) (hc : ConvexMeasureNs1422 Γ C) (hQ : ArtinGaloisNs1704 Γ C Q) (hφ : ArtinGaloisNs1644 Γ C φ) :
    PolynomialRingsNs30 Γ fun π x => (Q π x).suppSumProdDef 0 (φ π x) := by
  refine PolynomialRingsNs30.congr ?_ fun π x => core_arithmetic_prop_lem_3680 L (Q π x) (φ π x)
  exact dl.prop_fld_454 fun Γ' ρ a ha => pb.zero (hc.pull ρ) (hQ.pull ρ)
    (kl.sub (hc.pull ρ) (hφ.pull ρ) (kl.const (hc.pull ρ) ha))

theorem core_arithmetic_eq_lem_25468 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (IsMatrixLinearExistsPred212 : ArtinGaloisStruct208) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) (hc : ConvexMeasureNs1422 Γ C) (hQ : ArtinGaloisNs1704 Γ C Q) (hφ : ArtinGaloisNs1644 Γ C φ) :
    PolynomialRingsNs1346 Γ fun π x => (Q π x).val (φ π x) := by
  refine IsMatrixLinearExistsPred212.graph fun Γ' ρ a ha => ?_
  have hc' := hc.pull ρ
  refine PolynomialRingsNs30.congr ?_ fun π x => core_arithmetic_iff_lem_898 L _ _ _
  exact dl.or (pb.zero hc' (hQ.pull ρ) (kl.sub hc' (hφ.pull ρ) (kl.const hc' ha)))
    (dl.and (dl.not (core_arithmetic_eq_lem_13548 L dl kl pb hc' (hQ.pull ρ) (hφ.pull ρ))) (IsMatrixLinearExistsPred212.eq ha IsMatrixLinearExistsPred212.zero))

theorem core_arithmetic_eq_lem_20950 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (fd : IsMatrixLinearEqPred118) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) (hc : ConvexMeasureNs1422 Γ C) (hQ : ArtinGaloisNs1704 Γ C Q) (hφ : ArtinGaloisNs1644 Γ C φ) :
    PolynomialRingsNs30 Γ fun π x => (Q π x).nat_deg_exists_lem (φ π x) = 1 := by
  obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
  refine PolynomialRingsNs30.congr ?_ fun π x => core_arithmetic_iff_lem_180 L (Q π x) (φ π x)
  refine dl.and (dl.not (kl.eq hc hφ (kl.zero hc))) (dl.and (pb.zero hc hQ hφ) ?_)
  refine kl.prop_fld_2034 (fun π => 2 * g π + 1) hc (core_arithmetic_exists_lem_1376 tg) ?_ fun Γ' ρ f hf =>
    dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (core_arithmetic_eq_lem_13548 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.div (hc.pull ρ) hf (hφ.pull ρ)))
  intro π x h
  by_cases hu : φ π x = 0
  · intro f _
    rw [hu, div_zero]
    exact matrix_linear_eq_lem_12404 _ _
  · obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
    exact core_arithmetic_prop_lem_1542 L _ hu (core_arithmetic_le_lem_1150 L _ hu ht (h t (htd.trans (by have := hg π x; omega))))

theorem core_arithmetic_eq_lem_17490 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (fd : IsMatrixLinearEqPred118) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) {n : Γ.P → ℤ} (hc : ConvexMeasureNs1422 Γ C) (mkPlacedTensor : ArtinGaloisNs2378 n) (hQ : ArtinGaloisNs1704 Γ C Q) (hφ : ArtinGaloisNs1644 Γ C φ) :
    PolynomialRingsNs30 Γ fun π x => (Q π x).suppSumProdDef (n π) (φ π x) := by
  obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
  refine PolynomialRingsNs30.congr ?_ fun π x => artin_galois_iff_lem_442 L (Q π x) (n π) (φ π x)
  refine kl.prop_fld_454 (fun π => 2 * g π + 1) hc (core_arithmetic_exists_lem_1376 tg) ?_ fun Γ' ρ t ht =>
    dl.and (core_arithmetic_eq_lem_20950 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) ht)
      (core_arithmetic_eq_lem_13548 L dl kl pb (hc.pull ρ) (hQ.pull ρ)
        (kl.div (hc.pull ρ) (hφ.pull ρ) (kl.zpow (hc.pull ρ) ht (mkPlacedTensor.comp ρ.core_arithmetic_prop_of_prime_lem_8))))
  rintro π x t ⟨ht, h⟩
  obtain ⟨t', htd, ht'⟩ := (fd ℂ (C π x).K).param (Q π x)
  exact ⟨t', htd.trans (by have := hg π x; omega), ht', (core_arithmetic_iff_lem_762 L _ ht' _ _).1 ((core_arithmetic_iff_lem_762 L _ ht _ _).2 h)⟩

theorem core_arithmetic_eq_zero_lem_904 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) (hc : ConvexMeasureNs1422 Γ C) (hQ : ArtinGaloisNs1704 Γ C Q) (hφ : ArtinGaloisNs1644 Γ C φ) :
    PolynomialRingsNs30 Γ fun π x => (Q π x).nat_deg_exists_lem (φ π x) = 0 := by
  refine PolynomialRingsNs30.congr ?_ fun π x => core_arithmetic_iff_lem_1000 (Q π x) (φ π x)
  exact dl.or (kl.eq hc hφ (kl.zero hc))
    (dl.and (core_arithmetic_eq_lem_13548 L dl kl pb hc hQ hφ) (dl.not (pb.zero hc hQ hφ)))

theorem core_arithmetic_eq_zero_lem_380 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (fd : IsMatrixLinearEqPred118) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) {X : ∀ π x, Frame ℂ (C π x).K} (hc : ConvexMeasureNs1422 Γ C) (hX : ArtinGaloisNs1644 Γ C fun π x => (X π x).x)
    (hQ : ArtinGaloisNs1704 Γ C Q) : PolynomialRingsNs30 Γ fun π x => (X π x).K (Q π x) = 0 := by
  obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
  refine PolynomialRingsNs30.congr ?_ fun π x => discr_iff_of_prime_lem L (X π x) (Q π x)
  refine kl.prop_fld_454 (fun π => 2 * g π + 1) hc (core_arithmetic_exists_lem_1376 tg) ?_ fun Γ' ρ u hu =>
    dl.and (core_arithmetic_eq_lem_20950 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) hu)
      (core_arithmetic_eq_zero_lem_904 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.deriv_sum_eq_of_coeff_lem (hc.pull ρ) (hX.pull ρ) hu))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
  have e1 := L.val_fld_2682 ℂ _ (X π x) (Q π x) u hu
  have e2 := L.val_fld_2682 ℂ _ (X π x) (Q π x) t ht
  exact ⟨t, htd.trans (by have := hg π x; omega), ht, by omega⟩

end Arithmetic2.EffectiveForm.MatrixLinearNs1114
