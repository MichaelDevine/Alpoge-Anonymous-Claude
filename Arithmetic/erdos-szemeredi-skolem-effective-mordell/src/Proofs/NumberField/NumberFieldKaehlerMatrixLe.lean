module
public import Proofs.NumberField.NumberFieldValuationKaehler
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq2
public import Proofs.NumberField.NumberFieldRingHomAlgHom3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealEq2
public import Proofs.NumberField.NumberFieldIdealLocalizationEq
public import Proofs.NumberField.NumberFieldPlaceFinrank8
public import Proofs.Derivation.DerivationKaehlerMatrix2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

namespace AuxNs6285

theorem aux_le_lem_6667 {n z P Q E aux_sym_6360 : ℝ} (hE : 0 < E) (hQ : 0 < Q) (hP : 0 ≤ P) (hlg : 0 ≤ aux_sym_6360)
    (h : E * n ≤ -z) : n * P / Q * aux_sym_6360 ≤ -(z * P / (E * Q)) * aux_sym_6360 := by
  have e1 : n * P / Q = (E * n) * P / (E * Q) := by
    field_simp
  rw [e1, show -(z * P / (E * Q)) = (-z) * P / (E * Q) by ring]
  gcongr

theorem sum_eq_of_finset_lem_2 {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem ne_zero_of_number_field_lem_12 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ω : ⋀[K]^g Ω[K⁄L]} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : (I : Set L) = smoothMultipliers_2 L (𝓞 L) ω) :
    ω ≠ 0 := by
  rintro rfl
  have huniv : ∀ b : L, b ∈ I := by
    intro b
    have hb : b ∈ (I : Set L) := by
      rw [hI]
      intro O _ _
      rw [smul_zero]
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact hb
  obtain ⟨a, ha, hint⟩ := I.isFractional
  have ha0 : algebraMap (𝓞 L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (nonZeroDivisors.ne_zero ha)
  apply RingOfIntegers.not_isField L
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {r} hr => ?_⟩
  have hr0 : algebraMap (𝓞 L) L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hr
  obtain ⟨t, ht⟩ := hint ((algebraMap (𝓞 L) L (a * r))⁻¹) (huniv _)
  refine ⟨t, IsFractionRing.injective (𝓞 L) L ?_⟩
  rw [map_mul, ht, Algebra.smul_def, map_mul, map_one]
  field_simp

theorem le_of_number_field_alg_hom_lem_3 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AuxNs1953 L K g) {L₁ K₁ L₄ aux_sym_2985 : Type} [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁]
    [Algebra L₁ K₁] [Algebra K K₁] [Field L₄] [NumberField L₄] [Field aux_sym_2985] [Algebra L L₄] [Algebra L₁ L₄]
    [Algebra L₄ aux_sym_2985] [Algebra K aux_sym_2985] [Algebra K₁ aux_sym_2985] [Algebra L₁ aux_sym_2985] [IsScalarTower L L₁ L₄]
    [IsScalarTower L₁ L₄ aux_sym_2985] [IsScalarTower L₁ K₁ aux_sym_2985] [IsScalarTower K K₁ aux_sym_2985]
    (h_step_6662 : kaehlerAlgHomSumDef_2) (aux_sym_1515 : numberFieldAlgHomSubalgebraDef_3)
    (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (I : FractionalIdeal (𝓞 L₁)⁰ L₁) (O₁ : Subalgebra (𝓞 L₁) K₁) (h_step_54791 : Subalgebra (𝓞 L₄) aux_sym_2985) (T : Fin g → K₁)
    (hw₁ : IsAbovePlaceInternal w w₁) (hw₄ : IsAbovePlaceInternal w₁ w₄) (hT : AuxStruct170 w₁ O₁ T)
    (hT₄ : AuxStruct170 w₄ h_step_54791 (algebraMap K₁ aux_sym_2985 ∘ T)) (hsub : ∀ x ∈ O₁, algebraMap K₁ aux_sym_2985 x ∈ h_step_54791)
    (h_step_19212 : ∀ c : L₁, c ≠ 0 → RegularOnInternal L₁ O₁ (algebraMap L₁ K₁ c • m.kaehlerAlgHomCoeffDef L₁ K₁) →
      FractionalIdeal.count L₁ w₁ I ≤ aux_sym_3788 w₁ c)
    (aux_sym_8036 : m.kaehlerAlgHomCoeffDef L₄ aux_sym_2985 ≠ 0) :
    ∀ t ∈ m.numberFieldAlgHomDef_16 w w₄ (aux_sym_1532 h_step_54791 hT₄.smooth.1), numberFieldIdealAlgHomDef_5 w w₁ I ≤ t := by
  classical
  choose A hA using fun j : Fin g =>
    sum_eq_lem_412 (L := L₁) (O₁ : Set K₁) hT.smooth.1 T hT.span (algebraMap K K₁ (m.coord j : K))
  have h_step_29818 : m.kaehlerAlgHomCoeffDef L₁ K₁ = (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti K₁ g (fun i => KaehlerDifferential.D L₁ K₁ (T i)) := by
    unfold AuxNs1953.kaehlerAlgHomCoeffDef
    simp_rw [hA]
    rw [det_sum_lem_6, smul_smul]
  have h_step_25145 : ∀ j, KaehlerDifferential.D L₄ aux_sym_2985 (algebraMap K aux_sym_2985 (m.coord j : K)) =
      ∑ i, algebraMap K₁ aux_sym_2985 (A j i) • KaehlerDifferential.D L₄ aux_sym_2985 (algebraMap K₁ aux_sym_2985 (T i)) := by
    intro j
    rw [IsScalarTower.algebraMap_apply K K₁ aux_sym_2985]
    exact kaehler_alg_hom_lem T _ (A j) (hA j)
  have h_step_45773 : m.kaehlerAlgHomCoeffDef L₄ aux_sym_2985 = algebraMap K₁ aux_sym_2985 (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti aux_sym_2985 g (fun i => KaehlerDifferential.D L₄ aux_sym_2985 ((algebraMap K₁ aux_sym_2985 ∘ T) i)) := by
    unfold AuxNs1953.kaehlerAlgHomCoeffDef
    simp_rw [h_step_25145]
    rw [det_sum_lem_6, smul_smul, IsScalarTower.algebraMap_apply K K₁ aux_sym_2985 (m.coeff : K), map_mul,
      RingHom.map_det]
    rfl
  set h₁ := algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det with h_step_27474
  set W := exteriorPower.ιMulti aux_sym_2985 g (fun i => KaehlerDifferential.D L₄ aux_sym_2985 ((algebraMap K₁ aux_sym_2985 ∘ T) i))
  have hW : W ≠ 0 := fun h => aux_sym_8036 (by rw [h_step_45773, h, smul_zero])
  have hh₁ : algebraMap K₁ aux_sym_2985 h₁ ≠ 0 := fun h => aux_sym_8036 (by rw [h_step_45773, h, zero_smul])
  have h_step_39184 : h₁ ≠ 0 := fun h => hh₁ (by rw [h, map_zero])
  rintro t ⟨c, hc0, h_step_22420, rfl⟩
  have h_step_43118 := aux_sym_1515 L₄ aux_sym_2985 w₄ h_step_54791 hT₄.smooth hT₄.above
  obtain ⟨a, ha, heq⟩ := h_step_6662 L₄ aux_sym_2985 g (aux_sym_1532 h_step_54791 hT₄.smooth.1) (algebraMap K₁ aux_sym_2985 ∘ T) hT₄.span
    (fun y hy => by
      obtain ⟨c', hc', h1, h2⟩ := h_step_43118 y hy
      exact ⟨c', (map_ne_zero _).2 hc', h1, h2⟩) (algebraMap L₄ aux_sym_2985 c) _ h_step_22420
  have hψ : algebraMap K₁ aux_sym_2985 h₁ = algebraMap L₄ aux_sym_2985 c * a := by
    have h0 : (algebraMap K₁ aux_sym_2985 h₁ - algebraMap L₄ aux_sym_2985 c * a) • W = 0 := by
      rw [sub_smul, mul_smul, ← heq, ← h_step_45773, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hW)
  obtain ⟨c₀, hc₀, aux_sym_1386, aux_sym_5010⟩ := aux_sym_1515 L₁ K₁ w₁ O₁ hT.smooth hT.above h₁ h_step_39184
  have hreg : RegularOnInternal L₁ O₁ (algebraMap L₁ K₁ c₀⁻¹ • m.kaehlerAlgHomCoeffDef L₁ K₁) := by
    refine ⟨1, fun _ => h₁ / algebraMap L₁ K₁ c₀, fun _ => T, fun _ => ⟨aux_sym_1386, hT.mem⟩, ?_⟩
    rw [h_step_29818, smul_smul, Fin.sum_univ_one, map_inv₀, div_eq_mul_inv, mul_comm]
  have h_step_40890 := h_step_19212 c₀⁻¹ (inv_ne_zero hc₀) hreg
  rw [aux_eq_lem_13783] at h_step_40890
  have aux_sym_989 : algebraMap L₁ L₄ c₀ ≠ 0 := (map_ne_zero _).2 hc₀
  have hmem : algebraMap L₄ aux_sym_2985 (algebraMap L₁ L₄ c₀ / c) ∈ h_step_54791 := by
    have h2 := mul_mem (hsub _ aux_sym_5010) ha
    convert h2 using 1
    have h_step_8279 : algebraMap L₄ aux_sym_2985 c ≠ 0 := (map_ne_zero _).2 hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hψ
      exact hh₁ hψ
    rw [map_div₀, ← IsScalarTower.algebraMap_apply L₁ L₄ aux_sym_2985, IsScalarTower.algebraMap_apply L₁ K₁ aux_sym_2985,
      map_div₀ (algebraMap K₁ aux_sym_2985), hψ]
    field_simp
  have aux_sym_6589 := (hT₄.above _).1 hmem
  rw [aux_iff_lem_41 _ (div_ne_zero aux_sym_989 hc0), div_eq_mul_inv, aux_eq_lem_4844 _ aux_sym_989 (inv_ne_zero hc0),
    aux_eq_lem_13783] at aux_sym_6589
  obtain ⟨e, he, hmul⟩ := alg_hom_ne_zero_lem_12 hw₄
  rw [hmul c₀ hc₀] at aux_sym_6589
  have aux_sym_6804 := ideal_ne_zero_lem w
  have hP := ideal_lt_lem_7 w
  have hQ : 0 < aux_sym_3788 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) :=
    (aux_iff_lem_27 _ ((map_ne_zero _).2 aux_sym_6804)).1 ((hw₁ _).2 ((aux_iff_lem_27 w aux_sym_6804).2 hP))
  have aux_sym_5417 : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := by
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h => aux_sym_6804 (by simp [h])
    exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
  have hz : e * FractionalIdeal.count L₁ w₁ I ≤ -aux_sym_3788 w₄ c := by nlinarith
  have h_step_27280 : (e : ℝ) * FractionalIdeal.count L₁ w₁ I ≤ -(aux_sym_3788 w₄ c : ℝ) := by exact_mod_cast hz
  unfold numberFieldIdealAlgHomDef_5 normalizedLogAbs_2
  rw [IsScalarTower.algebraMap_apply L L₁ L₄, hmul _ ((map_ne_zero _).2 aux_sym_6804)]
  rw [Int.cast_mul]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hQR : (0 : ℝ) < aux_sym_3788 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) := by exact_mod_cast hQ
  have hPR : (0 : ℝ) < aux_sym_3788 w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast hP
  exact aux_le_lem_6667 heR hQR hPR.le aux_sym_5417 h_step_27280


theorem aux_sym_9499 {L : Type} [Field L] [NumberField L] {L₄ aux_sym_2985 : Type} [Field L₄]
    [NumberField L₄] [Field aux_sym_2985] [Algebra L L₄] [Algebra L₄ aux_sym_2985]
    (aux_sym_1515 : numberFieldAlgHomSubalgebraDef_3) (w : HeightOneSpectrum (𝓞 L)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (h_step_54791 : Subalgebra (𝓞 L₄) aux_sym_2985) (hw₄ : IsAbovePlaceInternal w w₄) (aux_sym_4595 : IsSmoothPlaceInternal L₄ h_step_54791)
    (h_step_40959 : ∀ c : L₄, algebraMap L₄ aux_sym_2985 c ∈ h_step_54791 ↔ w₄.valuation L₄ c ≤ 1) :
    ∀ x : aux_sym_2985, ∃ k : ℕ, algebraMap L₄ aux_sym_2985 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x ∈ h_step_54791 := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc, hxc, -⟩ := aux_sym_1515 L₄ aux_sym_2985 w₄ h_step_54791 aux_sym_4595 h_step_40959 x hx
  obtain ⟨e, he, hmul⟩ := alg_hom_ne_zero_lem_12 hw₄
  have aux_sym_6804 := ideal_ne_zero_lem w
  have aux_sym_9796 : algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ≠ 0 := (map_ne_zero _).2 aux_sym_6804
  have hpo : 0 < aux_sym_3788 w₄ (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L)) := by
    rw [hmul _ aux_sym_6804]
    exact mul_pos he (ideal_lt_lem_7 w)
  refine ⟨(-aux_sym_3788 w₄ c).toNat, ?_⟩
  set k := (-aux_sym_3788 w₄ c).toNat
  have hc' : algebraMap L₄ aux_sym_2985 c ≠ 0 := (map_ne_zero _).2 hc
  have key : algebraMap L₄ aux_sym_2985 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x =
      algebraMap L₄ aux_sym_2985 (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ^ k * c) * (x / algebraMap L₄ aux_sym_2985 c) := by
    rw [map_pow, map_mul]
    field_simp
  rw [key]
  refine mul_mem ?_ hxc
  rw [h_step_40959, aux_iff_lem_41 _ (mul_ne_zero (pow_ne_zero _ aux_sym_9796) hc),
    aux_eq_lem_4844 _ (pow_ne_zero _ aux_sym_9796) hc, ← zpow_natCast, aux_eq_lem_10276]
  have hk : -aux_sym_3788 w₄ c ≤ (k : ℤ) := Int.self_le_toNat _
  nlinarith

theorem aux_lem_2386 (aux_sym_10764 : AuxNs3081) (hres : numberFieldAlgHomComapDef) (aux_sym_1561 : intermediateFieldNumberFieldIdealDef_2)
    (hch : numberFieldAlgHomSubalgebraDef_4) (aux_sym_1515 : numberFieldAlgHomSubalgebraDef_3) (hsum : numberFieldSumDef_5) (hnorm : numberFieldFinrankLogDef_66)
    (hcomp : numberFieldAlgHomDef_25) (h_step_20175 : intermediateFieldNumberFieldAlgHomDef_9) (h_step_19212 : numberFieldAlgHomSubalgebraDef_6) (h_step_6662 : kaehlerAlgHomSumDef_2) :
    numberFieldFinrankAlgHomDef_27 := by
  intro g L K _ _ _ _ m H halg hreg hstab
  obtain ⟨L₁, _, _, a, aux_sym_398⟩ := hstab
  letI : Algebra L L₁ := a.toAlgebra
  obtain ⟨K₁, _, _, _, hK₁, aux_sym_8993⟩ := hcomp L K L₁ g (fun j => (m.coord j : K)) halg m.isTranscendenceBasis
  obtain ⟨I, hI0, h_step_17165, h_step_11902⟩ := aux_sym_398 L₁ K₁ (RingHom.id L₁) hK₁
  obtain ⟨aux_sym_10991, aux_sym_9291, hfin, hle⟩ := hnorm L L₁ I hI0
  have hloc : ∀ w, ((numberFieldIdealAlgHomDef_5 w (aux_sym_10991 w) I : ℝ) : EReal) ≤ m.intermediateFieldNumberFieldIdealDef w := by
    intro w
    apply aux_sym_1561 g L K m w
    intro L₃ _ _ _ K₃ _ _ _ _ _ _ w₃ hinj hadj hw₃
    obtain ⟨L₄, aux_sym_2985, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w₄, h_step_24143, aux_sym_4030, h_step_55273, hc1⟩ :=
      h_step_20175 L K L₁ K₁ L₃ K₃ w (aux_sym_10991 w) w₃ halg hK₁ hinj hadj (aux_sym_9291 w) hw₃
    obtain ⟨O₁, h_step_31558, h_step_13144, aux_sym_7917⟩ := h_step_19212 L₁ K₁ g (m.kaehlerAlgHomCoeffDef L₁ K₁) I hI0 h_step_17165 (aux_sym_10991 w)
    obtain ⟨T, hT⟩ := hch L₁ K₁ g (aux_sym_10991 w) O₁ _ aux_sym_8993 h_step_31558 h_step_13144
    obtain ⟨h_step_54791, hT₄, hsub⟩ := aux_sym_10764 L₁ K₁ g (aux_sym_10991 w) O₁ T hT L₄ aux_sym_2985 w₄ hc1 h_step_24143
    have h_step_1461 : IsCompositumInternal ((algebraMap L₁ L₄).comp a) (algebraMap L K) (algebraMap L₄ aux_sym_2985) (algebraMap K aux_sym_2985) := by
      rwa [show (algebraMap L₁ L₄).comp a = algebraMap L L₄ from (IsScalarTower.algebraMap_eq L L₁ L₄).symm]
    obtain ⟨h_step_8393, -, h_step_30623, -⟩ := aux_sym_398 L₄ aux_sym_2985 (algebraMap L₁ L₄) h_step_1461
    have aux_sym_8036 := ne_zero_of_number_field_lem_12 h_step_30623
    obtain ⟨h_step_41058, h_step_17977⟩ := hres g L K m w _ L₃ L₄ K₃ aux_sym_2985 w₃ w₄ (aux_sym_1532 h_step_54791 hT₄.smooth.1) aux_sym_4030 hT₄.above
      (le_of_number_field_alg_hom_lem_3 m h_step_6662 aux_sym_1515 w (aux_sym_10991 w) w₄ I O₁ h_step_54791 T (aux_sym_9291 w) h_step_24143 hT hT₄ hsub aux_sym_7917 aux_sym_8036)
    refine ⟨_, h_step_41058, ?_, h_step_17977⟩
    have hw₄ : IsAbovePlaceInternal w w₄ := fun c => by rw [IsScalarTower.algebraMap_apply L L₃ L₄, aux_sym_4030, hw₃]
    intro x
    obtain ⟨k, hk⟩ := aux_sym_9499 aux_sym_1515 w w₄ h_step_54791 hw₄ hT₄.smooth hT₄.above (algebraMap K₃ aux_sym_2985 x)
    refine ⟨k, ?_⟩
    rw [ValuationSubring.mem_comap, map_mul, IsScalarTower.algebraMap_apply L L₃ K₃,
      ← IsScalarTower.algebraMap_apply L₃ K₃ aux_sym_2985, IsScalarTower.algebraMap_apply L₃ L₄ aux_sym_2985,
      ← IsScalarTower.algebraMap_apply L L₃ L₄]
    exact hk
  have hS := hsum g L K m _ hfin hloc
  have h_step_4221 : ∀ s, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) =
      ((Real.log (m.integralRingHomAlgHomDef s).toReal / 2 : ℝ) : EReal) := by
    intro s
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
    congr 1
    ring
  have h_step_54013 : ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) =
      ((∑ s : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef s).toReal / 2 : ℝ) : EReal) := by
    simp_rw [h_step_4221]
    exact (sum_eq_of_finset_lem_2 _ _).symm
  unfold AuxNs1953.ringHomComplexLogDef
  rw [h_step_54013]
  set A := ∑ s : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef s).toReal / 2
  set S := ∑ᶠ w, numberFieldIdealAlgHomDef_5 w (aux_sym_10991 w) I
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd₁ : (0 : ℝ) < finrank ℚ L₁ := by exact_mod_cast Module.finrank_pos
  have h_step_38824 : -(S + A) ≤ finrank ℚ L * H := by
    have h2 := mul_le_mul_of_nonneg_left h_step_11902 hd.le
    have e1 : (finrank ℚ L : ℝ) * -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L₁ + A / finrank ℚ L) =
        -((finrank ℚ L : ℝ) / finrank ℚ L₁ * Real.log (FractionalIdeal.absNorm I)) - A := by
      field_simp
      ring
    linarith
  calc -(m.ennrealSumDef_2 + (A : EReal)) ≤ -((S : EReal) + A) := EReal.neg_le_neg_iff.2 (add_le_add_left hS _)
    _ = ((-(S + A) : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.2 h_step_38824

end AuxNs6285

open AuxNs6285 in
public theorem aux_lem_13666 : AuxNs6285 := fun aux_sym_10764 hres aux_sym_1561 =>
  aux_lem_2386 aux_sym_10764 hres aux_sym_1561 aux_lem_26967 aux_lem_21183 aux_lem_9290 aux_lem_21629
    aux_lem_5716 aux_lem_32143 aux_lem_5044 aux_lem_28037

end aux_sym_5167.aux_sym_6953.AuxNs4886
