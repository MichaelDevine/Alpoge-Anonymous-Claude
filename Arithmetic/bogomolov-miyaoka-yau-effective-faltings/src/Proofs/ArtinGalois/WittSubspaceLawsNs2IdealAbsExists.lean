import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs1892

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K]

theorem ideal_abs_exists_lem_10 (P : Place ArtinGaloisStruct462 K) : P.nat_deg_exists_lem 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.IsIdealAbsExistsPred6 0 = 0 := by
    unfold Place.IsIdealAbsExistsPred6
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place.nat_deg_exists_lem, P.R.zero_mem, h0]

variable [MatrixLinearNs232 ArtinGaloisStruct462 K]

theorem artin_galois_eq_zero_lem_278 (L : LinearRecurrenceNs64) (P : Place ArtinGaloisStruct462 K) : P.nat_deg_exists_lem 1 = 0 := by
  have := L.val_eq_lem_308 ArtinGaloisStruct462 K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem matrix_linear_le_lem_176 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {m n : ℤ} {a c : K} (ha : P.suppSumProdDef m a)
    (hc : P.suppSumProdDef n c) : P.suppSumProdDef (m + n) (a * c) := by
  by_cases a0 : a = 0
  · left; simp [a0]
  by_cases c0 : c = 0
  · left; simp [c0]
  rcases ha with h | h
  · exact absurd h a0
  rcases hc with h' | h'
  · exact absurd h' c0
  right
  rw [L.val_eq_lem_308 ArtinGaloisStruct462 K P a c a0 c0]
  omega

theorem artin_galois_mem_lem_918 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {a : K} (h : a ∈ P.R) : P.suppSumProdDef 0 a :=
  (L.val_fld_892 ArtinGaloisStruct462 K P a).mp h

theorem artin_galois_mem_lem_402 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {a : K} (h : P.suppSumProdDef 0 a) : a ∈ P.R :=
  (L.val_fld_892 ArtinGaloisStruct462 K P a).mpr h

theorem abs_eq_lem_1306 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {n : ℤ} {a : K} (ha : P.suppSumProdDef n a) (m : ℕ) :
    P.suppSumProdDef (m * n) (a ^ m) := by
  induction m with
  | zero => right; simp [artin_galois_eq_zero_lem_278 L P]
  | succ m ih =>
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℤ) * n = m * n + n := by push_cast; ring
    rw [e]
    exact matrix_linear_le_lem_176 L ih ha

theorem matrix_linear_eq_lem_9004 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {n : ℤ} {a : K} (ha : P.suppSumProdDef n a) :
    P.suppSumProdDef n (-a) := by
  have h1 : P.suppSumProdDef 0 (-1 : K) := artin_galois_mem_lem_918 L (P.R.neg_mem _ P.R.one_mem)
  have := matrix_linear_le_lem_176 L h1 ha
  rwa [zero_add, neg_one_mul] at this

theorem matrix_linear_eq_lem_4472 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {n : ℤ} {a c : K} (ha : P.suppSumProdDef n a)
    (hc : P.suppSumProdDef n c) : P.suppSumProdDef n (a - c) := by
  rw [sub_eq_add_neg]
  exact L.artinGaloisDef_482 ArtinGaloisStruct462 K P n a (-c) ha (matrix_linear_eq_lem_9004 L hc)

theorem matrix_linear_eq_lem_226 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {a : K} {c : ArtinGaloisStruct462}
    (h : P.suppSumProdDef 1 (a - algebraMap ArtinGaloisStruct462 K c)) : P.val a = c := by
  have hex : ∃ c : ArtinGaloisStruct462, P.suppSumProdDef 1 (a - algebraMap ArtinGaloisStruct462 K c) := ⟨c, h⟩
  have core_arithmetic_eq_lem_15176 : P.val a = Classical.choose hex := by
    unfold Place.val
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [core_arithmetic_eq_lem_15176]
  by_contra coeff_ne_zero_of_val_lem
  have hd := matrix_linear_eq_lem_4472 L hs h
  have e : a - algebraMap ArtinGaloisStruct462 K (Classical.choose hex) - (a - algebraMap ArtinGaloisStruct462 K c) =
      algebraMap ArtinGaloisStruct462 K (c - Classical.choose hex) := by
    rw [map_sub]; ring
  rw [e] at hd
  have hne' : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem)
  rcases hd with h0 | h1
  · exact hne' ((map_eq_zero_iff _ (algebraMap ArtinGaloisStruct462 K).injective).mp h0)
  · rw [L.val_fld_270 ArtinGaloisStruct462 K P _ hne'] at h1
    omega

theorem val_iff_lem_102 (L : LinearRecurrenceNs64) (P : Place ArtinGaloisStruct462 K) (c : ArtinGaloisStruct462) :
    P.val (algebraMap ArtinGaloisStruct462 K c) = c :=
  matrix_linear_eq_lem_226 L (by left; simp)

theorem artin_galois_mem_lem_24 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {a c : K} (ha : P.suppSumProdDef 0 a) (hc : P.suppSumProdDef 0 c) :
    P.val (a * c) = P.val a * P.val c := by
  apply matrix_linear_eq_lem_226 L
  have h1 := L.val_fld_4816 ArtinGaloisStruct462 K P a ha
  have h2 := L.val_fld_4816 ArtinGaloisStruct462 K P c hc
  have hk : P.suppSumProdDef 0 (algebraMap ArtinGaloisStruct462 K (P.val a)) := artin_galois_mem_lem_918 L (P.prop_fld_770 _)
  have e : a * c - algebraMap ArtinGaloisStruct462 K (P.val a * P.val c) =
      (a - algebraMap ArtinGaloisStruct462 K (P.val a)) * c +
        algebraMap ArtinGaloisStruct462 K (P.val a) * (c - algebraMap ArtinGaloisStruct462 K (P.val c)) := by
    rw [map_mul]; ring
  rw [e]
  apply L.artinGaloisDef_482 ArtinGaloisStruct462 K P 1
  · have := matrix_linear_le_lem_176 L h1 hc
    rwa [add_zero] at this
  · have := matrix_linear_le_lem_176 L hk h2
    rwa [zero_add] at this

theorem artin_galois_prop_lem_1450 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {a : K} (ha : P.suppSumProdDef 0 a) (m : ℕ) :
    P.suppSumProdDef 0 (a ^ m) :=
  artin_galois_mem_lem_918 L (pow_mem (artin_galois_mem_lem_402 L ha) m)

theorem artin_galois_eq_zero_lem_8 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {a : K} (ha : P.suppSumProdDef 0 a) (m : ℕ) :
    P.val (a ^ m) = P.val a ^ m := by
  induction m with
  | zero => simpa using val_iff_lem_102 L P 1
  | succ m ih => rw [pow_succ, artin_galois_mem_lem_24 L (artin_galois_prop_lem_1450 L ha m) ha, ih, pow_succ]

theorem prod_mem_lem_162 (L : LinearRecurrenceNs64) {P : Place ArtinGaloisStruct462 K} {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, P.suppSumProdDef 0 (f i)) : P.val (∏ i ∈ S, f i) = ∏ i ∈ S, P.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using val_iff_lem_102 L P 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      artin_galois_mem_lem_24 L (hf a) (artin_galois_mem_lem_918 L (prod_mem fun i _ => artin_galois_mem_lem_402 L (hf i))), ih]

theorem artin_galois_prop_lem_626 (L : LinearRecurrenceNs64) (hV : Val.CoreArithmeticNs134) {X : Frame ArtinGaloisStruct462 K} {s : ℕ} {b : Fin s → ArtinGaloisStruct462}
    (hB : MatrixLinearNs118 X b) (y : Place ArtinGaloisStruct462 K) (hy : y.suppSumProdDef 0 X.x) : y.suppSumProdDef (X.K y) (derivDef_8 X b) := by
  obtain ⟨-, -, -, -, hO⟩ := hV.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hB
  have hc := L.val_fld_4816 ArtinGaloisStruct462 K y X.x hy
  obtain ⟨-, -, hK, hK0, -⟩ := (hO y).2 _ hc
  have hmem : ∀ l, X.x - algebraMap ArtinGaloisStruct462 K (b l) ∈ y.R := fun l =>
    y.R.sub_mem (artin_galois_mem_lem_402 L hy) (y.prop_fld_770 _)
  have h_prod_mem_hyp_4 : ∀ S : Finset (Fin s), y.suppSumProdDef 0 (∏ l ∈ S, (X.x - algebraMap ArtinGaloisStruct462 K (b l))) :=
    fun S => artin_galois_mem_lem_918 L (prod_mem fun l _ => hmem l)
  by_cases hcb : y.val X.x ∈ Set.range b
  · obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hcb
    unfold derivDef_8
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h1 : y.suppSumProdDef (X.K y) (X.x - algebraMap ArtinGaloisStruct462 K (b i0)) := by
      rw [matrix_linear_eq_zero_lem_1390]
      by_cases h0 : X.x - algebraMap ArtinGaloisStruct462 K (y.val X.x) = 0
      · left; exact h0
      · right; rw [hK]; omega
    have h2 := matrix_linear_le_lem_176 L h1 (h_prod_mem_hyp_4 (Finset.univ.erase i0))
    rwa [add_zero] at h2
  · rw [hK0 hcb]
    exact h_prod_mem_hyp_4 Finset.univ

theorem artin_galois_prop_lem_1584 (L : LinearRecurrenceNs64) (hV : Val.CoreArithmeticNs134) {X : Frame ArtinGaloisStruct462 K} {s : ℕ} {b : Fin s → ArtinGaloisStruct462}
    (hB : MatrixLinearNs118 X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : Place ArtinGaloisStruct462 K)
    (hy : y.suppSumProdDef 0 X.x) : y.suppSumProdDef 0 (φ * derivDef_8 X b ^ w) := by
  have h1 : y.suppSumProdDef (-((w : ℤ) * X.K y)) φ := by
    have := (L.val_fld_2362 ArtinGaloisStruct462 K (((w : ℤ)) • X.K + 0) φ).mp hφ y
    simpa using this
  have h2 := abs_eq_lem_1306 L (artin_galois_prop_lem_626 L hV hB y hy) w
  have := matrix_linear_le_lem_176 L h1 h2
  rwa [neg_add_cancel] at this

theorem card_le_of_matrix_lem_2 (L : LinearRecurrenceNs64) {X : Frame ArtinGaloisStruct462 K} (hx : Transcendental ArtinGaloisStruct462 X.x) (x0 : ArtinGaloisStruct462)
    (T : Finset (Place ArtinGaloisStruct462 K)) (hT : ∀ y ∈ T, y.suppSumProdDef 1 (X.x - algebraMap ArtinGaloisStruct462 K x0)) :
    T.card ≤ deg_ne_lem X := by
  have hu0 : X.x - algebraMap ArtinGaloisStruct462 K x0 ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero] at h
    rw [h]
    exact isAlgebraic_algebraMap x0
  have core_arithmetic_eq_zero_lem_46 : (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹ ≠ 0 := inv_ne_zero hu0
  have hxe : X.x = ((X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹)⁻¹ + algebraMap ArtinGaloisStruct462 K x0 := by
    rw [inv_inv]; ring
  have hnc : ∀ c : ArtinGaloisStruct462, (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹ ≠ algebraMap ArtinGaloisStruct462 K c := by
    intro c hc
    apply hx
    rw [hxe, hc, ← map_inv₀, ← map_add]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, h_step_hyp_56208⟩ := L.artinGaloisDef_748 ArtinGaloisStruct462 K _ hnc
  have hadj : ArtinGaloisStruct462⟮(X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹⟯ = ArtinGaloisStruct462⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (sub_mem (mem_adjoin_simple_self ArtinGaloisStruct462 X.x)
        (IntermediateField.algebraMap_mem _ x0))
    · rw [adjoin_simple_le_iff]
      have h := add_mem (inv_mem (mem_adjoin_simple_self ArtinGaloisStruct462 ((X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹)))
        (IntermediateField.algebraMap_mem ArtinGaloisStruct462⟮(X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹⟯ x0)
      rwa [← hxe] at h
  have hfin := L.val_fld_6160 ArtinGaloisStruct462 K _ core_arithmetic_eq_zero_lem_46
  have log_height_le_lem_26 : ∀ P : Place ArtinGaloisStruct462 K, (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 ArtinGaloisStruct462 (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹) P =
      P.nat_deg_exists_lem (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹ := by
    intro P
    unfold CoreArithmeticNs3662.core_arithmetic_eq_lem_300 SchemesCurvesNs8.wittCoeffWittDef
    rw [dif_pos (show (Function.support fun P : Place ArtinGaloisStruct462 K =>
      P.nat_deg_exists_lem (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹).Finite from hfin)]
    rfl
  have h_step_hyp_30152 : ∀ y ∈ T, y.nat_deg_exists_lem (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹ ≤ -1 := by
    intro y hy
    have h1 := L.val_eq_lem_308 ArtinGaloisStruct462 K y _ _ core_arithmetic_eq_zero_lem_46 hu0
    rw [inv_mul_cancel₀ hu0, artin_galois_eq_zero_lem_278 L] at h1
    rcases hT y hy with h | h
    · exact absurd h hu0
    · omega
  have hsub : T ⊆ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 ArtinGaloisStruct462 (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹).support := by
    intro y hy
    rw [Finsupp.mem_support_iff, log_height_le_lem_26]
    have := h_step_hyp_30152 y hy
    omega
  have key : (T.card : ℤ) ≤ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 ArtinGaloisStruct462 (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹).artinGaloisDef_748 := by
    unfold SchemesCurvesNs8.artinGaloisDef_748 Finsupp.sum
    calc (T.card : ℤ) = ∑ y ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ T, max 0 (-((CoreArithmeticNs3662.core_arithmetic_eq_lem_300 ArtinGaloisStruct462 (X.x - algebraMap ArtinGaloisStruct462 K x0)⁻¹) y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [log_height_le_lem_26]
            have := h_step_hyp_30152 y hy
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [h_step_hyp_56208] at key
  unfold deg_ne_lem
  rw [← hadj]
  exact_mod_cast key

theorem schemes_curves_prop_lem_8 {s : ℕ} (d M : Fin s → ℝ) (a C : ℝ) (w : ℕ) (i : Fin s) (ha : 0 ≤ a)
    (core_arithmetic_exists_lem_828 : ∀ l, 0 ≤ d l) (hC : 0 ≤ C) (h_dvd_hyp_248 : ∀ l, d l ≤ C * M l) (h_eq_hyp_4702 : ∀ l, M i ≤ M l)
    (prop_fld_1538 : ∀ l, 0 ≤ M l) (h_step_hyp_29500 : a * (⨅ l, d l) ^ w ≤ 1) :
    a * (∏ l, d l) ^ w ≤ (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
  have coeff_ne_zero_of_val_lem : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := d)
  rw [← hm] at h_step_hyp_29500
  have h_ne_zero_hyp_604 : 0 ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l :=
    mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun l _ => prop_fld_1538 l)
  have hD : ∏ l, d l ≤ d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ m)]
    apply mul_le_mul_of_nonneg_left _ (core_arithmetic_exists_lem_828 m)
    calc ∏ l ∈ Finset.univ.erase m, d l ≤ ∏ l ∈ Finset.univ.erase m, (C * M l) :=
          Finset.prod_le_prod₀ (fun l _ => core_arithmetic_exists_lem_828 l) (fun l _ => h_dvd_hyp_248 l)
      _ = C ^ (s - 1) * ∏ l ∈ Finset.univ.erase m, M l := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      _ ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
          by_cases hmi : m = i
          · rw [hmi]
          · rw [← Finset.mul_prod_erase (Finset.univ.erase m) M
              (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩),
              ← Finset.mul_prod_erase (Finset.univ.erase i) M
              (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩), Finset.erase_right_comm]
            exact mul_le_mul_of_nonneg_right (h_eq_hyp_4702 m) (Finset.prod_nonneg fun l _ => prop_fld_1538 l)
  calc a * (∏ l, d l) ^ w
      ≤ a * (d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l)) ^ w :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => core_arithmetic_exists_lem_828 l) hD w) ha
    _ = (a * d m ^ w) * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
        rw [mul_pow]; ring
    _ ≤ 1 * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w :=
        mul_le_mul_of_nonneg_right h_step_hyp_29500 (pow_nonneg h_ne_zero_hyp_604 w)
    _ = _ := one_mul _

theorem card_le_lem_802 {s : ℕ} (b : Fin s → ArtinGaloisStruct462) (c e : ArtinGaloisStruct462) (he : e ≠ 0) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun l : ℕ => c + (l : ArtinGaloisStruct462) * e ∈ Set.range b)).card ≤ s := by
  calc _ ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun l : ℕ => c + (l : ArtinGaloisStruct462) * e)
        · intro l hl
          rw [Finset.mem_coe, Finset.mem_filter] at hl
          obtain ⟨-, k, hk⟩ := hl
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, hk⟩
        · intro l _ l' _ h
          have h' : (l : ArtinGaloisStruct462) * e = (l' : ArtinGaloisStruct462) * e := add_left_cancel h
          have : (l : ArtinGaloisStruct462) = l' := mul_right_cancel₀ he h'
          exact_mod_cast this
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = s := Finset.card_fin s

theorem sum_le_lem_30 {ι : Type} (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (hna : IsNonarchimedean v) (T : Finset ι)
    (g : ι → ArtinGaloisStruct462) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ T, v (g y) ≤ t) : v (∑ y ∈ T, g y) ≤ t := by
  induction T using Finset.induction_on with
  | empty => simpa using ht
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a T))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem core_arithmetic_nonempty_lem (L : LinearRecurrenceNs64) (hV : Val.CoreArithmeticNs134) {X : Frame ArtinGaloisStruct462 K} {s : ℕ} {b : Fin s → ArtinGaloisStruct462}
    (hB : MatrixLinearNs118 X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (N : ℕ) (v : AbsoluteValue ArtinGaloisStruct462 ℝ)
    (h_step_hyp_29500 : ArtinGaloisNs1088 v X b N w φ) (n : ℕ) (i j : Fin s) (l : ℕ) (hl : l ≤ N)
    (hx0 : b i + l * (b j - b i) ∉ Set.range b) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ l', v (b i + l * (b j - b i) - b l') ≤ C * max (v (b i - b j)) (v (b i - b l'))) :
    ∃ T : Finset (Place ArtinGaloisStruct462 K), T.card ≤ deg_ne_lem X ∧
      (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ n)).eval (b i + l * (b j - b i)) =
        ∑ y ∈ T, y.val ((φ * derivDef_8 X b ^ w) ^ n) ∧
      ∀ y ∈ T, v (y.val ((φ * derivDef_8 X b ^ w) ^ n)) ≤
        ((C ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ w) ^
          n := by
  obtain ⟨matrix_linear_mem_lem_1702, -, -, hfinite, hO⟩ := hV.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hB
  have hreg : ∀ y : Place ArtinGaloisStruct462 K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 ((φ * derivDef_8 X b ^ w) ^ n) := fun y hy =>
    artin_galois_prop_lem_1450 L (artin_galois_prop_lem_1584 L hV hB hφ y hy) n
  have htv := hV.val_fld_5476 ArtinGaloisStruct462 K X s b hB _ hreg _ hx0
  have hfin := hfinite (b i + l * (b j - b i))
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact card_le_of_matrix_lem_2 L matrix_linear_mem_lem_1702 _ _ (fun y hy => hfin.mem_toFinset.mp hy)
  · rw [htv]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  · intro y hy
    have hy1 := hfin.mem_toFinset.mp hy
    obtain ⟨hy0, hyv, -, hK0, -⟩ := (hO y).2 _ hy1
    have h_step_hyp_10300 : y.suppSumProdDef 0 φ := by
      have := (L.val_fld_2362 ArtinGaloisStruct462 K (((w : ℤ)) • X.K + 0) φ).mp hφ y
      simpa [hK0 hx0] using this
    have hmem : ∀ l', y.suppSumProdDef 0 (X.x - algebraMap ArtinGaloisStruct462 K (b l')) := fun l' =>
      artin_galois_mem_lem_918 L (y.R.sub_mem (artin_galois_mem_lem_402 L hy0) (y.prop_fld_770 _))
    have h_step_hyp_57064 : y.suppSumProdDef 0 (derivDef_8 X b) :=
      artin_galois_mem_lem_918 L (prod_mem fun l' _ => artin_galois_mem_lem_402 L (hmem l'))
    have hψ : y.suppSumProdDef 0 (φ * derivDef_8 X b ^ w) := by
      have := matrix_linear_le_lem_176 L h_step_hyp_10300 (artin_galois_prop_lem_1450 L h_step_hyp_57064 w)
      rwa [add_zero] at this
    have h_step_hyp_914 : ∀ l', y.val (X.x - algebraMap ArtinGaloisStruct462 K (b l')) = b i + l * (b j - b i) - b l' := by
      intro l'
      apply matrix_linear_eq_lem_226 L
      have e : X.x - algebraMap ArtinGaloisStruct462 K (b l') - algebraMap ArtinGaloisStruct462 K (b i + l * (b j - b i) - b l') =
          X.x - algebraMap ArtinGaloisStruct462 K (b i + l * (b j - b i)) := by
        rw [map_sub (algebraMap ArtinGaloisStruct462 K) (b i + l * (b j - b i))]; ring
      rw [e]
      exact hy1
    have h_eq_hyp_6104 : y.val (derivDef_8 X b) = ∏ l', (b i + l * (b j - b i) - b l') := by
      unfold derivDef_8
      rw [prod_mem_lem_162 L _ _ hmem]
      exact Finset.prod_congr rfl (fun l' _ => h_step_hyp_914 l')
    rw [artin_galois_eq_zero_lem_8 L hψ, artin_galois_mem_lem_24 L h_step_hyp_10300 (artin_galois_prop_lem_1450 L h_step_hyp_57064 w), artin_galois_eq_zero_lem_8 L h_step_hyp_57064, h_eq_hyp_6104, map_pow]
    apply pow_le_pow_left₀ (v.nonneg _) _ n
    rw [map_mul, map_pow, map_prod]
    have h_step_hyp_17622 := h_step_hyp_29500 y ⟨hy0, i, j, l, hl, hyv⟩
    rw [hyv] at h_step_hyp_17622
    refine schemes_curves_prop_lem_8 (fun l' => v (b i + l * (b j - b i) - b l'))
      (fun l' => max (v (b i - b j)) (v (b i - b l'))) _ C w i (v.nonneg _) (fun _ => v.nonneg _)
      hC hd ?_ (fun _ => (v.nonneg _).trans (le_max_left _ _)) h_step_hyp_17622
    intro l'
    rw [sub_self, map_zero]
    exact max_le (le_max_left _ _) ((v.nonneg _).trans (le_max_left _ _))

end ArtinGaloisNs1892

theorem ArtinGaloisNs1892 : IsWittSubspaceEqPred1464 := by
  intro L hV _ hI N₀ N w
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), ?_⟩
  intro K _ _ _ X s b hB IsPolyCoeffNatDegLePred6 hN hw v φ hφ h_step_hyp_29500 n core_arithmetic_le_lem_1142 hnN
  have hfp := (hV.primeDef_30 ArtinGaloisStruct462 K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have h_le_hyp_7720 : deg_ne_lem X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : ArtinGaloisStruct462) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := ArtinGaloisNs1892.card_le_lem_802 b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : ArtinGaloisStruct462) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : ArtinGaloisStruct462) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : ArtinGaloisStruct462) * (b j - b i) ∉ Set.range b := by
    intro i j l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  constructor
  · intro hna i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hg := (hI v _ (b i) (b j - b i) N _
      ((∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n)) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).1 hna
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      rw [one_mul]
      exact hg
    · obtain ⟨h_log_ne_zero_hyp, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ArtinGaloisNs1892.core_arithmetic_nonempty_lem L hV hB hφ N v h_step_hyp_29500 n i j l h_log_ne_zero_hyp hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have val_fld_1682 : v (l : ArtinGaloisStruct462) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : ArtinGaloisStruct462) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right val_fld_1682 (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine ArtinGaloisNs1892.sum_le_lem_30 v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := supp_coeff_le_of_mvpoly_poly_lem_80 y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro h_mem_hyp_368 i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 h_mem_hyp_368
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have deriv_coeff_nat_deg_le_lem_6 : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [deriv_coeff_nat_deg_le_lem_6] at hg
      have val_fld_4070 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have h_lt_hyp_628 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * matrix_linear_dvd_of_ideal_prime_lem (⇑v) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) val_fld_4070) h_lt_hyp_628
        _ = _ := by ring
    · obtain ⟨h_log_ne_zero_hyp, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ArtinGaloisNs1892.core_arithmetic_nonempty_lem L hV hB hφ N v h_step_hyp_29500 n i j l h_log_ne_zero_hyp hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), h_mem_hyp_368 l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast h_log_ne_zero_hyp
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ supp_coeff_le_of_mvpoly_poly_lem_80).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans h_le_hyp_7720

end Arithmetic2.Parshin.WittSubspaceLawsNs2
