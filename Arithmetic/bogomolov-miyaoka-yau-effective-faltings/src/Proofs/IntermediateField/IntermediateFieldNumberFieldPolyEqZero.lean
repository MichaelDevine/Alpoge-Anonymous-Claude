import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs4144

variable {K : Type} [Field K] [Algebra aux_sym_7787 K]

theorem aux_eq_zero_lem_787 (P : aux_sym_9762 aux_sym_7787 K) : P.aux_sym_61 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.localRingDef_6 0 = 0 := by
    unfold aux_sym_9762.localRingDef_6
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [aux_sym_9762.aux_sym_61, P.R.zero_mem, h0]

variable [AuxNs699 aux_sym_7787 K]

theorem aux_eq_zero_lem_691 (L : AuxNs2638) (P : aux_sym_9762 aux_sym_7787 K) : P.aux_sym_61 1 = 0 := by
  have := L.aux_sym_7194 aux_sym_7787 K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem aux_sym_1014 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {m n : ℤ} {a c : K} (ha : P.aux_decl_218 m a)
    (hc : P.aux_decl_218 n c) : P.aux_decl_218 (m + n) (a * c) := by
  by_cases a0 : a = 0
  · left; simp [a0]
  by_cases c0 : c = 0
  · left; simp [c0]
  rcases ha with h | h
  · exact absurd h a0
  rcases hc with h' | h'
  · exact absurd h' c0
  right
  rw [L.aux_sym_7194 aux_sym_7787 K P a c a0 c0]
  omega

theorem aux_lem_22109 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {a : K} (h : a ∈ P.R) : P.aux_decl_218 0 a :=
  (L.aux_sym_1768 aux_sym_7787 K P a).mp h

theorem aux_mem_lem_824 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {a : K} (h : P.aux_decl_218 0 a) : a ∈ P.R :=
  (L.aux_sym_1768 aux_sym_7787 K P a).mpr h

theorem aux_lem_27939 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {n : ℤ} {a : K} (ha : P.aux_decl_218 n a) (m : ℕ) :
    P.aux_decl_218 (m * n) (a ^ m) := by
  induction m with
  | zero => right; simp [aux_eq_zero_lem_691 L P]
  | succ m ih =>
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℤ) * n = m * n + n := by push_cast; ring
    rw [e]
    exact aux_sym_1014 L ih ha

theorem aux_sym_7075 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {n : ℤ} {a : K} (ha : P.aux_decl_218 n a) :
    P.aux_decl_218 n (-a) := by
  have h1 : P.aux_decl_218 0 (-1 : K) := aux_lem_22109 L (P.R.neg_mem _ P.R.one_mem)
  have := aux_sym_1014 L h1 ha
  rwa [zero_add, neg_one_mul] at this

theorem aux_sym_3675 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {n : ℤ} {a c : K} (ha : P.aux_decl_218 n a)
    (hc : P.aux_decl_218 n c) : P.aux_decl_218 n (a - c) := by
  rw [sub_eq_add_neg]
  exact L.aux_sym_3120 aux_sym_7787 K P n a (-c) ha (aux_sym_7075 L hc)

theorem aux_lem_611 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {a : K} {c : aux_sym_7787}
    (h : P.aux_decl_218 1 (a - algebraMap aux_sym_7787 K c)) : P.val a = c := by
  have hex : ∃ c : aux_sym_7787, P.aux_decl_218 1 (a - algebraMap aux_sym_7787 K c) := ⟨c, h⟩
  have aux_sym_6589 : P.val a = Classical.choose hex := by
    unfold aux_sym_9762.val
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [aux_sym_6589]
  by_contra aux_sym_8036
  have hd := aux_sym_3675 L hs h
  have e : a - algebraMap aux_sym_7787 K (Classical.choose hex) - (a - algebraMap aux_sym_7787 K c) =
      algebraMap aux_sym_7787 K (c - Classical.choose hex) := by
    rw [map_sub]; ring
  rw [e] at hd
  have hne' : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm aux_sym_8036)
  rcases hd with h0 | h1
  · exact hne' ((map_eq_zero_iff _ (algebraMap aux_sym_7787 K).injective).mp h0)
  · rw [L.fld_124 aux_sym_7787 K P _ hne'] at h1
    omega

theorem alg_hom_eq_lem_71 (L : AuxNs2638) (P : aux_sym_9762 aux_sym_7787 K) (c : aux_sym_7787) :
    P.val (algebraMap aux_sym_7787 K c) = c :=
  aux_lem_611 L (by left; simp)

theorem aux_lem_585 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {a c : K} (ha : P.aux_decl_218 0 a) (hc : P.aux_decl_218 0 c) :
    P.val (a * c) = P.val a * P.val c := by
  apply aux_lem_611 L
  have h1 := L.aux_sym_7926 aux_sym_7787 K P a ha
  have h2 := L.aux_sym_7926 aux_sym_7787 K P c hc
  have hk : P.aux_decl_218 0 (algebraMap aux_sym_7787 K (P.val a)) := aux_lem_22109 L (P.alg_hom_fld_13 _)
  have e : a * c - algebraMap aux_sym_7787 K (P.val a * P.val c) =
      (a - algebraMap aux_sym_7787 K (P.val a)) * c +
        algebraMap aux_sym_7787 K (P.val a) * (c - algebraMap aux_sym_7787 K (P.val c)) := by
    rw [map_mul]; ring
  rw [e]
  apply L.aux_sym_3120 aux_sym_7787 K P 1
  · have := aux_sym_1014 L h1 hc
    rwa [add_zero] at this
  · have := aux_sym_1014 L hk h2
    rwa [zero_add] at this

theorem aux_lem_14900 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {a : K} (ha : P.aux_decl_218 0 a) (m : ℕ) :
    P.aux_decl_218 0 (a ^ m) :=
  aux_lem_22109 L (pow_mem (aux_mem_lem_824 L ha) m)

theorem aux_lem_531 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {a : K} (ha : P.aux_decl_218 0 a) (m : ℕ) :
    P.val (a ^ m) = P.val a ^ m := by
  induction m with
  | zero => simpa using alg_hom_eq_lem_71 L P 1
  | succ m ih => rw [pow_succ, aux_lem_585 L (aux_lem_14900 L ha m) ha, ih, pow_succ]

theorem aux_lem_14696 (L : AuxNs2638) {P : aux_sym_9762 aux_sym_7787 K} {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, P.aux_decl_218 0 (f i)) : P.val (∏ i ∈ S, f i) = ∏ i ∈ S, P.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using alg_hom_eq_lem_71 L P 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      aux_lem_585 L (hf a) (aux_lem_22109 L (prod_mem fun i _ => aux_mem_lem_824 L (hf i))), ih]

theorem aux_lem_6365 (L : AuxNs2638) (hV : Val.AuxNs263) {X : Frame aux_sym_7787 K} {s : ℕ} {b : Fin s → aux_sym_7787}
    (hB : AuxNs364 X b) (y : aux_sym_9762 aux_sym_7787 K) (hy : y.aux_decl_218 0 X.x) : y.aux_decl_218 (X.K y) (aux_sym_310 X b) := by
  obtain ⟨-, -, -, -, hO⟩ := hV.aux_sym_3699 aux_sym_7787 K X s b hB
  have hc := L.aux_sym_7926 aux_sym_7787 K y X.x hy
  obtain ⟨-, -, hK, hK0, -⟩ := (hO y).2 _ hc
  have hmem : ∀ l, X.x - algebraMap aux_sym_7787 K (b l) ∈ y.R := fun l =>
    y.R.sub_mem (aux_mem_lem_824 L hy) (y.alg_hom_fld_13 _)
  have h_step_12352 : ∀ S : Finset (Fin s), y.aux_decl_218 0 (∏ l ∈ S, (X.x - algebraMap aux_sym_7787 K (b l))) :=
    fun S => aux_lem_22109 L (prod_mem fun l _ => hmem l)
  by_cases hcb : y.val X.x ∈ Set.range b
  · obtain ⟨i0, aux_sym_8999⟩ := hcb
    unfold aux_sym_310
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h1 : y.aux_decl_218 (X.K y) (X.x - algebraMap aux_sym_7787 K (b i0)) := by
      rw [aux_sym_8999]
      by_cases h0 : X.x - algebraMap aux_sym_7787 K (y.val X.x) = 0
      · left; exact h0
      · right; rw [hK]; omega
    have h2 := aux_sym_1014 L h1 (h_step_12352 (Finset.univ.erase i0))
    rwa [add_zero] at h2
  · rw [hK0 hcb]
    exact h_step_12352 Finset.univ

theorem aux_lem_16246 (L : AuxNs2638) (hV : Val.AuxNs263) {X : Frame aux_sym_7787 K} {s : ℕ} {b : Fin s → aux_sym_7787}
    (hB : AuxNs364 X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : aux_sym_9762 aux_sym_7787 K)
    (hy : y.aux_decl_218 0 X.x) : y.aux_decl_218 0 (φ * aux_sym_310 X b ^ w) := by
  have h1 : y.aux_decl_218 (-((w : ℤ) * X.K y)) φ := by
    have := (L.aux_sym_3971 aux_sym_7787 K (((w : ℤ)) • X.K + 0) φ).mp hφ y
    simpa using this
  have h2 := aux_lem_27939 L (aux_lem_6365 L hV hB y hy) w
  have := aux_sym_1014 L h1 h2
  rwa [neg_add_cancel] at this

theorem aux_lem_451 (L : AuxNs2638) {X : Frame aux_sym_7787 K} (hx : Transcendental aux_sym_7787 X.x) (x0 : aux_sym_7787)
    (T : Finset (aux_sym_9762 aux_sym_7787 K)) (hT : ∀ y ∈ T, y.aux_decl_218 1 (X.x - algebraMap aux_sym_7787 K x0)) :
    T.card ≤ aux_sym_377 X := by
  have hu0 : X.x - algebraMap aux_sym_7787 K x0 ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero] at h
    rw [h]
    exact isAlgebraic_algebraMap x0
  have aux_sym_706 : (X.x - algebraMap aux_sym_7787 K x0)⁻¹ ≠ 0 := inv_ne_zero hu0
  have hxe : X.x = ((X.x - algebraMap aux_sym_7787 K x0)⁻¹)⁻¹ + algebraMap aux_sym_7787 K x0 := by
    rw [inv_inv]; ring
  have hnc : ∀ c : aux_sym_7787, (X.x - algebraMap aux_sym_7787 K x0)⁻¹ ≠ algebraMap aux_sym_7787 K c := by
    intro c hc
    apply hx
    rw [hxe, hc, ← map_inv₀, ← map_add]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, h_step_49761⟩ := L.aux_sym_5160 aux_sym_7787 K _ hnc
  have hadj : aux_sym_7787⟮(X.x - algebraMap aux_sym_7787 K x0)⁻¹⟯ = aux_sym_7787⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (sub_mem (mem_adjoin_simple_self aux_sym_7787 X.x)
        (IntermediateField.algebraMap_mem _ x0))
    · rw [adjoin_simple_le_iff]
      have h := add_mem (inv_mem (mem_adjoin_simple_self aux_sym_7787 ((X.x - algebraMap aux_sym_7787 K x0)⁻¹)))
        (IntermediateField.algebraMap_mem aux_sym_7787⟮(X.x - algebraMap aux_sym_7787 K x0)⁻¹⟯ x0)
      rwa [← hxe] at h
  have hfin := L.fld_2726 aux_sym_7787 K _ aux_sym_706
  have aux_sym_2075 : ∀ P : aux_sym_9762 aux_sym_7787 K, (AuxNs6291.aux_decl_448 aux_sym_7787 (X.x - algebraMap aux_sym_7787 K x0)⁻¹) P =
      P.aux_sym_61 (X.x - algebraMap aux_sym_7787 K x0)⁻¹ := by
    intro P
    unfold AuxNs6291.aux_decl_448 AuxNs84.auxDef_165
    rw [dif_pos (show (Function.support fun P : aux_sym_9762 aux_sym_7787 K =>
      P.aux_sym_61 (X.x - algebraMap aux_sym_7787 K x0)⁻¹).Finite from hfin)]
    rfl
  have h_step_26621 : ∀ y ∈ T, y.aux_sym_61 (X.x - algebraMap aux_sym_7787 K x0)⁻¹ ≤ -1 := by
    intro y hy
    have h1 := L.aux_sym_7194 aux_sym_7787 K y _ _ aux_sym_706 hu0
    rw [inv_mul_cancel₀ hu0, aux_eq_zero_lem_691 L] at h1
    rcases hT y hy with h | h
    · exact absurd h hu0
    · omega
  have hsub : T ⊆ (AuxNs6291.aux_decl_448 aux_sym_7787 (X.x - algebraMap aux_sym_7787 K x0)⁻¹).support := by
    intro y hy
    rw [Finsupp.mem_support_iff, aux_sym_2075]
    have := h_step_26621 y hy
    omega
  have key : (T.card : ℤ) ≤ (AuxNs6291.aux_decl_448 aux_sym_7787 (X.x - algebraMap aux_sym_7787 K x0)⁻¹).aux_sym_5160 := by
    unfold AuxNs84.aux_sym_5160 Finsupp.sum
    calc (T.card : ℤ) = ∑ y ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ T, max 0 (-((AuxNs6291.aux_decl_448 aux_sym_7787 (X.x - algebraMap aux_sym_7787 K x0)⁻¹) y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [aux_sym_2075]
            have := h_step_26621 y hy
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [h_step_49761] at key
  unfold aux_sym_377
  rw [← hadj]
  exact_mod_cast key

theorem aux_decl_119 {s : ℕ} (d M : Fin s → ℝ) (a C : ℝ) (w : ℕ) (i : Fin s) (ha : 0 ≤ a)
    (aux_sym_6653 : ∀ l, 0 ≤ d l) (hC : 0 ≤ C) (h_step_53173 : ∀ l, d l ≤ C * M l) (h_step_27188 : ∀ l, M i ≤ M l)
    (aux_sym_7333 : ∀ l, 0 ≤ M l) (h_step_26073 : a * (⨅ l, d l) ^ w ≤ 1) :
    a * (∏ l, d l) ^ w ≤ (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
  have aux_sym_8036 : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := d)
  rw [← hm] at h_step_26073
  have h_step_17208 : 0 ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l :=
    mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun l _ => aux_sym_7333 l)
  have hD : ∏ l, d l ≤ d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ m)]
    apply mul_le_mul_of_nonneg_left _ (aux_sym_6653 m)
    calc ∏ l ∈ Finset.univ.erase m, d l ≤ ∏ l ∈ Finset.univ.erase m, (C * M l) :=
          Finset.prod_le_prod₀ (fun l _ => aux_sym_6653 l) (fun l _ => h_step_53173 l)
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
            exact mul_le_mul_of_nonneg_right (h_step_27188 m) (Finset.prod_nonneg fun l _ => aux_sym_7333 l)
  calc a * (∏ l, d l) ^ w
      ≤ a * (d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l)) ^ w :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => aux_sym_6653 l) hD w) ha
    _ = (a * d m ^ w) * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
        rw [mul_pow]; ring
    _ ≤ 1 * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w :=
        mul_le_mul_of_nonneg_right h_step_26073 (pow_nonneg h_step_17208 w)
    _ = _ := one_mul _

theorem finset_card_le_lem_67 {s : ℕ} (b : Fin s → aux_sym_7787) (c e : aux_sym_7787) (he : e ≠ 0) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun l : ℕ => c + (l : aux_sym_7787) * e ∈ Set.range b)).card ≤ s := by
  calc _ ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun l : ℕ => c + (l : aux_sym_7787) * e)
        · intro l hl
          rw [Finset.mem_coe, Finset.mem_filter] at hl
          obtain ⟨-, k, hk⟩ := hl
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, hk⟩
        · intro l _ l' _ h
          have h' : (l : aux_sym_7787) * e = (l' : aux_sym_7787) * e := add_left_cancel h
          have : (l : aux_sym_7787) = l' := mul_right_cancel₀ he h'
          exact_mod_cast this
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = s := Finset.card_fin s

theorem sum_le_of_finset_lem_3 {ι : Type} (v : AbsoluteValue aux_sym_7787 ℝ) (hna : IsNonarchimedean v) (T : Finset ι)
    (g : ι → aux_sym_7787) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ T, v (g y) ≤ t) : v (∑ y ∈ T, g y) ≤ t := by
  induction T using Finset.induction_on with
  | empty => simpa using ht
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a T))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem aux_sym_296 (L : AuxNs2638) (hV : Val.AuxNs263) {X : Frame aux_sym_7787 K} {s : ℕ} {b : Fin s → aux_sym_7787}
    (hB : AuxNs364 X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (N : ℕ) (v : AbsoluteValue aux_sym_7787 ℝ)
    (h_step_26073 : aux_sym_3628 v X b N w φ) (n : ℕ) (i j : Fin s) (l : ℕ) (hl : l ≤ N)
    (hx0 : b i + l * (b j - b i) ∉ Set.range b) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ l', v (b i + l * (b j - b i) - b l') ≤ C * max (v (b i - b j)) (v (b i - b l'))) :
    ∃ T : Finset (aux_sym_9762 aux_sym_7787 K), T.card ≤ aux_sym_377 X ∧
      (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ n)).eval (b i + l * (b j - b i)) =
        ∑ y ∈ T, y.val ((φ * aux_sym_310 X b ^ w) ^ n) ∧
      ∀ y ∈ T, v (y.val ((φ * aux_sym_310 X b ^ w) ^ n)) ≤
        ((C ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ w) ^
          n := by
  obtain ⟨aux_sym_6778, -, -, hfinite, hO⟩ := hV.aux_sym_3699 aux_sym_7787 K X s b hB
  have hreg : ∀ y : aux_sym_9762 aux_sym_7787 K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 ((φ * aux_sym_310 X b ^ w) ^ n) := fun y hy =>
    aux_lem_14900 L (aux_lem_16246 L hV hB hφ y hy) n
  have htv := hV.aux_sym_8986 aux_sym_7787 K X s b hB _ hreg _ hx0
  have hfin := hfinite (b i + l * (b j - b i))
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact aux_lem_451 L aux_sym_6778 _ _ (fun y hy => hfin.mem_toFinset.mp hy)
  · rw [htv]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  · intro y hy
    have hy1 := hfin.mem_toFinset.mp hy
    obtain ⟨hy0, hyv, -, hK0, -⟩ := (hO y).2 _ hy1
    have h_step_9063 : y.aux_decl_218 0 φ := by
      have := (L.aux_sym_3971 aux_sym_7787 K (((w : ℤ)) • X.K + 0) φ).mp hφ y
      simpa [hK0 hx0] using this
    have hmem : ∀ l', y.aux_decl_218 0 (X.x - algebraMap aux_sym_7787 K (b l')) := fun l' =>
      aux_lem_22109 L (y.R.sub_mem (aux_mem_lem_824 L hy0) (y.alg_hom_fld_13 _))
    have h_step_50510 : y.aux_decl_218 0 (aux_sym_310 X b) :=
      aux_lem_22109 L (prod_mem fun l' _ => aux_mem_lem_824 L (hmem l'))
    have hψ : y.aux_decl_218 0 (φ * aux_sym_310 X b ^ w) := by
      have := aux_sym_1014 L h_step_9063 (aux_lem_14900 L h_step_50510 w)
      rwa [add_zero] at this
    have h_step_756 : ∀ l', y.val (X.x - algebraMap aux_sym_7787 K (b l')) = b i + l * (b j - b i) - b l' := by
      intro l'
      apply aux_lem_611 L
      have e : X.x - algebraMap aux_sym_7787 K (b l') - algebraMap aux_sym_7787 K (b i + l * (b j - b i) - b l') =
          X.x - algebraMap aux_sym_7787 K (b i + l * (b j - b i)) := by
        rw [map_sub (algebraMap aux_sym_7787 K) (b i + l * (b j - b i))]; ring
      rw [e]
      exact hy1
    have h_step_35170 : y.val (aux_sym_310 X b) = ∏ l', (b i + l * (b j - b i) - b l') := by
      unfold aux_sym_310
      rw [aux_lem_14696 L _ _ hmem]
      exact Finset.prod_congr rfl (fun l' _ => h_step_756 l')
    rw [aux_lem_531 L hψ, aux_lem_585 L h_step_9063 (aux_lem_14900 L h_step_50510 w), aux_lem_531 L h_step_50510, h_step_35170, map_pow]
    apply pow_le_pow_left₀ (v.nonneg _) _ n
    rw [map_mul, map_pow, map_prod]
    have h_step_15531 := h_step_26073 y ⟨hy0, i, j, l, hl, hyv⟩
    rw [hyv] at h_step_15531
    refine aux_decl_119 (fun l' => v (b i + l * (b j - b i) - b l'))
      (fun l' => max (v (b i - b j)) (v (b i - b l'))) _ C w i (v.nonneg _) (fun _ => v.nonneg _)
      hC hd ?_ (fun _ => (v.nonneg _).trans (le_max_left _ _)) h_step_15531
    intro l'
    rw [sub_self, map_zero]
    exact max_le (le_max_left _ _) ((v.nonneg _).trans (le_max_left _ _))

end AuxNs4144

theorem AuxNs4144 : auxDef_13049 := by
  intro L hV _ hI N₀ N w
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), ?_⟩
  intro K _ _ _ X s b hB aux_sym_8921 hN hw v φ hφ h_step_26073 n aux_sym_1930 hnN
  have hfp := (hV.aux_sym_1537 aux_sym_7787 K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have h_step_27621 : aux_sym_377 X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : aux_sym_7787) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := AuxNs4144.finset_card_le_lem_67 b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : aux_sym_7787) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : aux_sym_7787) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : aux_sym_7787) * (b j - b i) ∉ Set.range b := by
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
    · obtain ⟨h_step_8977, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, aux_sym_7917⟩ := AuxNs4144.aux_sym_296 L hV hB hφ N v h_step_26073 n i j l h_step_8977 hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have aux_sym_2961 : v (l : aux_sym_7787) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : aux_sym_7787) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right aux_sym_2961 (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine AuxNs4144.sum_le_of_finset_lem_3 v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := aux_sym_7917 y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro h_step_4221 i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 h_step_4221
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have aux_sym_5406 : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [aux_sym_5406] at hg
      have aux_sym_6804 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have h_step_16365 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * aux_sym_3533 (⇑v) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) aux_sym_6804) h_step_16365
        _ = _ := by ring
    · obtain ⟨h_step_8977, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, aux_sym_7917⟩ := AuxNs4144.aux_sym_296 L hV hB hφ N v h_step_26073 n i j l h_step_8977 hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), h_step_4221 l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast h_step_8977
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ aux_sym_7917).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans h_step_27621

end aux_sym_5167.AuxNs6225.aux_sym_3661
