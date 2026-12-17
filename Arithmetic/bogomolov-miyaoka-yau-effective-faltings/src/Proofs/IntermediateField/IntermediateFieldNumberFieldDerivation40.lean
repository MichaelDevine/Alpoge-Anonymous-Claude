module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956.AuxNs4047

open aux_sym_5167.V.aux_sym_956 MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_4157

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F}
    (h : aux_sym_6190 e t) (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb he, hz⟩

theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x :=
  aux_lem_7501 h hg

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ).support = {0} from support_one]
  simpa using Nat.one_le_two_pow

theorem coeff_sum_of_mvpoly_lem_4 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab =>
    Finsupp.mapDomain_injective hf hab]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

theorem aux_lem_15362 {τ τ' K : Type} [CommRing K] (e : τ' ≃ τ) {y : τ → K}
    {x : K} {g : ℕ} (h : aux_sym_9536 g y x) : aux_sym_9536 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hinj (by simpa using h0)),
    ⟨(totalDegree_rename_le _ _).trans hb.1, (coeff_sum_of_mvpoly_lem_4 hinj H).le.trans hb.2⟩, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o
  cases o <;> simp

theorem coeff_sum_eq_of_mvpoly_lem_54 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp [coeff_mul_X]

theorem coeff_sum_mem_of_mvpoly_lem {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ} (j : Fin n → σ)
    (s : Finset (Fin n)) :
    ∑ a ∈ (P * ∏ l ∈ s, X (j l)).support, ((P * ∏ l ∈ s, X (j l)).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show P * (X (j a) * ∏ l ∈ s, X (j l)) =
      (P * ∏ l ∈ s, X (j l)) * X (j a) by ring, coeff_sum_eq_of_mvpoly_lem_54, ih]

theorem coeff_sum_mem_of_mvpoly_lem_3 {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ}
    (j : Fin n → σ) (m : ℕ) :
    ∑ a ∈ (P * (∏ l, X (j l)) ^ m).support, ((P * (∏ l, X (j l)) ^ m).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, coeff_sum_mem_of_mvpoly_lem, ih]

theorem mvpoly_prod_le_of_finset_lem_3 {σ : Type} {n : ℕ} (j : Fin n → σ) (s : Finset (Fin n)) :
    (∏ l ∈ s, (X (j l) : MvPolynomial σ ℤ)).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega

theorem prod_of_mvpoly_lem_4 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    {n : ℕ} (j : Fin n → σ) (m : ℕ) : aux_sym_388 (g + m * n) (P * (∏ l, X (j l)) ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 ((totalDegree_pow _ _).trans ?_)), ?_⟩
  · have := mvpoly_prod_le_of_finset_lem_3 j Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.mul_le_mul_left m this
  · rw [coeff_sum_mem_of_mvpoly_lem_3]
    exact h.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have h2 := hG.2 b
  omega

theorem aux_le_lem_2290 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a + b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : 2 * c ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem aux_le_lem_802 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a * b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : a * b ≤ (c + 2) ^ 2 := by
    calc a * b ≤ c * c := Nat.mul_le_mul ha hb
      _ ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hd : ∀ c, c ≤ G^[d] c := by
    intro c
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right _ _)).trans (aux_sym_5016 hG _)
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (hd b'))

abbrev auxDef_10191 {ι K : Type} [Zero K] (w : ι → K) : Type := {i // w i ≠ 0}

def aux_sym_313 {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L) :
    Fin (Nat.card (auxDef_10191 w) + 1) → L :=
  Fin.cons 1 fun j => w' ((Finite.equivFin (auxDef_10191 w)).symm j).1

def cardDef_124 {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) (h : w i ≠ 0) :
    Fin (Nat.card (auxDef_10191 w) + 1) :=
  ((Finite.equivFin (auxDef_10191 w)) ⟨i, h⟩).succ

theorem aux_eq_lem_12153 {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L)
    (i : ι) (h : w i ≠ 0) : aux_sym_313 w w' (cardDef_124 w i h) = w' i := by
  simp only [aux_sym_313, cardDef_124, Fin.cons_succ, Equiv.symm_apply_apply]

theorem aux_ne_zero_lem_208 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (j) :
    aux_sym_313 w w j ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [aux_sym_313]
  · simp only [aux_sym_313, Fin.cons_succ]
    exact ((Finite.equivFin (auxDef_10191 w)).symm j).2

theorem aux_eq_lem_2042 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (w : ι → K) :
    gen (aux_sym_313 w w) = gen w := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [aux_sym_313, Fin.cons_zero]
      exact (IntermediateField.adjoin ℚ (Set.range w)).one_mem
    · simp only [aux_sym_313, Fin.cons_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases h : w i = 0
    · rw [h]
      exact zero_mem _
    · rw [← aux_eq_lem_12153 w w i h]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩

def aux_decl_605 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) : Pair where
  K := K
  M := Nat.card (auxDef_10191 w)
  x := aux_sym_313 w w
  x_zero := Fin.cons_zero _ _
  x_ne := aux_ne_zero_lem_208 w
  intermediate_field_fld_3 := (aux_eq_lem_2042 w).trans hw
  n := n
  aux_sym_1508 := aux_sym_1508
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem card_le_of_derivation_lem {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) :
    (aux_decl_605 w hw aux_sym_1508).M ≤ Fintype.card ι :=
  (Finite.card_subtype_le _).trans (Nat.card_eq_fintype_card).le

theorem eq_zero_of_number_field_derivation_lem {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (w : ι → K) (hw : gen w = ⊤) {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) {F : Type}
    [Field F] [NumberField F] (y : Fin ((aux_decl_605 w hw aux_sym_1508).M + 1) → F) :
    (aux_decl_605 w hw aux_sym_1508).logSumDef_13 y = 0 := by
  unfold Pair.logSumDef_13
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ¬ (∀ j, ∃ b,
      v.valuation F (aeval y ((aux_decl_605 w hw aux_sym_1508).g j)) <
        v.valuation F (y b) ^ (aux_decl_605 w hw aux_sym_1508).deg j) := by
    intro v aux_sym_6589
    obtain ⟨b, hb⟩ := aux_sym_6589 ⟨0, by simp [aux_decl_605]⟩
    have h1 : aeval y ((aux_decl_605 w hw aux_sym_1508).g ⟨0, by simp [aux_decl_605]⟩) = 1 := map_one _
    rw [h1, map_one] at hb
    simp [aux_decl_605] at hb
  rw [finsum_eq_zero_of_forall_eq_zero fun v => ?_, zero_div]
  have : IsEmpty _ := ⟨h v⟩
  exact finsum_of_isEmpty _

theorem aux_sym_3909 {ι K F : Type} [Fintype ι] [Field K] [Field F] {w : ι → K}
    {w' : ι → F} (h : AuxNs3351 w w') : AuxNs3351 (aux_sym_313 w w) (aux_sym_313 w w') := by
  intro f hf
  have key : ∀ {R : Type} [CommRing R] (v : ι → R), aux_sym_313 w v =
      fun j => aeval v ((Fin.cons 1 fun j => X ((Finite.equivFin (auxDef_10191 w)).symm j).1 :
        Fin (Nat.card (auxDef_10191 w) + 1) → MvPolynomial ι ℤ) j) := by
    intro R _ v
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [aux_sym_313]
  rw [key] at hf ⊢
  rw [← aeval_bind₁] at hf ⊢
  exact h _ hf

theorem le_of_number_field_lem_2 {ι K F κ : Type} [Fintype ι] [Finite κ] [Field K] [Field F]
    [NumberField F] (w : ι → K) (w' : ι → F) (v : κ → F)
    (aux_sym_6589 : ∀ l, v l ≠ 0 → ∃ i, ∃ _ : w i ≠ 0, v l = w' i) :
    Height.logHeight v ≤ Height.logHeight (aux_sym_313 w w') := by
  rw [Height.logHeight_eq_logHeight_restrict_support v]
  have hc : ∀ l : Function.support v, ∃ j, v l.1 = aux_sym_313 w w' j := by
    intro l
    obtain ⟨i, hi, e⟩ := aux_sym_6589 l.1 l.2
    exact ⟨cardDef_124 w i hi, by rw [aux_eq_lem_12153, e]⟩
  choose f hf using hc
  have hvf : (fun l : Function.support v => v l.1) = aux_sym_313 w w' ∘ f := funext hf
  rw [hvf]
  exact Height.logHeight_comp_le f _

theorem aux_iff_lem_625 {k : Type} [Field k] (V : ProjVarietyInternal k) (i : Fin (V.M + 1)) :
    V.aux_sym_271 i = 0 ↔ X i ∈ V.ideal := by
  rw [ProjVarietyInternal.aux_sym_271, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem eq_of_intermediate_field_number_field_lem_6 {k : Type} [Field k] [NumberField k] (V : ProjVarietyInternal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    gen (aux_sym_2772 V θ hb) = ⊤ := by
  set w := aux_sym_2772 V θ hb with hw
  have hb' : V.aux_sym_271 b ≠ 0 := fun h => hb ((aux_iff_lem_625 V b).1 h)
  have hk : ∀ c : k, algebraMap k V.auxDef_212 c ∈ gen w := by
    intro c
    have hle : IntermediateField.adjoin ℚ {θ} ≤
        (gen w).comap (algebraMap k V.auxDef_212).toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    rw [hθ] at hle
    exact hle IntermediateField.mem_top
  let aux_sym_6097 : IntermediateField k V.auxDef_212 := (gen w).toSubfield.toIntermediateField hk
  have hle : V.auxDef_212 ≤ aux_sym_6097.map V.auxDef_212.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro y ⟨i, j, hj, rfl⟩
    have hj' : V.aux_sym_271 j ≠ 0 := fun h => hj ((aux_iff_lem_625 V j).1 h)
    refine ⟨w (some i) / w (some j), ?_, ?_⟩
    · change _ ∈ gen w
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩)
        (IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩)
    · change ((w (some i) / w (some j) : V.auxDef_212) : V.mvpolyLocalizationDef_2) = _
      rw [IntermediateField.coe_div]
      change V.aux_sym_271 i / V.aux_sym_271 b / (V.aux_sym_271 j / V.aux_sym_271 b) = V.aux_sym_271 i / V.aux_sym_271 j
      field_simp
  rw [eq_top_iff]
  intro a _
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]
  exact ha'

theorem aux_iff_lem_1876 {k : Type} [Field k] (V : ProjVarietyInternal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (i : Fin (V.M + 1)) :
    aux_sym_2772 V θ hb (some i) = 0 ↔ X i ∈ V.ideal := by
  have hb' : V.aux_sym_271 b ≠ 0 := fun h => hb ((aux_iff_lem_625 V b).1 h)
  have key : ((aux_sym_2772 V θ hb (some i) : V.auxDef_212) : V.mvpolyLocalizationDef_2) =
      V.aux_sym_271 i / V.aux_sym_271 b := rfl
  rw [← aux_iff_lem_625 V i, ← ZeroMemClass.coe_eq_zero, key, div_eq_zero_iff, or_iff_left hb']

theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (g : σ → S)
    (p : MvPolynomial σ ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  rw [map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ S)) (algebraMap ℤ T)]
  rfl

section Evaluation

variable {k : Type} [Field k] (V : ProjVarietyInternal k)

noncomputable def mvpolyIdealRingHomDef_3 : MvPolynomial (Fin (V.M + 1)) k →+* V.mvpolyLocalizationDef_2 :=
  (algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.mvpolyLocalizationDef_2).comp
    (Ideal.Quotient.mk V.ideal)

theorem iff_of_mvpoly_lem_31 (P : MvPolynomial (Fin (V.M + 1)) k) :
    mvpolyIdealRingHomDef_3 V P = 0 ↔ P ∈ V.ideal := by
  rw [mvpolyIdealRingHomDef_3, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ V.mvpolyLocalizationDef_2), Ideal.Quotient.eq_zero_iff_mem]

theorem alg_hom_eq_lem_197 (c : k) : mvpolyIdealRingHomDef_3 V (C c) = algebraMap k V.mvpolyLocalizationDef_2 c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.mvpolyLocalizationDef_2,
    ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  rfl

variable {F : Type} [Field F] [Algebra k F]

theorem ne_zero_of_mvpoly_aeval_lem_2 {x : Fin (V.M + 1) → F} (hx : V.aux_decl_954 x)
    {Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) : mvpolyIdealRingHomDef_3 V Q ≠ 0 :=
  fun h => hQ (hx.2 Q ((iff_of_mvpoly_lem_31 V Q).1 h))

theorem aeval_eq_of_mvpoly_lem_206 {x : Fin (V.M + 1) → F} (hx : V.aux_decl_954 x)
    {P Q P' Q' : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) (hQ' : aeval x Q' ≠ 0)
    (h : mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q = mvpolyIdealRingHomDef_3 V P' / mvpolyIdealRingHomDef_3 V Q') :
    aeval x P / aeval x Q = aeval x P' / aeval x Q' := by
  rw [div_eq_div_iff (ne_zero_of_mvpoly_aeval_lem_2 V hx hQ) (ne_zero_of_mvpoly_aeval_lem_2 V hx hQ'), ← map_mul,
    ← map_mul, ← sub_eq_zero, ← map_sub, iff_of_mvpoly_lem_31] at h
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact hx.2 _ h

noncomputable def mvpolySubringAevalDef_2 (x : Fin (V.M + 1) → F) (hx : V.aux_decl_954 x) :
    Subring V.mvpolyLocalizationDef_2 where
  carrier := {f | ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
    f = mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (ne_zero_of_mvpoly_aeval_lem_2 V hx hQ) (ne_zero_of_mvpoly_aeval_lem_2 V hx hQ')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩

noncomputable def auxDef_7241 (x : Fin (V.M + 1) → F) (f : V.mvpolyLocalizationDef_2) : F := by
  classical
  exact if h : ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
      f = mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q then
    aeval x h.choose / aeval x h.choose_spec.choose else 0

theorem aeval_eq_of_mvpoly_lem_168 {x : Fin (V.M + 1) → F} (hx : V.aux_decl_954 x)
    {P Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) :
    auxDef_7241 V x (mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q) = aeval x P / aeval x Q := by
  have h : ∃ P' Q' : MvPolynomial (Fin (V.M + 1)) k, aeval x Q' ≠ 0 ∧
      mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q = mvpolyIdealRingHomDef_3 V P' / mvpolyIdealRingHomDef_3 V Q' := ⟨P, Q, hQ, rfl⟩
  unfold auxDef_7241
  split_ifs with h'
  · exact aeval_eq_of_mvpoly_lem_206 V hx h'.choose_spec.choose_spec.1 hQ h'.choose_spec.choose_spec.2.symm
  · exact absurd h h'

noncomputable def aux_sym_636 (x : Fin (V.M + 1) → F) (hx : V.aux_decl_954 x) :
    mvpolySubringAevalDef_2 V x hx →+* F where
  toFun f := auxDef_7241 V x f
  map_one' := by
    have h := aeval_eq_of_mvpoly_lem_168 V hx (P := 1) (Q := 1) (by simp)
    simpa using h
  map_zero' := by
    have h := aeval_eq_of_mvpoly_lem_168 V hx (P := 0) (Q := 1) (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_step_2166 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change auxDef_7241 V x (mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q * (mvpolyIdealRingHomDef_3 V P' / mvpolyIdealRingHomDef_3 V Q'))
      = auxDef_7241 V x (mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q) *
        auxDef_7241 V x (mvpolyIdealRingHomDef_3 V P' / mvpolyIdealRingHomDef_3 V Q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, aeval_eq_of_mvpoly_lem_168 V hx h_step_2166, aeval_eq_of_mvpoly_lem_168 V hx hQ,
      aeval_eq_of_mvpoly_lem_168 V hx hQ', map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_step_2166 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change auxDef_7241 V x (mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q + mvpolyIdealRingHomDef_3 V P' / mvpolyIdealRingHomDef_3 V Q')
      = auxDef_7241 V x (mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q) +
        auxDef_7241 V x (mvpolyIdealRingHomDef_3 V P' / mvpolyIdealRingHomDef_3 V Q')
    rw [div_add_div _ _ (ne_zero_of_mvpoly_aeval_lem_2 V hx hQ) (ne_zero_of_mvpoly_aeval_lem_2 V hx hQ'), ← map_mul,
      ← map_mul, ← map_mul, ← map_add, aeval_eq_of_mvpoly_lem_168 V hx h_step_2166, aeval_eq_of_mvpoly_lem_168 V hx hQ,
      aeval_eq_of_mvpoly_lem_168 V hx hQ', div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]

theorem aeval_eq_of_mvpoly_lem_49 {x : Fin (V.M + 1) → F} (hx : V.aux_decl_954 x)
    (P Q : MvPolynomial (Fin (V.M + 1)) k) (hQ : aeval x Q ≠ 0) :
    aux_sym_636 V x hx ⟨mvpolyIdealRingHomDef_3 V P / mvpolyIdealRingHomDef_3 V Q, P, Q, hQ, rfl⟩ = aeval x P / aeval x Q :=
  aeval_eq_of_mvpoly_lem_168 V hx hQ

end Evaluation

theorem alg_hom_lem_149 {k : Type} [Field k] (V : ProjVarietyInternal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) (hx : V.aux_decl_954 x) (hxb : x b ≠ 0) :
    AuxNs3351 (aux_sym_2772 V θ hb) (fun o => o.elim (algebraMap k F θ) fun i => x i / x b) := by
  intro f hf
  have h1 : aeval x (1 : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simp
  have h_step_42629 : aeval x (X b : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simpa using hxb
  let z : Option (Fin (V.M + 1)) → mvpolySubringAevalDef_2 V x hx := fun o => o.elim
    ⟨mvpolyIdealRingHomDef_3 V (C θ) / mvpolyIdealRingHomDef_3 V 1, C θ, 1, h1, rfl⟩
    fun i => ⟨mvpolyIdealRingHomDef_3 V (X i) / mvpolyIdealRingHomDef_3 V (X b), X i, X b, h_step_42629, rfl⟩
  have hz : ∀ o, (mvpolySubringAevalDef_2 V x hx).subtype (z o) =
      (V.auxDef_212.val : V.auxDef_212 →+* V.mvpolyLocalizationDef_2) (aux_sym_2772 V θ hb o) := by
    rintro (_ | i)
    · change mvpolyIdealRingHomDef_3 V (C θ) / mvpolyIdealRingHomDef_3 V 1 = _
      rw [alg_hom_eq_lem_197, map_one, div_one]
      rfl
    · rfl
  have aux_sym_398 : ∀ o, aux_sym_636 V x hx (z o) = o.elim (algebraMap k F θ) fun i => x i / x b := by
    rintro (_ | i)
    · change aux_sym_636 V x hx ⟨mvpolyIdealRingHomDef_3 V (C θ) / mvpolyIdealRingHomDef_3 V 1, C θ, 1, h1, rfl⟩ = _
      rw [aeval_eq_of_mvpoly_lem_49 V hx _ _ h1]
      simp
    · change aux_sym_636 V x hx ⟨mvpolyIdealRingHomDef_3 V (X i) / mvpolyIdealRingHomDef_3 V (X b), X i, X b, h_step_42629, rfl⟩ = _
      rw [aeval_eq_of_mvpoly_lem_49 V hx _ _ h_step_42629]
      simp
  have h2 := aeval_eq_of_mvpoly_ring_hom_lem_11 (V.auxDef_212.val : V.auxDef_212 →+* V.mvpolyLocalizationDef_2)
    (aux_sym_2772 V θ hb) f
  have h3 := aeval_eq_of_mvpoly_ring_hom_lem_11 (mvpolySubringAevalDef_2 V x hx).subtype z f
  rw [show (fun i => (mvpolySubringAevalDef_2 V x hx).subtype (z i)) =
    fun i => (V.auxDef_212.val : V.auxDef_212 →+* V.mvpolyLocalizationDef_2) (aux_sym_2772 V θ hb i) from
      funext hz, ← h2, hf, map_zero] at h3
  have aux_sym_6647 : aeval z f = 0 := Subtype.ext h3
  have aux_sym_7858 := aeval_eq_of_mvpoly_ring_hom_lem_11 (aux_sym_636 V x hx) z f
  rw [aux_sym_6647, map_zero] at aux_sym_7858
  rw [show (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) =
    fun i => aux_sym_636 V x hx (z i) from funext fun o => (aux_sym_398 o).symm]
  exact aux_sym_7858.symm


end aux_sym_5167.V.aux_sym_956.AuxNs4047
