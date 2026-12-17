module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq28
public import Proofs.IntermediateField.IntermediateFieldFinsetIUnion
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix130

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs289 aux_sym_5167.V.AuxNs289.AuxNs57 aux_sym_5167.V.AuxNs5957 MvPolynomial AuxNs3435
open Fintype (card)

namespace AuxNs2777

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

variable {G : ℕ → ℕ} {E : AuxNs1828} {g : ℕ}

theorem aux_lem_1772 (hG : aux_sym_8606 G) {i j : ℕ} {x : E.K} (hx : aux_sym_9536 (G^[i] g) E.y x) (hij : i ≤ j) :
    aux_sym_9536 (G^[j] g) E.y x :=
  aux_sym_10705 (hG.aux_sym_3857 hij le_rfl) hx

theorem aux_sym_7953 (hA : AuxNs32.AuxNs2804 G) {i : ℕ} {a b : E.K} (ha : aux_sym_9536 (G^[i] g) E.y a)
    (hb : aux_sym_9536 (G^[i] g) E.y b) : aux_sym_9536 (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem aux_sym_9371 (hA : AuxNs32.AuxNs2804 G) {i : ℕ} {a b : E.K} (ha : aux_sym_9536 (G^[i] g) E.y a)
    (hb : aux_sym_9536 (G^[i] g) E.y b) : aux_sym_9536 (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem aux_sym_8390 (hA : AuxNs32.AuxNs2804 G) {i : ℕ} {a : E.K} (ha : aux_sym_9536 (G^[i] g) E.y a) :
    aux_sym_9536 (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem aux_lem_17373 (hA : AuxNs32.AuxNs2804 G) {i : ℕ} {a : E.K} (ha : aux_sym_9536 (G^[i] g) E.y a) :
    aux_sym_9536 (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem aux_sym_8302 (hG : aux_sym_8606 G) (hA : AuxNs32.AuxNs2804 G) {i : ℕ} {a b : E.K} (ha : aux_sym_9536 (G^[i] g) E.y a)
    (hb : aux_sym_9536 (G^[i] g) E.y b) : aux_sym_9536 (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact aux_sym_7953 hA (aux_lem_1772 hG ha (Nat.le_succ i)) (aux_sym_8390 hA hb)

theorem aux_lem_13690 (hG : aux_sym_8606 G) (hA : AuxNs32.AuxNs2804 G) {i : ℕ} {a b : E.K} (ha : aux_sym_9536 (G^[i] g) E.y a)
    (hb : aux_sym_9536 (G^[i] g) E.y b) : aux_sym_9536 (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact aux_sym_9371 hA (aux_lem_1772 hG ha (Nat.le_succ i)) (aux_lem_17373 hA hb)

theorem aux_eq_lem_12126 {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem multiset_prod_eq_of_finset_lem {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem card_multiset_le_of_finset_lem {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem mem_of_finset_multiset_lem {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem prod_mem_of_finset_card_lem_2 (hG : aux_sym_8606 G) (h_step_50180 : AuxNs32.aux_sym_309 G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : aux_sym_9536 (G^[i] g) E.y a) (h1 : aux_sym_9536 (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, aux_sym_9536 (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    aux_sym_9536 (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, aux_sym_9536 (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have h_step_4125 : R.card * G g ≤ G^[2] g := hG.aux_sym_351 (i := 1) hR le_rfl
  have aux_sym_8200 : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      aux_sym_388 (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine aux_sym_6714 h_step_4125 (prod_of_mvpoly_lem_2 R _ fun β hβ => aux_sym_6714 ?_ (aux_lem_9332 (mvpoly_lem_226 (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.aux_le_lem_9459 2 g; omega
    exact (hG.aux_sym_266 h2 le_rfl).trans (hG.aux_sym_3857 hi le_rfl)
  have hnum : aux_sym_388 (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    aux_sym_6714 h3 (aux_lem_8754 (mvpoly_lem_226 none) (aux_sym_8200 _ hpos))
  have hden : aux_sym_388 (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    aux_sym_6714 ((Nat.le_add_left _ 1).trans h3) (aux_sym_8200 _ hneg)
  have h_step_31994 : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have aux_sym_7253 : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (h_step_50180 E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [aux_sym_7253]
    exact h_step_31994
  · rw [aux_sym_7253, map_mul, aux_sym_7253, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem card_multiset_le_lem (s : Multiset M)
    (h_step_42453 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (auxDef_13949 O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => h_step_42453 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [aux_eq_lem_2477 h, aux_eq_lem_5559 h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [aux_eq_lem_11745 h, aux_eq_lem_3268 (h_step_42453 a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem aux_eq_lem_16559 {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (aux_sym_8036 : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (aux_sym_8036 k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (aux_sym_8036 (k + 1) k.succ_pos (by omega)).2

theorem ne_of_intermediate_field_card_lem (hG : aux_sym_8606 G) (hA : AuxNs32.AuxNs2804 G) (hRoot : polyCardCoeffDef G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : aux_sym_9536 (G^[1] g) E.y 0) (h1 : aux_sym_9536 (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (aux_sym_6822 : aux_sym_9536 (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, aux_sym_9536 (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (h_step_50299 : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have aux_sym_875 : aux_sym_9536 (G^[5] g) E.y (-f) := aux_sym_8390 hA aux_sym_6822
  have hrs : aux_sym_9536 (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.aux_sym_582 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact h_step_50299.trans (hG.aux_sym_3857 (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using aux_lem_1772 hG h1 (by norm_num : 1 ≤ 5)
      · simpa using aux_sym_875
      · simpa using aux_lem_1772 hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (aux_lem_1772 hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (aux_lem_17373 hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end AuxNs2777

open AuxNs2777

theorem aux_lem_5107 : auxDef_12914 := by
  intro dual G G' hL h_step_4500 aux_sym_9085 hRoot factor E _ O g γ _ c hc aux_sym_6778 strict D hD
  classical
  obtain ⟨hA, h_step_50180, -⟩ := h_step_4500
  have hG : aux_sym_8606 G := hL.1
  let K₀ : IntermediateField ℚ E.K := intermediateFieldDef_52 (gen (c ∘ some))
  have : IsAlgClosed K₀ := of_intermediate_field_lem_13 _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : aux_sym_9536 g E.y (c none) := hc.2.2 none
  have h0 : aux_sym_9536 (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : aux_sym_9536 (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => aux_sym_6778 (iff_of_intermediate_field_lem_2.1 h)
  obtain ⟨aux_sym_9950, h_step_4242, h_step_20518⟩ := derivation_lem dual K₀ fun h => hxK (aux_mem_lem_1779 K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ aux_sym_9536 (G^[1] g) E.y z}.Finite :=
    (aux_sym_9085 E (G g) (hτ.trans (hG.aux_sym_582 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨h_step_52704, h_step_31350⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have h_step_29792 : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ h_step_52704)
  obtain ⟨b, h_step_44602, hbs, aux_sym_989, h_step_47102⟩ : ∃ b ∈ K₀, aux_sym_9536 (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, aux_sym_9536 (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, aux_sym_9536 (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, h_step_43403, hzs, aux_sym_6080⟩ := hex
      refine ⟨z, h_step_43403, hzs, fun h => h_step_29792 ?_, Or.inl aux_sym_6080⟩
      rw [← aux_sym_6080, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, aux_lem_1772 hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', h_step_26867, h_step_12819⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • aux_sym_9950, fun z hz => by simp [h_step_4242 z hz],
      by simp [h_step_20518]⟩
  rw [← h_step_26867 a₀ h_step_52704, ← h_step_26867 b h_step_44602] at h_step_12819
  have h_step_27686 : ∀ z ∈ K₀, aux_sym_9536 (G^[9] g) E.y z → auxDef_5298 O strict D' z := by
    intro z hz hzs
    unfold auxDef_5298
    rw [h_step_26867 z hz]
    exact hD z (iff_of_intermediate_field_lem_2.1 hz) (aux_sym_10705 (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => h_step_26867 z (le_of_intermediate_field_lem_5 _ hz), fun f hf aux_sym_6822 => ?_⟩
  by_cases aux_sym_706 : f = 0
  · subst aux_sym_706
    simp [auxDef_5298]
  obtain ⟨a, R, n, hfac, h_step_9252, aux_sym_10975, haK, hRK⟩ := factor E g γ c f hc hf aux_sym_706 aux_sym_6822
  have h_step_45817 : a ∈ K₀ := iff_of_intermediate_field_lem_2.2 haK
  have h_step_50429 : ∀ β ∈ R, β ∈ K₀ := fun β hβ => iff_of_intermediate_field_lem_2.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact aux_sym_706 (by rw [hfac, zero_mul])
  have h_step_5560 : ∀ β ∈ R, aux_sym_9536 (G^[3] g) E.y (a₀ - β) := fun β hβ => aux_sym_8302 hG hA h_step_31350 (h_step_9252.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim mem_of_finset_multiset_lem mem_of_finset_multiset_lem
  have aux_sym_8200 : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [multiset_prod_eq_of_finset_lem, multiset_prod_eq_of_finset_lem]
  have h_step_32987 : Multiset.card P ≤ G^[2] g :=
    (card_multiset_le_of_finset_lem R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.aux_sym_351 (i := 1) h_step_9252.1 le_rfl)
  have h_step_12139 : Multiset.card Q ≤ G^[2] g :=
    (card_multiset_le_of_finset_lem R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.aux_sym_351 (i := 1) h_step_9252.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [aux_sym_8200, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => aux_eq_lem_12126 _ _
  have h_step_42453 : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨h_step_50429 β (hPR β hβ), h_step_9252.2 β (hPR β hβ)⟩
  have h_step_38524 : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => h_step_42453 β (Multiset.mem_add.2 (Or.inl hβ))
  have h_step_16473 : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => h_step_42453 β (Multiset.mem_add.2 (Or.inr hβ))
  have h_step_48607 : ∀ β ∈ R, auxDef_13949 O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold auxDef_13949
    split_ifs
    · exact sub_mem h_step_52704 (h_step_50429 β hβ)
    · exact h_step_44602
  have h_step_32332 : a * (P.map (auxDef_13949 O (c none) a₀ b)).prod / (Q.map (auxDef_13949 O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [aux_sym_8200]
    exact div_mem (mul_mem h_step_45817 (prod_mem fun β hβ => pow_mem (h_step_48607 β hβ) _))
      (prod_mem fun β hβ => pow_mem (h_step_48607 β hβ) _)
  have h_step_54320 : aux_sym_9536 (G^[8] g) E.y
      (a * (P.map (auxDef_13949 O (c none) a₀ b)).prod / (Q.map (auxDef_13949 O (c none) a₀ b)).prod) := by
    rw [aux_sym_8200]
    refine prod_mem_of_finset_card_lem_2 hG h_step_50180 (i := 7) (by norm_num) a _ R n (aux_lem_1772 (i := 1) hG aux_sym_10975 (by norm_num))
      (aux_lem_1772 hG h1 (by norm_num)) (fun β hβ => ⟨?_, aux_ne_zero_lem_911 aux_sym_989 β⟩) h_step_9252.1 hn
    unfold auxDef_13949
    split_ifs
    · exact aux_lem_1772 hG (h_step_5560 β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine prod_of_derivation_multiset_lem strict D' aux_sym_989 ha0 h_step_12819 (fun β hβ => hxa β (h_step_50429 β (hPR β hβ))) h_step_42453
    (fun β hβ => h_step_27686 _ (div_mem (sub_mem h_step_52704 (h_step_50429 β (hPR β hβ))) h_step_44602)
      (aux_lem_13690 hG hA (aux_lem_1772 hG (h_step_5560 β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (h_step_27686 _ h_step_32332 (aux_lem_1772 hG h_step_54320 (by norm_num)))
  · intro β hβ heq
    rcases h_step_47102 with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_step_29792]
    · exact absurd heq (hnone _ (sub_mem h_step_52704 (h_step_50429 β (hPR β hβ)))
        (aux_lem_1772 hG (h_step_5560 β (hPR β hβ)) (by norm_num)))
  · rcases h_step_47102 with hvb | ⟨rfl, hnone⟩
    · have aux_sym_6589 : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (auxDef_13949 O (c none) a₀ b)).prod /
            (Q.map (auxDef_13949 O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, prod_eq_of_multiset_lem_2 hvb _ h_step_38524, prod_eq_of_multiset_lem_2 hvb _ h_step_16473]
      exact fun h => aux_sym_6589 ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := card_multiset_le_lem P h_step_38524
      obtain ⟨m₂, hm₂, hn₂⟩ := card_multiset_le_lem Q h_step_16473
      have h_step_25255 : O.valuation (Q.map (auxDef_13949 O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, h_step_51736⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact aux_ne_zero_lem_911 one_ne_zero β h_step_51736
      have h_step_6837 : aux_sym_9536 (G^[4] g) E.y
          (a * (P.map (auxDef_13949 O (c none) a₀ 1)).prod / (Q.map (auxDef_13949 O (c none) a₀ 1)).prod) := by
        rw [aux_sym_8200]
        refine prod_mem_of_finset_card_lem_2 hG h_step_50180 (i := 3) le_rfl a _ R n (aux_lem_1772 (i := 1) hG aux_sym_10975 (by norm_num))
          (aux_lem_1772 hG h1 (by norm_num)) (fun β hβ => ⟨?_, aux_ne_zero_lem_911 one_ne_zero β⟩) h_step_9252.1 hn
        unfold auxDef_13949
        split_ifs
        · exact h_step_5560 β hβ
        · exact aux_lem_1772 hG h1 (by norm_num)
      refine aux_eq_lem_16559 (B := G^[2] g) h_step_29792 (hm₁.trans h_step_32987) (hm₂.trans h_step_12139) ?_
        fun k hk h_step_50299 => ne_of_intermediate_field_card_lem hG hA hRoot O K₀ hτ h0 h1 h_step_32332 h_step_6837 hnone k hk h_step_50299
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero h_step_25255 (pow_ne_zero _ h_step_29792))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff h_step_25255, mul_assoc, hv1, mul_comm]

end aux_sym_5167.V.AuxNs1934.AuxNs228
