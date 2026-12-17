module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs6472 aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), ?_⟩
  show mvpolyCoeffSumDef_18 (P * Q) ≤ _
  rw [pow_add]
  exact (le_of_mvpoly_lem_131 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

private theorem prod_of_mvpoly_lem_2 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ g fun i hi => (h i hi).1
  · show mvpolyCoeffSumDef_18 _ ≤ _
    refine (prod_le_of_mvpoly_finset_lem_3 s f).trans ((Finset.prod_le_pow_card s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
    rw [← pow_mul, mul_comm]

private theorem sum_of_mvpoly_lem_2 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans ((Finset.sup_le fun i hi => (h i hi).1).trans (Nat.le_add_right _ _)),
    ?_⟩
  show mvpolyCoeffSumDef_18 _ ≤ _
  refine (sum_le_of_mvpoly_finset_lem_16 s f).trans ((Finset.sum_le_card_nsmul s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
  rw [smul_eq_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

private theorem aux_sym_10023 {σ τ : Type} {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show mvpolyCoeffSumDef_18 _ ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, aux_lem_10125]

private theorem aux_lem_17869 {ι : Type} [Fintype ι] {d g : ℕ} (β : ι → Fin d) (hι : Fintype.card ι ≤ g) :
    aux_sym_388 (g * d) (∏ l, X l ^ (β l : ℕ) : MvPolynomial ι ℤ) := by
  have h := prod_of_mvpoly_lem_2 (g := d) Finset.univ (fun l => (X l ^ (β l : ℕ) : MvPolynomial ι ℤ)) fun l _ => by
    refine ⟨(totalDegree_X_pow l _).le.trans (β l).2.le, ?_⟩
    show mvpolyCoeffSumDef_18 _ ≤ _
    rw [X_pow_eq_monomial, aux_lem_10125]
    simpa using Nat.one_le_two_pow
  exact aux_sym_6714 (Nat.mul_le_mul_right _ (by simpa using hι)) h

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show mvpolyCoeffSumDef_18 _ ≤ _
  rw [mvpoly_eq_lem_190]
  exact Nat.one_le_two_pow

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    _ ≤ G b := hG.2 b

private theorem aux_lem_13978 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x y b : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y + x ^ y + x + y ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : x ^ y ≤ (b + 2) ^ b :=
    (Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) hy)
  have h3 : x * y ≤ b * b := Nat.mul_le_mul hx hy
  have h2 : 1 ≤ (b + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  generalize (b + 2) ^ b = P at h1 h2 ⊢
  nlinarith

private theorem finset_lem_74 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (w : ι → K) : ∃ S : Finset ι, AlgebraicIndependent ℚ (fun s : S => w s) ∧
      ∀ l, ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (w l) fun s : S => w s) := by
  classical
  have h0 : (∅ : Finset ι) ∈ Finset.univ.filter fun S : Finset ι => AlgebraicIndependent ℚ (fun s : S => w s) := by
    have _ : IsEmpty (∅ : Finset ι) := ⟨fun s => Finset.notMem_empty _ s.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, h0⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun l hl => ?_⟩
  by_cases h_step_34078 : l ∈ S
  · exact Option.some_ne_none (⟨l, h_step_34078⟩ : S) (hl.injective (a₁ := some ⟨l, h_step_34078⟩) (a₂ := none) rfl)
  · have h_step_35346 : AlgebraicIndependent ℚ (fun s : (insert l S : Finset ι) => w s) := by
      have := (algebraicIndependent_equiv (Finset.subtypeInsertEquivOption h_step_34078)).mpr hl
      convert this using 1
      funext y
      by_cases hy : (y : ι) = l
      · simp [Finset.subtypeInsertEquivOption, hy]
      · simp [Finset.subtypeInsertEquivOption, hy]
    have := hmax (insert l S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_step_35346⟩)
    rw [Finset.card_insert_of_notMem h_step_34078] at this
    omega

private theorem aeval_mem_lem_26 {K σ : Type} [Field K] [CharZero K] (v : σ → K) (P : MvPolynomial σ ℤ) :
    aeval v P ∈ gen v := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

private theorem aeval_eval_of_mvpoly_lem_8 {K σ : Type} [CommRing K] (a : K) (v : σ → K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval v).toRingHom a = aeval (fun o : Option σ => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq =>
    simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢
    simp [hp, hq]
  | mul_X p o hp =>
    simp only [AlgHom.toRingHom_eq_coe] at hp ⊢
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem mvpoly_alg_hom_injective_lem_4 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (aux_sym_6589 : AlgebraicIndependent ℚ v) : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K) := by
  intro p q h
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply aux_sym_6589
  rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_map_algebraMap]
  exact h

private theorem finset_sum_le_of_mvpoly_lem_2 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (aux_sym_6589 : AlgebraicIndependent ℚ v) {a : K} {d : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (hd : H.totalDegree ≤ d) (he : aeval (fun o : Option σ => o.elim a v) H = 0) :
    ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ gen v) ∧ a ^ n = ∑ i ∈ Finset.range n, e i * a ^ i := by
  set q := optionEquivLeft ℤ σ H with hq
  have aux_sym_2439 : q ≠ 0 := by
    rw [hq, Ne, EmbeddingLike.map_eq_zero_iff]
    exact hH
  set c := aeval v q.leadingCoeff with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hc, ← map_zero (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K)] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr aux_sym_2439 (mvpoly_alg_hom_injective_lem_4 aux_sym_6589 h0)
  refine ⟨q.natDegree, ?_, fun i => -aeval v (q.coeff i) / c, fun i => ?_, ?_⟩
  · rw [hq, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hd
  · exact div_mem (neg_mem (aeval_mem_lem_26 v _)) (aeval_mem_lem_26 v _)
  · have h0 := aeval_eval_of_mvpoly_lem_8 a v H
    rw [he, ← hq, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
    have hs : ∑ i ∈ Finset.range q.natDegree, aeval v (q.coeff i) * a ^ i = -(c * a ^ q.natDegree) :=
      eq_neg_of_add_eq_zero_left h0
    rw [Finset.sum_congr rfl fun i _ => show -aeval v (q.coeff i) / c * a ^ i =
      aeval v (q.coeff i) * a ^ i * (-c⁻¹) by ring, ← Finset.sum_mul, hs]
    field_simp

private theorem submodule_prod_mem_of_intermediate_field_lem {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (L : IntermediateField ℚ K)
    (w : ι → K) (d : ℕ)
    (hw : ∀ l, ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i)
    (α : ι → ℕ) :
    ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) := by
  suffices h : ∀ s, ∀ α : ι → ℕ, ∑ l, α l = s →
      ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) from h _ α rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro α hs
  by_cases hα : ∀ l, α l < d
  · exact Submodule.subset_span ⟨fun l => ⟨α l, hα l⟩, rfl⟩
  push Not at hα
  obtain ⟨l, hl⟩ := hα
  obtain ⟨n, hn, e, h_step_47537, he⟩ := hw l
  have aux_sym_8200 : ∀ i, ∏ k, w k ^ Function.update α l (α l - n + i) k =
      w l ^ (α l - n + i) * ∏ k ∈ Finset.univ.erase l, w k ^ α k := by
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsplit : w l ^ α l = w l ^ (α l - n) * w l ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (hn.trans hl)]
  have key : ∏ k, w k ^ α k =
      ∑ i ∈ Finset.range n, e i * ∏ k, w k ^ Function.update α l (α l - n + i) k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hsplit, he, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_sym_8200, pow_add]
    ring
  rw [key]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hlt : ∑ k, Function.update α l (α l - n + i) k < s := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ l), ← hs,
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l) α]
    have := Finset.mem_range.mp hi
    omega
  have hmem := ih _ hlt _ rfl
  have := Submodule.smul_mem _ (⟨e i, h_step_47537 i⟩ : L) hmem
  rwa [Algebra.smul_def] at this

private theorem mem_of_intermediate_field_lem_14 {K ι : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) (w : ι → K)
    (hL : ∀ l, IsAlgebraic L (w l)) {x : K} (hx : x ∈ gen w) :
    x ∈ Algebra.adjoin L (Set.range w) ∧ IsAlgebraic L x := by
  have h1 : x ∈ IntermediateField.adjoin L (Set.range w) := by
    have : gen w ≤ (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L (Set.range w))
    exact this hx
  refine ⟨?_, ?_⟩
  · rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by rintro _ ⟨l, rfl⟩; exact hL l)]
    exact h1
  · have := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range w)
      (by rintro _ ⟨l, rfl⟩; exact (hL l).isIntegral)
    exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, h1⟩ : IntermediateField.adjoin L (Set.range w))).algHom
      (IntermediateField.val _)

private theorem aux_lem_30952 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (L : IntermediateField ℚ K) (w : ι → K) (V : Submodule L K)
    (hV : ∀ α : ι → ℕ, ∏ l, w l ^ α l ∈ V) {x : K} (hx : x ∈ Algebra.adjoin L (Set.range w)) : x ∈ V := by
  classical
  have h3 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin L (Set.range w)) := hx
  rw [Algebra.adjoin_eq_span] at h3
  refine Submodule.span_le.mpr ?_ h3
  intro z hz
  have : ∃ α : ι → ℕ, z = ∏ l, w l ^ α l := by
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨l, rfl⟩ := hz
      exact ⟨Pi.single l 1, by simp [Pi.single_apply, pow_ite]⟩
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨α, rfl⟩ := ha
      obtain ⟨β, rfl⟩ := hb
      exact ⟨α + β, by simp [pow_add, Finset.prod_mul_distrib]⟩
  obtain ⟨α, rfl⟩ := this
  exact hV α

theorem aux_lem_6444 : auxDef_9021 := by
  intro G G' hL hR hD h_step_16276 hSA E g ι _ w x hw hx hxw
  classical
  have hG := hL.1
  obtain ⟨S, hS, h_step_32633⟩ := finset_lem_74 w
  let E' : AuxNs1828 := ⟨E.K, S, fun s => w s, hS⟩
  let L : IntermediateField ℚ E.K := gen fun s : S => w s
  have h_step_31628 : Fintype.card S ≤ g := by
    rw [Fintype.card_coe]
    exact S.card_le_univ.trans hw.2.1
  have hrel : ∀ a : E.K, aux_sym_9536 g E.y a →
      ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim a fun s : S => w s) →
      aux_sym_9536 (G (g + 1)) (fun s : S => w s) a := by
    intro a ha hna
    refine hD E (g + 1) (Option S) _ ⟨hw.1.trans (Nat.le_succ g), ?_, fun o => ?_⟩ hna
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none => exact aux_sym_10705 (Nat.le_succ g) ha
      | some s => exact aux_sym_10705 (Nat.le_succ g) (hw.2.2 s)
  have hwl : ∀ l, aux_sym_9536 (G (g + 1)) (fun s : S => w s) (w l) := fun l => hrel _ (hw.2.2 l) (h_step_32633 l)
  have halg : ∀ l, IsAlgebraic L (w l) := by
    intro l
    have h := mt (hS.option_iff_transcendental (w l)).mpr (h_step_32633 l)
    rw [← IntermediateField.transcendental_adjoin_iff] at h
    exact not_not.mp h
  set d := G (g + 1)
  have aux_sym_5406 : ∀ l, ∃ n ≤ d, ∃ e : ℕ → E.K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i := by
    intro l
    obtain ⟨H, hH, hb, he⟩ := hwl l
    exact finset_sum_le_of_mvpoly_lem_2 hS hH hb.1 he
  let m : (ι → Fin d) → E.K := fun β => ∏ l, w l ^ (β l : ℕ)
  obtain ⟨h_step_55627, h_step_10291⟩ := mem_of_intermediate_field_lem_14 L w halg hxw
  have h_step_44965 : x ∈ Submodule.span L (Set.range m) :=
    aux_lem_30952 L w _ (submodule_prod_mem_of_intermediate_field_lem L w d aux_sym_5406) h_step_55627
  have hxs : aux_sym_9536 d (fun s : S => w s) x := hrel x hx fun h =>
    (IntermediateField.transcendental_adjoin_iff.mpr ((hS.option_iff_transcendental x).mp h)) h_step_10291
  have hgd : g + 1 < d := aux_sym_3933 hG _
  set g2 := d * g + d ^ g + d + g with hg2
  have hm : ∀ β, aux_sym_9536 (G g2) (fun s : S => w s) (m β) := by
    intro β
    refine (hR E' g2 ι).1 w (m β) (fun l => aux_sym_10705 (by omega) (hwl l))
      ⟨∏ l, X l ^ (β l : ℕ), 1, aux_sym_6714 ?_ (aux_lem_17869 β hw.2.1), aux_sym_413 g2, by simp, by simp [m]⟩
    rw [hg2, mul_comm g d]
    omega
  set aux_sym_8244 := G g2 with hg3
  have h23 : g2 < aux_sym_8244 := aux_sym_3933 hG _
  have hN : Fintype.card (ι → Fin d) ≤ g2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have := Nat.pow_le_pow_right (show 0 < d by omega) hw.2.1
    omega
  have aux_sym_10797 : E'.AuxStruct302 aux_sym_8244 m := ⟨by show Fintype.card S ≤ aux_sym_8244; omega, by omega, hm⟩
  obtain ⟨c, hc, hxc⟩ := hSA E' aux_sym_8244 L (ι → Fin d) m x
    (fun s => IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩) aux_sym_10797 (aux_sym_10705 (by omega) hxs) h_step_44965
  set aux_sym_10718 := G aux_sym_8244 with h_step_28395
  have aux_sym_4030 : aux_sym_8244 < aux_sym_10718 := aux_sym_3933 hG _
  have hq : ∀ β, AuxNs6360 (G aux_sym_10718) (fun s : S => w s) (c β) := fun β =>
    h_step_16276 E' aux_sym_10718 (c β) (by show Fintype.card S ≤ aux_sym_10718; omega) (hc β).1 (hc β).2
  choose a b hab using hq
  set aux_sym_1654 := G aux_sym_10718 with h_step_11169
  set N := Fintype.card (ι → Fin d) with h_step_50861
  have hA : aux_sym_388 (aux_sym_1654 + N * aux_sym_1654 + g * d + N) (∑ β, (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) := by
    have := sum_of_mvpoly_lem_2 (g := aux_sym_1654 + N * aux_sym_1654 + g * d) Finset.univ (fun β : ι → Fin d => (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) fun β _ => by
      refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_8754 (aux_sym_10023 _ (hab β).1)
        (prod_of_mvpoly_lem_2 _ _ fun β' _ => aux_sym_10023 _ (hab β').2.1)) (aux_lem_17869 β hw.2.1))
      have : (Finset.univ.erase β).card ≤ N := (Finset.card_erase_le).trans (by simp [h_step_50861])
      have := Nat.mul_le_mul_right aux_sym_1654 this
      omega
    simpa [h_step_50861] using this
  have hB : aux_sym_388 (N * aux_sym_1654) (∏ β, rename Subtype.val (b β)) := by
    simpa [h_step_50861] using prod_of_mvpoly_lem_2 Finset.univ _ fun β _ => aux_sym_10023 Subtype.val (hab β).2.1
  have h1 : g + 1 ≤ G g := aux_sym_3933 hG g
  have h_step_33835 : d ≤ G (G g) := hG.1 h1
  have hgB : g ≤ G (G g) := (Nat.le_succ g).trans (h1.trans (aux_sym_3933 hG _).le)
  have h2 : g2 ≤ G (G (G g)) := by
    have := aux_lem_13978 hG h_step_33835 hgB
    rw [hg2]
    omega
  have h3 : aux_sym_8244 ≤ G (G (G (G g))) := hG.1 h2
  have h4 : aux_sym_10718 ≤ G (G (G (G (G g)))) := hG.1 h3
  have h5 : aux_sym_1654 ≤ G (G (G (G (G (G g))))) := hG.1 h4
  set B := G (G (G (G (G (G g)))))
  have h2B : g2 ≤ B := by
    have := aux_sym_3933 hG (G (G (G (G (G g)))))
    have := aux_sym_3933 hG (G (G (G (G g))))
    have := aux_sym_3933 hG (G (G (G g)))
    omega
  have hT : aux_sym_1654 + N * aux_sym_1654 + g * d + N ≤ G' g := by
    have aux_sym_5024 := aux_lem_13978 hG (le_refl B) (le_refl B)
    have h_step_45557 : B ≤ B ^ B := Nat.le_self_pow (by have := aux_sym_3933 hG (G (G (G (G (G g))))); omega) B
    have h_step_43032 : N * aux_sym_1654 ≤ B * B := Nat.mul_le_mul (by omega) h5
    have h_step_16381 : g * d ≤ g2 := by rw [hg2, mul_comm g d]; omega
    have h7 : G B ≤ G^[99] g := by
      have := Function.monotone_iterate_of_id_le (f := G) (fun b => (aux_sym_3933 hG b).le)
        (show 7 ≤ 99 by norm_num) g
      exact this
    have := hL.2 g
    omega
  refine ⟨_, _, aux_sym_6714 hT hA, aux_sym_6714 ((by omega : N * aux_sym_1654 ≤ aux_sym_1654 + N * aux_sym_1654 + g * d + N).trans hT) hB,
    ?_, ?_⟩
  · simp only [map_prod, aeval_rename]
    exact Finset.prod_ne_zero_iff.mpr fun β _ => (hab β).2.2.1
  · simp only [map_sum, map_mul, map_prod, aeval_rename, map_pow, aeval_X]
    rw [hxc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hb : aeval (w ∘ Subtype.val) (b β) * c β = aeval (w ∘ Subtype.val) (a β) := (hab β).2.2.2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β), ← hb]
    simp only [m]
    ring

end aux_sym_5167.V.aux_sym_7037.AuxNs32
