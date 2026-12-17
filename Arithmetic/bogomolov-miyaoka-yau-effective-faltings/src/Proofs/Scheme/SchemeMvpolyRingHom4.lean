module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe15
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq21
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq22
public import Proofs.MvPolynomial.MvpolyFinsetCardNeZero2
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6848

theorem mvpoly_card_lem {ι : Type} [Fintype ι] {h : ℕ} (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    aux_sym_388 (h + 1 + Fintype.card ι) (∑ i, C (s i) * X i : MvPolynomial ι ℤ) := by
  classical
  have key : ∀ u : Finset ι, aux_sym_388 (h + 1 + u.card) (∑ i ∈ u, C (s i) * X i : MvPolynomial ι ℤ) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simpa using (aux_lem_31905 ι ι (h + 1) 0 0 0).2.1
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
      have hC := (aux_lem_31905 ι ι h 0 0 0).2.2.2.1 (s a) (hs a)
      have hX := (aux_lem_31905 ι ι 0 0 0 0).2.2.1 a
      have h_step_12338 := (aux_lem_31905 ι ι h 1 (C (s a)) (X a)).2.2.2.2.2.2.1 hC hX
      have h_step_5641 := (aux_lem_31905 ι ι (h + 1) (h + 1 + u.card) (C (s a) * X a) 0).1 (by omega) h_step_12338
      exact (aux_lem_31905 ι ι (h + 1 + u.card) 0 (C (s a) * X a) (∑ i ∈ u, C (s i) * X i)).2.2.2.2.2.1 h_step_5641 ih
  simpa using key Finset.univ

theorem card_sum_lem_16 {G : ℕ → ℕ} (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {ι : Type} [Fintype ι] {h : ℕ}
    (w : ι → E.K) (hw : ∀ i, aux_sym_9536 h E.y (w i)) (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    aux_sym_9536 (G (h + 1 + Fintype.card ι)) E.y (∑ i, (s i : E.K) * w i) := by
  have h1 : aux_sym_388 (h + 1 + Fintype.card ι) (1 : MvPolynomial ι ℤ) := by
    simpa using (aux_lem_31905 ι ι (h + 1 + Fintype.card ι) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  refine (hR E (h + 1 + Fintype.card ι) ι).1 w _ (fun i => aux_sym_10705 (by omega) (hw i))
    ⟨∑ i, C (s i) * X i, 1, mvpoly_card_lem s hs, h1, by simp, by simp⟩

end AuxNs6848

open AuxNs6848 in
theorem aux_lem_26447 : AuxNs6848 := by
  intro G G' aux_sym_5952 hT hN E g ι _ w hw L _ _ x hx
  classical
  have hG := aux_sym_5952.1
  have hL := hT.1
  have h_step_50180 := hL.2.1
  have h_step_29959 := hL.2.2.1
  let L' := AlgebraicClosure L
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  let x' : ι → L' := fun i => algebraMap L L' (x i)
  suffices hs : AuxNs3351 w x' by
    intro f hf
    apply (algebraMap L L').injective
    rw [map_zero, aeval_of_mvpoly_lem_11 (algebraMap L L')]
    exact hs f hf
  have hx' : ∀ h : MvPolynomial ι ℤ, aux_sym_388 (G' g) h → aeval w h = 0 → aeval x' h = 0 := fun h hb hw0 => by
    have := aeval_of_mvpoly_lem_11 (algebraMap L L') x h
    rw [hx h hb hw0, map_zero] at this
    exact this.symm
  obtain ⟨r, ℓ, hr, hℓ, hind, hint⟩ := card_sum_le_lem_38 hG hL hN E g w hw
  set n := Fintype.card ι with hn
  set y : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with hy
  set y' : Fin r → L' := fun k => ∑ i, (ℓ k i : L') * x' i with hy'
  have h_step_47354 : g ≤ G g := aux_le_lem_4312 hG g
  set h_step_18163 := G (n * G^[4] g + g + 1 + n) with h_step_43639
  have hY : ∀ k, aux_sym_9536 h_step_18163 E.y (y k) := fun k =>
    card_sum_lem_16 h_step_50180 E w (fun i => aux_sym_10705 (Nat.le_add_left _ _) (hw.2.2 i)) (ℓ k)
      (fun i => (hℓ k i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have h_step_13864 : ∀ (h : ℕ) (u : E.K), aux_sym_9536 h E.y u → IsIntegral (Algebra.adjoin ℚ (Set.range y)) u →
      ∃ P : MvPolynomial (Option (Fin r)) ℤ, aux_sym_388 ((G (h + h_step_18163 + G g + 1) + 2) ^ (r + 3)) P ∧
        aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
        (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
          P.map (Int.castRingHom ℚ) ∣ Q) ∧
        ∃ s : Finset L', s.card ≤ G (h + h_step_18163 + G g + 1) ∧
          ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
    intro h u hu hui
    have aux_sym_9871 : E.AuxStruct302 (h + h_step_18163 + G g + 1) (fun o : Option (Fin r) => o.elim u y) := by
      refine ⟨by have := hw.1; omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, ?_⟩
      rintro (_ | k)
      · exact aux_sym_10705 (by omega) hu
      · exact aux_sym_10705 (by omega) (hY k)
    have h_step_32633 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin r) => o.elim u y) := fun hi =>
      (AlgebraicIndependent.option_iff.mp hi).2 hui.isAlgebraic
    obtain ⟨R, h_step_12408, hRb, h_step_16104⟩ := h_step_29959 E _ _ _ aux_sym_9871 h_step_32633
    obtain ⟨P, hPb, h_step_32599, h_step_16866, h_step_47118⟩ := mvpoly_finset_eq_zero_lem_5 y hind u hui hRb h_step_12408 h_step_16104
    obtain ⟨s, hs, hsr⟩ := h_step_47118 L' y'
    exact ⟨P, hPb, h_step_32599, h_step_16866, s, hs, hsr⟩
  have h_step_40667 : ∀ i, ∃ P : MvPolynomial (Option (Fin r)) ℤ, aeval (fun o : Option (Fin r) => o.elim (w i) y) P = 0 ∧
      ∃ s : Finset L', s.card ≤ G (g + h_step_18163 + G g + 1) ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := fun i => by
    obtain ⟨P, -, h_step_32599, -, s, hs, hsr⟩ := h_step_13864 g (w i) (hw.2.2 i) (hint i)
    exact ⟨P, h_step_32599, s, hs, hsr⟩
  choose aux_sym_8100 hPc sc aux_sym_9897 h_step_23555 using h_step_40667
  set aux_sym_10678 := G (g + h_step_18163 + G g + 1) with hN1
  let Spec : (ι → L') → Prop := fun v => AuxNs3351 (Sum.elim y w) (Sum.elim y' v)
  let S : Finset (ι → L') := (Fintype.piFinset sc).filter Spec
  have h_step_34360 : ∀ v, Spec v → v ∈ S := fun v aux_sym_6589 => by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => h_step_23555 i (v i) ?_, aux_sym_6589⟩
    have h_step_55675 : (Sum.elim y w ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (w i) y := by
      funext o
      cases o <;> rfl
    have h_step_21865 : (Sum.elim y' v ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (v i) y' := by
      funext o
      cases o <;> rfl
    have h_step_55918 := aux_sym_6589 (rename (fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) (aux_sym_8100 i))
      (by rw [aeval_rename, h_step_55675]; exact hPc i)
    rw [aeval_rename, h_step_21865] at h_step_55918
    exact h_step_55918
  have h_step_15706 : S.card ≤ aux_sym_10678 ^ n :=
    (Finset.card_filter_le _ _).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => aux_sym_9897 i).trans_eq (by rw [Finset.card_univ]))
  by_cases hxS : Spec x'
  · intro f hf
    have := hxS (rename Sum.inr f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at this
  exfalso
  have aux_sym_8036 : ∀ d ∈ S.image (fun v => v - x'), d ≠ 0 := by
    intro d hd h0
    obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_image.mp hd
    apply hxS
    rw [← sub_eq_zero.mp h0]
    exact (Finset.mem_filter.mp aux_sym_6589).2
  obtain ⟨t, ht, htS⟩ := card_sum_ne_zero_of_finset_lem _ aux_sym_8036
  have aux_sym_8993 : ∀ i, ((t i : ℤ)).natAbs ≤ 2 ^ (n * aux_sym_10678) := fun i => by
    rw [Int.natAbs_natCast]
    calc t i ≤ (S.image fun v => v - x').card := ht i
      _ ≤ S.card := Finset.card_image_le
      _ ≤ aux_sym_10678 ^ n := h_step_15706
      _ ≤ (2 ^ aux_sym_10678) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * aux_sym_10678) := by rw [← pow_mul, mul_comm]
  set aux_sym_3795 : ι → ℤ := fun i => (t i : ℤ) with h_step_16013
  set u : E.K := ∑ i, (aux_sym_3795 i : E.K) * w i with h_step_24134
  have hu : aux_sym_9536 (G (n * aux_sym_10678 + g + 1 + n)) E.y u :=
    card_sum_lem_16 h_step_50180 E w (fun i => aux_sym_10705 (Nat.le_add_left _ _) (hw.2.2 i)) aux_sym_3795
      (fun i => (aux_sym_8993 i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hcast : ∀ z : ℤ, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (z : E.K) := fun z => by
    simpa using (isIntegral_algebraMap (R := Algebra.adjoin ℚ (Set.range y)) (A := E.K) (x := (z : _)))
  have hui : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u :=
    IsIntegral.sum _ fun i _ => (hcast (aux_sym_3795 i)).mul (hint i)
  obtain ⟨P, hPb, h_step_32599, h_step_16866, -⟩ := h_step_13864 _ u hu hui
  let F : Option (Fin r) → MvPolynomial ι ℤ := fun o => o.elim (∑ i, C (aux_sym_3795 i) * X i) fun k => ∑ i, C (ℓ k i) * X i
  have hcomp : ∀ {A : Type} [CommRing A] (z : ι → A), aeval z (aeval F P) = aeval (fun o => aeval z (F o)) P :=
    fun z => by rw [← AlgHom.comp_apply, comp_aeval]
  have h_step_9403 : (fun o => aeval w (F o)) = fun o : Option (Fin r) => o.elim u y := by
    funext o
    cases o <;> simp [F, u, y]
  have h_step_36299 : (fun o => aeval x' (F o)) = fun o : Option (Fin r) => o.elim (∑ i, (aux_sym_3795 i : L') * x' i) y' := by
    funext o
    cases o <;> simp [F, y']
  have h_step_21191 : aeval w (aeval F P) = 0 := by rw [hcomp, h_step_9403]; exact h_step_32599
  have h_step_28942 : aux_sym_388 (G' g) (aeval F P) := by
    have hF : ∀ o, aux_sym_388 (n * aux_sym_10678 + n * G^[4] g + g + 1 + n) (F o) := by
      rintro (_ | k)
      · refine (aux_lem_31905 ι ι _ _ (F none) 0).1 ?_ (mvpoly_card_lem aux_sym_3795 aux_sym_8993)
        rw [← hn]
        have := Nat.le_add_right (n * aux_sym_10678) (n * G^[4] g)
        omega
      · refine (aux_lem_31905 ι ι _ _ (F (some k)) 0).1 ?_ (mvpoly_card_lem (ℓ k) (hℓ k))
        rw [← hn]
        have := Nat.le_add_left (n * G^[4] g) (n * aux_sym_10678)
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_20985, -⟩ :=
      aux_lem_31905 (Option (Fin r)) ι ((G (G (n * aux_sym_10678 + g + 1 + n) + h_step_18163 + G g + 1) + 2) ^ (r + 3))
        (n * aux_sym_10678 + n * G^[4] g + g + 1 + n) P P
    refine (aux_lem_31905 ι ι _ _ (aeval F P) 0).1 ?_ (h_step_20985 hPb F hF)
    obtain ⟨hlt, -, -, hmono, aux_sym_446, -, -, -, h_step_46925, -, -⟩ := aux_lem_6251 G hG
    have up : ∀ {a i j : ℕ}, a ≤ G^[i] g → i ≤ j → a ≤ G^[j] g := fun ha hij => ha.trans (hmono _ _ g g hij le_rfl)
    have A : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a + b ≤ G^[i + 1] g :=
      fun i a b ha hb => (aux_sym_446 i g a b ha hb).1
    have M : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a * b ≤ G^[i + 1] g :=
      fun i a b ha hb => (aux_sym_446 i g a b ha hb).2.1
    have aux_sym_4191 : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a ^ b ≤ G^[i + 1] g :=
      fun i a b ha hb => (aux_sym_446 i g a b ha hb).2.2.1
    have aux_sym_7260 : ∀ i {a : ℕ}, a ≤ G^[i] g → G a ≤ G^[i + 1] g := fun i a ha => (aux_sym_446 i g a a ha ha).2.2.2.2.2
    have aux_sym_10046 : 4 ≤ G^[1] g := by
      refine le_trans ?_ (hG.2 g)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have aux_sym_2745 : ∀ c ≤ 4, ∀ i, 1 ≤ i → c ≤ G^[i] g := fun c hc i hi => up (hc.trans aux_sym_10046) hi
    have h_step_23647 : g ≤ G^[0] g := le_rfl
    have h_step_1236 : n ≤ G^[0] g := hw.2.1
    have h_step_33408 : G g ≤ G^[1] g := le_rfl
    have h_step_49287 : r ≤ G^[1] g := hr
    have aux_sym_10256 : n * G^[4] g ≤ G^[5] g := M 4 (up h_step_1236 (by norm_num)) le_rfl
    have aux_sym_6523 : n * G^[4] g + g ≤ G^[6] g := A 5 aux_sym_10256 (up h_step_23647 (by norm_num))
    have aux_sym_2344 : n * G^[4] g + g + 1 ≤ G^[7] g := A 6 aux_sym_6523 (aux_sym_2745 1 (by norm_num) 6 (by norm_num))
    have h_step_23250 : n * G^[4] g + g + 1 + n ≤ G^[8] g := A 7 aux_sym_2344 (up h_step_1236 (by norm_num))
    have aux_sym_4378 : h_step_18163 ≤ G^[9] g := aux_sym_7260 8 h_step_23250
    have aux_sym_5655 : g + h_step_18163 ≤ G^[10] g := A 9 (up h_step_23647 (by norm_num)) aux_sym_4378
    have aux_sym_9088 : g + h_step_18163 + G g ≤ G^[11] g := A 10 aux_sym_5655 (up h_step_33408 (by norm_num))
    have aux_sym_6849 : g + h_step_18163 + G g + 1 ≤ G^[12] g := A 11 aux_sym_9088 (aux_sym_2745 1 (by norm_num) 11 (by norm_num))
    have h_step_44032 : aux_sym_10678 ≤ G^[13] g := aux_sym_7260 12 aux_sym_6849
    have h_step_20968 : n * aux_sym_10678 ≤ G^[14] g := M 13 (up h_step_1236 (by norm_num)) h_step_44032
    have aux_sym_1033 : n * aux_sym_10678 + g ≤ G^[15] g := A 14 h_step_20968 (up h_step_23647 (by norm_num))
    have h_step_13204 : n * aux_sym_10678 + g + 1 ≤ G^[16] g := A 15 aux_sym_1033 (aux_sym_2745 1 (by norm_num) 15 (by norm_num))
    have h_step_42818 : n * aux_sym_10678 + g + 1 + n ≤ G^[17] g := A 16 h_step_13204 (up h_step_1236 (by norm_num))
    have h_step_731 : G (n * aux_sym_10678 + g + 1 + n) ≤ G^[18] g := aux_sym_7260 17 h_step_42818
    have h_step_22656 : G (n * aux_sym_10678 + g + 1 + n) + h_step_18163 ≤ G^[19] g := A 18 h_step_731 (up aux_sym_4378 (by norm_num))
    have h_step_24330 : G (n * aux_sym_10678 + g + 1 + n) + h_step_18163 + G g ≤ G^[20] g := A 19 h_step_22656 (up h_step_33408 (by norm_num))
    have h_step_16389 : G (n * aux_sym_10678 + g + 1 + n) + h_step_18163 + G g + 1 ≤ G^[21] g := A 20 h_step_24330 (aux_sym_2745 1 (by norm_num) 20 (by norm_num))
    have h_step_15838 : G (G (n * aux_sym_10678 + g + 1 + n) + h_step_18163 + G g + 1) ≤ G^[22] g := aux_sym_7260 21 h_step_16389
    have l23 : G (G (n * aux_sym_10678 + g + 1 + n) + h_step_18163 + G g + 1) + 2 ≤ G^[23] g :=
      A 22 h_step_15838 (aux_sym_2745 2 (by norm_num) 22 (by norm_num))
    have h_step_47466 : r + 3 ≤ G^[23] g := up (A 1 h_step_49287 (aux_sym_2745 3 (by norm_num) 1 le_rfl)) (by norm_num)
    have h_step_12381 : (G (G (n * aux_sym_10678 + g + 1 + n) + h_step_18163 + G g + 1) + 2) ^ (r + 3) ≤ G^[24] g := aux_sym_4191 23 l23 h_step_47466
    have h_step_19274 : n * aux_sym_10678 + n * G^[4] g ≤ G^[15] g := A 14 h_step_20968 (up aux_sym_10256 (by norm_num))
    have h_step_6684 : n * aux_sym_10678 + n * G^[4] g + g ≤ G^[16] g := A 15 h_step_19274 (up h_step_23647 (by norm_num))
    have h_step_19879 : n * aux_sym_10678 + n * G^[4] g + g + 1 ≤ G^[17] g := A 16 h_step_6684 (aux_sym_2745 1 (by norm_num) 16 (by norm_num))
    have h_step_51661 : n * aux_sym_10678 + n * G^[4] g + g + 1 + n ≤ G^[18] g := A 17 h_step_19879 (up h_step_1236 (by norm_num))
    have h_step_27578 := M 24 h_step_12381 (up h_step_51661 (by norm_num))
    have h_step_41623 := A 25 (up h_step_12381 (by norm_num)) h_step_27578
    calc _ ≤ G^[26] g := h_step_41623
      _ ≤ G^[99] g := hmono 26 99 g g (by norm_num) le_rfl
      _ ≤ aux_sym_1727 G g := by simpa using h_step_46925 1 (by norm_num) g
      _ ≤ G' g := by simpa using aux_sym_5952.2 g
  have hhx := hx' _ h_step_28942 h_step_21191
  rw [← AlgHom.comp_apply, comp_aeval, h_step_36299] at hhx
  obtain ⟨v, aux_sym_6589, hvt⟩ := sum_eq_of_mvpoly_option_lem y hind w hint aux_sym_3795 (P.map (Int.castRingHom ℚ))
    (by rw [aeval_eq_of_mvpoly_lem_9]; exact h_step_32599) h_step_16866 y' _ (by
      rw [aeval_eq_of_mvpoly_lem_9]
      have e : algebraMap ℤ L' = Int.castRingHom L' := RingHom.ext_int _ _
      rw [aeval_def, e] at hhx
      simpa only [aeval_def, algebraMap_int_eq] using hhx)
  refine htS (v - x') (Finset.mem_image_of_mem _ (h_step_34360 v aux_sym_6589)) ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simpa [aux_sym_3795] using hvt

end AuxNs3019.AuxNs3294
