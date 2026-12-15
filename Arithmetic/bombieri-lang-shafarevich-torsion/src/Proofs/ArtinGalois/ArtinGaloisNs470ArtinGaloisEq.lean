import Mathlib
import Proofs.ArtinGalois.SMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.S.ArtinGaloisNs470

open TensorLiouvilleNs66.S

noncomputable section

theorem artin_galois_eq_zero_lem_870 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem artin_galois_eq_lem_276 {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (AbelianHeightsNs446.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have h_eq_hyp_8490 : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [AbelianHeightsNs446.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, artin_galois_eq_zero_lem_870, smul_eq_mul]
  field_simp
  ring

theorem artin_galois_eq_zero_lem_696 {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, artin_galois_eq_zero_lem_870]
  simp

theorem artin_galois_eq_lem_2264 : TensorLiouvilleNs66.S.ArtinGaloisStruct534 := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, artin_galois_eq_zero_lem_870, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have coeff_ne_zero_of_val_lem : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h coeff_ne_zero_of_val_lem
  · exact sub_eq_zero.1 h

theorem matrix_lt_lem_88 : TensorLiouvilleNs66.S.ArtinGaloisStruct122 := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem matrix_det_eq_lem_166 : TensorLiouvilleNs66.S.DetStruct2 := by
  intro K _ _ t s r hs
  simp [matrixDef_380, Matrix.det_fin_three]
  field_simp
  ring

theorem matrix_lt_lem_140 : TensorLiouvilleNs66.S.ArtinGaloisStruct522 := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [artinGaloisDef_580, matrixDef_380, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem artin_galois_lt_lem_322 : TensorLiouvilleNs66.S.ArtinGaloisStruct474 := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem artin_galois_eq_lem_6816 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : artinGaloisDef_466 D L lam f = lam (D (f : F)) :=
  rfl

theorem artin_galois_exists_lem_960 : TensorLiouvilleNs66.S.ArtinGaloisStruct156 := by
  intro C F _ _ _ D det_exists_lem_30 L ⟨f, h_le_hyp_8228, hf⟩
  constructor
  · obtain ⟨lam, val_fld_4140⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => val_fld_4140 ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, h_le_hyp_8228⟩) h0
    simpa [artin_galois_eq_lem_6816] using h1
  · intro g hg
    have h_eq_hyp_986 : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [artin_galois_eq_lem_6816] at h1
    obtain ⟨c, hc⟩ := det_exists_lem_30 g h_eq_hyp_986
    exact ⟨c, Subtype.ext hc⟩

theorem artin_galois_eq_lem_5256 {R : Type} [CommRing R] (p : Fin 3 → R) :
    matrixDef_764 p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [matrixDef_764, matrix_linear_le_of_matrix_lem_2, Pi.single_apply]

theorem artin_galois_ne_zero_lem_760 : TensorLiouvilleNs66.S.ArtinGaloisStruct90 := by
  intro C K _ _ _ _ t l s r δ δ' hs h_ne_zero_hyp_608 val_fld_1682
  have h_le_hyp_9356 : l - 1 ≠ 0 := sub_ne_zero.2 val_fld_1682
  have ha := artin_galois_eq_lem_276 δ l h_ne_zero_hyp_608 val_fld_1682
  have ha' := artin_galois_eq_lem_276 δ' l h_ne_zero_hyp_608 val_fld_1682
  ext j
  fin_cases j <;> simp [omega, matrix_linear_le_of_matrix_lem_2, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, artin_galois_eq_zero_lem_870, artin_galois_eq_zero_lem_696,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [AbelianHeightsNs446.a] <;> field_simp <;> ring

theorem artin_galois_ne_zero_lem_710 : TensorLiouvilleNs66.S.ArtinGaloisStruct220 := by
  intro C K _ _ _ _ t l s r δ hs h_ne_zero_hyp_608 val_fld_1682
  have h_le_hyp_9356 : l - 1 ≠ 0 := sub_ne_zero.2 val_fld_1682
  rw [artin_galois_eq_lem_5256]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixDef_380, AbelianHeightsNs446.M.matrixDef_876, AbelianHeightsNs446.M.matrixDef_336, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, artin_galois_eq_zero_lem_870, artin_galois_eq_zero_lem_696,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [AbelianHeightsNs446.a]) <;> (try field_simp) <;> ring

theorem artin_galois_eq_lem_2724 : TensorLiouvilleNs66.S.ArtinGaloisStruct238 := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 matrix_linear_le_lem_662 h_ne_hyp_266 h12
  have h_eq_hyp_3258 := artin_galois_eq_lem_2264 C F D t P Q R e0 hQR hP hQ hR h0
  have h_eq_hyp_3860 := artin_galois_eq_lem_2264 C F D t P Q R e1 hQR hP hQ hR h1
  have h_eq_hyp_7164 := artin_galois_eq_lem_2264 C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm matrix_linear_le_lem_662)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm h_ne_hyp_266)
  have polynomial_rings_lt_lem_158 : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have h_step_hyp_26216 : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 matrix_linear_le_lem_662)
    linear_combination h4
  have h_step_hyp_19650 : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h_ne_hyp_266)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination h_step_hyp_26216 - h_step_hyp_19650
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -h_step_hyp_26216 / 3
  have h_step_hyp_58844 : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : artinGaloisDef_1544 e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold artinGaloisDef_1544 artinGaloisDef_220; ring
  have val_fld_1682 : artinGaloisDef_1544 e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : AbelianHeightsNs446.a (artinGaloisDef_1544 e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold AbelianHeightsNs446.a; rw [val_fld_1682, hl]; field_simp
  have hr : artinGaloisDef_826 P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold artinGaloisDef_826 artinGaloisDef_220; rw [hl]; ring
  have hs : artinGaloisDef_220 e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := val_fld_1682
    rw [h, sub_self] at h3
    exact div_ne_zero polynomial_rings_lt_lem_158 u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, artin_galois_eq_zero_lem_870, artin_galois_eq_zero_lem_696,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_eq_hyp_3258, h_eq_hyp_3860, h_eq_hyp_7164, hP]
    field_simp
    subst hsum
    subst h_step_hyp_58844
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, artin_galois_eq_zero_lem_870, artin_galois_eq_zero_lem_696,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_eq_hyp_3258, h_eq_hyp_3860, h_eq_hyp_7164, hP]
    field_simp
    subst hsum
    subst h_step_hyp_58844
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, artin_galois_eq_zero_lem_870, artin_galois_eq_zero_lem_696,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_eq_hyp_3258, h_eq_hyp_3860, h_eq_hyp_7164, hP]
    field_simp
    subst hsum
    subst h_step_hyp_58844
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold matrix_det_prod_ne_zero_lem
    rw [val_fld_1682, hl]
    field_simp
    subst hsum
    subst h_step_hyp_58844
    subst hQe
    ring

theorem artin_galois_le_lem_2340 {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : artinGaloisDef_56 C A ≤ artinGaloisDef_56 C B := by
  unfold artinGaloisDef_56
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem artin_galois_prop_lem_212 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) (S : Subalgebra C E) (hx : matrix_det_prod_ne_zero_lem l ∈ S) : IsAlgebraic S l := by
  have h_le_hyp_9356 : l - 1 ≠ 0 := sub_ne_zero.2 val_fld_1682
  let IsCoreArithmeticLtPred36 : S := ⟨matrix_det_prod_ne_zero_lem l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C IsCoreArithmeticLtPred36 * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - matrix_det_prod_ne_zero_lem l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold matrix_det_prod_ne_zero_lem
    field_simp
    ring

theorem card_ncard_le_lem {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem artin_galois_le_lem_2598 : TensorLiouvilleNs66.S.CardStruct52 := by
  intro C F _ _ _ _ ι _ t l s r x h_ne_zero_hyp_608 val_fld_1682 hx
  have h_step_hyp_15620 : artinGaloisDef_56 C (Set.range l) ≤ artinGaloisDef_56 C (Set.range x) := by
    apply artin_galois_le_lem_2340
    rintro _ ⟨i, rfl⟩
    exact artin_galois_prop_lem_212 (h_ne_zero_hyp_608 i) (val_fld_1682 i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : artinGaloisDef_56 C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (card_ncard_le_lem s)
  have hr : artinGaloisDef_56 C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (card_ncard_le_lem r)
  unfold artinGaloisDef_56 at *
  set M := AlgebraicIndependent.matroid C F
  calc M.eRk (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r)
      ≤ M.eRk (Set.range t ∪ Set.range l ∪ Set.range s) + M.eRk (Set.range r) :=
        Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t ∪ Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range x) + Fintype.card ι + Fintype.card ι := by
        gcongr
    _ = M.eRk (Set.range t) + M.eRk (Set.range x) + 2 * (Fintype.card ι : ℕ∞) := by ring

theorem artin_galois_eq_zero_lem_484 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have h_poly_hyp_102 : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [h_poly_hyp_102]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have has_deriv_eq_lem_62 : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [has_deriv_eq_lem_62]; exact ne_of_beq_false rfl)
  have hq : e1 ^ 2 + e0 * e1 + (e0 ^ 2 - 3 * Q) = 0 := by
    have h := he1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have key : Q ^ 3 - R ^ 2 = (e0 - e1) ^ 2 * (e0 + 2 * e1) ^ 2 * (2 * e0 + e1) ^ 2 / 108 := by
    have hQ : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hq / 3
    have hR : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
    rw [hR, hQ]
    ring
  refine ⟨e0, e1, h0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e1 - e0) * hq + h0
  · linear_combination (-e0 - e1 - e0) * hq + h0
  · intro h
    apply hQR
    rw [h] at key
    linear_combination key
  · intro h
    have h' : e1 = -2 * e0 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key
  · intro h
    have h' : e0 = -2 * e1 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key

theorem artin_galois_eq_lem_7112 {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem artin_galois_eq_lem_5810 (h_step_hyp_19634 : TensorLiouvilleNs66.S.IsMvpolyPolyIffPred16) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : artinGaloisDef_56 C (φ '' S) = artinGaloisDef_56 C S := by
  have h := h_step_hyp_19634 C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem artin_galois_prop_lem_2374 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let coreArithmeticDef_2286 : Algebra.adjoin C G := ⟨s, hs⟩
    let IsCoreArithmeticEqPred2478 : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C coreArithmeticDef_2286 * Polynomial.X - Polynomial.C IsCoreArithmeticEqPred2478, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C coreArithmeticDef_2286 * Polynomial.X - Polynomial.C IsCoreArithmeticEqPred2478).coeff 1 = coreArithmeticDef_2286 := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [coreArithmeticDef_2286] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem artin_galois_eq_lem_3674 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem artin_galois_eq_lem_9238 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((AbelianHeightsNs446.a x : K) : E) = AbelianHeightsNs446.a (x : E) := by
  show K.val (AbelianHeightsNs446.a x) = AbelianHeightsNs446.a (K.val x)
  simp only [AbelianHeightsNs446.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem artin_galois_mem_lem_670 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : matrix_det_prod_ne_zero_lem y ∈ K := by
  have h_mem_hyp_3970 : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold matrix_det_prod_ne_zero_lem
  exact div_mem (mul_mem h_mem_hyp_3970 (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem artin_galois_prop_lem_1520 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
    (hG : G.Finite) : (⊤ : IntermediateField C (IntermediateField.adjoin C G)).FG := by
  have hT : IntermediateField.adjoin C
      ((IntermediateField.adjoin C G).val ⁻¹' G) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have h1 : (y : E) ∈ (IntermediateField.adjoin C
        ((IntermediateField.adjoin C G).val ⁻¹' G)).map (IntermediateField.adjoin C G).val := by
      rw [IntermediateField.adjoin_map]
      have h2 : (IntermediateField.adjoin C G).val '' ((IntermediateField.adjoin C G).val ⁻¹' G)
          = G := Set.image_preimage_eq_of_subset (by
            intro g hg; exact ⟨⟨g, IntermediateField.subset_adjoin C G hg⟩, rfl⟩)
      rw [h2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := h1
    have h3 : z = y := Subtype.ext hzy
    rw [← h3]
    exact hz
  rw [← hT]
  exact IntermediateField.fg_adjoin_of_finite (hG.preimage (fun a _ b _ h => Subtype.ext h))

theorem artin_galois_eq_lem_8656 (h_step_hyp_30480 : TensorLiouvilleNs66.S.IsArtinGaloisExistsPred298) (h_step_hyp_19634 : TensorLiouvilleNs66.S.IsMvpolyPolyIffPred16) : TensorLiouvilleNs66.S.ArtinGaloisStruct76 := by
  intro C F _ _ _ _ _ D det_exists_lem_30 ι _ _ t P Q R h_step_hyp_24056 hQR h_sum_eq_zero_hyp
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    artin_galois_eq_zero_lem_484 _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', h_step_hyp_32048, h_scheme_le_hyp_2⟩ := h_step_hyp_30480 C F E D det_exists_lem_30
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let finrank_submodule_exists_of_card_zmod_lem : ι → E := fun i => algebraMap F E (t i)
  let MatrixLinearNs776 : ι → E := fun i => algebraMap F E (P i)
  let IsMvpolyPolyIffPred26 : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let linear_recurrence_eq_lem_96 : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -linear_recurrence_eq_lem_96 i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have core_arithmetic_eq_zero_lem_46 : ∀ i, algebraMap E (AlgebraicClosure F) (linear_recurrence_eq_lem_96 i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, linear_recurrence_eq_lem_96 i ^ 3 - 3 * IsMvpolyPolyIffPred26 i * linear_recurrence_eq_lem_96 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, IsMvpolyPolyIffPred26, RE, hA, core_arithmetic_eq_zero_lem_46]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * IsMvpolyPolyIffPred26 i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, IsMvpolyPolyIffPred26, RE, hA, hf1]
    exact (he i).2.1
  have norm_le_lem_26 : ∀ i, f2 i ^ 3 - 3 * IsMvpolyPolyIffPred26 i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, IsMvpolyPolyIffPred26, RE, hA,
      core_arithmetic_eq_zero_lem_46, hf1, f2]
    exact (he i).2.2.1
  have h_ne_hyp_312 : ∀ i, linear_recurrence_eq_lem_96 i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [core_arithmetic_eq_zero_lem_46, hf1] at h2)
  have h_ne_hyp_260 : ∀ i, linear_recurrence_eq_lem_96 i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, core_arithmetic_eq_zero_lem_46, hf1] at h2
    exact h2)
  have h_ne_hyp_158 : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, core_arithmetic_eq_zero_lem_46, hf1] at h2
    exact h2)
  have h_ne_hyp_142 : ∀ i, IsMvpolyPolyIffPred26 i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have h_step_hyp_40878 : ∀ i, D' (MatrixLinearNs776 i) = D' (finrank_submodule_exists_of_card_zmod_lem i) * (MatrixLinearNs776 i ^ 2 - IsMvpolyPolyIffPred26 i) ∧
      D' (IsMvpolyPolyIffPred26 i) = D' (finrank_submodule_exists_of_card_zmod_lem i) * (4 * (MatrixLinearNs776 i * IsMvpolyPolyIffPred26 i - RE i)) ∧
      D' (RE i) = D' (finrank_submodule_exists_of_card_zmod_lem i) * (6 * (MatrixLinearNs776 i * RE i - IsMvpolyPolyIffPred26 i ^ 2)) := by
    intro i
    simp only [MatrixLinearNs776, IsMvpolyPolyIffPred26, RE, finrank_submodule_exists_of_card_zmod_lem, h_step_hyp_32048, (h_sum_eq_zero_hyp i).1, (h_sum_eq_zero_hyp i).2.1, (h_sum_eq_zero_hyp i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have h_step_hyp_8802 : ∀ i, D' (finrank_submodule_exists_of_card_zmod_lem i) ≠ 0 := fun i h => h_step_hyp_24056 i ((algebraMap F E).injective (by
    rw [map_zero, ← h_step_hyp_32048]; exact h))
  let s : ι → E := fun i => artinGaloisDef_220 (linear_recurrence_eq_lem_96 i) (f1 i)
  let l : ι → E := fun i => artinGaloisDef_1544 (linear_recurrence_eq_lem_96 i) (f1 i) (f2 i)
  let r : ι → E := fun i => artinGaloisDef_826 (MatrixLinearNs776 i) (linear_recurrence_eq_lem_96 i) (f1 i) (f2 i)
  have hb := fun i => artin_galois_eq_lem_2724 C E D' (finrank_submodule_exists_of_card_zmod_lem i) (MatrixLinearNs776 i) (IsMvpolyPolyIffPred26 i) (RE i) (linear_recurrence_eq_lem_96 i) (f1 i) (f2 i) (h_ne_hyp_142 i)
    (h_step_hyp_40878 i).1 (h_step_hyp_40878 i).2.1 (h_step_hyp_40878 i).2.2 (hc0 i) (hc1 i) (norm_le_lem_26 i) (h_ne_hyp_312 i) (h_ne_hyp_260 i) (h_ne_hyp_158 i)

  let G : Set E := Set.range finrank_submodule_exists_of_card_zmod_lem ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have h_mem_hyp_1972 : ∀ i, finrank_submodule_exists_of_card_zmod_lem i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have h_mem_hyp_864 : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have matrix_linear_eventually_lem_18 : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have h_mem_hyp_1280 : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let schemesCurvesDef_850 : ι → K := fun i => ⟨finrank_submodule_exists_of_card_zmod_lem i, h_mem_hyp_1972 i⟩
  let h_step_hyp_62784 : ι → K := fun i => ⟨l i, h_mem_hyp_864 i⟩
  let submoduleMatrixSubmoduleDef : ι → K := fun i => ⟨s i, matrix_linear_eventually_lem_18 i⟩
  let h_step_hyp_38882 : ι → K := fun i => ⟨r i, h_mem_hyp_1280 i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h_step_hyp_43548 := artin_galois_exists_lem_960 C E D' h_scheme_le_hyp_2 K ⟨finrank_submodule_exists_of_card_zmod_lem i0, h_mem_hyp_1972 i0, h_step_hyp_8802 i0⟩
  have h_step_hyp_12862 : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := artin_galois_eq_lem_7112 y halg
    exact hy (D'.map_algebraMap c)
  have h_discr_eq_hyp_4 : ∀ i, D' (l i) ≠ 0 := fun i h => h_step_hyp_8802 i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have h_step_hyp_25682 : ∀ i, ((AbelianHeightsNs446.a (h_step_hyp_62784 i) : K) : E) = AbelianHeightsNs446.a (l i) := fun i => artin_galois_eq_lem_9238 K (h_step_hyp_62784 i)
  have hxE : ∀ i, φ (mvpolyPolyDef_302 Q R i) = matrix_det_prod_ne_zero_lem (l i) := fun i => by
    rw [hφ]
    simp only [mvpolyPolyDef_302, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, schemesCurvesDef_850, h_step_hyp_62784, submoduleMatrixSubmoduleDef, h_step_hyp_38882,
    Set.range (fun lam : E →ₗ[K] K => artinGaloisDef_466 D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact h_step_hyp_12862 (finrank_submodule_exists_of_card_zmod_lem i) (h_step_hyp_8802 i) (halg.algHom K.val)
    · intro i halg
      exact h_step_hyp_12862 (l i) (h_discr_eq_hyp_4 i) (halg.algHom K.val)
    · exact artin_galois_prop_lem_1520 G ((((Set.finite_range finrank_submodule_exists_of_card_zmod_lem).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (finrank_submodule_exists_of_card_zmod_lem i) = ((AbelianHeightsNs446.a (h_step_hyp_62784 i) * submoduleMatrixSubmoduleDef i : K) : E) * D' (l i) := by
          push_cast [h_step_hyp_25682]
          exact (hb i).2.2.2.1
        calc artinGaloisDef_466 D' K lam (schemesCurvesDef_850 i) = lam (D' (finrank_submodule_exists_of_card_zmod_lem i)) := rfl
          _ = lam (((AbelianHeightsNs446.a (h_step_hyp_62784 i) * submoduleMatrixSubmoduleDef i : K) : E) * D' (l i)) := by rw [e1]
          _ = AbelianHeightsNs446.a (h_step_hyp_62784 i) * submoduleMatrixSubmoduleDef i * artinGaloisDef_466 D' K lam (h_step_hyp_62784 i) := artin_galois_eq_lem_3674 K lam _ _
      · have e1 : D' (s i) = ((-2 * AbelianHeightsNs446.a (h_step_hyp_62784 i) * h_step_hyp_38882 i * submoduleMatrixSubmoduleDef i : K) : E) * D' (l i) := by
          push_cast [h_step_hyp_25682]
          exact (hb i).2.2.2.2.1
        calc artinGaloisDef_466 D' K lam (submoduleMatrixSubmoduleDef i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * AbelianHeightsNs446.a (h_step_hyp_62784 i) * h_step_hyp_38882 i * submoduleMatrixSubmoduleDef i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * AbelianHeightsNs446.a (h_step_hyp_62784 i) * h_step_hyp_38882 i * submoduleMatrixSubmoduleDef i * artinGaloisDef_466 D' K lam (h_step_hyp_62784 i) := artin_galois_eq_lem_3674 K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + AbelianHeightsNs446.a (h_step_hyp_62784 i) * h_step_hyp_38882 i ^ 2) : K) : E) * D' (l i) := by
          push_cast [h_step_hyp_25682]
          exact (hb i).2.2.2.2.2.1
        calc artinGaloisDef_466 D' K lam (h_step_hyp_38882 i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + AbelianHeightsNs446.a (h_step_hyp_62784 i) * h_step_hyp_38882 i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + AbelianHeightsNs446.a (h_step_hyp_62784 i) * h_step_hyp_38882 i ^ 2) * artinGaloisDef_466 D' K lam (h_step_hyp_62784 i) := artin_galois_eq_lem_3674 K lam _ _
    · obtain ⟨lam, val_fld_4140⟩ := h_step_hyp_43548.1
      exact ⟨_, ⟨lam, rfl⟩, val_fld_4140⟩
    · intro f hf
      exact h_step_hyp_43548.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have h_eq_hyp_9578 := artin_galois_le_lem_2598 C E ι finrank_submodule_exists_of_card_zmod_lem l s r (fun i => φ (mvpolyPolyDef_302 Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : artinGaloisDef_56 C (Set.univ : Set K) = artinGaloisDef_56 C (K : Set E) := by
      rw [← artin_galois_eq_lem_5810 h_step_hyp_19634 K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : artinGaloisDef_56 C (K : Set E) ≤ artinGaloisDef_56 C G :=
      artin_galois_le_lem_2340 _ _ (fun y hy => artin_galois_prop_lem_2374 G y hy)
    have h3 : Set.range finrank_submodule_exists_of_card_zmod_lem = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (mvpolyPolyDef_302 Q R i)) = φ '' Set.range (mvpolyPolyDef_302 Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc artinGaloisDef_56 C (K : Set E) ≤ artinGaloisDef_56 C G := h2
      _ ≤ artinGaloisDef_56 C (Set.range finrank_submodule_exists_of_card_zmod_lem) + artinGaloisDef_56 C (Set.range (fun i => φ (mvpolyPolyDef_302 Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := h_eq_hyp_9578
      _ = _ := by rw [h3, h4, artin_galois_eq_lem_5810 h_step_hyp_19634, artin_galois_eq_lem_5810 h_step_hyp_19634]
  · intro i k
    calc artinGaloisDef_56 C ({schemesCurvesDef_850 i, schemesCurvesDef_850 k} : Set K) = artinGaloisDef_56 C (K.val '' {schemesCurvesDef_850 i, schemesCurvesDef_850 k}) := (artin_galois_eq_lem_5810 h_step_hyp_19634 K.val _).symm
      _ = artinGaloisDef_56 C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = artinGaloisDef_56 C ({t i, t k} : Set F) := artin_galois_eq_lem_5810 h_step_hyp_19634 φ _
  · intro i k
    calc artinGaloisDef_56 C ({mvpolyPolyDef_302 Q R i, mvpolyPolyDef_302 Q R k} : Set F)
        = artinGaloisDef_56 C (φ '' {mvpolyPolyDef_302 Q R i, mvpolyPolyDef_302 Q R k}) := (artin_galois_eq_lem_5810 h_step_hyp_19634 φ _).symm
      _ = artinGaloisDef_56 C ({matrix_det_prod_ne_zero_lem (l i), matrix_det_prod_ne_zero_lem (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ artinGaloisDef_56 C ({l i, l k} : Set E) := by
          apply artin_galois_le_lem_2340
          intro a ha
          apply artin_galois_prop_lem_2374
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact artin_galois_mem_lem_670 _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact artin_galois_mem_lem_670 _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = artinGaloisDef_56 C (K.val '' {h_step_hyp_62784 i, h_step_hyp_62784 k}) := by rw [Set.image_pair]; rfl
      _ = artinGaloisDef_56 C ({h_step_hyp_62784 i, h_step_hyp_62784 k} : Set K) := artin_galois_eq_lem_5810 h_step_hyp_19634 K.val _

end

end TensorLiouvilleNs66.S.ArtinGaloisNs470
