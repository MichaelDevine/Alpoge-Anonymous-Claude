import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.S.IntermediateFieldDerivationNs9

open aux_sym_2662.S

noncomputable section

theorem eq_zero_of_derivation_lem_105 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem aux_sym_572 {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (aux_sym_8266.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have h_step_48525 : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [aux_sym_8266.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, eq_zero_of_derivation_lem_105, smul_eq_mul]
  field_simp
  ring

theorem eq_zero_of_derivation_lem_84 {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, eq_zero_of_derivation_lem_105]
  simp

theorem aux_lem_7346 : aux_sym_2662.S.derivationDef_114 := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, eq_zero_of_derivation_lem_105, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have aux_sym_8036 : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h aux_sym_8036
  · exact sub_eq_zero.1 h

theorem aux_lem_16861 : aux_sym_2662.S.derivationDef_25 := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem aux_lem_17115 : aux_sym_2662.S.detDef_23 := by
  intro K _ _ t s r hs
  simp [matrixDef_136, Matrix.det_fin_three]
  field_simp
  ring

theorem aux_lem_28920 : aux_sym_2662.S.auxDef_11308 := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [matrixDef_140, matrixDef_136, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem aux_lem_12203 : aux_sym_2662.S.derivationDef_102 := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem eq_of_intermediate_field_derivation_lem_8 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : intermediateFieldDerivationLinearMapDef_2 D L lam f = lam (D (f : F)) :=
  rfl

theorem aux_lem_30715 : aux_sym_2662.S.intermediateFieldDerivationLinearMapDef := by
  intro C F _ _ _ D aux_sym_5181 L ⟨f, h_step_29554, hf⟩
  constructor
  · obtain ⟨lam, aux_sym_6910⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => aux_sym_6910 ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, h_step_29554⟩) h0
    simpa [eq_of_intermediate_field_derivation_lem_8] using h1
  · intro g hg
    have h_step_5815 : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [eq_of_intermediate_field_derivation_lem_8] at h1
    obtain ⟨c, hc⟩ := aux_sym_5181 g h_step_5815
    exact ⟨c, Subtype.ext hc⟩

theorem aux_eq_lem_8397 {R : Type} [CommRing R] (p : Fin 3 → R) :
    matrixDef_288 p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [matrixDef_288, aux_sym_1028, Pi.single_apply]

theorem aux_lem_28568 : aux_sym_2662.S.derivationDef_19 := by
  intro C K _ _ _ _ t l s r δ δ' hs h_step_17229 aux_sym_2961
  have h_step_33329 : l - 1 ≠ 0 := sub_ne_zero.2 aux_sym_2961
  have ha := aux_sym_572 δ l h_step_17229 aux_sym_2961
  have ha' := aux_sym_572 δ' l h_step_17229 aux_sym_2961
  ext j
  fin_cases j <;> simp [omega, aux_sym_1028, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, eq_zero_of_derivation_lem_105, eq_zero_of_derivation_lem_84,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [aux_sym_8266.a] <;> field_simp <;> ring

theorem aux_lem_26906 : aux_sym_2662.S.derivationDef_45 := by
  intro C K _ _ _ _ t l s r δ hs h_step_17229 aux_sym_2961
  have h_step_33329 : l - 1 ≠ 0 := sub_ne_zero.2 aux_sym_2961
  rw [aux_eq_lem_8397]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixDef_136, aux_sym_8266.M.aux_sym_10372, aux_sym_8266.M.matrixDef_123, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, eq_zero_of_derivation_lem_105, eq_zero_of_derivation_lem_84,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [aux_sym_8266.a]) <;> (try field_simp) <;> ring

theorem aux_lem_8898 : aux_sym_2662.S.derivationDef_49 := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 aux_sym_3145 h_step_32407 h12
  have h_step_18596 := aux_lem_7346 C F D t P Q R e0 hQR hP hQ hR h0
  have h_step_21845 := aux_lem_7346 C F D t P Q R e1 hQR hP hQ hR h1
  have h_step_41196 := aux_lem_7346 C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm aux_sym_3145)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm h_step_32407)
  have aux_sym_6643 : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have h_step_23173 : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 aux_sym_3145)
    linear_combination h4
  have h_step_17401 : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h_step_32407)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination h_step_23173 - h_step_17401
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -h_step_23173 / 3
  have h_step_52087 : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : auxDef_13455 e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold auxDef_13455 auxDef_1550; ring
  have aux_sym_2961 : auxDef_13455 e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : aux_sym_8266.a (auxDef_13455 e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold aux_sym_8266.a; rw [aux_sym_2961, hl]; field_simp
  have hr : auxDef_6980 P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold auxDef_6980 auxDef_1550; rw [hl]; ring
  have hs : auxDef_1550 e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := aux_sym_2961
    rw [h, sub_self] at h3
    exact div_ne_zero aux_sym_6643 u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, eq_zero_of_derivation_lem_105, eq_zero_of_derivation_lem_84,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_step_18596, h_step_21845, h_step_41196, hP]
    field_simp
    subst hsum
    subst h_step_52087
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, eq_zero_of_derivation_lem_105, eq_zero_of_derivation_lem_84,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_step_18596, h_step_21845, h_step_41196, hP]
    field_simp
    subst hsum
    subst h_step_52087
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, eq_zero_of_derivation_lem_105, eq_zero_of_derivation_lem_84,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_step_18596, h_step_21845, h_step_41196, hP]
    field_simp
    subst hsum
    subst h_step_52087
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold aux_sym_6436
    rw [aux_sym_2961, hl]
    field_simp
    subst hsum
    subst h_step_52087
    subst hQe
    ring

theorem aux_le_lem_6591 {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : aux_sym_332 C A ≤ aux_sym_332 C B := by
  unfold aux_sym_332
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem of_subalgebra_lem_7 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) (S : Subalgebra C E) (hx : aux_sym_6436 l ∈ S) : IsAlgebraic S l := by
  have h_step_33329 : l - 1 ≠ 0 := sub_ne_zero.2 aux_sym_2961
  let aux_sym_4665 : S := ⟨aux_sym_6436 l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C aux_sym_4665 * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - aux_sym_6436 l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold aux_sym_6436
    field_simp
    ring

theorem card_le_lem_34 {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem aux_lem_22992 : aux_sym_2662.S.cardDef_65 := by
  intro C F _ _ _ _ ι _ t l s r x h_step_17229 aux_sym_2961 hx
  have h_step_13788 : aux_sym_332 C (Set.range l) ≤ aux_sym_332 C (Set.range x) := by
    apply aux_le_lem_6591
    rintro _ ⟨i, rfl⟩
    exact of_subalgebra_lem_7 (h_step_17229 i) (aux_sym_2961 i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : aux_sym_332 C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (card_le_lem_34 s)
  have hr : aux_sym_332 C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (card_le_lem_34 r)
  unfold aux_sym_332 at *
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

theorem aux_eq_zero_lem_1130 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have h_step_56180 : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [h_step_56180]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have aux_sym_5488 : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [aux_sym_5488]; exact ne_of_beq_false rfl)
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

theorem alg_hom_eq_lem_273 {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem aux_eq_lem_9246 (h_step_17385 : aux_sym_2662.S.mvpolyAevalDef_45) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : aux_sym_332 C (φ '' S) = aux_sym_332 C S := by
  have h := h_step_17385 C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem aux_lem_25379 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let aux_sym_8567 : Algebra.adjoin C G := ⟨s, hs⟩
    let aux_sym_9080 : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C aux_sym_8567 * Polynomial.X - Polynomial.C aux_sym_9080, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C aux_sym_8567 * Polynomial.X - Polynomial.C aux_sym_9080).coeff 1 = aux_sym_8567 := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [aux_sym_8567] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem eq_of_intermediate_field_linear_map_lem_2 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem eq_of_intermediate_field_lem_41 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((aux_sym_8266.a x : K) : E) = aux_sym_8266.a (x : E) := by
  show K.val (aux_sym_8266.a x) = aux_sym_8266.a (K.val x)
  simp only [aux_sym_8266.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem mem_of_intermediate_field_lem_9 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : aux_sym_6436 y ∈ K := by
  have h_step_51120 : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold aux_sym_6436
  exact div_mem (mul_mem h_step_51120 (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem intermediate_field_lem_28 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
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

theorem aux_lem_27276 (h_step_26893 : aux_sym_2662.S.derivationAlgHomDef_18) (h_step_17385 : aux_sym_2662.S.mvpolyAevalDef_45) : aux_sym_2662.S.derivationAlgHomCardDef := by
  intro C F _ _ _ _ _ D aux_sym_5181 ι _ _ t P Q R h_step_21322 hQR h_step_5122
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    aux_eq_zero_lem_1130 _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', h_step_28266, h_step_43657⟩ := h_step_26893 C F E D aux_sym_5181
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let aux_sym_8294 : ι → E := fun i => algebraMap F E (t i)
  let aux_sym_2723 : ι → E := fun i => algebraMap F E (P i)
  let aux_sym_8461 : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let aux_sym_1305 : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -aux_sym_1305 i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have aux_sym_706 : ∀ i, algebraMap E (AlgebraicClosure F) (aux_sym_1305 i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, aux_sym_1305 i ^ 3 - 3 * aux_sym_8461 i * aux_sym_1305 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, aux_sym_8461, RE, hA, aux_sym_706]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * aux_sym_8461 i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, aux_sym_8461, RE, hA, hf1]
    exact (he i).2.1
  have aux_sym_514 : ∀ i, f2 i ^ 3 - 3 * aux_sym_8461 i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, aux_sym_8461, RE, hA,
      aux_sym_706, hf1, f2]
    exact (he i).2.2.1
  have h_step_38473 : ∀ i, aux_sym_1305 i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [aux_sym_706, hf1] at h2)
  have h_step_31242 : ∀ i, aux_sym_1305 i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, aux_sym_706, hf1] at h2
    exact h2)
  have h_step_19828 : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, aux_sym_706, hf1] at h2
    exact h2)
  have h_step_18706 : ∀ i, aux_sym_8461 i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have h_step_36106 : ∀ i, D' (aux_sym_2723 i) = D' (aux_sym_8294 i) * (aux_sym_2723 i ^ 2 - aux_sym_8461 i) ∧
      D' (aux_sym_8461 i) = D' (aux_sym_8294 i) * (4 * (aux_sym_2723 i * aux_sym_8461 i - RE i)) ∧
      D' (RE i) = D' (aux_sym_8294 i) * (6 * (aux_sym_2723 i * RE i - aux_sym_8461 i ^ 2)) := by
    intro i
    simp only [aux_sym_2723, aux_sym_8461, RE, aux_sym_8294, h_step_28266, (h_step_5122 i).1, (h_step_5122 i).2.1, (h_step_5122 i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have h_step_7736 : ∀ i, D' (aux_sym_8294 i) ≠ 0 := fun i h => h_step_21322 i ((algebraMap F E).injective (by
    rw [map_zero, ← h_step_28266]; exact h))
  let s : ι → E := fun i => auxDef_1550 (aux_sym_1305 i) (f1 i)
  let l : ι → E := fun i => auxDef_13455 (aux_sym_1305 i) (f1 i) (f2 i)
  let r : ι → E := fun i => auxDef_6980 (aux_sym_2723 i) (aux_sym_1305 i) (f1 i) (f2 i)
  have hb := fun i => aux_lem_8898 C E D' (aux_sym_8294 i) (aux_sym_2723 i) (aux_sym_8461 i) (RE i) (aux_sym_1305 i) (f1 i) (f2 i) (h_step_18706 i)
    (h_step_36106 i).1 (h_step_36106 i).2.1 (h_step_36106 i).2.2 (hc0 i) (hc1 i) (aux_sym_514 i) (h_step_38473 i) (h_step_31242 i) (h_step_19828 i)

  let G : Set E := Set.range aux_sym_8294 ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have h_step_25253 : ∀ i, aux_sym_8294 i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have h_step_10627 : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have aux_sym_1312 : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have h_step_15618 : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let aux_sym_10772 : ι → K := fun i => ⟨aux_sym_8294 i, h_step_25253 i⟩
  let h_step_55577 : ι → K := fun i => ⟨l i, h_step_10627 i⟩
  let aux_sym_9204 : ι → K := fun i => ⟨s i, aux_sym_1312 i⟩
  let h_step_34346 : ι → K := fun i => ⟨r i, h_step_15618 i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h_step_38452 := aux_lem_30715 C E D' h_step_43657 K ⟨aux_sym_8294 i0, h_step_25253 i0, h_step_7736 i0⟩
  have h_step_11360 : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := alg_hom_eq_lem_273 y halg
    exact hy (D'.map_algebraMap c)
  have h_step_44293 : ∀ i, D' (l i) ≠ 0 := fun i h => h_step_7736 i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have h_step_22692 : ∀ i, ((aux_sym_8266.a (h_step_55577 i) : K) : E) = aux_sym_8266.a (l i) := fun i => eq_of_intermediate_field_lem_41 K (h_step_55577 i)
  have hxE : ∀ i, φ (auxDef_2825 Q R i) = aux_sym_6436 (l i) := fun i => by
    rw [hφ]
    simp only [auxDef_2825, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, aux_sym_10772, h_step_55577, aux_sym_9204, h_step_34346,
    Set.range (fun lam : E →ₗ[K] K => intermediateFieldDerivationLinearMapDef_2 D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact h_step_11360 (aux_sym_8294 i) (h_step_7736 i) (halg.algHom K.val)
    · intro i halg
      exact h_step_11360 (l i) (h_step_44293 i) (halg.algHom K.val)
    · exact intermediate_field_lem_28 G ((((Set.finite_range aux_sym_8294).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (aux_sym_8294 i) = ((aux_sym_8266.a (h_step_55577 i) * aux_sym_9204 i : K) : E) * D' (l i) := by
          push_cast [h_step_22692]
          exact (hb i).2.2.2.1
        calc intermediateFieldDerivationLinearMapDef_2 D' K lam (aux_sym_10772 i) = lam (D' (aux_sym_8294 i)) := rfl
          _ = lam (((aux_sym_8266.a (h_step_55577 i) * aux_sym_9204 i : K) : E) * D' (l i)) := by rw [e1]
          _ = aux_sym_8266.a (h_step_55577 i) * aux_sym_9204 i * intermediateFieldDerivationLinearMapDef_2 D' K lam (h_step_55577 i) := eq_of_intermediate_field_linear_map_lem_2 K lam _ _
      · have e1 : D' (s i) = ((-2 * aux_sym_8266.a (h_step_55577 i) * h_step_34346 i * aux_sym_9204 i : K) : E) * D' (l i) := by
          push_cast [h_step_22692]
          exact (hb i).2.2.2.2.1
        calc intermediateFieldDerivationLinearMapDef_2 D' K lam (aux_sym_9204 i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * aux_sym_8266.a (h_step_55577 i) * h_step_34346 i * aux_sym_9204 i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * aux_sym_8266.a (h_step_55577 i) * h_step_34346 i * aux_sym_9204 i * intermediateFieldDerivationLinearMapDef_2 D' K lam (h_step_55577 i) := eq_of_intermediate_field_linear_map_lem_2 K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + aux_sym_8266.a (h_step_55577 i) * h_step_34346 i ^ 2) : K) : E) * D' (l i) := by
          push_cast [h_step_22692]
          exact (hb i).2.2.2.2.2.1
        calc intermediateFieldDerivationLinearMapDef_2 D' K lam (h_step_34346 i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + aux_sym_8266.a (h_step_55577 i) * h_step_34346 i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + aux_sym_8266.a (h_step_55577 i) * h_step_34346 i ^ 2) * intermediateFieldDerivationLinearMapDef_2 D' K lam (h_step_55577 i) := eq_of_intermediate_field_linear_map_lem_2 K lam _ _
    · obtain ⟨lam, aux_sym_6910⟩ := h_step_38452.1
      exact ⟨_, ⟨lam, rfl⟩, aux_sym_6910⟩
    · intro f hf
      exact h_step_38452.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have h_step_54687 := aux_lem_22992 C E ι aux_sym_8294 l s r (fun i => φ (auxDef_2825 Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : aux_sym_332 C (Set.univ : Set K) = aux_sym_332 C (K : Set E) := by
      rw [← aux_eq_lem_9246 h_step_17385 K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : aux_sym_332 C (K : Set E) ≤ aux_sym_332 C G :=
      aux_le_lem_6591 _ _ (fun y hy => aux_lem_25379 G y hy)
    have h3 : Set.range aux_sym_8294 = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (auxDef_2825 Q R i)) = φ '' Set.range (auxDef_2825 Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc aux_sym_332 C (K : Set E) ≤ aux_sym_332 C G := h2
      _ ≤ aux_sym_332 C (Set.range aux_sym_8294) + aux_sym_332 C (Set.range (fun i => φ (auxDef_2825 Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := h_step_54687
      _ = _ := by rw [h3, h4, aux_eq_lem_9246 h_step_17385, aux_eq_lem_9246 h_step_17385]
  · intro i k
    calc aux_sym_332 C ({aux_sym_10772 i, aux_sym_10772 k} : Set K) = aux_sym_332 C (K.val '' {aux_sym_10772 i, aux_sym_10772 k}) := (aux_eq_lem_9246 h_step_17385 K.val _).symm
      _ = aux_sym_332 C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = aux_sym_332 C ({t i, t k} : Set F) := aux_eq_lem_9246 h_step_17385 φ _
  · intro i k
    calc aux_sym_332 C ({auxDef_2825 Q R i, auxDef_2825 Q R k} : Set F)
        = aux_sym_332 C (φ '' {auxDef_2825 Q R i, auxDef_2825 Q R k}) := (aux_eq_lem_9246 h_step_17385 φ _).symm
      _ = aux_sym_332 C ({aux_sym_6436 (l i), aux_sym_6436 (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ aux_sym_332 C ({l i, l k} : Set E) := by
          apply aux_le_lem_6591
          intro a ha
          apply aux_lem_25379
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact mem_of_intermediate_field_lem_9 _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact mem_of_intermediate_field_lem_9 _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = aux_sym_332 C (K.val '' {h_step_55577 i, h_step_55577 k}) := by rw [Set.image_pair]; rfl
      _ = aux_sym_332 C ({h_step_55577 i, h_step_55577 k} : Set K) := aux_eq_lem_9246 h_step_17385 K.val _

end

end aux_sym_2662.S.IntermediateFieldDerivationNs9
