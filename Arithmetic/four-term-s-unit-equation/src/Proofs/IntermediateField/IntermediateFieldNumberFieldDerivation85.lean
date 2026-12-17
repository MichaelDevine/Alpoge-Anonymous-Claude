import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace AuxNs2608

def aux_sym_7834 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial (Polynomial ℤ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Ψ

def mvpolyPolyDef_36 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  (aux_sym_7834 Ψ).resultant (Polynomial.derivative (aux_sym_7834 Ψ))

def mvpolyPolyCoeffDef_20 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) : Polynomial ℤ :=
  if c i 2 = 0 then Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X
  else ∑ m ∈ Ψ.support, Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
    (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
    Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)

def auxDef_3146 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) : Polynomial ℤ :=
  mvpolyPolyDef_36 Ψ * ∏ i, mvpolyPolyCoeffDef_20 Ψ c i

def aux_decl_269 (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem aux_le_lem_2975 (p : Polynomial ℤ) : 0 ≤ aux_decl_269 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_sum_eq_of_poly_lem_7 (p : Polynomial ℤ) (s : Finset ℕ) (h : p.support ⊆ s) :
    aux_decl_269 p = ∑ i ∈ s, |p.coeff i| :=
  Finset.sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem le_of_poly_lem_28 (p q : Polynomial ℤ) : aux_decl_269 (p + q) ≤ aux_decl_269 p + aux_decl_269 q := by
  rw [coeff_sum_eq_of_poly_lem_7 (p + q) _ Polynomial.support_add,
    coeff_sum_eq_of_poly_lem_7 p (p.support ∪ q.support) Finset.subset_union_left,
    coeff_sum_eq_of_poly_lem_7 q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem poly_eq_lem_98 (n : ℕ) (a : ℤ) : aux_decl_269 (Polynomial.monomial n a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp [aux_decl_269]
  · simp [aux_decl_269, Polynomial.support_monomial n ha]

theorem sum_le_of_poly_finset_lem {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ) :
    aux_decl_269 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, aux_decl_269 (g i) :=
  Finset.le_sum_of_subadditive aux_decl_269 (by simp [aux_decl_269]) le_of_poly_lem_28 s g

theorem le_of_poly_lem_131 (p q : Polynomial ℤ) :
    aux_decl_269 (p + q) ≤ aux_decl_269 p + aux_decl_269 q ∧ aux_decl_269 (p * q) ≤ aux_decl_269 p * aux_decl_269 q ∧ aux_decl_269 (-p) = aux_decl_269 p := by
  refine ⟨le_of_poly_lem_28 p q, ?_, ?_⟩
  · rw [Polynomial.mul_eq_sum_sum]
    refine (sum_le_of_poly_finset_lem _ _).trans ?_
    simp_rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum fun i _ => sum_le_of_poly_finset_lem _ _).trans ?_
    simp_rw [poly_eq_lem_98, abs_mul]
    rw [aux_decl_269, aux_decl_269, Finset.sum_mul_sum]
  · simp [aux_decl_269, Polynomial.support_neg, Polynomial.coeff_neg, abs_neg]

theorem sum_le_of_poly_finset_lem_3 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) :
    aux_decl_269 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_decl_269 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_decl_269]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (le_of_poly_lem_131 (f a) (∑ i ∈ s, f i)).1
    linarith

theorem card_prod_le_of_poly_lem {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) (B : ℤ)
    (h : ∀ i ∈ s, aux_decl_269 (f i) ≤ B) : aux_decl_269 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [aux_decl_269, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := (le_of_poly_lem_131 (f a) (∏ i ∈ s, f i)).2.1
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := aux_le_lem_2975 (f a)
    have h2 := aux_le_lem_2975 (∏ i ∈ s, f i)
    have hB : 0 ≤ B := h0.trans ha'
    calc aux_decl_269 (f a * ∏ i ∈ s, f i) ≤ aux_decl_269 (f a) * aux_decl_269 (∏ i ∈ s, f i) := h1
      _ ≤ B * B ^ s.card := mul_le_mul ha' ih' h2 hB
      _ = B ^ s.card * B := mul_comm _ _

theorem eq_of_poly_lem_124 (u : ℤˣ) (p : Polynomial ℤ) : aux_decl_269 (u • p) = aux_decl_269 p := by
  rcases Int.units_eq_one_or u with hu | hu <;> subst hu
  · simp
  · rw [Units.neg_smul, one_smul]
    exact (le_of_poly_lem_131 p p).2.2

theorem poly_det_le_of_matrix_lem_5 (k B e : ℕ) (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (h : ∀ i j, aux_decl_269 (M i j) ≤ B ∧ (M i j).natDegree ≤ e) :
    aux_decl_269 M.det ≤ ((k.factorial * B ^ k : ℕ) : ℤ) ∧ M.det.natDegree ≤ k * e := by
  constructor
  · rw [Matrix.det_apply]
    refine (sum_le_of_poly_finset_lem_3 _ _).trans ?_
    have h_step_12338 : ∀ σ : Equiv.Perm (Fin k),
        aux_decl_269 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ (B : ℤ) ^ k := by
      intro σ
      rw [eq_of_poly_lem_124]
      have := card_prod_le_of_poly_lem Finset.univ (fun i => M (σ i) i) (B : ℤ)
        (fun i _ => (h (σ i) i).1)
      simpa using this
    refine (Finset.sum_le_sum fun σ _ => h_step_12338 σ).trans ?_
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (h (σ i) i).2).trans ?_
    simp

theorem poly_coeff_le_lem_58 (f H : Polynomial ℤ) (hd : f ∣ H) (hH : H ≠ 0) (i : ℕ) :
    |f.coeff i| ≤ 2 ^ f.natDegree * aux_decl_269 H := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := right_ne_zero_of_mul hH
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (f.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ))
    (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  rw [← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.coeff_map] at h1
  have h2 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((f * q).map (Int.castRingHom ℂ))
  have h3 : ((f * q).map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) =
      ((aux_decl_269 (f * q) : ℤ) : ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ hinj, aux_decl_269]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  have hch : ((f.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ f.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have aux_sym_7333 := Polynomial.mahlerMeasure_nonneg ((f * q).map (Int.castRingHom ℂ))
  have hc : ‖(Int.castRingHom ℂ) (f.coeff i)‖ = ((|f.coeff i| : ℤ) : ℝ) := by
    rw [eq_intCast, Complex.norm_intCast, Int.cast_abs]
  have key : ((|f.coeff i| : ℤ) : ℝ) ≤ ((2 ^ f.natDegree * aux_decl_269 (f * q) : ℤ) : ℝ) := by
    calc ((|f.coeff i| : ℤ) : ℝ) = ‖(Int.castRingHom ℂ) (f.coeff i)‖ := hc.symm
      _ ≤ _ := h1
      _ ≤ 2 ^ f.natDegree * ((f * q).map (Int.castRingHom ℂ)).mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch aux_sym_7333
      _ ≤ 2 ^ f.natDegree * ((aux_decl_269 (f * q) : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
      _ = ((2 ^ f.natDegree * aux_decl_269 (f * q) : ℤ) : ℝ) := by push_cast; ring
  exact_mod_cast key

theorem poly_complex_eq_zero_lem_6 (H : Polynomial ℤ) (hH : H ≠ 0) : ∃ f : Polynomial ℤ,
    (f.map (Int.castRingHom ℚ)).Separable ∧ f ∣ H ∧
      ∀ x : ℂ, Polynomial.aeval x H = 0 → Polynomial.aeval x f = 0 := by
  have e : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_step_16007 : H.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hH
  have hrs : (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))).Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have h_step_55866 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ∣
      H.map (Int.castRingHom ℚ) := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))
  have aux_sym_989 : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have h_step_46364 : (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) := by
    rw [e] at hg
    rw [hg, Algebra.smul_def, Polynomial.algebraMap_apply, e]
    rfl
  have hr0 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_step_55866
    exact h_step_16007 h_step_55866
  have hg0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at h_step_46364
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr aux_sym_989) hr0 h_step_46364.symm
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).primPart, ?_, ?_, ?_⟩
  · refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ (Polynomial.primPart_dvd _))
    rw [h_step_46364]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ aux_sym_989)) hrs
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (Polynomial.isPrimitive_primPart _)).mpr ?_
    have hu : Polynomial.C (b : ℚ) * H.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) :=
      ⟨Polynomial.C (b : ℚ)⁻¹, by
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ aux_sym_989, Polynomial.C_1, one_mul]⟩
    refine ((Polynomial.map_dvd _ (Polynomial.primPart_dvd _)).trans ?_).trans hu
    rw [h_step_46364]
    exact mul_dvd_mul_left _ h_step_55866
  · intro x hx
    have hxq : Polynomial.aeval x (H.map (Int.castRingHom ℚ)) = 0 := by
      rw [← e, Polynomial.aeval_map_algebraMap]
      exact hx
    have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨_, h_step_16007, hxq⟩).isIntegral
    have hm : minpoly ℚ x ∣ UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        h_step_16007).mpr (minpoly.dvd ℚ x hxq)
    have hrx : Polynomial.aeval x
        (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) = 0 := by
      obtain ⟨q, hq⟩ := hm
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have hgx := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _ hrx
    rw [Polynomial.eq_C_content_mul_primPart (IsLocalization.integerNormalization
      (nonZeroDivisors ℤ) (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))),
      map_mul, Polynomial.aeval_C] at hgx
    have hc0 := (Polynomial.content_eq_zero_iff).not.mpr hg0
    rcases mul_eq_zero.mp hgx with h | h
    · exact absurd (by simpa using h) hc0
    · exact h

theorem mvpoly_poly_eq_lem_19 (K : Type) [CommRing K] (Φ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    MvPolynomial.aeval ![x, y] Φ =
        (aux_sym_7834 Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y ∧
      aux_sym_7834 (pderiv 1 Φ) = Polynomial.derivative (aux_sym_7834 Φ) := by
  refine ⟨?_, ?_⟩
  · induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [aux_sym_7834, eq_intCast]
      rw [map_intCast, map_intCast]
      exact (map_intCast
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) x) y) a).symm
    | add p q hp hq => simp only [map_add, aux_sym_7834, Polynomial.eval₂_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, aux_sym_7834, Polynomial.eval₂_mul] at *
      rw [hp]
      fin_cases i <;> simp
  · induction Φ using MvPolynomial.induction_on with
    | C a => simp [aux_sym_7834]
    | add p q hp hq => simp only [map_add, aux_sym_7834] at *; rw [hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, aux_sym_7834, Polynomial.derivative_mul] at *
      rw [hp]
      fin_cases i <;> simp [pderiv_X] <;> ring

theorem poly_coeff_eq_of_mvpoly_lem_3 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (aux_sym_7834 P).coeff k = ∑ m ∈ P.support,
      if m 1 = k then Polynomial.monomial (m 0) (P.coeff m) else 0 := by
  conv_lhs => rw [aux_sym_7834, P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_intCast, Int.cast_id,
    Polynomial.C_mul_X_pow_eq_monomial]
  simp only [eq_comm]

theorem mvpoly_poly_eq_lem_15 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] P).coeff k =
      ∑ m ∈ P.support, if m 1 = k then (P.coeff m : ℚ) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem mvpoly_le_lem_93 (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem finsupp_eq_lem_130 (m : Fin 2 →₀ ℕ) (D : ℕ) (h1 : m 1 = D) (h : m 0 + m 1 ≤ D) :
    m = Finsupp.single 1 D := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply, Fin.one_eq_zero_iff]
    simp
    omega
  · simp [h1]

theorem mvpoly_poly_ne_zero_lem_10 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x₀ y₀) :
    1 ≤ Ψ.totalDegree ∧ Ψ.totalDegree ≤ n ∧ (aux_sym_7834 Ψ).natDegree = Ψ.totalDegree ∧
      Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 ∧
      (aux_sym_7834 Ψ).leadingCoeff = Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
  have hirr := h.aux_sym_4779
  have hinf := h.inf.1
  have hD1 : 1 ≤ Ψ.totalDegree := by
    rcases Nat.eq_zero_or_pos Ψ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, MvPolynomial.map_C] at hirr
      by_cases hq : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
      · rw [hq, map_zero] at hirr
        exact hirr.ne_zero rfl
      · exact hirr.not_isUnit ((Ne.isUnit hq).map MvPolynomial.C)
    · exact h0
  have htop : (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
    unfold top
    rw [mvpoly_poly_eq_lem_15, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
    · intro m hm aux_sym_8036
      rw [if_neg]
      intro h1
      apply aux_sym_8036
      apply finsupp_eq_lem_130 m _ h1
      apply mvpoly_le_lem_93
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_homogeneousComponent] at hm
      intro h0
      apply hm
      simp [h0]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have h_step_9736 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) ≠ 0 := by
    rw [← htop]
    have aux_sym_8036 : top Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinf
      omega
    have := Polynomial.leadingCoeff_ne_zero.mpr aux_sym_8036
    rwa [Polynomial.leadingCoeff, hinf] at this
  have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by exact_mod_cast h_step_9736
  have h_step_27721 : (aux_sym_7834 Ψ).coeff Ψ.totalDegree =
      Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
    rw [poly_coeff_eq_of_mvpoly_lem_3, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp)]
      simp
    · intro m hm aux_sym_8036
      rw [if_neg]
      intro h1
      exact aux_sym_8036 (finsupp_eq_lem_130 m _ h1 (mvpoly_le_lem_93 Ψ m hm))
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hyk : ∀ k, Ψ.totalDegree < k → (aux_sym_7834 Ψ).coeff k = 0 := by
    intro k hk
    rw [poly_coeff_eq_of_mvpoly_lem_3]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    have := mvpoly_le_lem_93 Ψ m hm
    omega
  have aux_sym_1276 : (aux_sym_7834 Ψ).natDegree = Ψ.totalDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hyk
    · rw [h_step_27721]
      exact Polynomial.C_ne_zero.mpr hc
  refine ⟨hD1, h.size.1.1, aux_sym_1276, hc, ?_⟩
  rw [Polynomial.leadingCoeff, aux_sym_1276, h_step_27721]

theorem poly_aeval_eq_zero_of_mvpoly_lem_5 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (x y : ℂ) (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0) (hl : aux_sym_378 c 1 x y i = 0) :
    Polynomial.aeval x (mvpolyPolyCoeffDef_20 Ψ c i) = 0 := by
  have hl' : ((c i 0 : ℤ) : ℂ) + (c i 1 : ℂ) * x +
      (c i 2 : ℂ) * y = 0 := by
    simpa [aux_sym_378] using hl
  unfold mvpolyPolyCoeffDef_20
  split_ifs with h2
  · simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    simpa [h2] using hl'
  · have hy : -((c i 0 : ℂ) + (c i 1 : ℂ) * x) =
        (c i 2 : ℂ) * y := by linear_combination -hl'
    rw [map_sum]
    have key : ∀ m ∈ Ψ.support, Polynomial.aeval x (Polynomial.C (Ψ.coeff m) *
        Polynomial.X ^ (m 0) * (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^
          (m 1) * Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) =
        (c i 2 : ℂ) ^ Ψ.totalDegree *
          ((Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1))) := by
      intro m hm
      have hle : m 1 ≤ Ψ.totalDegree := by
        have := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
        omega
      simp only [map_mul, map_pow, map_neg, map_add, Polynomial.aeval_X, eq_intCast,
        map_intCast]
      rw [hy, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have he : MvPolynomial.aeval ![x, y] Ψ = ∑ m ∈ Ψ.support,
        (Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [← he, hΨ, mul_zero]

theorem mvpoly_poly_eq_lem_14 : ∃ e : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ),
    ∀ p, e p = (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)) p := by
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f, g, Polynomial.eval₂_C]
    · intro i; fin_cases i <;> simp [f, g]
  have hfg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [f, g]
    · simp [f, g]
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, fun p => rfl⟩

theorem ne_zero_of_mvpoly_lem_5 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x₀ y₀) : mvpolyPolyDef_36 Ψ ≠ 0 := by
  obtain ⟨-, -, -, hc0, hlc⟩ := mvpoly_poly_ne_zero_lem_10 n Ψ c s b x₀ y₀ h
  obtain ⟨e, he⟩ := mvpoly_poly_eq_lem_14
  let φ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ : Function.Injective φ := Polynomial.map_injective _ Int.cast_injective
  have hPQ : (aux_sym_7834 Ψ).map φ = e (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [he]
    have key : (Polynomial.mapRingHom φ).comp
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial (Polynomial ℤ)).toRingHom =
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; fin_cases i <;> simp [φ]
    exact congrArg (fun F => F Ψ) key
  have hirr : Irreducible ((aux_sym_7834 Ψ).map φ) := by
    rw [hPQ]; exact (MulEquiv.irreducible_iff e).2 h.aux_sym_4779
  have hprim : ((aux_sym_7834 Ψ).map φ).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr ((aux_sym_7834 Ψ).map φ).natDegree
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_map_of_injective hφ, hlc] at h1
    refine isUnit_of_dvd_unit h1 ?_
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hq : ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc0
    exact Polynomial.isUnit_C.2 hq.isUnit
  have h_step_43365 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 hirr
  let ι : Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp φ
  have hι : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hφ
  rw [Polynomial.map_map] at h_step_43365
  have hsep : ((aux_sym_7834 Ψ).map ι).Separable := h_step_43365.separable
  have aux_sym_8036 := Polynomial.resultant_ne_zero _ _ hsep
  rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.natDegree_map_eq_of_injective hι, Polynomial.resultant_map_map] at aux_sym_8036
  intro h0
  apply aux_sym_8036
  unfold mvpolyPolyDef_36 at h0
  rw [h0, map_zero]

theorem poly_coeff_eq_lem_28 (u v : ℤ) (a b k : ℕ) (hk : a + b ≤ k) :
    (Polynomial.X ^ a * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ b).coeff k =
      if a + b = k then u ^ b else 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  have hd : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
    Polynomial.natDegree_linear_le
  split_ifs with h
  · have e : k - a = b * 1 := by omega
    rw [e, Polynomial.coeff_pow_of_natDegree_le hd, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc _ ≤ b * 1 := Polynomial.natDegree_pow_le_of_le b hd
      _ < k - a := by omega

theorem mvpoly_le_lem_256 (Ψ : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ Ψ.support) :
    m 0 + m 1 ≤ Ψ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this

theorem mvpoly_coeff_eq_lem_15 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (aux_sym_514 : c i 2 ≠ 0) :
    (mvpolyPolyCoeffDef_20 Ψ c i).coeff Ψ.totalDegree = ∑ m ∈ Ψ.support,
      Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1) *
        (if m 0 + m 1 = Ψ.totalDegree then (-c i 1) ^ m 1 else 0) := by
  unfold mvpolyPolyCoeffDef_20
  rw [if_neg aux_sym_514, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
      (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
      Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1) =
      Polynomial.C (Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1)) *
        (Polynomial.X ^ (m 0) *
          (Polynomial.C (-c i 1) * Polynomial.X + Polynomial.C (-c i 0)) ^ (m 1)) := by
    simp only [map_mul, map_pow, map_neg]; ring
  rw [e, Polynomial.coeff_C_mul, poly_coeff_eq_lem_28 _ _ _ _ _ (mvpoly_le_lem_256 Ψ m hm)]

theorem mvpoly_coeff_lem_14 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (aux_sym_514 : c i 2 ≠ 0) :
    (((mvpolyPolyCoeffDef_20 Ψ c i).coeff Ψ.totalDegree : ℤ) : ℚ) =
      (c i 2 : ℚ) ^ Ψ.totalDegree * (top Ψ).eval (-(c i 1 : ℚ) / c i 2) := by
  have h_step_11094 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast aux_sym_514
  rw [mvpoly_coeff_eq_lem_15 Ψ c i aux_sym_514]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.eval_finsetSum, Finset.sum_filter,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := mvpoly_le_lem_256 Ψ m hm
  have aux_sym_8921 : m.degree = m 0 + m 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [aux_sym_8921, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  split_ifs with h_step_23288
  · obtain ⟨k, hk⟩ : ∃ k, Ψ.totalDegree = k + m 1 := ⟨Ψ.totalDegree - m 1, by omega⟩
    simp
    rw [hk, Nat.add_sub_cancel, pow_add, div_pow]
    field_simp
  · simp

theorem ne_zero_of_mvpoly_lem_8 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    mvpolyPolyCoeffDef_20 Ψ c i ≠ 0 := by
  obtain ⟨hD1, -, -, -, -⟩ := mvpoly_poly_ne_zero_lem_10 n Ψ c s b x₀ y₀ h
  have hcop := h.inf.2.2 i
  have htop := h.inf.1
  by_cases aux_sym_514 : c i 2 = 0
  · have hc1 : c i 1 ≠ 0 := by
      intro hc1
      have h0 : aux_sym_378 c (0 : Polynomial ℚ) 1 Polynomial.X i = 0 := by
        simp [aux_sym_378, hc1, aux_sym_514]
      rw [h0, isCoprime_zero_right] at hcop
      have := Polynomial.natDegree_eq_zero_of_isUnit hcop
      omega
    unfold mvpolyPolyCoeffDef_20
    rw [if_pos aux_sym_514]
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
    simp at this
    exact hc1 this
  · have h_step_11094 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast aux_sym_514
    have aux_sym_8385 : (aux_sym_378 c (0 : Polynomial ℚ) 1 Polynomial.X i).eval (-(c i 1 : ℚ) / c i 2) = 0 := by
      simp [aux_sym_378]
      field_simp
      ring
    have aux_sym_6778 : (top Ψ).eval (-(c i 1 : ℚ) / c i 2) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval   (-(c i 1 : ℚ) / c i 2)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, aux_sym_8385, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact zero_ne_one this
    have h_step_36023 := mvpoly_coeff_lem_14 Ψ c i         aux_sym_514
    intro h0
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at h_step_36023
    exact (mul_ne_zero (pow_ne_zero _ h_step_11094) aux_sym_6778) h_step_36023.symm

theorem coeff_sum_eq_of_poly_lem_27 (p : Polynomial ℤ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    aux_decl_269 p = ∑ i ∈ S, |p.coeff i| := by
  unfold aux_decl_269
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem poly_eq_lem_14 (k : ℕ) (a : ℤ) : aux_decl_269 (Polynomial.monomial k a) = |a| := by
  rw [coeff_sum_eq_of_poly_lem_27 _ {k} (Polynomial.support_monomial_subset k a)]
  simp

theorem poly_coeff_eq_of_mvpoly_lem_9 (Ψ : MvPolynomial (Fin 2) ℤ) :
    aux_sym_7834 Ψ = ∑ m ∈ Ψ.support,
      Polynomial.C (Polynomial.monomial (m 0) (Ψ.coeff m)) * Polynomial.X ^ (m 1) := by
  unfold aux_sym_7834
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  rw [← mul_assoc]
  congr 2

theorem poly_coeff_eq_of_mvpoly_lem_5 (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) :
    (aux_sym_7834 Ψ).coeff j = ∑ m ∈ Ψ.support,
      if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0 := by
  rw [poly_coeff_eq_of_mvpoly_lem_9, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]

theorem poly_coeff_le_of_mvpoly_lem_8 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : aux_sym_388 n Ψ)
    (j : ℕ) : aux_decl_269 ((aux_sym_7834 Ψ).coeff j) ≤ 2 ^ n ∧ ((aux_sym_7834 Ψ).coeff j).natDegree ≤ n := by
  rw [poly_coeff_eq_of_mvpoly_lem_5]
  constructor
  · refine (Finset.le_sum_of_subadditive aux_decl_269 (by simp [aux_decl_269]) (fun p q => (le_of_poly_lem_131 p q).1)
      _ _).trans ?_
    calc ∑ m ∈ Ψ.support,
          aux_decl_269 (if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0)
        ≤ ∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℤ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · rw [poly_eq_lem_14, Int.abs_eq_natAbs]
          · simp [aux_decl_269]
      _ ≤ 2 ^ n := by exact_mod_cast hb.2
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hb.1)
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      omega
    · simp

theorem poly_coeff_le_of_mvpoly_lem_10 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : aux_sym_388 n Ψ)
    (hd : (aux_sym_7834 Ψ).natDegree ≤ n) (j : ℕ) :
    aux_decl_269 ((Polynomial.derivative (aux_sym_7834 Ψ)).coeff j) ≤ ((n * 2 ^ n : ℕ) : ℤ) ∧
      ((Polynomial.derivative (aux_sym_7834 Ψ)).coeff j).natDegree ≤ n := by
  rw [Polynomial.coeff_derivative]
  obtain ⟨h1, h2⟩ := poly_coeff_le_of_mvpoly_lem_8 n Ψ hb (j + 1)
  by_cases hj : j + 1 ≤ n
  · have e : ((j : Polynomial ℤ) + 1) = Polynomial.monomial 0 ((j + 1 : ℕ) : ℤ) := by
      rw [Polynomial.monomial_zero_left]; simp
    rw [e]
    constructor
    · refine ((le_of_poly_lem_131 _ _).2.1).trans ?_
      rw [poly_eq_lem_14, abs_of_nonneg (by positivity)]
      have : ((j + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hj
      push_cast
      nlinarith [aux_le_lem_2975 ((aux_sym_7834 Ψ).coeff (j + 1))]
    · rw [Polynomial.monomial_zero_left]
      exact (Polynomial.natDegree_mul_C_le _ _).trans h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp [aux_decl_269]

theorem aux_sym_4034 (f g : Polynomial (Polynomial ℤ)) (m k : ℕ)
    (i j : Fin (m + k)) :
    Polynomial.sylvester f g m k i j = 0 ∨ (∃ t, Polynomial.sylvester f g m k i j = f.coeff t) ∨
      ∃ t, Polynomial.sylvester f g m k i j = g.coeff t := by
  unfold Polynomial.sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

theorem aux_le_lem_5499 (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    k.factorial * (n * 2 ^ n) ^ k ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  have hn2 : n ≤ 2 ^ n := (Nat.lt_pow_self (by norm_num)).le
  have h1 : k.factorial ≤ (2 * n) ^ (2 * n) :=
    (Nat.factorial_le_pow k).trans
      ((Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk))
  have h2 : (n * 2 ^ n) ^ k ≤ (n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_right (by positivity) hk
  have h3 : (2 * n) ^ (2 * n) ≤ (2 ^ (n + 1)) ^ (2 * n) :=
    Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  have h4 : (n * 2 ^ n) ^ (2 * n) ≤ (2 ^ n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn2) _
  calc k.factorial * (n * 2 ^ n) ^ k
      ≤ (2 ^ (n + 1)) ^ (2 * n) * (2 ^ n * 2 ^ n) ^ (2 * n) :=
        Nat.mul_le_mul (h1.trans h3) (h2.trans h4)
    _ = 2 ^ (6 * n ^ 2 + 2 * n) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

theorem poly_le_of_mvpoly_lem_22 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x₀ y₀) :
    (mvpolyPolyDef_36 Ψ).natDegree ≤ 2 * n ^ 2 ∧ aux_decl_269 (mvpolyPolyDef_36 Ψ) ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_step_30864, aux_sym_8921, -, -⟩ := mvpoly_poly_ne_zero_lem_10 n Ψ c s b x₀ y₀ h
  have hb := h.size.1
  have hn : 1 ≤ n := hD1.trans h_step_30864
  have h_step_28935 : (aux_sym_7834 Ψ).natDegree ≤ n := aux_sym_8921 ▸ h_step_30864
  have h_step_17269 := Polynomial.natDegree_derivative_le (aux_sym_7834 Ψ)
  have h_step_1308 : ∀ i j, aux_decl_269 (Polynomial.sylvester (aux_sym_7834 Ψ) (Polynomial.derivative (aux_sym_7834 Ψ))
      (aux_sym_7834 Ψ).natDegree (Polynomial.derivative (aux_sym_7834 Ψ)).natDegree i j) ≤ n * 2 ^ n ∧
      (Polynomial.sylvester (aux_sym_7834 Ψ) (Polynomial.derivative (aux_sym_7834 Ψ))
      (aux_sym_7834 Ψ).natDegree (Polynomial.derivative (aux_sym_7834 Ψ)).natDegree i j).natDegree ≤ n := by
    intro i j
    rcases aux_sym_4034 (aux_sym_7834 Ψ) (Polynomial.derivative (aux_sym_7834 Ψ)) _ _ i j
      with e | ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]
    · simp [aux_decl_269]
    · obtain ⟨h1, h2⟩ := poly_coeff_le_of_mvpoly_lem_8 n Ψ hb t
      refine ⟨h1.trans ?_, h2⟩
      exact_mod_cast Nat.le_mul_of_pos_left _ hn
    · exact_mod_cast poly_coeff_le_of_mvpoly_lem_10 n Ψ hb h_step_28935 t
  obtain ⟨h_step_25974, h_step_14768⟩ := poly_det_le_of_matrix_lem_5 _ (n * 2 ^ n) n _ h_step_1308
  have hk : (aux_sym_7834 Ψ).natDegree + (Polynomial.derivative (aux_sym_7834 Ψ)).natDegree ≤ 2 * n := by
    omega
  unfold mvpolyPolyDef_36 Polynomial.resultant
  constructor
  · refine h_step_14768.trans ?_
    calc _ ≤ 2 * n * n := Nat.mul_le_mul_right _ hk
      _ = 2 * n ^ 2 := by ring
  · refine h_step_25974.trans ?_
    exact_mod_cast aux_le_lem_5499 n _ hn hk

theorem coeff_sum_eq_of_poly_lem_30 (p : Polynomial ℤ) (t : Finset ℕ) (ht : p.support ⊆ t) :
    aux_decl_269 p = ∑ j ∈ t, |p.coeff j| := by
  unfold aux_decl_269
  refine Finset.sum_subset ht fun x _ hx => ?_
  rw [Polynomial.notMem_support_iff.mp hx, abs_zero]

theorem poly_eq_lem_83 (a : ℤ) : aux_decl_269 (Polynomial.C a) = |a| := by
  rw [coeff_sum_eq_of_poly_lem_30 _ {0} (Polynomial.support_C_subset a)]
  simp

theorem poly_eq_lem_130 (k : ℕ) : aux_decl_269 ((Polynomial.X : Polynomial ℤ) ^ k) = 1 := by
  rw [coeff_sum_eq_of_poly_lem_30 _ {k} (Polynomial.support_X_pow k).le]
  simp

theorem le_of_poly_lem_40 (p q : Polynomial ℤ) (B C : ℤ) (hp : aux_decl_269 p ≤ B) (hq : aux_decl_269 q ≤ C) :
    aux_decl_269 (p * q) ≤ B * C :=
  (le_of_poly_lem_131 p q).2.1.trans (mul_le_mul hp hq (aux_le_lem_2975 q) ((aux_le_lem_2975 p).trans hp))

theorem le_of_poly_lem_103 (p : Polynomial ℤ) (k : ℕ) : aux_decl_269 (p ^ k) ≤ aux_decl_269 p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, poly_eq_lem_83, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_of_poly_lem_40 _ _ _ _ ih le_rfl

theorem aux_le_lem_1484 (n D m : ℕ) (hm : m ≤ D) (hD : D ≤ n) :
    (n + 1) * m + n * (D - m) ≤ n ^ 2 + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : n * (m + k) ≤ n * n := Nat.mul_le_mul_left n hD
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem poly_le_of_mvpoly_lem_16 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    (mvpolyPolyCoeffDef_20 Ψ c i).natDegree ≤ n ∧ aux_decl_269 (mvpolyPolyCoeffDef_20 Ψ c i) ≤ 2 ^ (n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_step_30864, -, -, -⟩ := mvpoly_poly_ne_zero_lem_10 n Ψ c s b x₀ y₀ h
  have hc : ∀ j, |c i j| ≤ 2 ^ n := fun j => by
    have := h.size.2 i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have aux_sym_8385 : aux_decl_269 (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X) ≤ 2 ^ (n + 1) := by
    calc _ ≤ aux_decl_269 (Polynomial.C (c i 0)) + aux_decl_269 (Polynomial.C (c i 1) * Polynomial.X) :=
          (le_of_poly_lem_131 _ _).1
      _ ≤ 2 ^ n + 2 ^ n * 1 := by
          refine add_le_add ((poly_eq_lem_83 _).le.trans (hc 0)) (le_of_poly_lem_40 _ _ _ _
            ((poly_eq_lem_83 _).le.trans (hc 1)) ?_)
          rw [← pow_one (Polynomial.X : Polynomial ℤ), poly_eq_lem_130]
      _ = 2 ^ (n + 1) := by ring
  have hdl : (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  unfold mvpolyPolyCoeffDef_20
  split_ifs with h2
  · refine ⟨hdl.trans hD1 |>.trans h_step_30864, aux_sym_8385.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_⟩
    · have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [← Polynomial.C_pow, Polynomial.natDegree_C, add_zero]
      refine Polynomial.natDegree_mul_le.trans ?_
      refine (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)))
        (Polynomial.natDegree_pow_le)).trans ?_
      rw [Polynomial.natDegree_neg]
      have := Nat.mul_le_mul_left (m 1) hdl
      omega
    · have aux_sym_2965 : ∑ m ∈ Ψ.support, |Ψ.coeff m| ≤ 2 ^ n := by
        have := h.size.1.2
        simp only [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc _ ≤ ∑ m ∈ Ψ.support, aux_decl_269 (Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
              (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
              Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) :=
            Finset.le_sum_of_subadditive aux_decl_269 (by simp [aux_decl_269]) (fun p q => (le_of_poly_lem_131 p q).1) _ _
        _ ≤ ∑ m ∈ Ψ.support, |Ψ.coeff m| * 2 ^ (n ^ 2 + n) := Finset.sum_le_sum fun m hm => ?_
        _ = (∑ m ∈ Ψ.support, |Ψ.coeff m|) * 2 ^ (n ^ 2 + n) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ n * 2 ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right aux_sym_2965 (by positivity)
        _ = 2 ^ (n ^ 2 + 2 * n) := by rw [← pow_add]; ring_nf
      have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      have hL : aux_decl_269 (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ≤
          2 ^ (n + 1) := by
        rw [(le_of_poly_lem_131 _ 0).2.2]
        exact aux_sym_8385
      have ht := le_of_poly_lem_40 _ _ _ _ (le_of_poly_lem_40 _ _ _ _
        (le_of_poly_lem_40 _ _ _ _ (poly_eq_lem_83 (Ψ.coeff m)).le (poly_eq_lem_130 (m 0)).le)
        ((le_of_poly_lem_103 _ (m 1)).trans (pow_le_pow_left₀ (aux_le_lem_2975 _) hL (m 1))))
        ((le_of_poly_lem_103 _ (Ψ.totalDegree - m 1)).trans
          (pow_le_pow_left₀ (aux_le_lem_2975 _) ((poly_eq_lem_83 _).le.trans (hc 2)) _))
      refine ht.trans ?_
      rw [mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by have := aux_le_lem_1484 n Ψ.totalDegree (m 1) (by omega) h_step_30864; linarith))
        (abs_nonneg _)

theorem poly_eq_zero_of_ring_hom_eval_lem {K : Type} [CommRing K] (φ : Polynomial ℤ →+* K) (y : K)
    (P Q : Polynomial (Polynomial ℤ)) (hP0 : P.natDegree ≠ 0) (hP : P.eval₂ φ y = 0)
    (hQ : Q.eval₂ φ y = 0) : φ (P.resultant Q) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (m := P.natDegree) (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hP0)
  have := congrArg (Polynomial.eval₂ φ y) hpq
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP, hQ, zero_mul, add_zero,
    Polynomial.eval₂_C] at this
  exact this.symm

theorem poly_aeval_eq_zero_of_mvpoly_lem_2 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    {κ : Type} [Field κ] (s : Fin 4 → κ) (b x₀ y₀ : κ)
    (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x₀ y₀) (x y : ℂ)
    (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0)
    (hc : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, aux_sym_378 c 1 x y i = 0) :
    Polynomial.aeval x (auxDef_3146 Ψ c) = 0 := by
  obtain ⟨hD1, -, aux_sym_8921, -, -⟩ := mvpoly_poly_ne_zero_lem_10 n Ψ c s b x₀ y₀ h
  unfold auxDef_3146
  rw [map_mul]
  rcases hc with hc | ⟨i, hi⟩
  · have e1 := (mvpoly_poly_eq_lem_19 _ Ψ x y).1
    have e2 := (mvpoly_poly_eq_lem_19 _ (pderiv 1 Ψ) x y).1
    rw [(mvpoly_poly_eq_lem_19 _ Ψ x y).2] at e2
    have h1 := poly_eq_zero_of_ring_hom_eval_lem (Polynomial.eval₂RingHom (Int.castRingHom (ℂ)) x) y
      (aux_sym_7834 Ψ) (Polynomial.derivative (aux_sym_7834 Ψ)) (by rw [aux_sym_8921]; omega) (by rw [← e1]; exact hΨ)
      (by rw [← e2]; exact hc)
    have h2 : Polynomial.aeval x (mvpolyPolyDef_36 Ψ) = 0 := by
      have e : algebraMap ℤ (ℂ) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, e]; exact h1
    rw [h2, zero_mul]
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (poly_aeval_eq_zero_of_mvpoly_lem_5 Ψ c i x y hΨ hi), mul_zero]

theorem poly_le_of_mvpoly_lem_9 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x₀ y₀) :
    (auxDef_3146 Ψ c).natDegree ≤ 2 * n ^ 2 + 4 * n ∧ aux_decl_269 (auxDef_3146 Ψ c) ≤ 2 ^ (10 * n ^ 2 + 10 * n) := by
  obtain ⟨hd, hl⟩ := poly_le_of_mvpoly_lem_22 n Ψ c s b x₀ y₀ h
  have hk := fun i => poly_le_of_mvpoly_lem_16 n Ψ c s b x₀ y₀ h i
  have m := fun p q => (le_of_poly_lem_131 p q).2.1
  unfold auxDef_3146
  rw [Fin.prod_univ_four]
  constructor
  · have e0 := Polynomial.natDegree_mul_le (p := mvpolyPolyDef_36 Ψ)
      (q := mvpolyPolyCoeffDef_20 Ψ c 0 * mvpolyPolyCoeffDef_20 Ψ c 1 * mvpolyPolyCoeffDef_20 Ψ c 2 * mvpolyPolyCoeffDef_20 Ψ c 3)
    have e1 := Polynomial.natDegree_mul_le
      (p := mvpolyPolyCoeffDef_20 Ψ c 0 * mvpolyPolyCoeffDef_20 Ψ c 1 * mvpolyPolyCoeffDef_20 Ψ c 2) (q := mvpolyPolyCoeffDef_20 Ψ c 3)
    have e2 := Polynomial.natDegree_mul_le
      (p := mvpolyPolyCoeffDef_20 Ψ c 0 * mvpolyPolyCoeffDef_20 Ψ c 1) (q := mvpolyPolyCoeffDef_20 Ψ c 2)
    have aux_sym_7858 := Polynomial.natDegree_mul_le (p := mvpolyPolyCoeffDef_20 Ψ c 0) (q := mvpolyPolyCoeffDef_20 Ψ c 1)
    have := (hk 0).1; have := (hk 1).1; have := (hk 2).1; have := (hk 3).1
    omega
  · have aux_sym_4026 := (m _ _).trans (mul_le_mul (hk 0).2 (hk 1).2 (aux_le_lem_2975 _) (by positivity))
    have h_step_12176 := (m _ _).trans (mul_le_mul aux_sym_4026 (hk 2).2 (aux_le_lem_2975 _) (by positivity))
    have h_step_41630 := (m _ _).trans (mul_le_mul h_step_12176 (hk 3).2 (aux_le_lem_2975 _) (by positivity))
    refine ((m _ _).trans (mul_le_mul hl h_step_41630 (aux_le_lem_2975 _) (by positivity))).trans (le_of_eq ?_)
    simp only [← pow_add]
    ring_nf

end AuxNs2608
theorem AuxNs2608 : AuxNs364 := by
  intro F _ _ n Ψ c s b x₀ y₀ h
  obtain ⟨hD1, h_step_30864, -, -, -⟩ := AuxNs2608.mvpoly_poly_ne_zero_lem_10 n Ψ c s b x₀ y₀ h
  have h_step_8519 : AuxNs2608.auxDef_3146 Ψ c ≠ 0 := by
    unfold AuxNs2608.auxDef_3146
    refine mul_ne_zero (AuxNs2608.ne_zero_of_mvpoly_lem_5 n Ψ c s b x₀ y₀ h) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => AuxNs2608.ne_zero_of_mvpoly_lem_8 n Ψ c s b x₀ y₀ h i
  obtain ⟨aux_sym_8921, aux_sym_2961⟩ := AuxNs2608.poly_le_of_mvpoly_lem_9 n Ψ c s b x₀ y₀ h
  obtain ⟨f, hsep, hdvd, aux_sym_5102⟩ := AuxNs2608.poly_complex_eq_zero_lem_6 _ h_step_8519
  have h_step_30869 : f.natDegree ≤ 2 * n ^ 2 + 4 * n :=
    (Polynomial.natDegree_le_of_dvd hdvd h_step_8519).trans aux_sym_8921
  have hn : 1 ≤ n := hD1.trans h_step_30864
  refine ⟨f, ⟨hsep, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i
    have h1 := AuxNs2608.poly_coeff_le_lem_58 f _ hdvd h_step_8519 i
    have h2 : (2 : ℤ) ^ f.natDegree ≤ 2 ^ (2 * n ^ 2 + 4 * n) :=
      pow_le_pow_right₀ (by norm_num) h_step_30869
    calc |f.coeff i| ≤ 2 ^ f.natDegree * AuxNs2608.aux_decl_269 (AuxNs2608.auxDef_3146 Ψ c) := h1
      _ ≤ 2 ^ (2 * n ^ 2 + 4 * n) * 2 ^ (10 * n ^ 2 + 10 * n) :=
        mul_le_mul h2 aux_sym_2961 (AuxNs2608.aux_le_lem_2975 _) (by positivity)
      _ = 2 ^ (12 * n ^ 2 + 14 * n) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((5 * n + 5) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((aux_sym_1700 n : ℕ) : ℤ) := by simp [aux_sym_1700]
  · intro x y hΨ hc
    have e : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
    have h_step_44832 : MvPolynomial.aeval ![x, y] Ψ = 0 := by
      rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map]; exact hΨ
    have hc' : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, aux_sym_378 c 1 x y i = 0 := by
      rcases hc with hc | hc
      · left
        rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]
        exact hc
      · exact Or.inr hc
    exact aux_sym_5102 x (AuxNs2608.poly_aeval_eq_zero_of_mvpoly_lem_2 n Ψ c s b x₀ y₀ h x y h_step_44832 hc')

end aux_sym_5167.aux_sym_6426.Field
