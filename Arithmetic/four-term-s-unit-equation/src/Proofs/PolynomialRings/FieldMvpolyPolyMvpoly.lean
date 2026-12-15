import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

namespace ArtinGaloisNs1144

def mvpolyPolyMvpolyDef_302 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial (Polynomial ℤ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Ψ

def mvpolyPolyDerivDef_72 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  (mvpolyPolyMvpolyDef_302 Ψ).resultant (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ))

def mvpolyPolySuppDef_62 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) : Polynomial ℤ :=
  if c i 2 = 0 then Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X
  else ∑ m ∈ Ψ.support, Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
    (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
    Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)

def polyProdMvpolyDef (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) : Polynomial ℤ :=
  mvpolyPolyDerivDef_72 Ψ * ∏ i, mvpolyPolySuppDef_62 Ψ c i

def sum_le_lem_8 (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem abs_le_lem_658 (p : Polynomial ℤ) : 0 ≤ sum_le_lem_8 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_abs_mem_of_poly_supp_lem (p : Polynomial ℤ) (s : Finset ℕ) (h : p.support ⊆ s) :
    sum_le_lem_8 p = ∑ i ∈ s, |p.coeff i| :=
  Finset.sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem poly_supp_coeff_le_lem (p q : Polynomial ℤ) : sum_le_lem_8 (p + q) ≤ sum_le_lem_8 p + sum_le_lem_8 q := by
  rw [coeff_abs_mem_of_poly_supp_lem (p + q) _ Polynomial.support_add,
    coeff_abs_mem_of_poly_supp_lem p (p.support ∪ q.support) Finset.subset_union_left,
    coeff_abs_mem_of_poly_supp_lem q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem poly_supp_abs_eq_zero_lem (n : ℕ) (a : ℤ) : sum_le_lem_8 (Polynomial.monomial n a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp [sum_le_lem_8]
  · simp [sum_le_lem_8, Polynomial.support_monomial n ha]

theorem sum_le_of_poly_lem {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ) :
    sum_le_lem_8 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, sum_le_lem_8 (g i) :=
  Finset.le_sum_of_subadditive sum_le_lem_8 (by simp [sum_le_lem_8]) poly_supp_coeff_le_lem s g

theorem polynomial_rings_le_of_poly_lem_12 (p q : Polynomial ℤ) :
    sum_le_lem_8 (p + q) ≤ sum_le_lem_8 p + sum_le_lem_8 q ∧ sum_le_lem_8 (p * q) ≤ sum_le_lem_8 p * sum_le_lem_8 q ∧ sum_le_lem_8 (-p) = sum_le_lem_8 p := by
  refine ⟨poly_supp_coeff_le_lem p q, ?_, ?_⟩
  · rw [Polynomial.mul_eq_sum_sum]
    refine (sum_le_of_poly_lem _ _).trans ?_
    simp_rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum fun i _ => sum_le_of_poly_lem _ _).trans ?_
    simp_rw [poly_supp_abs_eq_zero_lem, abs_mul]
    rw [sum_le_lem_8, sum_le_lem_8, Finset.sum_mul_sum]
  · simp [sum_le_lem_8, Polynomial.support_neg, Polynomial.coeff_neg, abs_neg]

theorem sum_le_of_poly_lem_2 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) :
    sum_le_lem_8 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_le_lem_8 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sum_le_lem_8]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (polynomial_rings_le_of_poly_lem_12 (f a) (∑ i ∈ s, f i)).1
    linarith

theorem card_prod_le_of_poly_lem {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) (B : ℤ)
    (h : ∀ i ∈ s, sum_le_lem_8 (f i) ≤ B) : sum_le_lem_8 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [sum_le_lem_8, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := (polynomial_rings_le_of_poly_lem_12 (f a) (∏ i ∈ s, f i)).2.1
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := abs_le_lem_658 (f a)
    have h2 := abs_le_lem_658 (∏ i ∈ s, f i)
    have hB : 0 ≤ B := h0.trans ha'
    calc sum_le_lem_8 (f a * ∏ i ∈ s, f i) ≤ sum_le_lem_8 (f a) * sum_le_lem_8 (∏ i ∈ s, f i) := h1
      _ ≤ B * B ^ s.card := mul_le_mul ha' ih' h2 hB
      _ = B ^ s.card * B := mul_comm _ _

theorem poly_matrix_det_le_lem (u : ℤˣ) (p : Polynomial ℤ) : sum_le_lem_8 (u • p) = sum_le_lem_8 p := by
  rcases Int.units_eq_one_or u with hu | hu <;> subst hu
  · simp
  · rw [Units.neg_smul, one_smul]
    exact (polynomial_rings_le_of_poly_lem_12 p p).2.2

theorem det_nat_deg_le_of_poly_matrix_lem_4 (k B e : ℕ) (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (h : ∀ i j, sum_le_lem_8 (M i j) ≤ B ∧ (M i j).natDegree ≤ e) :
    sum_le_lem_8 M.det ≤ ((k.factorial * B ^ k : ℕ) : ℤ) ∧ M.det.natDegree ≤ k * e := by
  constructor
  · rw [Matrix.det_apply]
    refine (sum_le_of_poly_lem_2 _ _).trans ?_
    have h_abs_hyp_36 : ∀ σ : Equiv.Perm (Fin k),
        sum_le_lem_8 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ (B : ℤ) ^ k := by
      intro σ
      rw [poly_matrix_det_le_lem]
      have := card_prod_le_of_poly_lem Finset.univ (fun i => M (σ i) i) (B : ℤ)
        (fun i _ => (h (σ i) i).1)
      simpa using this
    refine (Finset.sum_le_sum fun σ _ => h_abs_hyp_36 σ).trans ?_
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (h (σ i) i).2).trans ?_
    simp

theorem coeff_nat_deg_le_of_poly_lem_46 (f H : Polynomial ℤ) (hd : f ∣ H) (hH : H ≠ 0) (i : ℕ) :
    |f.coeff i| ≤ 2 ^ f.natDegree * sum_le_lem_8 H := by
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
      ((sum_le_lem_8 (f * q) : ℤ) : ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ hinj, sum_le_lem_8]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  have hch : ((f.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ f.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have prop_fld_1538 := Polynomial.mahlerMeasure_nonneg ((f * q).map (Int.castRingHom ℂ))
  have hc : ‖(Int.castRingHom ℂ) (f.coeff i)‖ = ((|f.coeff i| : ℤ) : ℝ) := by
    rw [eq_intCast, Complex.norm_intCast, Int.cast_abs]
  have key : ((|f.coeff i| : ℤ) : ℝ) ≤ ((2 ^ f.natDegree * sum_le_lem_8 (f * q) : ℤ) : ℝ) := by
    calc ((|f.coeff i| : ℤ) : ℝ) = ‖(Int.castRingHom ℂ) (f.coeff i)‖ := hc.symm
      _ ≤ _ := h1
      _ ≤ 2 ^ f.natDegree * ((f * q).map (Int.castRingHom ℂ)).mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch prop_fld_1538
      _ ≤ 2 ^ f.natDegree * ((sum_le_lem_8 (f * q) : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
      _ = ((2 ^ f.natDegree * sum_le_lem_8 (f * q) : ℤ) : ℝ) := by push_cast; ring
  exact_mod_cast key

theorem poly_eq_zero_of_separable_lem (H : Polynomial ℤ) (hH : H ≠ 0) : ∃ f : Polynomial ℤ,
    (f.map (Int.castRingHom ℚ)).Separable ∧ f ∣ H ∧
      ∀ x : ℂ, Polynomial.aeval x H = 0 → Polynomial.aeval x f = 0 := by
  have e : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_le_hyp_4384 : H.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hH
  have hrs : (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))).Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have h_abs_hyp_174 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ∣
      H.map (Int.castRingHom ℚ) := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))
  have polynomial_rings_eq_lem_496 : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have h_poly_hyp_80 : (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) := by
    rw [e] at hg
    rw [hg, Algebra.smul_def, Polynomial.algebraMap_apply, e]
    rfl
  have hr0 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_abs_hyp_174
    exact h_le_hyp_4384 h_abs_hyp_174
  have hg0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at h_poly_hyp_80
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr polynomial_rings_eq_lem_496) hr0 h_poly_hyp_80.symm
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).primPart, ?_, ?_, ?_⟩
  · refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ (Polynomial.primPart_dvd _))
    rw [h_poly_hyp_80]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ polynomial_rings_eq_lem_496)) hrs
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (Polynomial.isPrimitive_primPart _)).mpr ?_
    have hu : Polynomial.C (b : ℚ) * H.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) :=
      ⟨Polynomial.C (b : ℚ)⁻¹, by
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ polynomial_rings_eq_lem_496, Polynomial.C_1, one_mul]⟩
    refine ((Polynomial.map_dvd _ (Polynomial.primPart_dvd _)).trans ?_).trans hu
    rw [h_poly_hyp_80]
    exact mul_dvd_mul_left _ h_abs_hyp_174
  · intro x hx
    have hxq : Polynomial.aeval x (H.map (Int.castRingHom ℚ)) = 0 := by
      rw [← e, Polynomial.aeval_map_algebraMap]
      exact hx
    have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨_, h_le_hyp_4384, hxq⟩).isIntegral
    have hm : minpoly ℚ x ∣ UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        h_le_hyp_4384).mpr (minpoly.dvd ℚ x hxq)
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

theorem mvpoly_poly_deriv_eq_lem_56 (K : Type) [CommRing K] (Φ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    MvPolynomial.aeval ![x, y] Φ =
        (mvpolyPolyMvpolyDef_302 Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y ∧
      mvpolyPolyMvpolyDef_302 (pderiv 1 Φ) = Polynomial.derivative (mvpolyPolyMvpolyDef_302 Φ) := by
  refine ⟨?_, ?_⟩
  · induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [mvpolyPolyMvpolyDef_302, eq_intCast]
      rw [map_intCast, map_intCast]
      exact (map_intCast
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) x) y) a).symm
    | add p q hp hq => simp only [map_add, mvpolyPolyMvpolyDef_302, Polynomial.eval₂_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, mvpolyPolyMvpolyDef_302, Polynomial.eval₂_mul] at *
      rw [hp]
      fin_cases i <;> simp
  · induction Φ using MvPolynomial.induction_on with
    | C a => simp [mvpolyPolyMvpolyDef_302]
    | add p q hp hq => simp only [map_add, mvpolyPolyMvpolyDef_302] at *; rw [hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, mvpolyPolyMvpolyDef_302, Polynomial.derivative_mul] at *
      rw [hp]
      fin_cases i <;> simp [pderiv_X] <;> ring

theorem poly_supp_mem_of_mvpoly_lem_2 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (mvpolyPolyMvpolyDef_302 P).coeff k = ∑ m ∈ P.support,
      if m 1 = k then Polynomial.monomial (m 0) (P.coeff m) else 0 := by
  conv_lhs => rw [mvpolyPolyMvpolyDef_302, P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_intCast, Int.cast_id,
    Polynomial.C_mul_X_pow_eq_monomial]
  simp only [eq_comm]

theorem mvpoly_poly_supp_mem_lem_14 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] P).coeff k =
      ∑ m ∈ P.support, if m 1 = k then (P.coeff m : ℚ) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem tot_deg_le_of_mvpoly_poly_lem_88 (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem polynomial_rings_eq_lem_5480 (m : Fin 2 →₀ ℕ) (D : ℕ) (h1 : m 1 = D) (h : m 0 + m 1 ≤ D) :
    m = Finsupp.single 1 D := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply, Fin.one_eq_zero_iff]
    simp
    omega
  · simp [h1]

theorem poly_coeff_ne_zero_of_mvpoly_lem_6 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    1 ≤ Ψ.totalDegree ∧ Ψ.totalDegree ≤ n ∧ (mvpolyPolyMvpolyDef_302 Ψ).natDegree = Ψ.totalDegree ∧
      Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 ∧
      (mvpolyPolyMvpolyDef_302 Ψ).leadingCoeff = Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
  have hirr := h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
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
    rw [mvpoly_poly_supp_mem_lem_14, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
    · intro m hm coeff_ne_zero_of_val_lem
      rw [if_neg]
      intro h1
      apply coeff_ne_zero_of_val_lem
      apply polynomial_rings_eq_lem_5480 m _ h1
      apply tot_deg_le_of_mvpoly_poly_lem_88
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_homogeneousComponent] at hm
      intro h0
      apply hm
      simp [h0]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have h_le_hyp_2628 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) ≠ 0 := by
    rw [← htop]
    have coeff_ne_zero_of_val_lem : top Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinf
      omega
    have := Polynomial.leadingCoeff_ne_zero.mpr coeff_ne_zero_of_val_lem
    rwa [Polynomial.leadingCoeff, hinf] at this
  have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by exact_mod_cast h_le_hyp_2628
  have h_mem_hyp_2138 : (mvpolyPolyMvpolyDef_302 Ψ).coeff Ψ.totalDegree =
      Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
    rw [poly_supp_mem_of_mvpoly_lem_2, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp)]
      simp
    · intro m hm coeff_ne_zero_of_val_lem
      rw [if_neg]
      intro h1
      exact coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_5480 m _ h1 (tot_deg_le_of_mvpoly_poly_lem_88 Ψ m hm))
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hyk : ∀ k, Ψ.totalDegree < k → (mvpolyPolyMvpolyDef_302 Ψ).coeff k = 0 := by
    intro k hk
    rw [poly_supp_mem_of_mvpoly_lem_2]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    have := tot_deg_le_of_mvpoly_poly_lem_88 Ψ m hm
    omega
  have log_height_abs_le_lem : (mvpolyPolyMvpolyDef_302 Ψ).natDegree = Ψ.totalDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hyk
    · rw [h_mem_hyp_2138]
      exact Polynomial.C_ne_zero.mpr hc
  refine ⟨hD1, h.size.1.1, log_height_abs_le_lem, hc, ?_⟩
  rw [Polynomial.leadingCoeff, log_height_abs_le_lem, h_mem_hyp_2138]

theorem poly_eq_zero_of_mvpoly_lem_10 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (x y : ℂ) (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0) (hl : matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = 0) :
    Polynomial.aeval x (mvpolyPolySuppDef_62 Ψ c i) = 0 := by
  have hl' : ((c i 0 : ℤ) : ℂ) + (c i 1 : ℂ) * x +
      (c i 2 : ℂ) * y = 0 := by
    simpa [matrix_linear_prop_of_mvpoly_poly_lem_16] using hl
  unfold mvpolyPolySuppDef_62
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

theorem mvpoly_poly_eq_lem_312 : ∃ e : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ),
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

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_12 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) : mvpolyPolyDerivDef_72 Ψ ≠ 0 := by
  obtain ⟨-, -, -, hc0, hlc⟩ := poly_coeff_ne_zero_of_mvpoly_lem_6 n Ψ c s b x₀ y₀ h
  obtain ⟨e, he⟩ := mvpoly_poly_eq_lem_312
  let φ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ : Function.Injective φ := Polynomial.map_injective _ Int.cast_injective
  have hPQ : (mvpolyPolyMvpolyDef_302 Ψ).map φ = e (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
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
  have hirr : Irreducible ((mvpolyPolyMvpolyDef_302 Ψ).map φ) := by
    rw [hPQ]; exact (MulEquiv.irreducible_iff e).2 h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  have hprim : ((mvpolyPolyMvpolyDef_302 Ψ).map φ).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr ((mvpolyPolyMvpolyDef_302 Ψ).map φ).natDegree
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_map_of_injective hφ, hlc] at h1
    refine isUnit_of_dvd_unit h1 ?_
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hq : ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc0
    exact Polynomial.isUnit_C.2 hq.isUnit
  have h_irred_hyp_78 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 hirr
  let ι : Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp φ
  have hι : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hφ
  rw [Polynomial.map_map] at h_irred_hyp_78
  have hsep : ((mvpolyPolyMvpolyDef_302 Ψ).map ι).Separable := h_irred_hyp_78.separable
  have coeff_ne_zero_of_val_lem := Polynomial.resultant_ne_zero _ _ hsep
  rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.natDegree_map_eq_of_injective hι, Polynomial.resultant_map_map] at coeff_ne_zero_of_val_lem
  intro h0
  apply coeff_ne_zero_of_val_lem
  unfold mvpolyPolyDerivDef_72 at h0
  rw [h0, map_zero]

theorem poly_coeff_eq_lem_50 (u v : ℤ) (a b k : ℕ) (hk : a + b ≤ k) :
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

theorem tot_deg_le_of_mvpoly_poly_lem_272 (Ψ : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ Ψ.support) :
    m 0 + m 1 ≤ Ψ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this

theorem supp_coeff_mem_of_mvpoly_poly_lem_26 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (norm_le_lem_26 : c i 2 ≠ 0) :
    (mvpolyPolySuppDef_62 Ψ c i).coeff Ψ.totalDegree = ∑ m ∈ Ψ.support,
      Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1) *
        (if m 0 + m 1 = Ψ.totalDegree then (-c i 1) ^ m 1 else 0) := by
  unfold mvpolyPolySuppDef_62
  rw [if_neg norm_le_lem_26, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
      (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
      Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1) =
      Polynomial.C (Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1)) *
        (Polynomial.X ^ (m 0) *
          (Polynomial.C (-c i 1) * Polynomial.X + Polynomial.C (-c i 0)) ^ (m 1)) := by
    simp only [map_mul, map_pow, map_neg]; ring
  rw [e, Polynomial.coeff_C_mul, poly_coeff_eq_lem_50 _ _ _ _ _ (tot_deg_le_of_mvpoly_poly_lem_272 Ψ m hm)]

theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_14 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (norm_le_lem_26 : c i 2 ≠ 0) :
    (((mvpolyPolySuppDef_62 Ψ c i).coeff Ψ.totalDegree : ℤ) : ℚ) =
      (c i 2 : ℚ) ^ Ψ.totalDegree * (top Ψ).eval (-(c i 1 : ℚ) / c i 2) := by
  have h_ne_zero_hyp_374 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast norm_le_lem_26
  rw [supp_coeff_mem_of_mvpoly_poly_lem_26 Ψ c i norm_le_lem_26]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.eval_finsetSum, Finset.sum_filter,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := tot_deg_le_of_mvpoly_poly_lem_272 Ψ m hm
  have IsPolyCoeffNatDegLePred6 : m.degree = m 0 + m 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [IsPolyCoeffNatDegLePred6, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  split_ifs with h_le_hyp_6494
  · obtain ⟨k, hk⟩ : ∃ k, Ψ.totalDegree = k + m 1 := ⟨Ψ.totalDegree - m 1, by omega⟩
    simp
    rw [hk, Nat.add_sub_cancel, pow_add, div_pow]
    field_simp
  · simp

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_16 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    mvpolyPolySuppDef_62 Ψ c i ≠ 0 := by
  obtain ⟨hD1, -, -, -, -⟩ := poly_coeff_ne_zero_of_mvpoly_lem_6 n Ψ c s b x₀ y₀ h
  have hcop := h.inf.2.2 i
  have htop := h.inf.1
  by_cases norm_le_lem_26 : c i 2 = 0
  · have hc1 : c i 1 ≠ 0 := by
      intro hc1
      have h0 : matrix_linear_prop_of_mvpoly_poly_lem_16 c (0 : Polynomial ℚ) 1 Polynomial.X i = 0 := by
        simp [matrix_linear_prop_of_mvpoly_poly_lem_16, hc1, norm_le_lem_26]
      rw [h0, isCoprime_zero_right] at hcop
      have := Polynomial.natDegree_eq_zero_of_isUnit hcop
      omega
    unfold mvpolyPolySuppDef_62
    rw [if_pos norm_le_lem_26]
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
    simp at this
    exact hc1 this
  · have h_ne_zero_hyp_374 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast norm_le_lem_26
    have matrixLinearDef_1242 : (matrix_linear_prop_of_mvpoly_poly_lem_16 c (0 : Polynomial ℚ) 1 Polynomial.X i).eval (-(c i 1 : ℚ) / c i 2) = 0 := by
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
      field_simp
      ring
    have matrix_linear_mem_lem_1702 : (top Ψ).eval (-(c i 1 : ℚ) / c i 2) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval   (-(c i 1 : ℚ) / c i 2)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, matrixLinearDef_1242, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact zero_ne_one this
    have h_step_hyp_40776 := coeff_tot_deg_eq_of_mvpoly_poly_lem_14 Ψ c i         norm_le_lem_26
    intro h0
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at h_step_hyp_40776
    exact (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_374) matrix_linear_mem_lem_1702) h_step_hyp_40776.symm

theorem coeff_abs_mem_of_poly_supp_lem_2 (p : Polynomial ℤ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    sum_le_lem_8 p = ∑ i ∈ S, |p.coeff i| := by
  unfold sum_le_lem_8
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem mvpoly_poly_supp_mem_lem_6 (k : ℕ) (a : ℤ) : sum_le_lem_8 (Polynomial.monomial k a) = |a| := by
  rw [coeff_abs_mem_of_poly_supp_lem_2 _ {k} (Polynomial.support_monomial_subset k a)]
  simp

theorem poly_supp_mem_of_mvpoly_lem_16 (Ψ : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolyMvpolyDef_302 Ψ = ∑ m ∈ Ψ.support,
      Polynomial.C (Polynomial.monomial (m 0) (Ψ.coeff m)) * Polynomial.X ^ (m 1) := by
  unfold mvpolyPolyMvpolyDef_302
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  rw [← mul_assoc]
  congr 2

theorem poly_supp_mem_of_mvpoly_lem_4 (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) :
    (mvpolyPolyMvpolyDef_302 Ψ).coeff j = ∑ m ∈ Ψ.support,
      if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0 := by
  rw [poly_supp_mem_of_mvpoly_lem_16, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]

theorem coeff_nat_deg_le_of_mvpoly_poly_lem_18 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : Bounded2 n Ψ)
    (j : ℕ) : sum_le_lem_8 ((mvpolyPolyMvpolyDef_302 Ψ).coeff j) ≤ 2 ^ n ∧ ((mvpolyPolyMvpolyDef_302 Ψ).coeff j).natDegree ≤ n := by
  rw [poly_supp_mem_of_mvpoly_lem_4]
  constructor
  · refine (Finset.le_sum_of_subadditive sum_le_lem_8 (by simp [sum_le_lem_8]) (fun p q => (polynomial_rings_le_of_poly_lem_12 p q).1)
      _ _).trans ?_
    calc ∑ m ∈ Ψ.support,
          sum_le_lem_8 (if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0)
        ≤ ∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℤ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · rw [mvpoly_poly_supp_mem_lem_6, Int.abs_eq_natAbs]
          · simp [sum_le_lem_8]
      _ ≤ 2 ^ n := by exact_mod_cast hb.2
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hb.1)
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      omega
    · simp

theorem poly_deriv_le_of_mvpoly_lem_8 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : Bounded2 n Ψ)
    (hd : (mvpolyPolyMvpolyDef_302 Ψ).natDegree ≤ n) (j : ℕ) :
    sum_le_lem_8 ((Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ)).coeff j) ≤ ((n * 2 ^ n : ℕ) : ℤ) ∧
      ((Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ)).coeff j).natDegree ≤ n := by
  rw [Polynomial.coeff_derivative]
  obtain ⟨h1, h2⟩ := coeff_nat_deg_le_of_mvpoly_poly_lem_18 n Ψ hb (j + 1)
  by_cases hj : j + 1 ≤ n
  · have e : ((j : Polynomial ℤ) + 1) = Polynomial.monomial 0 ((j + 1 : ℕ) : ℤ) := by
      rw [Polynomial.monomial_zero_left]; simp
    rw [e]
    constructor
    · refine ((polynomial_rings_le_of_poly_lem_12 _ _).2.1).trans ?_
      rw [mvpoly_poly_supp_mem_lem_6, abs_of_nonneg (by positivity)]
      have : ((j + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hj
      push_cast
      nlinarith [abs_le_lem_658 ((mvpolyPolyMvpolyDef_302 Ψ).coeff (j + 1))]
    · rw [Polynomial.monomial_zero_left]
      exact (Polynomial.natDegree_mul_C_le _ _).trans h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp [sum_le_lem_8]

theorem poly_coeff_exists_lem_8 (f g : Polynomial (Polynomial ℤ)) (m k : ℕ)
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

theorem polynomial_rings_le_lem_1014 (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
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

theorem nat_deg_le_of_mvpoly_poly_lem_50 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    (mvpolyPolyDerivDef_72 Ψ).natDegree ≤ 2 * n ^ 2 ∧ sum_le_lem_8 (mvpolyPolyDerivDef_72 Ψ) ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_exists_hyp_264, IsPolyCoeffNatDegLePred6, -, -⟩ := poly_coeff_ne_zero_of_mvpoly_lem_6 n Ψ c s b x₀ y₀ h
  have hb := h.size.1
  have hn : 1 ≤ n := hD1.trans h_exists_hyp_264
  have h_eq_hyp_4996 : (mvpolyPolyMvpolyDef_302 Ψ).natDegree ≤ n := IsPolyCoeffNatDegLePred6 ▸ h_exists_hyp_264
  have h_step_hyp_19510 := Polynomial.natDegree_derivative_le (mvpolyPolyMvpolyDef_302 Ψ)
  have h_step_hyp_1538 : ∀ i j, sum_le_lem_8 (Polynomial.sylvester (mvpolyPolyMvpolyDef_302 Ψ) (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ))
      (mvpolyPolyMvpolyDef_302 Ψ).natDegree (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ)).natDegree i j) ≤ n * 2 ^ n ∧
      (Polynomial.sylvester (mvpolyPolyMvpolyDef_302 Ψ) (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ))
      (mvpolyPolyMvpolyDef_302 Ψ).natDegree (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ)).natDegree i j).natDegree ≤ n := by
    intro i j
    rcases poly_coeff_exists_lem_8 (mvpolyPolyMvpolyDef_302 Ψ) (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ)) _ _ i j
      with e | ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]
    · simp [sum_le_lem_8]
    · obtain ⟨h1, h2⟩ := coeff_nat_deg_le_of_mvpoly_poly_lem_18 n Ψ hb t
      refine ⟨h1.trans ?_, h2⟩
      exact_mod_cast Nat.le_mul_of_pos_left _ hn
    · exact_mod_cast poly_deriv_le_of_mvpoly_lem_8 n Ψ hb h_eq_hyp_4996 t
  obtain ⟨h_step_hyp_29404, h_matrix_det_eq_hyp_2⟩ := det_nat_deg_le_of_poly_matrix_lem_4 _ (n * 2 ^ n) n _ h_step_hyp_1538
  have hk : (mvpolyPolyMvpolyDef_302 Ψ).natDegree + (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ)).natDegree ≤ 2 * n := by
    omega
  unfold mvpolyPolyDerivDef_72 Polynomial.resultant
  constructor
  · refine h_matrix_det_eq_hyp_2.trans ?_
    calc _ ≤ 2 * n * n := Nat.mul_le_mul_right _ hk
      _ = 2 * n ^ 2 := by ring
  · refine h_step_hyp_29404.trans ?_
    exact_mod_cast polynomial_rings_le_lem_1014 n _ hn hk

theorem coeff_abs_mem_of_poly_supp_lem_4 (p : Polynomial ℤ) (t : Finset ℕ) (ht : p.support ⊆ t) :
    sum_le_lem_8 p = ∑ j ∈ t, |p.coeff j| := by
  unfold sum_le_lem_8
  refine Finset.sum_subset ht fun x _ hx => ?_
  rw [Polynomial.notMem_support_iff.mp hx, abs_zero]

theorem poly_supp_abs_eq_lem (a : ℤ) : sum_le_lem_8 (Polynomial.C a) = |a| := by
  rw [coeff_abs_mem_of_poly_supp_lem_4 _ {0} (Polynomial.support_C_subset a)]
  simp

theorem poly_supp_le_lem_2 (k : ℕ) : sum_le_lem_8 ((Polynomial.X : Polynomial ℤ) ^ k) = 1 := by
  rw [coeff_abs_mem_of_poly_supp_lem_4 _ {k} (Polynomial.support_X_pow k).le]
  simp

theorem polynomial_rings_le_of_poly_lem_4 (p q : Polynomial ℤ) (B C : ℤ) (hp : sum_le_lem_8 p ≤ B) (hq : sum_le_lem_8 q ≤ C) :
    sum_le_lem_8 (p * q) ≤ B * C :=
  (polynomial_rings_le_of_poly_lem_12 p q).2.1.trans (mul_le_mul hp hq (abs_le_lem_658 q) ((abs_le_lem_658 p).trans hp))

theorem poly_abs_le_lem_12 (p : Polynomial ℤ) (k : ℕ) : sum_le_lem_8 (p ^ k) ≤ sum_le_lem_8 p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, poly_supp_abs_eq_lem, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact polynomial_rings_le_of_poly_lem_4 _ _ _ _ ih le_rfl

theorem polynomial_rings_le_lem_290 (n D m : ℕ) (hm : m ≤ D) (hD : D ≤ n) :
    (n + 1) * m + n * (D - m) ≤ n ^ 2 + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : n * (m + k) ≤ n * n := Nat.mul_le_mul_left n hD
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem nat_deg_le_of_mvpoly_poly_lem_34 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    (mvpolyPolySuppDef_62 Ψ c i).natDegree ≤ n ∧ sum_le_lem_8 (mvpolyPolySuppDef_62 Ψ c i) ≤ 2 ^ (n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_exists_hyp_264, -, -, -⟩ := poly_coeff_ne_zero_of_mvpoly_lem_6 n Ψ c s b x₀ y₀ h
  have hc : ∀ j, |c i j| ≤ 2 ^ n := fun j => by
    have := h.size.2 i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have matrixLinearDef_1242 : sum_le_lem_8 (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X) ≤ 2 ^ (n + 1) := by
    calc _ ≤ sum_le_lem_8 (Polynomial.C (c i 0)) + sum_le_lem_8 (Polynomial.C (c i 1) * Polynomial.X) :=
          (polynomial_rings_le_of_poly_lem_12 _ _).1
      _ ≤ 2 ^ n + 2 ^ n * 1 := by
          refine add_le_add ((poly_supp_abs_eq_lem _).le.trans (hc 0)) (polynomial_rings_le_of_poly_lem_4 _ _ _ _
            ((poly_supp_abs_eq_lem _).le.trans (hc 1)) ?_)
          rw [← pow_one (Polynomial.X : Polynomial ℤ), poly_supp_le_lem_2]
      _ = 2 ^ (n + 1) := by ring
  have hdl : (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  unfold mvpolyPolySuppDef_62
  split_ifs with h2
  · refine ⟨hdl.trans hD1 |>.trans h_exists_hyp_264, matrixLinearDef_1242.trans ?_⟩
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
    · have log_height_finrank_log_le_lem_8 : ∑ m ∈ Ψ.support, |Ψ.coeff m| ≤ 2 ^ n := by
        have := h.size.1.2
        simp only [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc _ ≤ ∑ m ∈ Ψ.support, sum_le_lem_8 (Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
              (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
              Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) :=
            Finset.le_sum_of_subadditive sum_le_lem_8 (by simp [sum_le_lem_8]) (fun p q => (polynomial_rings_le_of_poly_lem_12 p q).1) _ _
        _ ≤ ∑ m ∈ Ψ.support, |Ψ.coeff m| * 2 ^ (n ^ 2 + n) := Finset.sum_le_sum fun m hm => ?_
        _ = (∑ m ∈ Ψ.support, |Ψ.coeff m|) * 2 ^ (n ^ 2 + n) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ n * 2 ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right log_height_finrank_log_le_lem_8 (by positivity)
        _ = 2 ^ (n ^ 2 + 2 * n) := by rw [← pow_add]; ring_nf
      have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      have hL : sum_le_lem_8 (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ≤
          2 ^ (n + 1) := by
        rw [(polynomial_rings_le_of_poly_lem_12 _ 0).2.2]
        exact matrixLinearDef_1242
      have ht := polynomial_rings_le_of_poly_lem_4 _ _ _ _ (polynomial_rings_le_of_poly_lem_4 _ _ _ _
        (polynomial_rings_le_of_poly_lem_4 _ _ _ _ (poly_supp_abs_eq_lem (Ψ.coeff m)).le (poly_supp_le_lem_2 (m 0)).le)
        ((poly_abs_le_lem_12 _ (m 1)).trans (pow_le_pow_left₀ (abs_le_lem_658 _) hL (m 1))))
        ((poly_abs_le_lem_12 _ (Ψ.totalDegree - m 1)).trans
          (pow_le_pow_left₀ (abs_le_lem_658 _) ((poly_supp_abs_eq_lem _).le.trans (hc 2)) _))
      refine ht.trans ?_
      rw [mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by have := polynomial_rings_le_lem_290 n Ψ.totalDegree (m 1) (by omega) h_exists_hyp_264; linarith))
        (abs_nonneg _)

theorem polynomial_rings_eq_zero_of_poly_nat_deg_lem {K : Type} [CommRing K] (φ : Polynomial ℤ →+* K) (y : K)
    (P Q : Polynomial (Polynomial ℤ)) (hP0 : P.natDegree ≠ 0) (hP : P.eval₂ φ y = 0)
    (hQ : Q.eval₂ φ y = 0) : φ (P.resultant Q) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (m := P.natDegree) (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hP0)
  have := congrArg (Polynomial.eval₂ φ y) hpq
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP, hQ, zero_mul, add_zero,
    Polynomial.eval₂_C] at this
  exact this.symm

theorem poly_eq_zero_of_mvpoly_lem (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    {κ : Type} [Field κ] (s : Fin 4 → κ) (b x₀ y₀ : κ)
    (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (x y : ℂ)
    (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0)
    (hc : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = 0) :
    Polynomial.aeval x (polyProdMvpolyDef Ψ c) = 0 := by
  obtain ⟨hD1, -, IsPolyCoeffNatDegLePred6, -, -⟩ := poly_coeff_ne_zero_of_mvpoly_lem_6 n Ψ c s b x₀ y₀ h
  unfold polyProdMvpolyDef
  rw [map_mul]
  rcases hc with hc | ⟨i, hi⟩
  · have e1 := (mvpoly_poly_deriv_eq_lem_56 _ Ψ x y).1
    have e2 := (mvpoly_poly_deriv_eq_lem_56 _ (pderiv 1 Ψ) x y).1
    rw [(mvpoly_poly_deriv_eq_lem_56 _ Ψ x y).2] at e2
    have h1 := polynomial_rings_eq_zero_of_poly_nat_deg_lem (Polynomial.eval₂RingHom (Int.castRingHom (ℂ)) x) y
      (mvpolyPolyMvpolyDef_302 Ψ) (Polynomial.derivative (mvpolyPolyMvpolyDef_302 Ψ)) (by rw [IsPolyCoeffNatDegLePred6]; omega) (by rw [← e1]; exact hΨ)
      (by rw [← e2]; exact hc)
    have h2 : Polynomial.aeval x (mvpolyPolyDerivDef_72 Ψ) = 0 := by
      have e : algebraMap ℤ (ℂ) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, e]; exact h1
    rw [h2, zero_mul]
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (poly_eq_zero_of_mvpoly_lem_10 Ψ c i x y hΨ hi), mul_zero]

theorem nat_deg_le_of_mvpoly_poly_lem_20 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    (polyProdMvpolyDef Ψ c).natDegree ≤ 2 * n ^ 2 + 4 * n ∧ sum_le_lem_8 (polyProdMvpolyDef Ψ c) ≤ 2 ^ (10 * n ^ 2 + 10 * n) := by
  obtain ⟨hd, hl⟩ := nat_deg_le_of_mvpoly_poly_lem_50 n Ψ c s b x₀ y₀ h
  have hk := fun i => nat_deg_le_of_mvpoly_poly_lem_34 n Ψ c s b x₀ y₀ h i
  have m := fun p q => (polynomial_rings_le_of_poly_lem_12 p q).2.1
  unfold polyProdMvpolyDef
  rw [Fin.prod_univ_four]
  constructor
  · have e0 := Polynomial.natDegree_mul_le (p := mvpolyPolyDerivDef_72 Ψ)
      (q := mvpolyPolySuppDef_62 Ψ c 0 * mvpolyPolySuppDef_62 Ψ c 1 * mvpolyPolySuppDef_62 Ψ c 2 * mvpolyPolySuppDef_62 Ψ c 3)
    have e1 := Polynomial.natDegree_mul_le
      (p := mvpolyPolySuppDef_62 Ψ c 0 * mvpolyPolySuppDef_62 Ψ c 1 * mvpolyPolySuppDef_62 Ψ c 2) (q := mvpolyPolySuppDef_62 Ψ c 3)
    have e2 := Polynomial.natDegree_mul_le
      (p := mvpolyPolySuppDef_62 Ψ c 0 * mvpolyPolySuppDef_62 Ψ c 1) (q := mvpolyPolySuppDef_62 Ψ c 2)
    have matrix_linear_eq_lem_9940 := Polynomial.natDegree_mul_le (p := mvpolyPolySuppDef_62 Ψ c 0) (q := mvpolyPolySuppDef_62 Ψ c 1)
    have := (hk 0).1; have := (hk 1).1; have := (hk 2).1; have := (hk 3).1
    omega
  · have matrix_linear_mem_lem_996 := (m _ _).trans (mul_le_mul (hk 0).2 (hk 1).2 (abs_le_lem_658 _) (by positivity))
    have h_eq_hyp_2128 := (m _ _).trans (mul_le_mul matrix_linear_mem_lem_996 (hk 2).2 (abs_le_lem_658 _) (by positivity))
    have h_eq_hyp_7268 := (m _ _).trans (mul_le_mul h_eq_hyp_2128 (hk 3).2 (abs_le_lem_658 _) (by positivity))
    refine ((m _ _).trans (mul_le_mul hl h_eq_hyp_7268 (abs_le_lem_658 _) (by positivity))).trans (le_of_eq ?_)
    simp only [← pow_add]
    ring_nf

end ArtinGaloisNs1144
theorem ArtinGaloisNs1144 : MatrixLinearNs118 := by
  intro F _ _ n Ψ c s b x₀ y₀ h
  obtain ⟨hD1, h_exists_hyp_264, -, -, -⟩ := ArtinGaloisNs1144.poly_coeff_ne_zero_of_mvpoly_lem_6 n Ψ c s b x₀ y₀ h
  have h_ne_zero_hyp_280 : ArtinGaloisNs1144.polyProdMvpolyDef Ψ c ≠ 0 := by
    unfold ArtinGaloisNs1144.polyProdMvpolyDef
    refine mul_ne_zero (ArtinGaloisNs1144.polynomial_rings_ne_zero_of_mvpoly_poly_lem_12 n Ψ c s b x₀ y₀ h) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ArtinGaloisNs1144.polynomial_rings_ne_zero_of_mvpoly_poly_lem_16 n Ψ c s b x₀ y₀ h i
  obtain ⟨IsPolyCoeffNatDegLePred6, val_fld_1682⟩ := ArtinGaloisNs1144.nat_deg_le_of_mvpoly_poly_lem_20 n Ψ c s b x₀ y₀ h
  obtain ⟨f, hsep, hdvd, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := ArtinGaloisNs1144.poly_eq_zero_of_separable_lem _ h_ne_zero_hyp_280
  have h_step_hyp_35008 : f.natDegree ≤ 2 * n ^ 2 + 4 * n :=
    (Polynomial.natDegree_le_of_dvd hdvd h_ne_zero_hyp_280).trans IsPolyCoeffNatDegLePred6
  have hn : 1 ≤ n := hD1.trans h_exists_hyp_264
  refine ⟨f, ⟨hsep, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i
    have h1 := ArtinGaloisNs1144.coeff_nat_deg_le_of_poly_lem_46 f _ hdvd h_ne_zero_hyp_280 i
    have h2 : (2 : ℤ) ^ f.natDegree ≤ 2 ^ (2 * n ^ 2 + 4 * n) :=
      pow_le_pow_right₀ (by norm_num) h_step_hyp_35008
    calc |f.coeff i| ≤ 2 ^ f.natDegree * ArtinGaloisNs1144.sum_le_lem_8 (ArtinGaloisNs1144.polyProdMvpolyDef Ψ c) := h1
      _ ≤ 2 ^ (2 * n ^ 2 + 4 * n) * 2 ^ (10 * n ^ 2 + 10 * n) :=
        mul_le_mul h2 val_fld_1682 (ArtinGaloisNs1144.abs_le_lem_658 _) (by positivity)
      _ = 2 ^ (12 * n ^ 2 + 14 * n) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((5 * n + 5) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((coreArithmeticDef_438 n : ℕ) : ℤ) := by simp [coreArithmeticDef_438]
  · intro x y hΨ hc
    have e : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
    have h_le_hyp_12496 : MvPolynomial.aeval ![x, y] Ψ = 0 := by
      rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map]; exact hΨ
    have hc' : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = 0 := by
      rcases hc with hc | hc
      · left
        rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]
        exact hc
      · exact Or.inr hc
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 x (ArtinGaloisNs1144.poly_eq_zero_of_mvpoly_lem n Ψ c s b x₀ y₀ h x y h_le_hyp_12496 hc')

end Arithmetic2.LevelSeven.Field
