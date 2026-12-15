import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNormNs2
open NumberField Module MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def IsPolynomialRingsLePred168 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

lemma card_le_lem_104 {k : ℕ} {μ : Fin r →₀ ℕ} (h : ∀ i, μ i ≤ k) : μ ∈ IsPolynomialRingsLePred168 r k := by
  refine Finset.mem_image.2 ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

lemma card_deg_sum_le_lem (k : ℕ) : (IsPolynomialRingsLePred168 r k).card ≤ (k + 1) ^ r := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

lemma deg_sum_eq_zero_lem (μ : Fin r →₀ ℕ) : μ.degree = ∑ i, μ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)

private lemma polynomial_rings_eq_zero_lem_232 : house (0 : F) = 0 := by simp [house]

private lemma mvpoly_poly_exp_mem_lem_2 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1

private lemma exp_coeff_mem_of_mvpoly_poly_lem_6 (ℓ : ℝ) {η : MvPolynomial (Fin r) F} {S : Finset (Fin r →₀ ℕ)}
    (h : η.support ⊆ S) :
    expSuppCoeffDef ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold expSuppCoeffDef
  refine Finset.sum_subset h (fun μ _ hμ => ?_)
  rw [notMem_support_iff.mp hμ, polynomial_rings_eq_zero_lem_232, zero_mul]

lemma mvpoly_poly_exp_le_lem_16 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ expSuppCoeffDef ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

lemma exp_coeff_le_of_mvpoly_poly_lem_4 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (μ : Fin r →₀ ℕ) :
    house (η.coeff μ) * Real.exp (ℓ * μ.degree) ≤ expSuppCoeffDef ℓ η := by
  by_cases hμ : μ ∈ η.support
  · exact Finset.single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hμ
  · rw [notMem_support_iff.mp hμ, polynomial_rings_eq_zero_lem_232, zero_mul]
    exact mvpoly_poly_exp_le_lem_16 ℓ η

lemma witt_subspace_le_of_mvpoly_poly_lem_36 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (η + η') ≤ expSuppCoeffDef ℓ η + expSuppCoeffDef ℓ η' := by
  classical
  rw [exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (support_add (p := η) (q := η')),
    exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (Finset.subset_union_left (s₁ := η.support) (s₂ := η'.support)),
    exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (Finset.subset_union_right (s₁ := η.support) (s₂ := η'.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

lemma mvpoly_poly_supp_le_lem_138 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : expSuppCoeffDef ℓ (-η) = expSuppCoeffDef ℓ η := by
  unfold expSuppCoeffDef
  rw [support_neg]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_neg]
  congr 1
  simp [house]

lemma witt_subspace_le_of_mvpoly_poly_lem_28 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (η - η') ≤ expSuppCoeffDef ℓ η + expSuppCoeffDef ℓ η' := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_le_lem_138 ℓ η']
  exact witt_subspace_le_of_mvpoly_poly_lem_36 ℓ η (-η')

private lemma mvpoly_poly_eq_zero_lem_150 (ℓ : ℝ) : expSuppCoeffDef ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [expSuppCoeffDef]

lemma sum_le_of_mvpoly_poly_lem_66 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, expSuppCoeffDef ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mvpoly_poly_eq_zero_lem_150]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (witt_subspace_le_of_mvpoly_poly_lem_36 ℓ _ _).trans (add_le_add le_rfl ih)

lemma exp_deg_le_lem_2 (ℓ : ℝ) (μ : Fin r →₀ ℕ) (x : F) :
    expSuppCoeffDef ℓ (monomial μ x) ≤ house x * Real.exp (ℓ * μ.degree) := by
  classical
  rw [exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (support_monomial_subset (s := μ) (a := x)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]

lemma mvpoly_poly_le_lem_274 (ℓ : ℝ) (x : F) : expSuppCoeffDef ℓ (C x : MvPolynomial (Fin r) F) ≤ house x := by
  rw [C_apply]
  refine (exp_deg_le_lem_2 ℓ 0 x).trans ?_
  simp

lemma mvpoly_poly_le_lem_68 (ℓ : ℝ) : expSuppCoeffDef ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have := mvpoly_poly_le_lem_274 (r := r) ℓ (1 : F)
  rw [mvpoly_poly_exp_mem_lem_2] at this
  simpa using this

lemma mvpoly_poly_exp_le_lem (ℓ : ℝ) (i : Fin r) : expSuppCoeffDef ℓ (X i : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
  have := exp_deg_le_lem_2 (r := r) ℓ (Finsupp.single i 1) (1 : F)
  rw [mvpoly_poly_exp_mem_lem_2, one_mul] at this
  simpa [X, Finsupp.degree_single] using this

lemma witt_subspace_le_of_mvpoly_poly_lem_4 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (η * η') ≤ expSuppCoeffDef ℓ η * expSuppCoeffDef ℓ η' := by
  classical
  have h : η * η' = ∑ a ∈ η.support, ∑ b ∈ η'.support, monomial (a + b) (η.coeff a * η'.coeff b)
      := by
    conv_lhs => rw [as_sum η, as_sum η']
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [h]
  refine (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans ?_
  unfold expSuppCoeffDef
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (exp_deg_le_lem_2 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  have h1 := house_mul_le (η.coeff a) (η'.coeff b)
  have h2 := Real.exp_pos (ℓ * a.degree)
  have h3 := Real.exp_pos (ℓ * b.degree)
  calc house (η.coeff a * η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ * b.degree))
      ≤ house (η.coeff a) * house (η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ *
          b.degree)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

lemma witt_subspace_le_of_mvpoly_poly_lem_76 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (k : ℕ) :
    expSuppCoeffDef ℓ (η ^ k) ≤ expSuppCoeffDef ℓ η ^ k := by
  induction k with
  | zero => simpa using mvpoly_poly_le_lem_68 (F := F) (r := r) ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (mvpoly_poly_exp_le_lem_16 ℓ η))

lemma polynomial_rings_le_of_mvpoly_poly_lem_28 (ℓ : ℝ) (x : F) (η : MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (C x * η) ≤ house x * expSuppCoeffDef ℓ η :=
  (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans (mul_le_mul_of_nonneg_right (mvpoly_poly_le_lem_274 ℓ x) (mvpoly_poly_exp_le_lem_16 ℓ η))

lemma polynomial_rings_le_of_mvpoly_poly_lem_150 (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) (hP : MatrixLinearTaylorNs2 ℓ k P
    B) :
    expSuppCoeffDef ℓ (map (Int.castRingHom F) P) ≤ (k + 1) ^ r * B := by
  classical
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hP.2 0)
  have hsub : (map (Int.castRingHom F) P).support ⊆ IsPolynomialRingsLePred168 r k := by
    intro μ hμ
    have hμ' : μ ∈ P.support := support_map_subset _ _ hμ
    exact card_le_lem_104 fun i => (monomial_le_degreeOf i hμ').trans (hP.1 i)
  rw [exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ hsub]
  calc ∑ μ ∈ IsPolynomialRingsLePred168 r k, house ((map (Int.castRingHom F) P).coeff μ) * Real.exp (ℓ * μ.degree)
      ≤ ∑ _μ ∈ IsPolynomialRingsLePred168 r k, B := Finset.sum_le_sum fun μ _ => by
        rw [coeff_map, eq_intCast, house_intCast]
        simpa [Int.cast_abs] using hP.2 μ
    _ = (IsPolynomialRingsLePred168 r k).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k + 1) ^ r * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast card_deg_sum_le_lem k

lemma prod_le_of_mvpoly_poly_lem (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (∏ i ∈ S, f i) ≤ ∏ i ∈ S, expSuppCoeffDef ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_68 (F := F) (r := r) ℓ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (mvpoly_poly_exp_le_lem_16 ℓ _))

lemma witt_subspace_le_of_mvpoly_poly_lem_60 (ℓ : ℝ) (R : MvPolynomial (Fin r) F) (g : Fin r → MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (aeval g R) ≤ ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, expSuppCoeffDef ℓ (g i) ^ ν i := by
  classical
  conv_lhs => rw [as_sum R]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine (polynomial_rings_le_of_mvpoly_poly_lem_28 ℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (prod_le_of_mvpoly_poly_lem ℓ _ _).trans (Finset.prod_le_prod₀ (fun i _ => mvpoly_poly_exp_le_lem_16 ℓ _)
    (fun i _ => witt_subspace_le_of_mvpoly_poly_lem_76 ℓ _ _))
end Norm

section ConvexMeasureNs280
variable {R : Type} [CommRing R] {r : ℕ}

def mvpolyPolyCoeffDef_28 (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico m (2 * m), x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : R)

private lemma mvpoly_poly_coeff_eq_zero_lem_36 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
    simp

private lemma coeff_eq_of_mvpoly_poly_lem_254 (μ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := by simp

lemma polynomial_rings_eq_lem_438 {S : Type} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (mvpolyPolyCoeffDef_28 m x) = mvpolyPolyCoeffDef_28 m (φ x) := by
  simp [mvpolyPolyCoeffDef_28, map_sum, map_mul, map_pow, map_sub, map_one, map_natCast]

lemma witt_subspace_prop_of_mvpoly_poly_lem_218 {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : MatrixLinearTaylorNs6 a f 0) (hg : MatrixLinearTaylorNs6 b g
    0) :
    MatrixLinearTaylorNs6 (a + b) (f * g) 0 := by
  classical
  intro μ hμ
  rw [coeff_mul, mvpoly_poly_coeff_eq_zero_lem_36]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hd : x.1.degree + x.2.degree = μ.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf x.1 h1, mvpoly_poly_coeff_eq_zero_lem_36, zero_mul]
  · have h2 : x.2.degree < b := by omega
    rw [hg x.2 h2, mvpoly_poly_coeff_eq_zero_lem_36,         mul_zero]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_122 {a : ℕ} {f : MvPolynomial (Fin r) R} (hf : MatrixLinearTaylorNs6 a f 0)
    (g : MvPolynomial (Fin r) R) : MatrixLinearTaylorNs6 a (f * g) 0 := by
  have h0 : MatrixLinearTaylorNs6 0 g 0 := fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  simpa using witt_subspace_prop_of_mvpoly_poly_lem_218 hf h0

private lemma sum_mem_of_mvpoly_poly_lem_38 {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ S, MatrixLinearTaylorNs6 a (f i) 0) : MatrixLinearTaylorNs6 a (∑ i ∈ S, f i) 0 := by
  intro μ hμ
  rw [coeff_sum, mvpoly_poly_coeff_eq_zero_lem_36]
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi μ hμ, mvpoly_poly_coeff_eq_zero_lem_36]

lemma polynomial_rings_prop_of_mvpoly_poly_lem_642 {f : MvPolynomial (Fin r) R} (hf : constantCoeff f = 0) (k : ℕ) : MatrixLinearTaylorNs6 k (f
    ^ k) 0 := by
  have h1 : MatrixLinearTaylorNs6 1 f 0 := by
    intro μ hμ
    have : μ.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff μ).mp this, ← constantCoeff_eq, hf, mvpoly_poly_coeff_eq_zero_lem_36]
  induction k with
  | zero => exact fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  | succ k ih => rw [pow_succ]; exact witt_subspace_prop_of_mvpoly_poly_lem_218 ih h1

lemma polynomial_rings_prop_of_mvpoly_poly_lem_148 (m : ℕ) {x : MvPolynomial (Fin r) R} (hx : constantCoeff x = 0)
    (g : MvPolynomial (Fin r) R) : MatrixLinearTaylorNs6 m (mvpolyPolyCoeffDef_28 m x * g) 0 := by
  rw [mvpolyPolyCoeffDef_28, Finset.sum_mul]
  apply sum_mem_of_mvpoly_poly_lem_38
  intro k hk
  have artin_galois_eq_lem_782 : m ≤ k := (Finset.mem_Ico.mp hk).1
  have deriv_coeff_nat_deg_le_lem_6 : x ^ k = x ^ m * x ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' artin_galois_eq_lem_782]
  rw [deriv_coeff_nat_deg_le_lem_6]
  have : x ^ m * x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial
      (Fin r) R) * g =
      x ^ m * (x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin
          r) R) * g) := by
    ring
  rw [this]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_122 (polynomial_rings_prop_of_mvpoly_poly_lem_642 hx m) _

lemma polynomial_rings_prop_of_mvpoly_poly_lem_806 (m : ℕ) (hm : 1 ≤ m) {x : MvPolynomial (Fin r) R} (hx :
    constantCoeff x = 1)
    (g : MvPolynomial (Fin r) R) : MatrixLinearTaylorNs6 m (mvpolyPolyCoeffDef_28 m x * g) g := by
  have hsplit : (1 : MvPolynomial (Fin r) R) = ∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) +
      mvpolyPolyCoeffDef_28 m x := by
    have h := add_pow x (1 - x) (2 * m - 1)
    rw [add_sub_cancel, one_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
    rw [mvpolyPolyCoeffDef_28, Finset.sum_range_add_sum_Ico
      (fun k => x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R))
      (by omega : m ≤ 2 * m)]
    exact h
  have hy : constantCoeff (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : MatrixLinearTaylorNs6 m ((∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g) 0
          := by
    rw [Finset.sum_mul]
    apply sum_mem_of_mvpoly_poly_lem_38
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have deriv_coeff_nat_deg_le_lem_6 : (1 - x) ^ (2 * m - 1 - k) = (1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m) := by
      rw [← pow_add]; congr 1; omega
    rw [deriv_coeff_nat_deg_le_lem_6]
    have : x ^ k * ((1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m)) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g = (1 - x) ^ m * (x ^ k *
        (1 - x) ^ (2 * m - 1 - k - m) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g) := by
            ring
    rw [this]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_122 (polynomial_rings_prop_of_mvpoly_poly_lem_642 hy m) _
  intro μ hμ
  have h := polynomial_rings_le_of_mvpoly_poly_lem_152 μ hμ
  have hg : g = (∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g +
      mvpolyPolyCoeffDef_28 m x * g := by
    rw [← add_mul, ← hsplit, one_mul]
  conv_rhs => rw [hg]
  rw [coeff_eq_of_mvpoly_poly_lem_254, h, mvpoly_poly_coeff_eq_zero_lem_36, zero_add]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1346 (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    constantCoeff (aeval (fun i => C (p i) + X i) f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X, map_add, constantCoeff_C, constantCoeff_X,
        add_zero]

lemma deg_le_of_mvpoly_poly_lem_10 (m : ℕ) {x : MvPolynomial (Fin r) R} (i : Fin r) (hx : x.degreeOf
    i ≤ 1) :
    (mvpolyPolyCoeffDef_28 m x).degreeOf i ≤ 2 * m - 1 := by
  classical
  have hsub : (1 - x).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i 1 x).trans ?_
    rw [← C_1, degreeOf_C]
    omega
  rw [mvpolyPolyCoeffDef_28, degreeOf_le_iff]
  intro μ hμ
  obtain ⟨k, hk, h_le_hyp_13728⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  have core_arithmetic_eq_lem_1694 : k < 2 * m := (Finset.mem_Ico.mp hk).2
  have h_abs_hyp_36 : (x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r)
      R)).degreeOf i
      ≤ 2 * m - 1 := by
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [← map_natCast C, degreeOf_C, add_zero]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 := (degreeOf_pow_le i x k).trans (Nat.mul_le_mul_left k hx)
    have h2 := (degreeOf_pow_le i (1 - x) (2 * m - 1 - k)).trans (Nat.mul_le_mul_left _ hsub)
    omega
  exact (monomial_le_degreeOf i h_le_hyp_13728).trans h_abs_hyp_36
end ConvexMeasureNs280

section Trace
variable {F : Type} [Field F] [NumberField F]

private lemma norm_le_lem_354 (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  have := Finset.le_sup' (f := fun φ : F →+* ℂ => ‖φ x‖₊) (Finset.mem_univ φ)
  exact_mod_cast this

lemma norm_prop_of_abs_sum_lem (x : F) : |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x)
  have h1 : |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ := by
    rw [Complex.norm_ratCast]
  rw [h1, show ((Algebra.trace ℚ F x : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F x) from rfl, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x := by
        gcongr with σ
        exact norm_le_lem_354 σ.toRingHom x
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ F ℂ, nsmul_eq_mul]

lemma finrank_abs_sum_exists_lem (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ => ‖φ (q : F)‖₊) ≤ ‖(q : ℂ)‖₊ := by
    apply Finset.sup'_le
    intro φ _
    rw [map_ratCast]
  have h2 : ((‖(q : ℂ)‖₊ : NNReal) : ℝ) = |(q : ℝ)| := by
    rw [coe_nnnorm, Complex.norm_ratCast]
  rw [← h2]
  exact_mod_cast this

lemma finrank_exists_of_sum_lem (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
  rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ)]
  rfl

open Classical in
lemma sum_eq_of_finrank_lem_2 (b b' : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (σ τ : F →ₐ[ℚ] ℂ) :
    ∑ i, τ (b' i) * σ (b i) = if τ = σ then 1 else 0 := by
  let M : Matrix (Fin (finrank ℚ F)) (F →ₐ[ℚ] ℂ) ℂ := Matrix.of fun i σ => σ (b' i)
  let N : Matrix (F →ₐ[ℚ] ℂ) (Fin (finrank ℚ F)) ℂ := Matrix.of fun σ j => σ (b j)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N, Matrix.of_apply]
    have := finrank_exists_of_sum_lem (F := F) (b' i * b j)
    simp only [map_mul] at this
    rw [← this, h i j]
    split_ifs <;> simp
  have e : Fin (finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ F ℂ])
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hMN
  have := congrFun (congrFun hNM σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [M, N, Matrix.of_apply] at this
  rw [show (∑ i, τ (b' i) * σ (b i)) = ∑ i, σ (b i) * τ (b' i) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, this]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp [hστ, Ne.symm hστ]

lemma discr_abs_le_lem_26 : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using this

lemma polynomial_rings_le_lem_424 : 0 ≤ logDef_62 F := by
  unfold logDef_62 finrankExpDef_4
  have h0 := discr_abs_le_lem_26 (F := F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp h0
  have : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) := by
    have : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  have := Real.log_nonneg this
  linarith

lemma log_le_lem_804 : 0 ≤ Real.log (finrankLogExpDef F) := by
  unfold finrankLogExpDef
  rw [Real.log_exp]
  positivity

lemma finrank_exp_le_lem : 2 ≤ zmod_eq_of_measurable_lem F := by
  unfold zmod_eq_of_measurable_lem; omega

lemma finrank_exp_le_lem_16 : (finrank ℚ F : ℝ) ≤ Real.exp (zmod_eq_of_measurable_lem F) := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ zmod_eq_of_measurable_lem F :=
    Nat.pow_le_pow_right (by norm_num) (by unfold zmod_eq_of_measurable_lem; omega)
  have h3 : (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ zmod_eq_of_measurable_lem F := by exact_mod_cast h1.trans h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ zmod_eq_of_measurable_lem F := h3
    _ ≤ Real.exp 1 ^ zmod_eq_of_measurable_lem F := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (zmod_eq_of_measurable_lem F) := by rw [← Real.exp_nat_mul, mul_one]
end Trace

end Arithmetic2.AllDegreesForm.PolynomialRingsNormNs2
