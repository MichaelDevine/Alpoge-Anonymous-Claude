import Proofs.WittSubspace.DMvpolyPolyDiscr

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section h_step_hyp_39726
variable {R : Type} [CommRing R]

def mvpolyPolyDef_462 : MvPolynomial (Fin 2) R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem mvpoly_poly_supp_mem_lem_82 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_964 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n := by
  rw [← mvpoly_poly_supp_mem_lem_82]
  exact hP (MvPolynomial.mem_support_iff.1 hm)

theorem supp_coeff_mem_of_mvpoly_poly_lem_60 (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvpolyPolyDef_462 P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  rw [mvpolyPolyDef_462, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
  rw [Polynomial.coeff_C_mul_X_pow]

theorem coeff_eq_of_mvpoly_poly_lem_30 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) : (mvpolyPolyDef_462 P).coeff (m 1) = P.coeff m := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_60]
  have key : ∀ b ∈ P.support, m 1 = b 1 → b = m := by
    intro b hb artin_galois_exists_lem_376
    have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP hb
    ext i
    fin_cases i <;> simp <;> omega
  by_cases hmem : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun b hb artin_galois_exists_lem_376 => if_neg fun h => artin_galois_exists_lem_376 (key b hb h))
      (fun h => absurd hmem h), if_pos rfl]
  · have h0 : P.coeff m = 0 := by
      by_contra h
      exact hmem (MvPolynomial.mem_support_iff.2 h)
    rw [h0]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with h
    · rw [key b hb h] at hb
      exact absurd hb hmem
    · rfl

theorem coeff_exists_of_mvpoly_poly_lem_30 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (k : ℕ) :
    ∃ m, (mvpolyPolyDef_462 P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have := coeff_eq_of_mvpoly_poly_lem_30 hP (Finsupp.single 0 (n - k) + Finsupp.single 1 k)
      (by simp; omega)
    simpa using this
  · rw [supp_coeff_mem_of_mvpoly_poly_lem_60]
    have h1 : P.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 k) = 0 := by
      by_contra h
      have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP (MvPolynomial.mem_support_iff.2 h)
      simp at this
      omega
    rw [h1]
    refine Finset.sum_eq_zero fun b hb => if_neg fun h => ?_
    have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP hb
    omega

theorem matrix_linear_eq_of_mvpoly_poly_lem_104 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : mvpolyPolyDef_462 P = mvpolyPolyDef_462 Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeff_eq_of_mvpoly_poly_lem_30 hP m hm, ← coeff_eq_of_mvpoly_poly_lem_30 hQ m hm, h]
  · have h1 : P.coeff m = 0 := by
      by_contra h'
      exact hm (polynomial_rings_eq_of_mvpoly_poly_lem_964 hP (MvPolynomial.mem_support_iff.2 h'))
    have h2 : Q.coeff m = 0 := by
      by_contra h'
      exact hm (polynomial_rings_eq_of_mvpoly_poly_lem_964 hQ (MvPolynomial.mem_support_iff.2 h'))
    rw [h1, h2]

theorem mvpoly_poly_coeff_eq_lem_52 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (mvpolyPolyDef_462 P).coeff n := by
  rw [MvPolynomial.eval_eq', supp_coeff_mem_of_mvpoly_poly_lem_60]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  by_cases h0 : m 0 = 0
  · rw [h0, pow_zero, mul_one, if_pos (by omega)]
  · rw [zero_pow h0, mul_zero, if_neg (by omega)]

theorem nat_deg_le_of_mvpoly_poly_lem_2 (P : MvPolynomial (Fin 2) R) :
    (mvpolyPolyDef_462 P).natDegree ≤ P.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [supp_coeff_mem_of_mvpoly_poly_lem_60]
  refine Finset.sum_eq_zero fun m hm => if_neg fun h => ?_
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
  omega

theorem mvpoly_poly_eq_lem_1586 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (mvpolyPolyDef_462 P).map f = mvpolyPolyDef_462 (MvPolynomial.map f P) := by
  have h : (Polynomial.mapRingHom f).comp mvpolyPolyDef_462 = mvpolyPolyDef_462.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyDef_462]
    · intro i
      fin_cases i <;> simp [mvpolyPolyDef_462]
  exact RingHom.congr_fun h P

end h_step_hyp_39726

section Homogenize
variable {K : Type} [Field K]

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_26 {Δ h : ArtinGaloisNs1316 K} {n : ℕ} (hΔ : Δ.IsHomogeneous n)
    (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) : h.totalDegree ≤ (mvpolyPolyDef_462 h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  have coeff_ne_zero_of_val_lem : h * q ≠ 0 := fun h0 => matrix_linear_le_lem_662 (by rw [h0, map_zero])
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
  have hc : (mvpolyPolyDef_462 (h * q)).coeff n ≠ 0 := by rwa [← mvpoly_poly_coeff_eq_lem_52 hΔ]
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyDef_462 (h * q)).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans hΔ.totalDegree_le) hc
  have h_le_hyp_7034 : (h * q).totalDegree = n := hΔ.totalDegree coeff_ne_zero_of_val_lem
  rw [MvPolynomial.totalDegree_mul_of_isDomain infPlaceFinPlaceDiscrDef polynomial_rings_eq_lem_1442] at h_le_hyp_7034
  have hne' : mvpolyPolyDef_462 (h * q) ≠ 0 := fun h0 => hc (by rw [h0, Polynomial.coeff_zero])
  rw [map_mul] at IsPolyCoeffNatDegLePred6 hne'
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at IsPolyCoeffNatDegLePred6
  have := nat_deg_le_of_mvpoly_poly_lem_2 h
  have := nat_deg_le_of_mvpoly_poly_lem_2 q
  omega

def mvpolyPolyDef_10 (k : ℕ) (g : K[X]) : ArtinGaloisNs1316 K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) * MvPolynomial.X 1 ^ i

theorem polynomial_rings_le_of_poly_lem (k : ℕ) (g : K[X]) : (mvpolyPolyDef_10 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (k - i))).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) i)
  convert this using 1
  omega

theorem polynomial_rings_eq_of_poly_nat_deg_lem {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    mvpolyPolyDef_462 (mvpolyPolyDef_10 k g) = g := by
  rw [mvpolyPolyDef_10, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mvpolyPolyDef_462, Polynomial.C_mul_X_pow_eq_monomial]

theorem nat_deg_dvd_lem {P : ArtinGaloisNs1316 K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]} (hg : g ∣ mvpolyPolyDef_462 P) :
    mvpolyPolyDef_10 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : mvpolyPolyDef_462 P = 0
  · have : P = 0 := matrix_linear_eq_of_mvpoly_poly_lem_104 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by rw [h0, map_zero])
    rw [this]
    exact dvd_zero _
  have hg0 : g ≠ 0 := fun h => h0 (by rw [hr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
  have IsPolyCoeffNatDegLePred6 : g.natDegree + r.natDegree ≤ n := by
    rw [← Polynomial.natDegree_mul hg0 hr0, ← hr]
    exact (nat_deg_le_of_mvpoly_poly_lem_2 P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * mvpolyPolyDef_10 r.natDegree r, ?_⟩
  refine matrix_linear_eq_of_mvpoly_poly_lem_104 hP ?_ ?_
  · have := (polynomial_rings_le_of_poly_lem g.natDegree g).mul
      ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (n - g.natDegree - r.natDegree)).mul
        (polynomial_rings_le_of_poly_lem r.natDegree r))
    convert this using 1
    omega
  · rw [map_mul, map_mul, map_pow, polynomial_rings_eq_of_poly_nat_deg_lem le_rfl, polynomial_rings_eq_of_poly_nat_deg_lem le_rfl, hr]
    simp [mvpolyPolyDef_462]

theorem nat_deg_lt_of_tot_deg_lem [DecidableEq K] {Δ Φ : ArtinGaloisNs1316 K} {D e c μ : ℕ} (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : ArtinGaloisNs1316 K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ) (coeff_ne_zero_of_val_lem : mvpolyPolyDef_462 Δ ≠ 0) :
    (gcd (mvpolyPolyDef_462 Φ) (mvpolyPolyDef_462 Δ)).natDegree + c < μ := by
  set g := gcd (mvpolyPolyDef_462 Φ) (mvpolyPolyDef_462 Δ) with h_step_hyp_50890
  have hg0 : g ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h_step_hyp_50890, gcd_eq_zero_iff] at h; exact h.2)
  have hne' : mvpolyPolyDef_10 g.natDegree g ≠ 0 := by
    intro h
    apply hg0
    rw [← polynomial_rings_eq_of_poly_nat_deg_lem (le_refl g.natDegree), h, map_zero]
  have := hR _ (nat_deg_dvd_lem hΔ (gcd_dvd_right _ _)) (nat_deg_dvd_lem hΦ (gcd_dvd_left _ _))
  rwa [(polynomial_rings_le_of_poly_lem g.natDegree g).totalDegree hne'] at this

end Homogenize

section ConvexMeasureNs2012
variable {R : Type} [CommRing R]

def IsPolyCoeffSumLtPred4 {n : ℕ} (v : Fin n → R) : R[X] := ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem matrix_linear_lt_of_coeff_lem_4 {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (IsPolyCoeffSumLtPred4 v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  rw [IsPolyCoeffSumLtPred4, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun (e : (b : ℕ) = i) => h (e ▸ b.2)

theorem coeff_eq_lem_536 {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    IsPolyCoeffSumLtPred4 (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [matrix_linear_lt_of_coeff_lem_4]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeff_eq_zero_of_nat_deg_lem_6 {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0) (hq : q.natDegree ≤ b)
    (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def matrixDef_816 (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def matrixCoeffDef_24 (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (matrixDef_816 e D δ φ j).coeff i

theorem matrix_linear_eq_lem_11974 {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (matrixCoeffDef_24 e D δ φ).map f = matrixCoeffDef_24 e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Matrix.map_apply, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_left]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  | right j =>
    simp only [Matrix.map_apply, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_right]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem sum_eq_lem_1624 (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • matrixDef_816 e D δ φ j = IsPolyCoeffSumLtPred4 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
      IsPolyCoeffSumLtPred4 (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  rw [Fin.sum_univ_add]
  simp only [matrixDef_816, Fin.addCases_left, Fin.addCases_right, IsPolyCoeffSumLtPred4, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] <;> ring

theorem coeff_sum_eq_lem_6 (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (matrixCoeffDef_24 e D δ φ).mulVec c i = (∑ j, c j • matrixDef_816 e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, matrixCoeffDef_24, Polynomial.finsetSum_coeff, mul_comm]

theorem coeff_eq_zero_of_nat_deg_lem_2 {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e)
    (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) : (matrixDef_816 e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases with
  | left j =>
    have := j.2
    rw [matrixDef_816, Fin.addCases_left, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  | right j =>
    have := j.2
    rw [matrixDef_816, Fin.addCases_right, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

end ConvexMeasureNs2012

section h_step_hyp_61080
variable {K : Type} [Field K]

theorem nat_deg_le_lem_80 {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (prop_fld_1244 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (matrixCoeffDef_24 e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := left_ne_zero_of_mul prop_fld_1244
  have val_fld_4130 : δ' ≠ 0 := right_ne_zero_of_mul prop_fld_1244
  set k := h.natDegree with hk
  have h_nat_deg_le_hyp_34 : k + δ'.natDegree ≤ D := by rw [← Polynomial.natDegree_mul infPlaceFinPlaceDiscrDef val_fld_4130]; exact hδ
  have hw : ∀ w : degreeLT K k, ∀ i, k ≤ i → (w : K[X]).coeff i = 0 := fun w i hi =>
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 w.2) (by exact_mod_cast hi))
  have hu : ∀ w : degreeLT K k, ∀ i, e ≤ i → ((w : K[X]) * φ').coeff i = 0 := by
    intro w i hi
    by_cases h0 : φ' = 0
    · rw [h0, mul_zero, Polynomial.coeff_zero]
    · have : k + φ'.natDegree ≤ e := by rw [← Polynomial.natDegree_mul infPlaceFinPlaceDiscrDef h0]; exact hφ
      exact coeff_eq_zero_of_nat_deg_lem_6 (hw w)               le_rfl i (by omega)
  have core_arithmetic_eq_lem_15176 : ∀ w : degreeLT K k, ∀ i, D ≤ i → ((w : K[X]) * -δ').coeff i = 0 := by
    intro w i hi
    rw [mul_neg, Polynomial.coeff_neg, coeff_eq_zero_of_nat_deg_lem_6 (hw w) le_rfl i (by omega), neg_zero]
  let Ψ : degreeLT K k →ₗ[K] (Fin (e + D) → K) :=
    { toFun := fun w => Fin.addCases (fun j : Fin e => ((w : K[X]) * φ').coeff j)
        (fun j : Fin D => ((w : K[X]) * -δ').coeff j)
      map_add' := by
        intro w w'
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_add, add_mul, Polynomial.coeff_add,
          Fin.addCases_left, Fin.addCases_right, Pi.add_apply]
      map_smul' := by
        intro a w
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_smul, smul_mul_assoc, Polynomial.coeff_smul,
          Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, RingHom.id_apply] }
  have h_mem_hyp_930 : ∀ w, Ψ w ∈ LinearMap.ker (matrixCoeffDef_24 e D (h * δ') (h * φ')).mulVecLin := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [coeff_sum_eq_lem_6, sum_eq_lem_1624]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right]
    rw [coeff_eq_lem_536 (hu w), coeff_eq_lem_536 (core_arithmetic_eq_lem_15176 w)]
    have : (w : K[X]) * φ' * (h * δ') + (w : K[X]) * -δ' * (h * φ') = 0 := by ring
    rw [this, Polynomial.coeff_zero, Pi.zero_apply]
  have h_inj_hyp_80 : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw0
    have hz : (w : K[X]) * -δ' = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < D
      · have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, Pi.zero_apply] at this
        exact this
      · exact core_arithmetic_eq_lem_15176 w i (not_lt.1 hi)
    have : (w : K[X]) = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · exact h'
      · exact absurd (neg_eq_zero.1 h') val_fld_4130
    exact Subtype.ext this
  have hle : Module.finrank K (degreeLT K k) ≤
      Module.finrank K (LinearMap.ker (matrixCoeffDef_24 e D (h * δ') (h * φ')).mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective (f := Ψ.codRestrict _ h_mem_hyp_930)
      (fun a b hab => h_inj_hyp_80 (congrArg Subtype.val hab))
  rw [(Polynomial.degreeLTEquiv K k).finrank_eq, Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (matrixCoeffDef_24 e D (h * δ') (h * φ')).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

theorem nat_deg_le_lem_130 [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D) (prop_fld_1244 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) : e + D ≤ (gcd φ δ).natDegree + (matrixCoeffDef_24 e D δ φ).rank := by
  set g := gcd φ δ with hg
  have hg0 : g ≠ 0 := fun h => prop_fld_1244 (((gcd_eq_zero_iff _ _).1 h).2)
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd prop_fld_1244
  have h_le_hyp_9148 : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have h_ne_zero_hyp_156 : δ / g ≠ 0 := fun h => prop_fld_1244 (by rw [← h_le_hyp_9148, h, mul_zero])
  have IsPolyCoeffNatDegLePred6 : g.natDegree + (δ / g).natDegree = D := by rw [← Polynomial.natDegree_mul hg0 h_ne_zero_hyp_156, h_le_hyp_9148, hδ]
  set s := (δ / g).natDegree with hs
  have det_exists_lem_30 : ∀ c ∈ LinearMap.ker (matrixCoeffDef_24 e D δ φ).mulVecLin,
      IsPolyCoeffSumLtPred4 (fun j : Fin e => c (Fin.castAdd D j)) * δ + IsPolyCoeffSumLtPred4 (fun j : Fin D => c (Fin.natAdd e j)) * φ
        = 0 := by
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [← sum_eq_lem_1624]
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < e + D
    · have := congrFun hc ⟨i, hi⟩
      rwa [coeff_sum_eq_lem_6] at this
    · rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Polynomial.coeff_smul, coeff_eq_zero_of_nat_deg_lem_2 hδ.le hφ j (not_lt.1 hi), smul_zero]
  let Θ : LinearMap.ker (matrixCoeffDef_24 e D δ φ).mulVecLin × degreeLT K s →ₗ[K] (Fin D → K) :=
    { toFun := fun x j => (x.1 : Fin (e + D) → K) (Fin.natAdd e j) + (x.2 : K[X]).coeff j
      map_add' := by
        intro x y
        funext j
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Polynomial.coeff_add]
        ring
      map_smul' := by
        intro a x
        funext j
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, Polynomial.coeff_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hr' : ∀ i, s ≤ i → r.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hr) (by exact_mod_cast hi))
    have hV : IsPolyCoeffSumLtPred4 (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      have h_eq_hyp_9734 : (fun j : Fin D => c (Fin.natAdd e j)) = fun j : Fin D => (-r).coeff j := by
        funext j
        have := congrFun hx j
        simp only [Θ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [Polynomial.coeff_neg]
        exact eq_neg_of_add_eq_zero_left this
      rw [h_eq_hyp_9734, coeff_eq_lem_536 (fun i hi => by rw [Polynomial.coeff_neg, hr' i (by omega), neg_zero])]
    have hU := det_exists_lem_30 c hc
    rw [hV] at hU
    have h1 : δ / g ∣ r * (φ / g) := by
      refine ⟨IsPolyCoeffSumLtPred4 (fun j : Fin e => c (Fin.castAdd D j)), ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (r * (φ / g)) = r * (g * (φ / g)) := by ring
        _ = r * φ := by rw [hφg]
        _ = IsPolyCoeffSumLtPred4 (fun j : Fin e => c (Fin.castAdd D  j)) * δ := by linear_combination (-1 : K[X]) * hU
        _ = g * (δ / g * IsPolyCoeffSumLtPred4 (fun j : Fin e => c (Fin.castAdd D j))) := by nth_rw 1 [← h_le_hyp_9148]; ring
    have h2 : δ / g ∣ r := hcop.symm.dvd_of_dvd_mul_right h1
    have hr0 : r = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have h3 := Polynomial.natDegree_le_of_dvd h2 coeff_ne_zero_of_val_lem
      have h4 : r.natDegree < s := by
        rw [Polynomial.natDegree_lt_iff_degree_lt coeff_ne_zero_of_val_lem]
        exact Polynomial.mem_degreeLT.1 hr
      omega
    rw [hr0, neg_zero] at hV
    rw [hr0, neg_zero, zero_mul, add_zero] at hU
    have h_le_hyp_6554 : IsPolyCoeffSumLtPred4 (fun j : Fin e => c (Fin.castAdd D j)) = 0 := by
      rcases mul_eq_zero.1 hU with h' | h'
      · exact h'
      · exact absurd h' prop_fld_1244
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j =>
        have := congrArg (fun p => p.coeff j) h_le_hyp_6554
        simpa [matrix_linear_lt_of_coeff_lem_4] using this
      | right j =>
        have := congrArg (fun p => p.coeff j) hV
        simpa [matrix_linear_lt_of_coeff_lem_4] using this
    subst hc0 hr0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  rw [Module.finrank_prod, Module.finrank_fin_fun, (Polynomial.degreeLTEquiv K s).finrank_eq,
    Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (matrixCoeffDef_24 e D δ φ).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

end h_step_hyp_61080

end Arithmetic2.D
