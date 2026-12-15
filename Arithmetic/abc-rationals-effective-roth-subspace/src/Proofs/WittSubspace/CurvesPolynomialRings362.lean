import Proofs.PolynomialRings.ExplicitBoundsMvpolyPoly462
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1364
import Proofs.WittSubspace.CurvesWeightWeightedHomogIff
import Proofs.WittSubspace.CurvesWittMvpoly18

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2 Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section

def polynomialRingsDef_362 {F : Type} [Field F] [NumberField F] (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : ℝ :=
  1 + suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam + Real.log |(discr F : ℝ)|

abbrev wittMvpolyPolyDef_48 {F : Type} [Field F] [NumberField F] (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (ArtinGaloisNs1316 F)[X] :=
  ArtinGaloisNs1534.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev wittMvpolyDef_10 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)) (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (ArtinGaloisNs1316 (AlgClosureLoc6 p))[X] :=
  (ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_8)

theorem mvpoly_poly_eq_of_witt_lem {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittMvpolyDef_10 σ G = G.map (MvPolynomial.map (wittPrimeDef_8.comp σ)) := by
  rw [wittMvpolyDef_10, Polynomial.map_map]
  congr 1
  ext <;> simp

def mvpolyPolyMvpolyDef_158 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem MvpolyPolyStruct116 :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (mvpolyPolyMvpolyDef_158 G H) =
        mvpolyPolyMvpolyDef_158 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => ExplicitBounds.matrix_linear_eq_lem_9520 (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem log_height_le_lem_88 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_sum_ne_zero_lem_2 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

theorem abelian_heights_le_of_mvpoly_poly_lem_30 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP_2 P :=
  Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

theorem witt_subspace_le_lem_268 (G : (ArtinGaloisNs1316 F)[X]) : 0 ≤ suppCoeffSumDef G :=
  Finset.sum_nonneg fun _ _ => abelian_heights_le_of_mvpoly_poly_lem_30 _

theorem discr_log_abs_le_lem_4 (f : F[X]) : 0 ≤ hU_2 f :=
  Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

end

theorem discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def mvpolyPolyDerivDef_56 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvpolyPolyMvpolyDef_346 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * mvpolyPolyDerivDef_56 0 G + C (MvPolynomial.C β) * mvpolyPolyDerivDef_56 1 G +
    C lam * derivative G

private theorem mvpoly_poly_deriv_eq_lem_188 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (mvpolyPolyDerivDef_56 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [mvpolyPolyDerivDef_56, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem coeff_eq_zero_of_mvpoly_poly_lem_42 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyStruct242 a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem mvpoly_poly_eq_lem_1058 (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem mvpoly_poly_deriv_eq_lem_240 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mvpolyPolyMvpolyDef_346 G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [mvpolyPolyMvpolyDef_346, coeff_add, coeff_C_mul, mvpoly_poly_deriv_eq_lem_188, coeff_derivative]

theorem mvpoly_poly_eq_lem_586 {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (mvpolyPolyMvpolyDef_346 G α β lam).map (MvPolynomial.map f) =
      mvpolyPolyMvpolyDef_346 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, mvpoly_poly_deriv_eq_lem_240, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem coeff_eq_zero_of_mvpoly_poly_lem_20 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyStruct242 a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (mvpolyPolyMvpolyDef_346 G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_mvpoly_poly_lem_42 hG h, map_zero]
  simp [mvpoly_poly_deriv_eq_lem_240, hp, coeff_eq_zero_of_mvpoly_poly_lem_42 hG (Nat.lt_succ_of_le hi)]

theorem coeff_prop_of_mvpoly_poly_lem_68 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyStruct242 a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (val_fld_4140 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((mvpolyPolyMvpolyDef_346 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have h_step_hyp_31806 := hG.prop_fld_1454 i hi.le
    have hd := (val_fld_4140.mul ((hG.prop_fld_1454 (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [mvpoly_poly_deriv_eq_lem_240, mvpoly_poly_eq_lem_1058]
    rw [h1] at h_step_hyp_31806
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (mvpoly_poly_deriv_prop_lem_2 h_step_hyp_31806 k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [coeff_eq_zero_of_mvpoly_poly_lem_20 hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem mvpoly_poly_prop_lem_148 {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyStruct242 a N G) (φ : R →+* K) :
    PolynomialRingsNs232 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.prop_fld_1454 i hi).map φ

theorem mvpoly_poly_prop_lem_56 {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]}
    (hG : PolynomialRingsNs232 a N G) : PolynomialRingsNs232 a N (G.map (MvPolynomial.map f)) :=
  mvpoly_poly_prop_lem_148 ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_34 {a N : ℕ} {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyStruct242
    a N ArtinGaloisNs1534) :
    PolynomialRingsNs232 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) :=
  mvpoly_poly_prop_lem_148 hG _

end

section

theorem polynomial_rings_prop_of_mvpoly_poly_lem_60 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : MvpolyPolyStruct242 a N (G.map (MvPolynomial.map f))) : MvpolyPolyStruct242 a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => witt_subspace_prop_of_mvpoly_poly_lem_116 hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.prop_fld_1454 i hi

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_48 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyStruct242 a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.prop_fld_1454 i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [coeff_eq_zero_of_mvpoly_poly_lem_42 hG hi]

end

section
variable {R : Type} [CommRing R]

theorem witt_subspace_le_of_mvpoly_poly_lem_48 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyStruct242
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, polynomial_rings_eq_of_mvpoly_poly_lem_964 (hG.prop_fld_1454 i hi) hm⟩
  · simp [coeff_eq_zero_of_mvpoly_poly_lem_42 hG hi] at hm

theorem witt_subspace_le_of_mvpoly_poly_lem_20 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyStruct242 a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (witt_subspace_le_of_mvpoly_poly_lem_48 hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem mvpoly_poly_deriv_eq_lem_280 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, mvpoly_poly_eq_lem_1058]

theorem deriv_coeff_prop_of_mvpoly_poly_lem {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyStruct242 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [mvpoly_poly_deriv_eq_lem_280]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.prop_fld_1454 (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [coeff_eq_zero_of_mvpoly_poly_lem_42 hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem deriv_coeff_eq_zero_of_mvpoly_poly_lem {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyStruct242 a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [mvpoly_poly_deriv_eq_lem_280, coeff_eq_zero_of_mvpoly_poly_lem_42 hG (Nat.lt_succ_of_le hi), mul_zero]

theorem mvpoly_poly_deriv_eq_lem_104 (i : Fin 2) (G : (ArtinGaloisNs1316 K)[X]) (n : ℕ) :
    (val_iff_lem_160 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  mvpoly_poly_deriv_eq_lem_188 i G n

private theorem deriv_eq_lem_490 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) : MvpolyPolyStruct242 a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem deriv_prop_lem_34 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    (tensor_liouville_le_lem_2 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  witt_subspace_prop_of_coeff_lem_10 hG (deriv_coeff_prop_of_mvpoly_poly_lem (deriv_eq_lem_490 hG)) fun i hi =>
    deriv_coeff_eq_zero_of_mvpoly_poly_lem (deriv_eq_lem_490 hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem matrix_linear_prop_lem_1126 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G)
    (ha : 1 ≤ a) {lam : ArtinGaloisNs1316 K} (val_fld_4140 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine witt_subspace_prop_of_coeff_lem_10 hG
    (coeff_prop_of_mvpoly_poly_lem_68 (deriv_eq_lem_490 hG) ha val_fld_4140 α β) fun i hi => ?_
  refine coeff_eq_zero_of_mvpoly_poly_lem_20 (deriv_eq_lem_490 hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem deriv_ne_zero_lem_10 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} {α β : K} {lam : ArtinGaloisNs1316 K}
    (hD : Data2 a N G α β lam) : tensor_liouville_le_lem_2 G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have h_abs_le_hyp_192 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases h_step_hyp_7622 : tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [h_step_hyp_7622]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(matrix_linear_prop_lem_1126 hD.form ha hD.val_fld_4140 α β).totalDegree h_step_hyp_7622] at h
    omega

theorem mvpoly_poly_eq_lem_314 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have convexMeasureDef_912 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mvpoly_poly_eq_lem_336 (hG.hom i convexMeasureDef_912), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def mvpolyPolyMvpolyDef_408 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem mvpoly_poly_eq_lem_392 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    mvpolyPolyMvpolyDef_408 (G.map (MvPolynomial.map φ)) = (mvpolyPolyMvpolyDef_408 G).map (mapRingHom
        φ) := by
  rw [mvpolyPolyMvpolyDef_408, mvpolyPolyMvpolyDef_408, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem supp_coeff_mem_of_mvpoly_poly_lem_162 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    polynomialRingsDef_182 (mvpolyPolyMvpolyDef_408 G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [polynomialRingsDef_182, mvpolyPolyMvpolyDef_408, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem coeff_nat_deg_le_of_mvpoly_poly_lem_16 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyStruct242 a N G) (i : ℕ) : ((mvpolyPolyMvpolyDef_408 G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := supp_coeff_mem_of_mvpoly_poly_lem_162 G i j
  rw [polynomialRingsDef_182] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (witt_subspace_le_of_mvpoly_poly_lem_48 hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem witt_subspace_prop_of_mvpoly_poly_lem_82 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyStruct242 a N G) : CoreArithmeticNs1364 N (a * N) (mvpolyPolyMvpolyDef_408 G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (coeff_nat_deg_le_of_mvpoly_poly_lem_16 hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem nat_deg_eq_lem_78 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    (Curves.mvpolyPolyDef_462 G).Monic ∧ (Curves.mvpolyPolyDef_462 G).natDegree = N ∧ CoreArithmeticNs1364 N (a * N)
        (Curves.mvpolyPolyDef_462 G) ∧
      CombinatoricsGraphNs552 a (a * N : ℕ) (Curves.mvpolyPolyDef_462 G) := by
  have IsPolyCoeffNatDegLePred6 : (Curves.mvpolyPolyDef_462 G).natDegree = N :=
      by rw [Curves.mvpolyPolyDef_462, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, IsPolyCoeffNatDegLePred6, witt_subspace_prop_of_mvpoly_poly_lem_82 (deriv_eq_lem_490 hG),
    fun i hi => ?_⟩
  have convexMeasureDef_912 : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (IsPolyCoeffNatDegLePred6 ▸ h))
  have h1 := coeff_nat_deg_le_of_mvpoly_poly_lem_16 (deriv_eq_lem_490 hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912]
  have h3 : ((Curves.mvpolyPolyDef_462 G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem mvpoly_poly_eq_lem_2048 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (mvpolyPolyMvpolyDef_114 G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [mvpolyPolyMvpolyDef_114, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem tot_deg_le_of_mvpoly_poly_lem_252 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyStruct242 a N G) : (mvpolyPolyMvpolyDef_114
        G).totalDegree ≤ a * N := by
  rw [mvpolyPolyMvpolyDef_114, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have convexMeasureDef_912 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.prop_fld_1454 i convexMeasureDef_912).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le convexMeasureDef_912
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end ExplicitBounds.Curves
