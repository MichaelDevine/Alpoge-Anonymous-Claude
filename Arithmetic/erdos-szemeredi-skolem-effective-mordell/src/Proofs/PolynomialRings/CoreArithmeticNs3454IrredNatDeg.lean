module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454PolynomialRingsNs934

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial Corollaries.Curves IntermediateField

namespace PolynomialRingsNs934

theorem IrredNatDegStruct {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsModel G t y := by
  set P := G.map (algebraMap k[X] (FractionRing k[X])) with hP
  have : Fact (Irreducible P) := ⟨hirr⟩
  set t : AdjoinRoot P := algebraMap (FractionRing k[X]) (AdjoinRoot P) (algebraMap k[X] _ X) with ht
  have h_poly_hyp_84 : ∀ p : k[X], aeval t p =
      algebraMap (FractionRing k[X]) (AdjoinRoot P) (algebraMap k[X] (FractionRing k[X]) p) := by
    intro p
    rw [ht, aeval_algebraMap_apply, aeval_algebraMap_apply, aeval_X_left_apply]
  have hinj : Function.Injective
      (fun p : k[X] => algebraMap (FractionRing k[X]) (AdjoinRoot P) (algebraMap k[X] (FractionRing k[X]) p)) :=
    (algebraMap (FractionRing k[X]) (AdjoinRoot P)).injective.comp (IsFractionRing.injective k[X] _)
  have hmem : ∀ l : FractionRing k[X], algebraMap (FractionRing k[X]) (AdjoinRoot P) l ∈ k⟮t⟯ := by
    intro l
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective k[X] l
    rw [map_div₀, ← h_poly_hyp_84, ← h_poly_hyp_84]
    exact div_mem (algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k t))
      (algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k t))
  refine ⟨AdjoinRoot P, inferInstance, inferInstance, t, AdjoinRoot.root P, ?_, ?_, ?_, hpos, ?_⟩
  · rintro ⟨p, hp, h0⟩
    rw [h_poly_hyp_84] at h0
    exact hp (hinj (by simpa using h0))
  · rw [eq_top_iff]
    rintro x -
    induction x using AdjoinRoot.induction_on with
    | ih q =>
    rw [← AdjoinRoot.aeval_eq]
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n l =>
      rw [aeval_monomial]
      refine mul_mem (adjoin.mono _ _ _ (by simp) (hmem l)) (pow_mem (subset_adjoin _ _ (by simp)) n)
  · have h : (aeval t : k[X] →ₐ[k] AdjoinRoot P).toRingHom =
        (algebraMap (FractionRing k[X]) (AdjoinRoot P)).comp (algebraMap k[X] (FractionRing k[X])) :=
      RingHom.ext h_poly_hyp_84
    rw [h, ← eval₂_map, ← hP]
    exact AdjoinRoot.eval₂_root P
  · have hP0 : P ≠ 0 := hirr.ne_zero
    have h1 : P.natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (IsFractionRing.injective k[X] _) G
    have h2 : Module.finrank (FractionRing k[X]) (AdjoinRoot P) = P.natDegree := by
      rw [(AdjoinRoot.powerBasis hP0).finrank, AdjoinRoot.powerBasis_dim]
    have hle : k⟮t⟯ ≤ (IsScalarTower.toAlgHom k (FractionRing k[X]) (AdjoinRoot P)).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap k[X] _ X, rfl⟩
    let i : FractionRing k[X] →+* k⟮t⟯ := (algebraMap (FractionRing k[X]) (AdjoinRoot P)).codRestrict k⟮t⟯ hmem
    have hi : Function.Bijective i := by
      refine ⟨fun a b hab => (algebraMap (FractionRing k[X]) (AdjoinRoot P)).injective
        (congrArg Subtype.val hab), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨l, rfl⟩ := hle hx
      exact ⟨l, rfl⟩
    rw [← h1, ← h2]
    exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective i hi) (RingEquiv.refl _) rfl


theorem polynomial_rings_exists_lem_610 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (M : Submonoid R)
    (hS : ∀ s : S, ∃ m ∈ M, i m * s ∈ Set.range i) (p : S[X]) :
    ∃ m ∈ M, C (i m) * p ∈ lifts i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, hpa⟩ := hp
    obtain ⟨b, hb, hqb⟩ := hq
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    have h : C (i (a * b)) * (p + q) = C (i b) * (C (i a) * p) + C (i a) * (C (i b) * q) := by
      simp only [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (C_mem_lifts i b) hpa) (mul_mem (C_mem_lifts i a) hqb)
  | monomial n s =>
    obtain ⟨m, hm, hs⟩ := hS s
    exact ⟨m, hm, by rw [C_mul_monomial]; exact monomial_mem_lifts n hs⟩

variable (R : Type) [CommRing R]

def injDef_94 : R[X] →+* FractionRing (FractionRing R)[X] :=
  (algebraMap (FractionRing R)[X] (FractionRing (FractionRing R)[X])).comp
    (mapRingHom (algebraMap R (FractionRing R)))

theorem inj_exists_lem_50 : Function.Injective (injDef_94 R) := by
  rw [injDef_94, RingHom.coe_comp, coe_mapRingHom]
  exact (IsFractionRing.injective _ _).comp (map_injective _ (IsFractionRing.injective R _))

theorem polynomial_rings_exists_lem_422 [IsDomain R] (l : FractionRing (FractionRing R)[X]) :
    ∃ m ∈ nonZeroDivisors R[X], injDef_94 R m * l ∈ Set.range (injDef_94 R) := by
  have hR : ∀ s : FractionRing R, ∃ m ∈ nonZeroDivisors R,
      algebraMap R _ m * s ∈ Set.range (algebraMap R (FractionRing R)) := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (FractionRing R)[X]) l
  obtain ⟨a, ha, hx⟩ := polynomial_rings_exists_lem_610 _ _ hR x
  obtain ⟨b, hb, hy⟩ := polynomial_rings_exists_lem_610 _ _ hR (y : (FractionRing R)[X])
  obtain ⟨x', hx'⟩ := (mem_lifts _).1 hx
  obtain ⟨y', hy'⟩ := (mem_lifts _).1 hy
  have hy0 : y' ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hy'
    exact hy'.elim (fun h => nonZeroDivisors.ne_zero hb (by simpa using h))
      (nonZeroDivisors.ne_zero y.2)
  refine ⟨C a * y', mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (C_ne_zero.2 (nonZeroDivisors.ne_zero ha)) hy0),
    C b * x', ?_⟩
  simp only [injDef_94, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, hx', hy', map_mul]
  linear_combination (-algebraMap (FractionRing R)[X] (FractionRing (FractionRing R)[X]) (C (algebraMap R _ a)) *
    algebraMap (FractionRing R)[X] (FractionRing (FractionRing R)[X]) (C (algebraMap R _ b))) * hxy

theorem nat_deg_exists_of_irred_lem [IsDomain R] (G : R[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (injDef_94 R))) :
    ∃ (A B : R[X][X]) (d : R[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  have hinj := inj_exists_lem_50 R
  have IsPolyCoeffNatDegLePred6 : (G.map (injDef_94 R)).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map (injDef_94 R)) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at IsPolyCoeffNatDegLePred6; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map (injDef_94 R) = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map (injDef_94 R) ≠ 0 := fun h => by rw [h, natDegree_zero] at IsPolyCoeffNatDegLePred6; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := polynomial_rings_exists_lem_610 _ _ (polynomial_rings_exists_lem_422 R) a
  obtain ⟨β, hβ, hB⟩ := polynomial_rings_exists_lem_610 _ _ (polynomial_rings_exists_lem_422 R) b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have h_nat_deg_hyp_10 : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have h_eq_hyp_3906 : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    h_nat_deg_hyp_10 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    h_eq_hyp_3906 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit polynomial_rings_eq_lem_496 hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

def mvpolyPolyIdealDef_204 {n : ℕ} (℘ : Ideal (MvpolyPolyStruct360 n)) : (MvpolyPolyStruct360 n ⧸ ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem mvpoly_poly_prop_of_sum_lem {n : ℕ} (℘ : Ideal (MvpolyPolyStruct360 n)) {S : Type} [CommRing S] (ψ : MvpolyPolyStruct360 n ⧸ ℘ →+* S) :
    (mvpolyPolyIdealDef_204 ℘).map (mapRingHom ψ) = ∑ p : Fin (n + 1) × Fin (n + 1),
      C (C (ψ (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) := by
  simp [mvpolyPolyIdealDef_204, Polynomial.map_sum]

theorem polynomial_rings_eq_of_ideal_prime_lem_2 {n : ℕ} (℘ : Ideal (MvpolyPolyStruct360 n)) [℘.IsPrime] :
    mvpolyPolyIdealDef_10 ℘ = (mvpolyPolyIdealDef_204 ℘).map (mapRingHom (algebraMap (MvpolyPolyStruct360 n ⧸ ℘) (MvpolyPolyStruct124 ℘))) := by
  rw [mvpoly_poly_prop_of_sum_lem]; rfl

theorem polynomial_rings_eq_of_sum_lem_14 {F : Type} [Field F] {n : ℕ} {G : F[X][X]} (hG : DegreeLe G n) :
    ∑ p : Fin (n + 1) × Fin (n + 1), C (C (mvpolyPolyDef_92 n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) = G := by
  have hsum : ∀ {S : Type} [Semiring S] (q : S[X]), q.natDegree ≤ n →
      q = ∑ i : Fin (n + 1), C (q.coeff i) * X ^ (i : ℕ) := fun q hq => by
    rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i)]
    exact as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [hsum G hG.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [hsum (G.coeff j) (hG.2 j), map_sum, Finset.sum_mul]
  simp only [mvpolyPolyDef_92, C_mul]

theorem ideal_ne_zero_lem_2 {F : Type} [Field F] [CharZero F] {n : ℕ} {℘ : Ideal (MvpolyPolyStruct360 n)}
    {f : MvpolyPolyStruct360 n} {G : F[X][X]} (hG : DegreeLe G n) (h : IsIdealPropPred18 ℘ f (mvpolyPolyDef_92 n G)) :
    ∃ φ : MvpolyPolyStruct360 n ⧸ ℘ →+* F, φ (Ideal.Quotient.mk ℘ f) ≠ 0 ∧ (mvpolyPolyIdealDef_204 ℘).map (mapRingHom φ) = G := by
  refine ⟨Ideal.Quotient.lift ℘ (MvPolynomial.aeval (mvpolyPolyDef_92 n G)).toRingHom h.1, ?_, ?_⟩
  · simpa using h.2
  · rw [mvpoly_poly_prop_of_sum_lem]
    simpa using polynomial_rings_eq_of_sum_lem_14 hG

theorem finrank_nat_deg_le_lem_4 {F K : Type} [Field F] [Field K] [Algebra F K] {G H : F[X][X]} {t y : K}
    (hG : IsModel G t y) (hH : H ≠ 0) (witt_subspace_prop_of_mvpoly_poly_lem_138 : H.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0) :
    Module.finrank F⟮t⟯ K ≤ H.natDegree := by
  let g : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hg : ∀ p : F[X], algebraMap F⟮t⟯ K (g p) = aeval t p := fun p => by
    simp only [g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hginj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun p hp => ?_
    by_contra hp0
    exact hG.transcendental ⟨p, hp0, by rw [← hg, hp, map_zero]⟩
  have h_ne_zero_hyp_604 : H.map g ≠ 0 := (Polynomial.map_ne_zero_iff hginj).2 hH
  have hQ : aeval y (H.map g) = 0 := by
    rw [aeval_def, eval₂_map]
    convert witt_subspace_prop_of_mvpoly_poly_lem_138 using 2
    exact RingHom.ext hg
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have hint : IsIntegral F⟮t⟯ y := IsAlgebraic.isIntegral ⟨H.map g, h_ne_zero_hyp_604, hQ⟩
  have hfin := adjoin.finrank hint
  rw [htop, finrank_top'] at hfin
  rw [hfin, ← natDegree_map_eq_of_injective hginj H]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ h_ne_zero_hyp_604 hQ)

theorem polynomial_rings_not_of_nat_deg_lem {R F K : Type} [CommRing R] [Field F] [Field K] [Algebra F K] (φ : R →+* F)
    {Q A B : R[X][X]} {d : R[X]} (hAB : A * B = C d * Q) (hA : 0 < A.natDegree) (hB : 0 < B.natDegree)
    (hd : φ d.leadingCoeff ≠ 0) (h_step_hyp_25724 : φ A.leadingCoeff.leadingCoeff ≠ 0)
    (h_log_le_hyp_1098 : φ B.leadingCoeff.leadingCoeff ≠ 0) (t y : K) :
    ¬ IsModel (Q.map (mapRingHom φ)) t y := by
  intro hG
  have coeff_ne_zero_of_val_lem : ∀ p : R[X], φ p.leadingCoeff ≠ 0 → p.map φ ≠ 0 := fun p hp h0 => hp (by
    rw [leadingCoeff, ← coeff_map, h0, coeff_zero])
  have h_nat_deg_hyp_10 := natDegree_map_of_leadingCoeff_ne_zero (mapRingHom φ) (coeff_ne_zero_of_val_lem _ h_step_hyp_25724)
  have h_eq_hyp_3906 := natDegree_map_of_leadingCoeff_ne_zero (mapRingHom φ) (coeff_ne_zero_of_val_lem _ h_log_le_hyp_1098)
  have h_ne_zero_hyp_1368 : A.map (mapRingHom φ) ≠ 0 := ne_zero_of_natDegree_gt (h_nat_deg_hyp_10 ▸ hA)
  have hB0 : B.map (mapRingHom φ) ≠ 0 := ne_zero_of_natDegree_gt (h_eq_hyp_3906 ▸ hB)
  have mvpoly_poly_coeff_eq_lem_106 : A.map (mapRingHom φ) * B.map (mapRingHom φ) = C (d.map φ) * Q.map (mapRingHom φ) := by
    rw [← Polynomial.map_mul, hAB, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom]
  have IsPolyCoeffNatDegLePred6 : (Q.map (mapRingHom φ)).natDegree = A.natDegree + B.natDegree := by
    rw [← natDegree_C_mul (coeff_ne_zero_of_val_lem _ hd), ← mvpoly_poly_coeff_eq_lem_106, natDegree_mul h_ne_zero_hyp_1368 hB0, h_nat_deg_hyp_10, h_eq_hyp_3906]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := congrArg (eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) mvpoly_poly_coeff_eq_lem_106
  rw [eval₂_mul, eval₂_mul, hG.root, mul_zero, mul_eq_zero] at witt_subspace_prop_of_mvpoly_poly_lem_138
  have hfin := hG.natDegree_eq
  rcases witt_subspace_prop_of_mvpoly_poly_lem_138 with h | h
  · have := finrank_nat_deg_le_lem_4 hG h_ne_zero_hyp_1368 h
    omega
  · have := finrank_nat_deg_le_lem_4 hG hB0 h
    omega

theorem nat_deg_exists_of_ideal_prime_lem {n : ℕ} (℘ : Ideal (MvpolyPolyStruct360 n)) [℘.IsPrime]
    (hno : ¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (MvpolyPolyStruct124 ℘) K) (t y : K), IsModel (mvpolyPolyIdealDef_10 ℘) t y) :
    (mvpolyPolyIdealDef_204 ℘).natDegree = 0 ∨ ∃ (A B : (MvpolyPolyStruct360 n ⧸ ℘)[X][X]) (d : (MvpolyPolyStruct360 n ⧸ ℘)[X]),
      d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * mvpolyPolyIdealDef_204 ℘ := by
  rcases Nat.eq_zero_or_pos (mvpolyPolyIdealDef_204 ℘).natDegree with h0 | hpos
  · exact Or.inl h0
  refine Or.inr (nat_deg_exists_of_irred_lem _ _ hpos fun hirr => hno ?_)
  have IsPolyCoeffNatDegLePred6 : 0 < (mvpolyPolyIdealDef_10 ℘).natDegree := by
    rw [polynomial_rings_eq_of_ideal_prime_lem_2, natDegree_map_eq_of_injective (map_injective _ (IsFractionRing.injective _ _))]
    exact hpos
  refine IrredNatDegStruct _ IsPolyCoeffNatDegLePred6 ?_
  rw [polynomial_rings_eq_of_ideal_prime_lem_2, Polynomial.map_map]
  exact hirr

end PolynomialRingsNs934

open PolynomialRingsNs934 in
theorem ideal_prime_abs_eq_lem_2 : PolynomialRingsNs934 := by
  intro n ℘ _ hno
  rcases nat_deg_exists_of_ideal_prime_lem ℘ hno with h0 | ⟨A, B, d, hd, hA, hB, hAB⟩
  · refine ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 h), ?_⟩
    intro F _ _ K _ _ G t y hG hle hst
    obtain ⟨φ, -, hφ⟩ := ideal_ne_zero_lem_2 hle hst
    have h_le_hyp_10054 := natDegree_map_le (f := mapRingHom φ) (p := mvpolyPolyIdealDef_204 ℘)
    rw [hφ, h0] at h_le_hyp_10054
    exact absurd hG.natDegree_pos (by omega)
  · have h_step_hyp_25724 : A.leadingCoeff.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hA))
    have h_log_le_hyp_1098 : B.leadingCoeff.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hB))
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
      (d.leadingCoeff * A.leadingCoeff.leadingCoeff * B.leadingCoeff.leadingCoeff)
    refine ⟨f, fun h => ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, hf] at h
      exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hd) h_step_hyp_25724) h_log_le_hyp_1098 h
    · intro F _ _ K _ _ G t y hG hle hst
      obtain ⟨φ, h_ne_zero_hyp_570, hφ⟩ := ideal_ne_zero_lem_2 hle hst
      rw [hf, map_mul, map_mul] at h_ne_zero_hyp_570
      rw [← hφ] at hG
      exact polynomial_rings_not_of_nat_deg_lem φ hAB hA hB (left_ne_zero_of_mul (left_ne_zero_of_mul h_ne_zero_hyp_570))
        (right_ne_zero_of_mul (left_ne_zero_of_mul h_ne_zero_hyp_570)) (right_ne_zero_of_mul h_ne_zero_hyp_570) t y hG
end Arithmetic2.CoreArithmeticNs3454
