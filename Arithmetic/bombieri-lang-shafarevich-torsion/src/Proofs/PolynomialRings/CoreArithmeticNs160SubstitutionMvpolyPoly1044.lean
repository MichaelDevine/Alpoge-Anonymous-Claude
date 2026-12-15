import Proofs.WittSubspace.DMvpolyPolyDiscr
import Proofs.MatrixLinear.DMatrixCoeffEq
import Proofs.PolynomialRings.DPolynomialRingsEqPart8
import Proofs.MatrixLinear.DWeightWeightedHomogIff

noncomputable section
namespace Arithmetic2.D.CoreArithmeticNs160
open NumberField Polynomial

section Substitution
variable {K : Type} [Field K]

def mvpolyPolyDef_1044 (m j : K) : ArtinGaloisNs1316 K →ₐ[K] ArtinGaloisNs1316 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

@[simp] theorem mvpoly_poly_eq_lem_2010 (m j : K) :
    mvpolyPolyDef_1044 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [mvpolyPolyDef_1044]

@[simp] theorem mvpoly_poly_eq_lem_862 (m j : K) :
    mvpolyPolyDef_1044 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [mvpolyPolyDef_1044]

@[simp] theorem mvpoly_poly_eq_lem_1698 (m j c : K) : mvpolyPolyDef_1044 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mvpolyPolyDef_1044]

def mvpolyPolyDef_652 (m j : K) : ArtinGaloisNs1316 K →ₐ[K] ArtinGaloisNs1316 K :=
  MvPolynomial.aeval ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

def mvpolyPolyDef_1134 {m : K} (hm : m ≠ 0) (j : K) : ArtinGaloisNs1316 K ≃ₐ[K] ArtinGaloisNs1316 K :=
  AlgEquiv.ofAlgHom (mvpolyPolyDef_1044 m j) (mvpolyPolyDef_652 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : ArtinGaloisNs1316 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [mvpolyPolyDef_652, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, mvpoly_poly_eq_lem_1698, mvpoly_poly_eq_lem_2010,
          mvpoly_poly_eq_lem_862]
        linear_combination (MvPolynomial.X 0 : ArtinGaloisNs1316 K) * h
      · simp only [mvpolyPolyDef_652, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, mvpoly_poly_eq_lem_1698,
          mvpoly_poly_eq_lem_862]
        linear_combination (MvPolynomial.X 1 : ArtinGaloisNs1316 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : ArtinGaloisNs1316 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, mvpoly_poly_eq_lem_2010, AlgHom.coe_id, id_eq]
        simp only [mvpolyPolyDef_652, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : ArtinGaloisNs1316 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, mvpoly_poly_eq_lem_862, AlgHom.coe_id, id_eq]
        simp only [mvpolyPolyDef_652, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : ArtinGaloisNs1316 K) * h)

theorem polynomial_rings_eq_lem_3856 {m : K} (hm : m ≠ 0) (j : K) (p : ArtinGaloisNs1316 K) :
    mvpolyPolyDef_1134 hm j p = mvpolyPolyDef_1044 m j p := rfl

theorem polynomial_rings_prop_lem_588 (m j : K) {p : ArtinGaloisNs1316 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (mvpolyPolyDef_1044 m j p).IsHomogeneous n := by
  have h := hp.aeval (![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1] : Fin 2 → ArtinGaloisNs1316 K) (n := 1) (by
      intro i
      fin_cases i
      · have e : MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) =
            MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C (-(m * j)) * MvPolynomial.X (1 : Fin 2) := by
          simp only [map_neg, map_mul]; ring
        simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
        exact (polynomial_rings_prop_of_mvpoly_poly_lem_912 (MvPolynomial.isHomogeneous_X K 0) m).add
          (polynomial_rings_prop_of_mvpoly_poly_lem_912 (MvPolynomial.isHomogeneous_X K 1) _)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact polynomial_rings_prop_of_mvpoly_poly_lem_912 (MvPolynomial.isHomogeneous_X K 1) m)
  rw [one_mul] at h
  exact h

theorem mvpoly_poly_eq_lem_1098 (m j : K) (x z : K) (p : ArtinGaloisNs1316 K) :
    MvPolynomial.eval ![x, z] (mvpolyPolyDef_1044 m j p) = MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    fin_cases i <;> simp

theorem mvpoly_poly_deriv_eq_lem_230 (m j : K) (p : ArtinGaloisNs1316 K) :
    MvPolynomial.pderiv 0 (mvpolyPolyDef_1044 m j p) = MvPolynomial.C m * mvpolyPolyDef_1044 m j (MvPolynomial.pderiv 0 p) ∧
    MvPolynomial.pderiv 1 (mvpolyPolyDef_1044 m j p) = MvPolynomial.C m * mvpolyPolyDef_1044 m j (MvPolynomial.pderiv 1 p) -
      MvPolynomial.C (m * j) * mvpolyPolyDef_1044 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    obtain ⟨h_step_hyp_15930, ih1⟩ := ih
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_step_hyp_15930, ih1]
    fin_cases i
    · simp only [Fin.zero_eta, mvpoly_poly_eq_lem_2010, MvPolynomial.pderiv_X, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, mvpoly_poly_eq_lem_1698]
      simp [Pi.single_apply]
      constructor <;> ring
    · simp only [Fin.mk_one, mvpoly_poly_eq_lem_862, MvPolynomial.pderiv_X, map_mul, Derivation.leibniz,
        smul_eq_mul, MvPolynomial.pderiv_C, mvpoly_poly_eq_lem_1698]
      simp [Pi.single_apply]
      constructor <;> ring

end Substitution

section Transform
variable {K : Type} [Field K]

omit [Field K] in
theorem mvpoly_poly_eq_lem_336 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := hp (MvPolynomial.mem_support_iff.1 he)
  rw [polynomial_rings_eq_zero_lem_390] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
  rw [← h, pow_add]
  ring

theorem mvpoly_poly_eq_lem_314 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have convexMeasureDef_912 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mvpoly_poly_eq_lem_336 (hG.hom i convexMeasureDef_912), mul_pow, ← pow_mul]
  have e : a * N = a * (N - i) + a * i := by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912]
  rw [e, pow_add]
  ring

theorem mvpoly_poly_deriv_eq_lem_104 (i : Fin 2) (G : (ArtinGaloisNs1316 K)[X]) (n : ℕ) :
    (val_iff_lem_160 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [val_iff_lem_160, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' G.support n]
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

theorem mvpoly_poly_eq_lem_1784 (G : (ArtinGaloisNs1316 K)[X]) (α β m j : K) (lam : ArtinGaloisNs1316 K) :
    mvpolyPolyDerivDef_68 (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * mvpolyPolyDef_1044 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (mvpolyPolyDerivDef_68 G α β lam).map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) := by
  ext1 n
  simp only [mvpolyPolyDerivDef_68, coeff_add, coeff_C_mul, mvpoly_poly_deriv_eq_lem_104, coeff_map, coeff_derivative, RingHom.coe_coe]
  rw [(mvpoly_poly_deriv_eq_lem_230 m j (G.coeff n)).1, (mvpoly_poly_deriv_eq_lem_230 m j (G.coeff n)).2]
  simp only [map_mul, map_add, map_pow, mvpoly_poly_eq_lem_1698, map_natCast, map_one]
  ring

omit [Field K] in
theorem polynomial_rings_iff_lem_410 {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u) (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem mvpoly_poly_prop_lem_62 (m j : K) (i : Fin 2) :
    (mvpolyPolyDef_1044 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have h := polynomial_rings_prop_lem_588 m j (MvPolynomial.isHomogeneous_X K i)
  exact h

theorem tot_deg_le_lem_234 (m j : K) (p : ArtinGaloisNs1316 K) :
    (mvpolyPolyDef_1044 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
  have hX : ∀ i : Fin 2, (mvpolyPolyDef_1044 m j (MvPolynomial.X i)).totalDegree ≤ 1 := fun i =>
    (mvpoly_poly_prop_lem_62 m j i).totalDegree_le
  have hmono : mvpolyPolyDef_1044 m j (MvPolynomial.monomial e (p.coeff e)) =
      MvPolynomial.C (p.coeff e) * (mvpolyPolyDef_1044 m j (MvPolynomial.X 0) ^ e 0 *
        mvpolyPolyDef_1044 m j (MvPolynomial.X 1) ^ e 1) := by
    rw [MvPolynomial.monomial_eq, map_mul, mvpoly_poly_eq_lem_1698, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rw [hmono]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  calc e 0 * (mvpolyPolyDef_1044 m j (MvPolynomial.X 0)).totalDegree + e 1 * (mvpolyPolyDef_1044 m j (MvPolynomial.X 1)).totalDegree
      ≤ e 0 * 1 + e 1 * 1 := add_le_add (Nat.mul_le_mul_left _ (hX 0)) (Nat.mul_le_mul_left _ (hX 1))
    _ ≤ p.totalDegree := by omega

theorem mvpoly_poly_eq_lem_482 {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) =
      (mvpolyPolyDef_1044 (φ m) (φ j) : ArtinGaloisNs1316 L →+* ArtinGaloisNs1316 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

end Transform

section Model
variable {K : Type} [Field K]

theorem deriv_eq_lem_178 {G : (ArtinGaloisNs1316 K)[X]} (hG : G.Monic) (m j : K) :
    tensor_liouville_le_lem_2 (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K)) (derivative (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K))) =
      mvpolyPolyDef_1044 m j (tensor_liouville_le_lem_2 G (derivative G)) := by
  rw [derivative_map, tensor_liouville_le_lem_2, tensor_liouville_le_lem_2]
  exact (matrix_linear_eq_lem_9520 (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) hG (derivative G)).symm

theorem mvpoly_poly_prop_lem_300 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} {α β : K} {lam : ArtinGaloisNs1316 K} (hD : Data2 a N G α β lam)
    {m : K} (hm : m ≠ 0) (j : K) :
    Data2 a N (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * mvpolyPolyDef_1044 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact polynomial_rings_prop_lem_588 m j (hD.form.hom i hi)⟩
  val_fld_4140 := polynomial_rings_prop_of_mvpoly_poly_lem_912 (polynomial_rings_prop_lem_588 m j hD.val_fld_4140) _
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 := by
    have hm' : algebraMap K (AlgebraicClosure K) m ≠ 0 := (_root_.map_ne_zero _).2 hm
    rw [Polynomial.map_map, mvpoly_poly_eq_lem_482, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (mvpolyPolyDef_1134 hm' (algebraMap K (AlgebraicClosure K) j)).toRingEquiv).toMulEquiv).2
      hD.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  R := by
    intro h h1 h2
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : ArtinGaloisNs1316 K) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hm)).map MvPolynomial.C
    rw [deriv_eq_lem_178 hD.form.monic] at h1
    rw [mvpoly_poly_eq_lem_1784, tensor_liouville_le_lem_2, polynomial_rings_iff_lem_410 hu,
      ← matrix_linear_eq_lem_9520 (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) hD.form.monic] at h2
    have linear_recurrence_eq_lem_486 : (mvpolyPolyDef_1134 hm j).symm h ∣ tensor_liouville_le_lem_2 G (derivative G) := by
      have := map_dvd (mvpolyPolyDef_1134 hm j).symm h1
      rwa [← polynomial_rings_eq_lem_3856 hm j, AlgEquiv.symm_apply_apply] at this
    have linear_recurrence_eq_lem_500 : (mvpolyPolyDef_1134 hm j).symm h ∣ tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam) := by
      have := map_dvd (mvpolyPolyDef_1134 hm j).symm h2
      rwa [RingHom.coe_coe, ← polynomial_rings_eq_lem_3856 hm j, AlgEquiv.symm_apply_apply] at this
    have hlt := hD.R _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    have IsPolyCoeffNatDegLePred6 : h.totalDegree ≤ ((mvpolyPolyDef_1134 hm j).symm h).totalDegree := by
      have := tot_deg_le_lem_234 m j ((mvpolyPolyDef_1134 hm j).symm h)
      rwa [← polynomial_rings_eq_lem_3856 hm j, AlgEquiv.apply_symm_apply] at this
    omega

theorem mvpoly_poly_eq_lem_658 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (m j s t : K) (h_step_hyp_17044 : 1 + j * t ≠ 0) :
    (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have core_arithmetic_eq_lem_15176 : ![m * (1 - j * (t / (1 + j * t))), m * (t / (1 + j * t))] =
      ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, mvpoly_poly_eq_lem_1098, core_arithmetic_eq_lem_15176]
  rw [eval₂_map, hf, mvpoly_poly_eq_lem_314 hG]

end Model

section WittSubspaceWeightsNs4
variable {R : Type} [CommRing R]

theorem mvpoly_poly_supp_mem_lem_40 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 1 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 1 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem mvpoly_poly_supp_mem_lem_8 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 0 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 0 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_564 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (matrix_linear_eq_zero_lem_1192 : e' ∈ p.support) (i : Fin 2) (h : e i = e' i) : e = e' := by
  have h1 := hp (MvPolynomial.mem_support_iff.1 he)
  have h2 := hp (MvPolynomial.mem_support_iff.1 matrix_linear_eq_zero_lem_1192)
  rw [polynomial_rings_eq_zero_lem_390] at h1 h2
  ext l
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢ <;> omega

theorem supp_coeff_mem_of_mvpoly_poly_lem_28 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) {e : Fin 2 →₀ ℕ}
    (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' => e' i = e i), p.coeff e' = p.coeff e := by
  refine Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun b hb hbe => ?_
  rw [Finset.mem_filter] at hb
  exact absurd (polynomial_rings_eq_of_mvpoly_poly_lem_564 hp hb.1 he i hb.2) hbe

theorem mvpoly_poly_coeff_exists_lem_24 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e := by
  rw [mvpoly_poly_supp_mem_lem_40]
  rcases (p.support.filter (fun e => e 1 = k)).eq_empty_or_nonempty with h | ⟨e, he⟩
  · left
    rw [h, Finset.sum_empty]
  · right
    rw [Finset.mem_filter] at he
    refine ⟨e, ?_⟩
    rw [← he.2]
    exact supp_coeff_mem_of_mvpoly_poly_lem_28 hp he.1 1

theorem mvpoly_poly_coeff_eq_lem_176 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  rw [mvpoly_poly_supp_mem_lem_40, Finset.sum_eq_single (Finsupp.single 1 n)]
  · intro b hb core_arithmetic_prop_lem_3428
    rw [Finset.mem_filter] at hb
    have hw := hp (MvPolynomial.mem_support_iff.1 hb.1)
    rw [polynomial_rings_eq_zero_lem_390] at hw
    exact absurd (polynomial_rings_eq_lem_5478 (by omega) hw) core_arithmetic_prop_lem_3428
  · intro h
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h', by simp⟩)

theorem mvpoly_poly_ne_zero_lem_176 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (h0 : p ≠ 0) :
    MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (fun q => q.coeff (e 0)) hq
  simp only [coeff_zero] at h
  rw [mvpoly_poly_supp_mem_lem_8, supp_coeff_mem_of_mvpoly_poly_lem_28 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem mvpoly_poly_nat_deg_le_lem_22 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [mvpoly_poly_supp_mem_lem_8]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  have hw := hp (MvPolynomial.mem_support_iff.1 he.1)
  rw [polynomial_rings_eq_zero_lem_390] at hw
  omega

end WittSubspaceWeightsNs4

section Discriminant
variable {K : Type} [Field K]

omit [Field K] in
theorem mvpoly_poly_deriv_prop_lem_2 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have h2 := hp (left_ne_zero_of_mul he)
  rw [polynomial_rings_eq_zero_lem_390] at h2 ⊢
  fin_cases i <;> simp at h2 <;> omega

omit [Field K] in
theorem mvpoly_poly_deriv_eq_lem_280 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  simp

omit [Field K] in
theorem deriv_coeff_prop_of_mvpoly_poly_lem {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : PolynomialRingsBoxNs2 a N G) (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [mvpoly_poly_deriv_eq_lem_280]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

omit [Field K] in
theorem deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : PolynomialRingsBoxNs2 a N G) (i : ℕ) (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [mvpoly_poly_deriv_eq_lem_280, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

theorem PolynomialRingsNs232.mvpoly_poly_deriv_eq_lem_242 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) : PolynomialRingsBoxNs2 a N G := ⟨hG.monic, hG.deg, hG.hom⟩

theorem mvpoly_poly_deriv_eq_lem_26 (G : (ArtinGaloisNs1316 K)[X]) (α β : K) (lam : ArtinGaloisNs1316 K) (i : ℕ) :
    (mvpolyPolyDerivDef_68 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (derivative G).coeff i := by
  simp only [mvpolyPolyDerivDef_68, coeff_add, coeff_C_mul, mvpoly_poly_deriv_eq_lem_104]

theorem coeff_eq_zero_lem_288 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (α β : K) (lam : ArtinGaloisNs1316 K) (i : ℕ)
    (hi : N ≤ i) : (mvpolyPolyDerivDef_68 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]⟩
    · exact ⟨1, by rw [← h, ← hG.deg, coeff_natDegree, hG.monic.leadingCoeff, map_one]⟩
  rw [mvpoly_poly_deriv_eq_lem_26, hc, deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 (PolynomialRingsNs232.mvpoly_poly_deriv_eq_lem_242 hG) i hi]
  simp

theorem coeff_prop_lem_24 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} {α β : K} {lam : ArtinGaloisNs1316 K} (hD : Data2 a N G α β lam)
    (i : ℕ) : ((mvpolyPolyDerivDef_68 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have ha := hD.a1
    have hc := hD.form.hom i hi.le
    have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - 1) = a * N - a := Nat.mul_sub_one a N
    have h3 : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a hi
    have h1 := mvpoly_poly_deriv_prop_lem_2 hc 0
    have h2 := mvpoly_poly_deriv_prop_lem_2 hc 1
    have IsPolyCoeffNatDegLePred6 : a * (N - i) - 1 = a * N - 1 - a * i := by omega
    rw [IsPolyCoeffNatDegLePred6] at h1 h2
    have h4 := hD.val_fld_4140.mul (deriv_coeff_prop_of_mvpoly_poly_lem (PolynomialRingsNs232.mvpoly_poly_deriv_eq_lem_242 hD.form) i)
    have h_finrank_le_hyp_42 : a - 1 + (a * (N - 1) - a * i) = a * N - 1 - a * i := by omega
    rw [h_finrank_le_hyp_42] at h4
    rw [mvpoly_poly_deriv_eq_lem_26]
    exact ((polynomial_rings_prop_of_mvpoly_poly_lem_912 h1 α).add (polynomial_rings_prop_of_mvpoly_poly_lem_912 h2 β)).add h4
  · rw [coeff_eq_zero_lem_288 hD.form α β lam i (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem deriv_prop_lem_34 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    (tensor_liouville_le_lem_2 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  matrix_linear_prop_of_coeff_lem_6 hG (deriv_coeff_prop_of_mvpoly_poly_lem (PolynomialRingsNs232.mvpoly_poly_deriv_eq_lem_242 hG)) (fun i hi => deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 (PolynomialRingsNs232.mvpoly_poly_deriv_eq_lem_242 hG) i
    (by
      by_contra h'
      push_neg at h'
      have : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a (by omega)
      omega))

theorem deriv_ne_zero_lem_10 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} {α β : K} {lam : ArtinGaloisNs1316 K} (hD : Data2 a N G α β lam) :
    tensor_liouville_le_lem_2 G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hP : 0 < a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : a * N * (N - 1) = a * N * N - a * N := Nat.mul_sub_one _ _
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  have matrix_linear_eq_lem_9940 : N * (a * N) = a * N * N := mul_comm _ _
  have matrix_linear_eq_lem_662 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N hP
  by_cases h_step_hyp_7622 : tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [h_step_hyp_7622]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega
  · have hΦ := matrix_linear_prop_of_coeff_lem_6 hD.form (w := a * N - 1) (coeff_prop_lem_24 hD)
      (fun i hi => coeff_eq_zero_lem_288 hD.form α β lam i (by
        by_contra h'
        push_neg at h'
        have : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a h'
        omega))
    have h := hD.R _ (by rw [h0]; exact dvd_zero _) (dvd_refl _)
    rw [hΦ.totalDegree h_step_hyp_7622] at h
    omega

end Discriminant

section Transfer

theorem witt_subspace_prop_of_mvpoly_poly_lem_116 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (h : (MvPolynomial.map f p).IsHomogeneous n) : p.IsHomogeneous n := by
  intro e he
  apply h
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero_iff f hf).2 he

theorem polynomial_rings_prop_of_mvpoly_poly_lem_60 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S}
    (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : PolynomialRingsBoxNs2 a N (G.map (MvPolynomial.map f))) : PolynomialRingsBoxNs2 a N G where
  monic := by
    have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
    have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  deg := by rw [← natDegree_map_eq_of_injective (MvPolynomial.map_injective (σ := Fin 2) f hf), h.deg]
  hom i hi := witt_subspace_prop_of_mvpoly_poly_lem_116 hf (by rw [← coeff_map]; exact h.hom i hi)

theorem mvpoly_poly_eq_lem_1256 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, eval_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem mvpoly_poly_eq_lem_878 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : MvPolynomial (Fin 2) R)
    (x : S) : Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

end Transfer

end Arithmetic2.D.CoreArithmeticNs160
