import Proofs.WittVector.WittNumberFieldPlace4
import Proofs.Polynomial.PolyMatrixRingHom2
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq4
import Proofs.MvPolynomial.MvpolyPolyMatrixIff

noncomputable section
namespace aux_sym_5167.D.AuxNs312
open NumberField Polynomial

section Substitution
variable {K : Type} [Field K]

def mvpolyAlgHomAevalDef_29 (m j : K) : AuxStruct153 K →ₐ[K] AuxStruct153 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

@[simp] theorem mvpoly_lem_240 (m j : K) :
    mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [mvpolyAlgHomAevalDef_29]

@[simp] theorem mvpoly_eq_lem_74 (m j : K) :
    mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [mvpolyAlgHomAevalDef_29]

@[simp] theorem mvpoly_eq_lem_156 (m j c : K) : mvpolyAlgHomAevalDef_29 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mvpolyAlgHomAevalDef_29]

def mvpolyAlgHomAevalDef_15 (m j : K) : AuxStruct153 K →ₐ[K] AuxStruct153 K :=
  MvPolynomial.aeval ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

def mvpolyMatrixAlgHomDef_5 {m : K} (hm : m ≠ 0) (j : K) : AuxStruct153 K ≃ₐ[K] AuxStruct153 K :=
  AlgEquiv.ofAlgHom (mvpolyAlgHomAevalDef_29 m j) (mvpolyAlgHomAevalDef_15 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : AuxStruct153 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [mvpolyAlgHomAevalDef_15, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, mvpoly_eq_lem_156, mvpoly_lem_240,
          mvpoly_eq_lem_74]
        linear_combination (MvPolynomial.X 0 : AuxStruct153 K) * h
      · simp only [mvpolyAlgHomAevalDef_15, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, mvpoly_eq_lem_156,
          mvpoly_eq_lem_74]
        linear_combination (MvPolynomial.X 1 : AuxStruct153 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : AuxStruct153 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, mvpoly_lem_240, AlgHom.coe_id, id_eq]
        simp only [mvpolyAlgHomAevalDef_15, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : AuxStruct153 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, mvpoly_eq_lem_74, AlgHom.coe_id, id_eq]
        simp only [mvpolyAlgHomAevalDef_15, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : AuxStruct153 K) * h)

theorem aux_eq_lem_8628 {m : K} (hm : m ≠ 0) (j : K) (p : AuxStruct153 K) :
    mvpolyMatrixAlgHomDef_5 hm j p = mvpolyAlgHomAevalDef_29 m j p := rfl

theorem aux_lem_9558 (m j : K) {p : AuxStruct153 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (mvpolyAlgHomAevalDef_29 m j p).IsHomogeneous n := by
  have h := hp.aeval (![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1] : Fin 2 → AuxStruct153 K) (n := 1) (by
      intro i
      fin_cases i
      · have e : MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) =
            MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C (-(m * j)) * MvPolynomial.X (1 : Fin 2) := by
          simp only [map_neg, map_mul]; ring
        simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
        exact (of_mvpoly_lem_364 (MvPolynomial.isHomogeneous_X K 0) m).add
          (of_mvpoly_lem_364 (MvPolynomial.isHomogeneous_X K 1) _)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact of_mvpoly_lem_364 (MvPolynomial.isHomogeneous_X K 1) m)
  rw [one_mul] at h
  exact h

theorem mvpoly_eval_lem_10 (m j : K) (x z : K) (p : AuxStruct153 K) :
    MvPolynomial.eval ![x, z] (mvpolyAlgHomAevalDef_29 m j p) = MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    fin_cases i <;> simp

theorem mvpoly_lem_246 (m j : K) (p : AuxStruct153 K) :
    MvPolynomial.pderiv 0 (mvpolyAlgHomAevalDef_29 m j p) = MvPolynomial.C m * mvpolyAlgHomAevalDef_29 m j (MvPolynomial.pderiv 0 p) ∧
    MvPolynomial.pderiv 1 (mvpolyAlgHomAevalDef_29 m j p) = MvPolynomial.C m * mvpolyAlgHomAevalDef_29 m j (MvPolynomial.pderiv 1 p) -
      MvPolynomial.C (m * j) * mvpolyAlgHomAevalDef_29 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    obtain ⟨h_step_14044, ih1⟩ := ih
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_step_14044, ih1]
    fin_cases i
    · simp only [Fin.zero_eta, mvpoly_lem_240, MvPolynomial.pderiv_X, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, mvpoly_eq_lem_156]
      simp [Pi.single_apply]
      constructor <;> ring
    · simp only [Fin.mk_one, mvpoly_eq_lem_74, MvPolynomial.pderiv_X, map_mul, Derivation.leibniz,
        smul_eq_mul, MvPolynomial.pderiv_C, mvpoly_eq_lem_156]
      simp [Pi.single_apply]
      constructor <;> ring

end Substitution

section Transform
variable {K : Type} [Field K]

omit [Field K] in
theorem eval_of_mvpoly_lem_5 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := hp (MvPolynomial.mem_support_iff.1 he)
  rw [finsupp_eq_lem_137] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
  rw [← h, pow_add]
  ring

theorem mvpoly_eval_lem_4 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have aux_sym_11024 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_of_mvpoly_lem_5 (hG.hom i aux_sym_11024), mul_pow, ← pow_mul]
  have e : a * N = a * (N - i) + a * i := by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024]
  rw [e, pow_add]
  ring

theorem mvpoly_coeff_eq_lem_25 (i : Fin 2) (G : (AuxStruct153 K)[X]) (n : ℕ) :
    (aux_sym_3308 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [aux_sym_3308, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' G.support n]
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

theorem mvpoly_ring_hom_lem_12 (G : (AuxStruct153 K)[X]) (α β m j : K) (lam : AuxStruct153 K) :
    aux_sym_9992 (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * mvpolyAlgHomAevalDef_29 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (aux_sym_9992 G α β lam).map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) := by
  ext1 n
  simp only [aux_sym_9992, coeff_add, coeff_C_mul, mvpoly_coeff_eq_lem_25, coeff_map, coeff_derivative, RingHom.coe_coe]
  rw [(mvpoly_lem_246 m j (G.coeff n)).1, (mvpoly_lem_246 m j (G.coeff n)).2]
  simp only [map_mul, map_add, map_pow, mvpoly_eq_lem_156, map_natCast, map_one]
  ring

omit [Field K] in
theorem norm_iff_of_poly_lem {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u) (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem mvpoly_lem_45 (m j : K) (i : Fin 2) :
    (mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have h := aux_lem_9558 m j (MvPolynomial.isHomogeneous_X K i)
  exact h

theorem mvpoly_le_lem_352 (m j : K) (p : AuxStruct153 K) :
    (mvpolyAlgHomAevalDef_29 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
  have hX : ∀ i : Fin 2, (mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X i)).totalDegree ≤ 1 := fun i =>
    (mvpoly_lem_45 m j i).totalDegree_le
  have hmono : mvpolyAlgHomAevalDef_29 m j (MvPolynomial.monomial e (p.coeff e)) =
      MvPolynomial.C (p.coeff e) * (mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 0) ^ e 0 *
        mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 1) ^ e 1) := by
    rw [MvPolynomial.monomial_eq, map_mul, mvpoly_eq_lem_156, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rw [hmono]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  calc e 0 * (mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 0)).totalDegree + e 1 * (mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 1)).totalDegree
      ≤ e 0 * 1 + e 1 * 1 := add_le_add (Nat.mul_le_mul_left _ (hX 0)) (Nat.mul_le_mul_left _ (hX 1))
    _ ≤ p.totalDegree := by omega

theorem mvpoly_ring_hom_lem_2 {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) =
      (mvpolyAlgHomAevalDef_29 (φ m) (φ j) : AuxStruct153 L →+* AuxStruct153 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

end Transform

section Model
variable {K : Type} [Field K]

theorem ring_hom_of_poly_lem {G : (AuxStruct153 K)[X]} (hG : G.Monic) (m j : K) :
    aux_sym_81 (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K)) (derivative (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K))) =
      mvpolyAlgHomAevalDef_29 m j (aux_sym_81 G (derivative G)) := by
  rw [derivative_map, aux_sym_81, aux_sym_81]
  exact (norm_of_poly_ring_hom_lem_2 (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) hG (derivative G)).symm

theorem mvpoly_ring_hom_lem_15 {a N : ℕ} {G : (AuxStruct153 K)[X]} {α β : K} {lam : AuxStruct153 K} (hD : AuxStruct29 a N G α β lam)
    {m : K} (hm : m ≠ 0) (j : K) :
    AuxStruct29 a N (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * mvpolyAlgHomAevalDef_29 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact aux_lem_9558 m j (hD.form.hom i hi)⟩
  aux_sym_6910 := of_mvpoly_lem_364 (aux_lem_9558 m j hD.aux_sym_6910) _
  aux_sym_4779 := by
    have hm' : algebraMap K (AlgebraicClosure K) m ≠ 0 := (_root_.map_ne_zero _).2 hm
    rw [Polynomial.map_map, mvpoly_ring_hom_lem_2, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (mvpolyMatrixAlgHomDef_5 hm' (algebraMap K (AlgebraicClosure K) j)).toRingEquiv).toMulEquiv).2
      hD.aux_sym_4779
  R := by
    intro h h1 h2
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : AuxStruct153 K) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hm)).map MvPolynomial.C
    rw [ring_hom_of_poly_lem hD.form.monic] at h1
    rw [mvpoly_ring_hom_lem_12, aux_sym_81, norm_iff_of_poly_lem hu,
      ← norm_of_poly_ring_hom_lem_2 (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) hD.form.monic] at h2
    have aux_sym_5336 : (mvpolyMatrixAlgHomDef_5 hm j).symm h ∣ aux_sym_81 G (derivative G) := by
      have := map_dvd (mvpolyMatrixAlgHomDef_5 hm j).symm h1
      rwa [← aux_eq_lem_8628 hm j, AlgEquiv.symm_apply_apply] at this
    have aux_sym_5555 : (mvpolyMatrixAlgHomDef_5 hm j).symm h ∣ aux_sym_81 G (aux_sym_9992 G α β lam) := by
      have := map_dvd (mvpolyMatrixAlgHomDef_5 hm j).symm h2
      rwa [RingHom.coe_coe, ← aux_eq_lem_8628 hm j, AlgEquiv.symm_apply_apply] at this
    have hlt := hD.R _ aux_sym_5336 aux_sym_5555
    have aux_sym_8921 : h.totalDegree ≤ ((mvpolyMatrixAlgHomDef_5 hm j).symm h).totalDegree := by
      have := mvpoly_le_lem_352 m j ((mvpolyMatrixAlgHomDef_5 hm j).symm h)
      rwa [← aux_eq_lem_8628 hm j, AlgEquiv.apply_symm_apply] at this
    omega

theorem mvpoly_ring_hom_lem_4 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (m j s t : K) (h_step_15035 : 1 + j * t ≠ 0) :
    (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have aux_sym_6589 : ![m * (1 - j * (t / (1 + j * t))), m * (t / (1 + j * t))] =
      ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, mvpoly_eval_lem_10, aux_sym_6589]
  rw [eval₂_map, hf, mvpoly_eval_lem_4 hG]

end Model

section AuxNs5246
variable {R : Type} [CommRing R]

theorem mvpoly_poly_eq_lem_30 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 1 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 1 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem mvpoly_poly_eq_lem_6 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 0 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 0 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem eq_of_mvpoly_lem_123 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (aux_sym_7719 : e' ∈ p.support) (i : Fin 2) (h : e i = e' i) : e = e' := by
  have h1 := hp (MvPolynomial.mem_support_iff.1 he)
  have h2 := hp (MvPolynomial.mem_support_iff.1 aux_sym_7719)
  rw [finsupp_eq_lem_137] at h1 h2
  ext l
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢ <;> omega

theorem coeff_sum_eq_of_mvpoly_lem_14 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) {e : Fin 2 →₀ ℕ}
    (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' => e' i = e i), p.coeff e' = p.coeff e := by
  refine Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun b hb hbe => ?_
  rw [Finset.mem_filter] at hb
  exact absurd (eq_of_mvpoly_lem_123 hp hb.1 he i hb.2) hbe

theorem aux_sym_3766 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e := by
  rw [mvpoly_poly_eq_lem_30]
  rcases (p.support.filter (fun e => e 1 = k)).eq_empty_or_nonempty with h | ⟨e, he⟩
  · left
    rw [h, Finset.sum_empty]
  · right
    rw [Finset.mem_filter] at he
    refine ⟨e, ?_⟩
    rw [← he.2]
    exact coeff_sum_eq_of_mvpoly_lem_14 hp he.1 1

theorem mvpoly_poly_eq_lem_76 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  rw [mvpoly_poly_eq_lem_30, Finset.sum_eq_single (Finsupp.single 1 n)]
  · intro b hb aux_sym_9715
    rw [Finset.mem_filter] at hb
    have hw := hp (MvPolynomial.mem_support_iff.1 hb.1)
    rw [finsupp_eq_lem_137] at hw
    exact absurd (finsupp_eq_lem_129 (by omega) hw) aux_sym_9715
  · intro h
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h', by simp⟩)

theorem mvpoly_poly_ne_zero_lem_15 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (h0 : p ≠ 0) :
    MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (fun q => q.coeff (e 0)) hq
  simp only [coeff_zero] at h
  rw [mvpoly_poly_eq_lem_6, coeff_sum_eq_of_mvpoly_lem_14 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem mvpoly_poly_le_lem_37 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [mvpoly_poly_eq_lem_6]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  have hw := hp (MvPolynomial.mem_support_iff.1 he.1)
  rw [finsupp_eq_lem_137] at hw
  omega

end AuxNs5246

section Discriminant
variable {K : Type} [Field K]

omit [Field K] in
theorem mvpoly_lem_119 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have h2 := hp (left_ne_zero_of_mul he)
  rw [finsupp_eq_lem_137] at h2 ⊢
  fin_cases i <;> simp at h2 <;> omega

omit [Field K] in
theorem mvpoly_coeff_eq_lem_69 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  simp

omit [Field K] in
theorem coeff_of_mvpoly_lem_20 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : AuxNs6769 a N G) (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [mvpoly_coeff_eq_lem_69]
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
theorem coeff_eq_zero_lem_59 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : AuxNs6769 a N G) (i : ℕ) (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [mvpoly_coeff_eq_lem_69, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

theorem AuxNs781.aux_lem_26817 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) : AuxNs6769 a N G := ⟨hG.monic, hG.deg, hG.hom⟩

theorem mvpoly_coeff_eq_lem_9 (G : (AuxStruct153 K)[X]) (α β : K) (lam : AuxStruct153 K) (i : ℕ) :
    (aux_sym_9992 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (derivative G).coeff i := by
  simp only [aux_sym_9992, coeff_add, coeff_C_mul, mvpoly_coeff_eq_lem_25]

theorem coeff_eq_zero_lem_52 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (α β : K) (lam : AuxStruct153 K) (i : ℕ)
    (hi : N ≤ i) : (aux_sym_9992 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]⟩
    · exact ⟨1, by rw [← h, ← hG.deg, coeff_natDegree, hG.monic.leadingCoeff, map_one]⟩
  rw [mvpoly_coeff_eq_lem_9, hc, coeff_eq_zero_lem_59 (AuxNs781.aux_lem_26817 hG) i hi]
  simp

theorem coeff_lem_42 {a N : ℕ} {G : (AuxStruct153 K)[X]} {α β : K} {lam : AuxStruct153 K} (hD : AuxStruct29 a N G α β lam)
    (i : ℕ) : ((aux_sym_9992 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have ha := hD.a1
    have hc := hD.form.hom i hi.le
    have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - 1) = a * N - a := Nat.mul_sub_one a N
    have h3 : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a hi
    have h1 := mvpoly_lem_119 hc 0
    have h2 := mvpoly_lem_119 hc 1
    have aux_sym_8921 : a * (N - i) - 1 = a * N - 1 - a * i := by omega
    rw [aux_sym_8921] at h1 h2
    have h4 := hD.aux_sym_6910.mul (coeff_of_mvpoly_lem_20 (AuxNs781.aux_lem_26817 hD.form) i)
    have h_step_13311 : a - 1 + (a * (N - 1) - a * i) = a * N - 1 - a * i := by omega
    rw [h_step_13311] at h4
    rw [mvpoly_coeff_eq_lem_9]
    exact ((of_mvpoly_lem_364 h1 α).add (of_mvpoly_lem_364 h2 β)).add h4
  · rw [coeff_eq_zero_lem_52 hD.form α β lam i (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem aux_lem_19187 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    (aux_sym_81 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  of_coeff_lem_3 hG (coeff_of_mvpoly_lem_20 (AuxNs781.aux_lem_26817 hG)) (fun i hi => coeff_eq_zero_lem_59 (AuxNs781.aux_lem_26817 hG) i
    (by
      by_contra h'
      push_neg at h'
      have : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a (by omega)
      omega))

theorem aux_ne_zero_lem_304 {a N : ℕ} {G : (AuxStruct153 K)[X]} {α β : K} {lam : AuxStruct153 K} (hD : AuxStruct29 a N G α β lam) :
    aux_sym_81 G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hP : 0 < a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : a * N * (N - 1) = a * N * N - a * N := Nat.mul_sub_one _ _
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  have aux_sym_7858 : N * (a * N) = a * N * N := mul_comm _ _
  have aux_sym_755 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N hP
  by_cases h_step_6692 : aux_sym_81 G (aux_sym_9992 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [h_step_6692]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega
  · have hΦ := of_coeff_lem_3 hD.form (w := a * N - 1) (coeff_lem_42 hD)
      (fun i hi => coeff_eq_zero_lem_52 hD.form α β lam i (by
        by_contra h'
        push_neg at h'
        have : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a h'
        omega))
    have h := hD.R _ (by rw [h0]; exact dvd_zero _) (dvd_refl _)
    rw [hΦ.totalDegree h_step_6692] at h
    omega

end Discriminant

section Transfer

theorem of_mvpoly_ring_hom_lem_14 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (h : (MvPolynomial.map f p).IsHomogeneous n) : p.IsHomogeneous n := by
  intro e he
  apply h
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero_iff f hf).2 he

theorem of_mvpoly_ring_hom_lem {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S}
    (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : AuxNs6769 a N (G.map (MvPolynomial.map f))) : AuxNs6769 a N G where
  monic := by
    have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
    have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  deg := by rw [← natDegree_map_eq_of_injective (MvPolynomial.map_injective (σ := Fin 2) f hf), h.deg]
  hom i hi := of_mvpoly_ring_hom_lem_14 hf (by rw [← coeff_map]; exact h.hom i hi)

theorem mvpoly_poly_eq_lem_46 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, eval_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem mvpoly_poly_lem_27 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : MvPolynomial (Fin 2) R)
    (x : S) : Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

end Transfer

end aux_sym_5167.D.AuxNs312
