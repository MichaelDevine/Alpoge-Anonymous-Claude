module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

theorem weighted_homog_prop_of_mvpoly_poly_lem_40 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

theorem weighted_homog_prop_of_mvpoly_poly_lem_14 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

theorem weighted_homog_sum_mem_of_mvpoly_poly_lem_4 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))

theorem weighted_homog_prop_of_mvpoly_poly_lem_84 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))

theorem weighted_homog_prop_of_mvpoly_poly_lem_70 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))

theorem weighted_homog_prop_of_mvpoly_poly_lem_92 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

theorem weighted_homog_prop_of_mvpoly_poly_lem_64 {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])

theorem weighted_homog_deriv_prop_of_mvpoly_poly_lem {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem weighted_homog_prop_of_mvpoly_poly_lem_80 (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights

theorem witt_subspace_eq_lem_640 (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (Arithmetic2.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic2.Roth.wt]

theorem weighted_homog_prop_of_mvpoly_poly_lem_72 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (mvpolyPolySuppDef_86 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    weighted_homog_prop_of_mvpoly_poly_lem_84 (weighted_homog_prop_of_mvpoly_poly_lem_80 p h) (by simpa using h.pow p)
  unfold mvpolyPolySuppDef_86
  exact weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))

section Expansion
variable {R : Type*} [CommRing R]

def IsPolyCoeffSumEqZeroPred (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)

theorem poly_nat_deg_sum_eq_zero_lem {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : IsPolyCoeffSumEqZeroPred T u v Q j = 0 := by
  unfold IsPolyCoeffSumEqZeroPred
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

theorem poly_sum_mem_of_nat_deg_lem {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (IsPolyCoeffSumEqZeroPred T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have h_mem_hyp_4128 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel h_mem_hyp_4128]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsPolyCoeffSumEqZeroPred, map_sum, Finset.sum_mul]

def polyDef_114 (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := IsPolyCoeffSumEqZeroPred T u v Q j
  map_add' Q₁ Q₂ := by simp only [IsPolyCoeffSumEqZeroPred, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [IsPolyCoeffSumEqZeroPred, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end Expansion

section h_step_hyp_34754
variable (p : ℕ) [Fact p.Prime]

theorem deriv_zmod_eq_of_mvpoly_poly_lem (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    CoreArithmeticNs2920 p l m Ψ ^ p = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p +
      C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p := by
  have : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) t) : MatrixLinearNs1918 p) ^ p = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [CoreArithmeticNs2920, add_pow_char, mul_pow, mul_pow, hc, hc]

theorem poly_zmod_eq_of_mvpoly_lem (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    polyZmodMvpolyDef p a b l m Ψ = Polynomial.C (CoreArithmeticNs2920 p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Ψ) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Ψ)) := by
  rw [deriv_zmod_eq_of_mvpoly_poly_lem]
  simp only [polyZmodMvpolyDef, mvpolyPolyDerivDef_54, mvpolyPolyDerivDef_80, map_add, map_sub, map_mul]
  ring

theorem weighted_homog_zmod_prop_of_mvpoly_poly_lem {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (h_mem_hyp_3830 : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (CoreArithmeticNs2920 p l m Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) g ∧
      (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Φ) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Φ)).IsWeightedHomogeneous
          (Arithmetic2.Roth.wt a b) (p * g + p * (a + b)) := by
  have hP : (mvpolyPolyMvpolyDef_204 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ := weighted_homog_prop_of_mvpoly_poly_lem_64 _ hΦ
  have hX : (pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ)).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (δ - a) := by
    simpa [Arithmetic2.Roth.wt] using weighted_homog_deriv_prop_of_mvpoly_poly_lem hP 0
  have hY : (pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (δ - b) := by
    simpa [Arithmetic2.Roth.wt] using weighted_homog_deriv_prop_of_mvpoly_poly_lem hP 1
  have hc : (mvpolyPolyMvpolyDef_56 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (p * δ) :=
    weighted_homog_prop_of_mvpoly_poly_lem_64 _ (weighted_homog_prop_of_mvpoly_poly_lem_72 p hΦ)
  have hA : (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (p * b + p * δ) :=
    weighted_homog_prop_of_mvpoly_poly_lem_40
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) 1).pow p)).mul hc)
      (by simp [Arithmetic2.Roth.wt])
  have hB : (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (p * a + p * δ) :=
    weighted_homog_prop_of_mvpoly_poly_lem_40
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) 0).pow p)).mul hc)
      (by simp [Arithmetic2.Roth.wt])
  rcases h_mem_hyp_3830 with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [CoreArithmeticNs2920]
      exact (weighted_homog_prop_of_mvpoly_poly_lem_92 hX _).add
        (weighted_homog_prop_of_mvpoly_poly_lem_92 (weighted_homog_prop_of_mvpoly_poly_lem_40 hY (by rw [hab])) _)
    · refine weighted_homog_prop_of_mvpoly_poly_lem_84
        (weighted_homog_prop_of_mvpoly_poly_lem_92 (weighted_homog_prop_of_mvpoly_poly_lem_40 hA ?_) _)
        (weighted_homog_prop_of_mvpoly_poly_lem_92 (weighted_homog_prop_of_mvpoly_poly_lem_40 hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [CoreArithmeticNs2920]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact weighted_homog_prop_of_mvpoly_poly_lem_92 hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact weighted_homog_prop_of_mvpoly_poly_lem_70 (weighted_homog_prop_of_mvpoly_poly_lem_92
          (weighted_homog_prop_of_mvpoly_poly_lem_40 hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [CoreArithmeticNs2920]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact weighted_homog_prop_of_mvpoly_poly_lem_92 hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact weighted_homog_prop_of_mvpoly_poly_lem_92 (weighted_homog_prop_of_mvpoly_poly_lem_40 hA (by zify [ha]; ring)) _

theorem witt_subspace_prop_of_weighted_homog_lem {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : MatrixLinearNs1918 p}
    (hh : h.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) 0) (coeff_ne_zero_of_val_lem : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [witt_subspace_eq_lem_640] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => coeff_ne_zero_of_val_lem (by rw [hC, h0, map_zero])).map C

def polynomialRingsDef_1234 (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

theorem mvpoly_poly_inj_eq_lem_8 : Function.Injective polynomialRingsDef_1234 := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [polynomialRingsDef_1234] at h0 h1
  exact Prod.ext h0 h1

def IsWittSubspaceLePred4 (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅

abbrev ConvexMeasureNs240 (a b E T : ℕ) : Type := (j : Fin (T + 1)) → IsWittSubspaceLePred4 p a b E j → CoreArithmeticNs2718 p

def sumDef_246 (a b E T : ℕ) (f : ConvexMeasureNs240 p a b E T) (j : Fin (T + 1)) : MatrixLinearNs1918 p :=
  ∑ q : IsWittSubspaceLePred4 p a b E j, monomial (polynomialRingsDef_1234 q.1) (f j q)

def matrixLinearDef_706 (a b E T : ℕ) : ConvexMeasureNs240 p a b E T →ₗ[CoreArithmeticNs2718 p] ArtinGaloisNs444 p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (sumDef_246 p a b E T f j)
  map_add' f g := by simp [sumDef_246, Finset.sum_add_distrib]
  map_smul' c f := by simp [sumDef_246, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]

variable {p}

theorem coeff_eq_lem_842 {a b E T : ℕ} (f : ConvexMeasureNs240 p a b E T) (j : Fin (T + 1)) :
    (matrixLinearDef_706 p a b E T f).coeff j = sumDef_246 p a b E T f j := by
  simp only [matrixLinearDef_706, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem coeff_eq_zero_lem_190 {a b E T : ℕ} (f : ConvexMeasureNs240 p a b E T) {j : ℕ} (hj : T < j) :
    (matrixLinearDef_706 p a b E T f).coeff j = 0 := by
  simp only [matrixLinearDef_706, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem coeff_lt_lem_26 {a b E T : ℕ} (f : ConvexMeasureNs240 p a b E T) : IsWeightedHomogCoeffEqZeroPred p a b E (matrixLinearDef_706 p a b E T f) := by
  intro j
  by_cases h_step_hyp_26426 : j < T + 1
  · have hc : (matrixLinearDef_706 p a b E T f).coeff j = sumDef_246 p a b E T f ⟨j, h_step_hyp_26426⟩ := coeff_eq_lem_842 f ⟨j, h_step_hyp_26426⟩
    rw [hc]
    constructor
    · refine weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold IsWittSubspaceLePred4 at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [witt_subspace_eq_lem_640, ← hq.2]
        simp [polynomialRingsDef_1234, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold IsWittSubspaceLePred4 at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [coeff_eq_zero_lem_190 f (by omega)]
    exact ⟨weighted_homog_prop_of_mvpoly_poly_lem_14 rfl _, fun _ => rfl⟩

theorem poly_coeff_nat_deg_ne_zero_lem_6 {a b E T : ℕ} (f : ConvexMeasureNs240 p a b E T) : (matrixLinearDef_706 p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => coeff_eq_zero_lem_190 f (by exact_mod_cast hj)

theorem witt_subspace_ne_zero_lem_188 {a b E T : ℕ} {f : ConvexMeasureNs240 p a b E T} (hf : f ≠ 0) : matrixLinearDef_706 p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : ArtinGaloisNs444 p => (P.coeff j).coeff (polynomialRingsDef_1234 q.1)) h0
  simp only [coeff_eq_lem_842, Polynomial.coeff_zero, MvPolynomial.coeff_zero, sumDef_246, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (mvpoly_poly_inj_eq_lem_8 he))]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem finrank_sum_le_lem_2 (a b E T : ℕ) : Module.finrank (CoreArithmeticNs2718 p) (ConvexMeasureNs240 p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then CombinatoricsGraphNs300 a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (IsWittSubspaceLePred4 p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold IsWittSubspaceLePred4 CombinatoricsGraphNs300
  split_ifs <;> simp

theorem weighted_homog_prop_lem_2 {a b E T abs_lt_lem_228 j : ℕ} {u v : MatrixLinearNs1918 p} {Q : ArtinGaloisNs444 p} (hQ : IsWeightedHomogCoeffEqZeroPred p a b E Q)
    (hu : u.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) abs_lt_lem_228)
    (core_arithmetic_eq_lem_15176 : v.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (abs_lt_lem_228 + p * (a + b))) (hj : j ≤ T) :
    (IsPolyCoeffSumEqZeroPred T u v Q j).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (E + T * abs_lt_lem_228 - j * (abs_lt_lem_228 + p * (a + b))) := by
  unfold IsPolyCoeffSumEqZeroPred
  refine weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun i hi => ?_
  have h_mem_hyp_4128 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact weighted_homog_prop_of_mvpoly_poly_lem_14 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact weighted_homog_prop_of_mvpoly_poly_lem_14 (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : MatrixLinearNs1918 p).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) 0 := by
    rw [← map_natCast (C : CoreArithmeticNs2718 p →+* MatrixLinearNs1918 p)]
    exact isWeightedHomogeneous_C _ _
  refine weighted_homog_prop_of_mvpoly_poly_lem_40 ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((weighted_homog_prop_of_mvpoly_poly_lem_70 core_arithmetic_eq_lem_15176).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * abs_lt_lem_228 ≤ T * abs_lt_lem_228 := Nat.mul_le_mul_right abs_lt_lem_228 hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (abs_lt_lem_228 + p * (a + b)) ≤ E + T * abs_lt_lem_228 := by nlinarith
  zify [hE, h_mem_hyp_4128, hji, h3]
  ring

end h_step_hyp_34754

theorem witt_subspace_exists_of_finrank_lem {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩

theorem weighted_homog_eq_lem_22 (h_step_hyp_17770 : IsWeightedHomogPrimeCoprimeExistsPred) (h_step_hyp_47802 : IsPolyWeightedHomogPrimeExistsPred2) (h_step_hyp_51784 : IsPolyPrimeNatDegLePred) : IsMvpolyPolyWeightedHomogExistsPred48 := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ coeff_ne_zero_of_val_lem hrel h_mem_hyp_3830 h_card_hyp_132
  have hh : (mvpolyPolyMvpolyDef_204 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ := weighted_homog_prop_of_mvpoly_poly_lem_64 _ hΦ
  have hlt : Module.finrank (CoreArithmeticNs2718 p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → CoreArithmeticNs2718 p) <
      Module.finrank (CoreArithmeticNs2718 p) (ConvexMeasureNs240 p a b E T) := by
    rw [finrank_sum_le_lem_2, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact h_card_hyp_132
  by_cases hu : IsUnit (mvpolyPolyMvpolyDef_204 p Φ)
  · obtain ⟨f, hf, -⟩ := witt_subspace_exists_of_finrank_lem
      (0 : ConvexMeasureNs240 p a b E T →ₗ[CoreArithmeticNs2718 p] ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → CoreArithmeticNs2718 p)) hlt
    exact ⟨matrixLinearDef_706 p a b E T f, witt_subspace_ne_zero_lem_188 hf, coeff_lt_lem_26 f, poly_coeff_nat_deg_ne_zero_lem_6 f,
      0, 0, 0, fun _ => 0, weighted_homog_prop_of_mvpoly_poly_lem_14 rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (witt_subspace_prop_of_weighted_homog_lem p ha hb (h0 ▸ hh) coeff_ne_zero_of_val_lem)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have h_ne_zero_hyp_1834 : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have h_le_hyp_232 : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, core_arithmetic_eq_lem_15176⟩ := weighted_homog_zmod_prop_of_mvpoly_poly_lem p l m hΦ h_ne_zero_hyp_1834 h_le_hyp_232 h_mem_hyp_3830
  rw [poly_zmod_eq_of_mvpoly_lem]
  have h_step_hyp_2964 : (CoreArithmeticNs2920 p l m Φ ^ p).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (p * g) := by
    simpa using hg.pow p
  have h_sum_hyp_324 : IsRelPrime (CoreArithmeticNs2920 p l m Φ ^ p) (mvpolyPolyMvpolyDef_204 p Φ) := hrel.pow_left
  generalize CoreArithmeticNs2920 p l m Φ ^ p = u at h_step_hyp_2964 h_sum_hyp_324 ⊢
  generalize (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Φ) -
    C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Φ)) = v at core_arithmetic_eq_lem_15176 ⊢
  choose L hL using fun j : Fin (T + 1) => h_step_hyp_17770 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (mvpolyPolyMvpolyDef_204 p Φ) ha hb hab hdvd coeff_ne_zero_of_val_lem hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((polyDef_114 T u v j).restrictScalars (CoreArithmeticNs2718 p)).comp (matrixLinearDef_706 p a b E T))
  obtain ⟨f, hf, hF⟩ := witt_subspace_exists_of_finrank_lem F hlt
  refine ⟨matrixLinearDef_706 p a b E T f, witt_subspace_ne_zero_lem_188 hf, coeff_lt_lem_26 f, poly_coeff_nat_deg_ne_zero_lem_6 f,
    u ^ T, T * (p * g), T, fun j => IsPolyCoeffSumEqZeroPred T u v (matrixLinearDef_706 p a b E T f) j,
    by simpa using h_step_hyp_2964.pow T, h_sum_hyp_324.pow_left, fun j => ?_,
    poly_sum_mem_of_nat_deg_lem u v (poly_coeff_nat_deg_ne_zero_lem_6 f)⟩
  beta_reduce
  by_cases h_step_hyp_26426 : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (weighted_homog_prop_lem_2 (coeff_lt_lem_26 f) h_step_hyp_2964 core_arithmetic_eq_lem_15176 h_step_hyp_26426) hz
    rw [← mul_tsub]
    exact this
  · rw [poly_nat_deg_sum_eq_zero_lem (by omega)]
    exact dvd_zero _

end Arithmetic2.Roth.WittSubspaceNs1056
