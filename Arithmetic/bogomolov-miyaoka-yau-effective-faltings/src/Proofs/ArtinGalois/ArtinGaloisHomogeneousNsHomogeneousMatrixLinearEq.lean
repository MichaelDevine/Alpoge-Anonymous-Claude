import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisHomogeneousNs

section Homogeneous

variable {σ k F : Type} [Field k] [Field F] [Algebra k F]

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : F)
    (v : σ → F) : aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← IsPolyCoeffNatDegLePred6, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {M : ℕ}

def mvpolyPolyTotDegDef_4 (P : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ e ∈ Finset.range (P.totalDegree + 1), X 0 ^ (P.totalDegree - e) * homogeneousComponent e P

theorem tot_deg_prop_of_mvpoly_poly_lem_12 (P : MvPolynomial (Fin (M + 1)) k) :
    (mvpolyPolyTotDegDef_4 P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (P.totalDegree - e)).mul
    (homogeneousComponent_isHomogeneous e P)
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))] at h

theorem artin_galois_eq_of_mvpoly_poly_lem_26 {v : Fin (M + 1) → F} (core_arithmetic_eq_lem_15176 : v 0 = 1) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval v (mvpolyPolyTotDegDef_4 P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [mvpolyPolyTotDegDef_4, core_arithmetic_eq_lem_15176, map_sum]

theorem tot_deg_eq_of_mvpoly_poly_lem_22 (y : Fin (M + 1) → F) (h0 : y 0 ≠ 0) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval (fun i => (y 0)⁻¹ * y i) P = (y 0)⁻¹ ^ P.totalDegree * aeval y (mvpolyPolyTotDegDef_4 P) := by
  rw [← artin_galois_eq_of_mvpoly_poly_lem_26 (v := fun i => (y 0)⁻¹ * y i) (inv_mul_cancel₀ h0),
    matrix_linear_eq_of_mvpoly_poly_lem_186 (tot_deg_prop_of_mvpoly_poly_lem_12 P)]

end Homogeneous

section Fractions

variable {σ k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  {x : σ → K} {v : σ → F}

variable (x v) in
def ArtinGaloisSpreadNs8 (a : K) (PQ : MvPolynomial σ k × MvPolynomial σ k) : Prop :=
  aeval v PQ.2 ≠ 0 ∧ aeval x PQ.2 * a = aeval x PQ.1

theorem artin_galois_prop_of_mvpoly_poly_lem_204 {a b : K} {PQ h_mvpoly_poly_hyp_8 : MvPolynomial σ k × MvPolynomial σ k} (ha : ArtinGaloisSpreadNs8 x v a PQ)
    (hb : ArtinGaloisSpreadNs8 x v b h_mvpoly_poly_hyp_8) :
    ArtinGaloisSpreadNs8 x v (a + b) (PQ.1 * h_mvpoly_poly_hyp_8.2 + h_mvpoly_poly_hyp_8.1 * PQ.2, PQ.2 * h_mvpoly_poly_hyp_8.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul, map_add]
  linear_combination aeval x h_mvpoly_poly_hyp_8.2 * ha.2 + aeval x PQ.2 * hb.2

theorem artin_galois_prop_of_mvpoly_poly_lem_420 {a b : K} {PQ h_mvpoly_poly_hyp_8 : MvPolynomial σ k × MvPolynomial σ k} (ha : ArtinGaloisSpreadNs8 x v a PQ)
    (hb : ArtinGaloisSpreadNs8 x v b h_mvpoly_poly_hyp_8) : ArtinGaloisSpreadNs8 x v (a * b) (PQ.1 * h_mvpoly_poly_hyp_8.1, PQ.2 * h_mvpoly_poly_hyp_8.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul]
  linear_combination (aeval x h_mvpoly_poly_hyp_8.2 * b) * ha.2 + aeval x PQ.1 * hb.2

theorem artin_galois_prop_of_mvpoly_poly_lem_50 {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k} (ha : ArtinGaloisSpreadNs8 x v a PQ) :
    ArtinGaloisSpreadNs8 x v (-a) (-PQ.1, PQ.2) := by
  refine ⟨ha.1, ?_⟩
  simp only [map_neg]
  linear_combination -ha.2

theorem mvpoly_poly_eq_lem_2170 (c : k) : ArtinGaloisSpreadNs8 x v (algebraMap k K c) (C c, 1) := by
  simp [ArtinGaloisSpreadNs8]

theorem mvpoly_poly_eq_lem_1506 (i : σ) : ArtinGaloisSpreadNs8 x v (x i) ((X i : MvPolynomial σ k), 1) := by
  simp [ArtinGaloisSpreadNs8]

variable (k x v) in
def IsSubmoduleMatrixMatrixNeZeroPred : Prop := ∀ P : MvPolynomial σ k, aeval x P = 0 → aeval v P = 0

theorem artin_galois_eq_of_mvpoly_poly_lem_72 (core_arithmetic_eq_lem_15176 : IsSubmoduleMatrixMatrixNeZeroPred k x v) {a : K} {PQ h_mvpoly_poly_hyp_8 : MvPolynomial σ k × MvPolynomial σ k}
    (h : ArtinGaloisSpreadNs8 x v a PQ) (h' : ArtinGaloisSpreadNs8 x v a h_mvpoly_poly_hyp_8) :
    aeval v PQ.1 / aeval v PQ.2 = aeval v h_mvpoly_poly_hyp_8.1 / aeval v h_mvpoly_poly_hyp_8.2 := by
  rw [div_eq_div_iff h.1 h'.1]
  have := core_arithmetic_eq_lem_15176 (PQ.1 * h_mvpoly_poly_hyp_8.2 - h_mvpoly_poly_hyp_8.1 * PQ.2) (by simp only [map_sub, map_mul, ← h.2, ← h'.2]; ring)
  simpa [map_sub, map_mul, sub_eq_zero] using this

variable (k x v) in
def artinGaloisDef_1254 : Subring K where
  carrier := {a | ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, ArtinGaloisSpreadNs8 x v a PQ}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, artin_galois_prop_of_mvpoly_poly_lem_420 ha hb⟩
  one_mem' := ⟨(1, 1), by simp [ArtinGaloisSpreadNs8]⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, artin_galois_prop_of_mvpoly_poly_lem_204 ha hb⟩
  zero_mem' := ⟨(0, 1), by simp [ArtinGaloisSpreadNs8]⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, artin_galois_prop_of_mvpoly_poly_lem_50 ha⟩

theorem mvpoly_poly_prop_lem_76 {a : K} :
    a ∈ artinGaloisDef_1254 k x v ↔ ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, ArtinGaloisSpreadNs8 x v a PQ :=
  Iff.rfl

variable (k x v) in
def polynomialRingsDef (a : artinGaloisDef_1254 k x v) : MvPolynomial σ k × MvPolynomial σ k :=
  (mvpoly_poly_prop_lem_76.mp a.2).choose

theorem artin_galois_eq_lem_4572 (a : artinGaloisDef_1254 k x v) : ArtinGaloisSpreadNs8 x v a (polynomialRingsDef k x v a) :=
  (mvpoly_poly_prop_lem_76.mp a.2).choose_spec

variable (k x v) in
def mvpolyPolyDef_800 (a : artinGaloisDef_1254 k x v) : F := aeval v (polynomialRingsDef k x v a).1 / aeval v (polynomialRingsDef k x v a).2

theorem artin_galois_eq_of_mvpoly_poly_lem_126 (core_arithmetic_eq_lem_15176 : IsSubmoduleMatrixMatrixNeZeroPred k x v) {a : artinGaloisDef_1254 k x v}
    {PQ : MvPolynomial σ k × MvPolynomial σ k} (h : ArtinGaloisSpreadNs8 x v a PQ) :
    mvpolyPolyDef_800 k x v a = aeval v PQ.1 / aeval v PQ.2 :=
  artin_galois_eq_of_mvpoly_poly_lem_72 core_arithmetic_eq_lem_15176 (artin_galois_eq_lem_4572 a) h

def artinGaloisDef_1344 (core_arithmetic_eq_lem_15176 : IsSubmoduleMatrixMatrixNeZeroPred k x v) : CoreArithmeticNs62 K F where
  A := artinGaloisDef_1254 k x v
  φ :=
    { toFun := mvpolyPolyDef_800 k x v
      map_one' := by
        rw [artin_galois_eq_of_mvpoly_poly_lem_126 core_arithmetic_eq_lem_15176 (a := 1) (PQ := (1, 1)) (by simp [ArtinGaloisSpreadNs8])]
        simp
      map_mul' := fun a b => by
        rw [artin_galois_eq_of_mvpoly_poly_lem_126 core_arithmetic_eq_lem_15176 (artin_galois_prop_of_mvpoly_poly_lem_420 (artin_galois_eq_lem_4572 a) (artin_galois_eq_lem_4572 b)), mvpolyPolyDef_800,
          mvpolyPolyDef_800, map_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        rw [artin_galois_eq_of_mvpoly_poly_lem_126 core_arithmetic_eq_lem_15176 (a := 0) (PQ := (0, 1)) (by simp [ArtinGaloisSpreadNs8])]
        simp
      map_add' := fun a b => by
        rw [artin_galois_eq_of_mvpoly_poly_lem_126 core_arithmetic_eq_lem_15176 (artin_galois_prop_of_mvpoly_poly_lem_204 (artin_galois_eq_lem_4572 a) (artin_galois_eq_lem_4572 b)), mvpolyPolyDef_800,
          mvpolyPolyDef_800, div_add_div _ _ (artin_galois_eq_lem_4572 a).1 (artin_galois_eq_lem_4572 b).1]
        simp only [map_mul, map_add]
        ring }

theorem artin_galois_eq_of_mvpoly_poly_lem_286 (core_arithmetic_eq_lem_15176 : IsSubmoduleMatrixMatrixNeZeroPred k x v) {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k}
    (h : ArtinGaloisSpreadNs8 x v a PQ) : (artinGaloisDef_1344 core_arithmetic_eq_lem_15176).val a = aeval v PQ.1 / aeval v PQ.2 := by
  have ha : a ∈ (artinGaloisDef_1344 core_arithmetic_eq_lem_15176).A := ⟨PQ, h⟩
  simp only [CoreArithmeticNs62.val, ha, ↓reduceDIte]
  exact artin_galois_eq_of_mvpoly_poly_lem_126 core_arithmetic_eq_lem_15176 (a := ⟨a, ha⟩) h

end Fractions

end Arithmetic2.WittSubspaceNs904.ArtinGaloisHomogeneousNs

namespace Arithmetic2.WittSubspaceNs904

open ArtinGaloisHomogeneousNs

theorem mvpoly_poly_exists_lem_114 : MvpolyPolyStruct72 := by
  intro k K _ _ _ Y T
  classical
  have hT : ∀ t : K, ∃ PQ : MvPolynomial (Fin (Y.M + 1)) k × MvPolynomial (Fin (Y.M + 1)) k,
      aeval Y.x PQ.2 ≠ 0 ∧ aeval Y.x PQ.2 * t = aeval Y.x PQ.1 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.adjoin_x ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k Y.x t).mp ht
    by_cases hs : aeval Y.x s = 0
    · exact ⟨(0, 1), by simp, by simp [hrs, hs]⟩
    · exact ⟨(r, s), hs, by rw [hrs]; field_simp⟩
  choose PQ hPQ using hT
  refine ⟨X 0 * ∏ t ∈ T, mvpolyPolyTotDegDef_4 (PQ t).2, 1 + ∑ t ∈ T, (PQ t).2.totalDegree,
    (isHomogeneous_X _ _).mul (IsHomogeneous.prod _ _ _ fun t _ => tot_deg_prop_of_mvpoly_poly_lem_12 _), ?_, ?_⟩
  · simp only [map_mul, map_prod, aeval_X, Y.x_zero, one_mul, artin_galois_eq_of_mvpoly_poly_lem_26 Y.x_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (hPQ t).1
  · intro F _ _ y hy hG
    simp only [map_mul, map_prod, aeval_X] at hG
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul hG
    have val_fld_2864 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG)
    have core_arithmetic_eq_lem_15176 : IsSubmoduleMatrixMatrixNeZeroPred k Y.x fun i => (y 0)⁻¹ * y i := by
      intro P hP
      rw [tot_deg_eq_of_mvpoly_poly_lem_22 y h0, hy.2 _ _ (tot_deg_prop_of_mvpoly_poly_lem_12 P)
        (by rw [artin_galois_eq_of_mvpoly_poly_lem_26 Y.x_zero]; exact hP), mul_zero]
    refine ⟨artinGaloisDef_1344 core_arithmetic_eq_lem_15176, fun t ht => mvpoly_poly_prop_lem_76.mpr ⟨PQ t, And.intro ?_ (hPQ t).2⟩, fun c => ?_,
      fun i => ⟨mvpoly_poly_prop_lem_76.mpr ⟨_, mvpoly_poly_eq_lem_1506 i⟩, ?_⟩⟩
    · rw [tot_deg_eq_of_mvpoly_poly_lem_22 y h0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (val_fld_2864 t ht)
    · rw [artin_galois_eq_of_mvpoly_poly_lem_286 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_2170 c)]
      simp
    · rw [artin_galois_eq_of_mvpoly_poly_lem_286 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_1506 i)]
      simp [h0]

end Arithmetic2.WittSubspaceNs904
