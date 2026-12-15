import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace PolynomialRingsPolyNs2

open MvPolynomial Arithmetic2.V.SchemeSetting

section Poly

variable {L A σ : Type} [Field L] [Field A] [Algebra L A]

theorem deg_eq_lem_62 (c : A) (x : σ → A) (d : σ →₀ ℕ) (a : L) :
    aeval (c • x) (monomial d a) = c ^ d.degree * aeval x (monomial d a) := by
  simp only [aeval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have h : (d.prod fun _ k => c ^ k) = c ^ d.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [h]; ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {G : MvPolynomial σ L} {e : ℕ} (hG : G.IsHomogeneous e)
    (c : A) (x : σ → A) : aeval (c • x) G = c ^ e * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [deg_eq_lem_62, Finsupp.degree_apply, ← hG.degree_eq_sum_deg_support hd]

def hom (b : σ) (e : ℕ) (P : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ d ∈ P.support, monomial (d + Finsupp.single b (e - d.degree)) (P.coeff d)

theorem core_arithmetic_le_lem_66 {P : MvPolynomial σ L} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := le_totalDegree hd

theorem artin_galois_prop_of_mvpoly_poly_lem_444 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) :
    (hom b e P).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by
    rw [map_add, Finsupp.degree_single]
    have := core_arithmetic_le_lem_66 hd
    omega)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_830 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) (x : σ → A)
    (hb : x b ≠ 0) : aeval x (hom b e P) = x b ^ e * aeval ((x b)⁻¹ • x) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [deg_eq_lem_62]
  obtain ⟨k, hk⟩ : ∃ k, e = d.degree + k := ⟨e - d.degree, by have := core_arithmetic_le_lem_66 hd; omega⟩
  subst hk
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

end Poly

section ComplexAnalyticNs64

variable {L K : Type} [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1))
  (u : Fin (X.M + 1) → L)

def ConvexMeasureNs670 : Prop := ∀ P Q : MvPolynomial (Fin (X.M + 1)) L,
  aeval (fun a => X.x a / X.x b) P = aeval (fun a => X.x a / X.x b) Q → aeval u P = aeval u Q

theorem mvpoly_poly_eq_lem_1330 {a : K} :
    a ∈ X.artin_galois_eq_lem_7100 b ↔ ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := by
  rw [ArtinGaloisNs80.artin_galois_eq_lem_7100, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

def IsMvpolyPolyExistsPred312 (a : K) : L := by
  classical
  exact if h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a then
    aeval u h.choose else 0

variable {X b u}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_910 (h_deriv_hyp_20 : ConvexMeasureNs670 X b u) {P : MvPolynomial (Fin (X.M + 1)) L} {a : K}
    (hP : aeval (fun i => X.x i / X.x b) P = a) : IsMvpolyPolyExistsPred312 X b u a = aeval u P := by
  have h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := ⟨P, hP⟩
  rw [IsMvpolyPolyExistsPred312, dite_eq_left_of_eq_true (eq_true h)]
  exact h_deriv_hyp_20 _ _ (h.choose_spec.trans hP.symm)

variable (X b u) in
def val_exists_lem (h_deriv_hyp_20 : ConvexMeasureNs670 X b u) : X.artin_galois_eq_lem_7100 b →ₐ[L] L where
  toFun s := IsMvpolyPolyExistsPred312 X b u s
  map_one' := by simpa using polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 (P := 1) (a := 1) (by simp)
  map_mul' s t := by
    obtain ⟨P, hP⟩ := (mvpoly_poly_eq_lem_1330 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (mvpoly_poly_eq_lem_1330 X b).1 t.2
    rw [Subalgebra.coe_mul, polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 (P := P * Q) (by rw [map_mul, hP, hQ]), polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 hP,
      polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 hQ, map_mul]
  map_zero' := by simpa using polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 (P := 0) (a := 0) (by simp)
  map_add' s t := by
    obtain ⟨P, hP⟩ := (mvpoly_poly_eq_lem_1330 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (mvpoly_poly_eq_lem_1330 X b).1 t.2
    rw [Subalgebra.coe_add, polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 (P := P + Q) (by rw [map_add, hP, hQ]), polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 hP,
      polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 hQ, map_add]
  commutes' c := by
    rw [Subalgebra.coe_algebraMap, polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 (P := C c) (by rw [aeval_C])]
    simp

variable (X b u) in
def prime_eventually_lem (h_deriv_hyp_20 : ConvexMeasureNs670 X b u) : PrimeSpectrum (X.artin_galois_eq_lem_7100 b) :=
  ⟨RingHom.ker (val_exists_lem X b u h_deriv_hyp_20), RingHom.ker_isPrime _⟩

theorem mvpoly_poly_ideal_iff_lem_14 (h_deriv_hyp_20 : ConvexMeasureNs670 X b u) : (prime_eventually_lem X b u h_deriv_hyp_20).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (val_exists_lem X b u h_deriv_hyp_20) fun c =>
    ⟨algebraMap L _ c, (val_exists_lem X b u h_deriv_hyp_20).commutes c⟩

theorem norm_iff_lem_94 (h_deriv_hyp_20 : ConvexMeasureNs670 X b u) {r : K} : r ∈ X.localRing b (prime_eventually_lem X b u h_deriv_hyp_20) ↔
    ∃ P S : MvPolynomial (Fin (X.M + 1)) L, aeval u S ≠ 0 ∧
      aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    obtain ⟨S, hS⟩ := (mvpoly_poly_eq_lem_1330 X b).1 s.2
    obtain ⟨P, hP⟩ := (mvpoly_poly_eq_lem_1330 X b).1 hsr
    refine ⟨P, S, fun h0 => hs ?_, by rw [hS, hP]⟩
    change IsMvpolyPolyExistsPred312 X b u s = 0
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 hS, h0]
  · rintro ⟨P, S, hS, h⟩
    refine ⟨⟨_, (mvpoly_poly_eq_lem_1330 X b).2 ⟨S, rfl⟩⟩, fun h0 => hS ?_, ?_⟩
    · have h1 : IsMvpolyPolyExistsPred312 X b u (aeval (fun i => X.x i / X.x b) S) = 0 := h0
      rwa [polynomial_rings_eq_of_mvpoly_poly_lem_910 h_deriv_hyp_20 rfl] at h1
    · change aeval (fun i => X.x i / X.x b) S * r ∈ X.artin_galois_eq_lem_7100 b
      exact h ▸ (mvpoly_poly_eq_lem_1330 X b).2 ⟨P, rfl⟩

variable (X b u) in
def mvpolyPolyMvpolyDef_164 (r : K) : L := by
  classical
  exact if h : ∃ MatrixLinearNs1270 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u MatrixLinearNs1270.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) MatrixLinearNs1270.2 * r = aeval (fun i => X.x i / X.x b) MatrixLinearNs1270.1
    then aeval u h.choose.1 / aeval u h.choose.2 else 0

theorem polynomial_rings_eq_of_mvpoly_poly_lem_510 (h_deriv_hyp_20 : ConvexMeasureNs670 X b u) {r : K} {P S : MvPolynomial (Fin (X.M + 1)) L}
    (hS : aeval u S ≠ 0)
    (h : aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P) :
    mvpolyPolyMvpolyDef_164 X b u r = aeval u P / aeval u S := by
  have h' : ∃ MatrixLinearNs1270 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u MatrixLinearNs1270.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) MatrixLinearNs1270.2 * r = aeval (fun i => X.x i / X.x b) MatrixLinearNs1270.1 :=
    ⟨(P, S), hS, h⟩
  rw [mvpolyPolyMvpolyDef_164, dite_eq_left_of_eq_true (eq_true h')]
  obtain ⟨hS', h2⟩ := h'.choose_spec
  have key := h_deriv_hyp_20 (h'.choose.2 * P) (S * h'.choose.1) (by
    simp only [map_mul]; rw [← h, ← h2]; ring)
  simp only [map_mul] at key
  rw [div_eq_div_iff hS' hS]
  linear_combination -key

variable (X b u) in
def ev (h_deriv_hyp_20 : ConvexMeasureNs670 X b u) : core_arithmetic_eq_lem_236 (prime_eventually_lem X b u h_deriv_hyp_20) →ₐ[L] L where
  toFun r := mvpolyPolyMvpolyDef_164 X b u r
  map_one' := by
    rw [OneMemClass.coe_one, polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 (P := 1) (S := 1) (by simp) (by simp)]
    simp
  map_mul' r t := by
    obtain ⟨P, S, hS, h⟩ := (norm_iff_lem_94 h_deriv_hyp_20).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (norm_iff_lem_94 h_deriv_hyp_20).1 t.2
    rw [MulMemClass.coe_mul, polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 hS h, polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 hT h',
      polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 (P := P * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul]
            linear_combination (aeval (fun i => X.x i / X.x b) T * (t : K)) * h +
          aeval (fun i => X.x i / X.x b) P * h')]
    rw [map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [ZeroMemClass.coe_zero, polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 (P := 0) (S := 1) (by simp) (by simp)]
    simp
  map_add' r t := by
    obtain ⟨P, S, hS, h⟩ := (norm_iff_lem_94 h_deriv_hyp_20).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (norm_iff_lem_94 h_deriv_hyp_20).1 t.2
    rw [AddMemClass.coe_add, polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 hS h, polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 hT h',
      polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 (P := T * P + S * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul, map_add]; linear_combination aeval (fun i => X.x i / X.x b) T * h +
          aeval (fun i => X.x i / X.x b) S * h')]
    simp only [map_mul, map_add]
    field_simp
  commutes' c := by
    change mvpolyPolyMvpolyDef_164 X b u (algebraMap L K c) = c
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 (P := C c) (S := 1) (by simp) (by simp)]
    simp

end ComplexAnalyticNs64

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred1970 := by
  intro cp L K _ _ _ X y b hy hb
  have h_deriv_hyp_20 : ConvexMeasureNs670 X b (fun a => y a / y b) := fun P Q h =>
    sub_eq_zero.1 (by simpa [map_sub] using cp L K X y b (P - Q) hy hb (by simp [map_sub, h]))
  have hx : (fun a => X.x a / X.x b) = (X.x b)⁻¹ • X.x := by
    funext a; simp [div_eq_inv_mul]
  have h_step_hyp_19990 : (fun a => y a / y b) = (y b)⁻¹ • y := by
    funext a; simp [div_eq_inv_mul]
  have hxb := X.x_ne b
  refine ⟨prime_eventually_lem X b _ h_deriv_hyp_20, ev X b _ h_deriv_hyp_20, mvpoly_poly_ideal_iff_lem_14 h_deriv_hyp_20, fun r v => ⟨?_, ?_⟩⟩
  · rintro ⟨G, H, e, hG, hH, h_matrix_mem_hyp_2, hr, core_arithmetic_eq_lem_15176⟩
    have h_step_hyp_30082 : aeval (fun a => y a / y b) H ≠ 0 := by
      rw [h_step_hyp_19990, polynomial_rings_eq_of_mvpoly_poly_lem_662 hH]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) h_matrix_mem_hyp_2
    have h_step_hyp_45232 : aeval X.x H ≠ 0 := by
      intro h0
      apply h_step_hyp_30082
      have := h_deriv_hyp_20 H 0 (by rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hH, h0, mul_zero, map_zero])
      simpa using this
    have hrel : aeval (fun a => X.x a / X.x b) H * r = aeval (fun a => X.x a / X.x b) G := by
      rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hH, polynomial_rings_eq_of_mvpoly_poly_lem_662 hG, hr]
      field_simp
    refine ⟨(norm_iff_lem_94 h_deriv_hyp_20).2 ⟨G, H, h_step_hyp_30082, hrel⟩, ?_⟩
    change mvpolyPolyMvpolyDef_164 X b _ r = v
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 h_step_hyp_30082 hrel, core_arithmetic_eq_lem_15176, h_step_hyp_19990, polynomial_rings_eq_of_mvpoly_poly_lem_662 hH,
      polynomial_rings_eq_of_mvpoly_poly_lem_662 hG]
    have : (y b)⁻¹ ^ e ≠ 0 := pow_ne_zero _ (inv_ne_zero hb)
    field_simp
  · rintro ⟨h, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
    obtain ⟨P, S, hS, hrel⟩ := (norm_iff_lem_94 h_deriv_hyp_20).1 h
    have h_step_hyp_38134 : mvpolyPolyMvpolyDef_164 X b _ r = v := matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_510 h_deriv_hyp_20 hS hrel] at h_step_hyp_38134
    set e := max P.totalDegree S.totalDegree
    have hPe : P.totalDegree ≤ e := le_max_left _ _
    have h_sum_hyp_216 : S.totalDegree ≤ e := le_max_right _ _
    have h_sum_hyp_82 : aeval (fun a => X.x a / X.x b) S ≠ 0 := by
      intro h0
      apply hS
      have := h_deriv_hyp_20 S 0 (by rw [h0, map_zero])
      simpa using this
    refine ⟨hom b e P, hom b e S, e, artin_galois_prop_of_mvpoly_poly_lem_444 b hPe, artin_galois_prop_of_mvpoly_poly_lem_444 b h_sum_hyp_216, ?_, ?_, ?_⟩
    · rw [polynomial_rings_prop_of_mvpoly_poly_lem_830 b h_sum_hyp_216 y hb, ← h_step_hyp_19990]
      exact mul_ne_zero (pow_ne_zero _ hb) hS
    · rw [polynomial_rings_prop_of_mvpoly_poly_lem_830 b hPe X.x hxb, polynomial_rings_prop_of_mvpoly_poly_lem_830 b h_sum_hyp_216 X.x hxb, ← hx, ← hrel]
      field_simp
    · rw [polynomial_rings_prop_of_mvpoly_poly_lem_830 b hPe y hb, polynomial_rings_prop_of_mvpoly_poly_lem_830 b h_sum_hyp_216 y hb, ← h_step_hyp_19990, ← h_step_hyp_38134]
      field_simp

end PolynomialRingsPolyNs2

theorem PolynomialRingsPolyNs2 : IsCoreArithmeticEqPred1970 :=
  PolynomialRingsPolyNs2.ideal_exists_of_prime_lem

end Arithmetic2.PolynomialRingsNs1682
