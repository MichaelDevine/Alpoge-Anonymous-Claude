import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.PolynomialRings.PolynomialRingsNs2138PolynomialRingsMvpoly
import Proofs.CoreArithmetic.TopCoreArithmeticEqPart8
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.MatrixLinear.TensorLiouvilleNs66MvpolyPolyIdeal
import Proofs.ArtinGalois.PolynomialRingsNs1996Zmod58

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530

open MvPolynomial

noncomputable section

theorem mvpoly_poly_le_lem_112 {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let core_arithmetic_le_lem_4728 : Fin s := ⟨1, hs⟩
    have matrix_linear_le_lem_662 : core_arithmetic_le_lem_4728 ≠ i0 := by simp [i0, core_arithmetic_le_lem_4728, Fin.ext_iff]
    let h_mvpoly_poly_hyp_26 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let h_mem_hyp_3796 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) core_arithmetic_le_lem_4728 0)
    have hcomp : h_mem_hyp_3796 = h_mem_hyp_3796.comp h_mvpoly_poly_hyp_26 := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [h_mvpoly_poly_hyp_26, h_mem_hyp_3796, Function.update_apply]
      · simp [h_mvpoly_poly_hyp_26, h_mem_hyp_3796, Function.update_apply, hj]
    have hle : RingHom.ker h_mvpoly_poly_hyp_26 ≤ RingHom.ker h_mem_hyp_3796 := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have coeff_ne_zero_of_val_lem : RingHom.ker h_mvpoly_poly_hyp_26 ≠ RingHom.ker h_mem_hyp_3796 := by
      intro h
      have h2 : X core_arithmetic_le_lem_4728 ∈ RingHom.ker h_mem_hyp_3796 := by
        rw [RingHom.mem_ker]
        simp [h_mem_hyp_3796]
      rw [← h, RingHom.mem_ker] at h2
      simp [h_mvpoly_poly_hyp_26, matrix_linear_le_lem_662] at h2
    have hbot : RingHom.ker h_mvpoly_poly_hyp_26 ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker h_mvpoly_poly_hyp_26 := by
        rw [RingHom.mem_ker]
        simp [h_mvpoly_poly_hyp_26]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime h_mvpoly_poly_hyp_26
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, matrix_linear_eq_lem_12664⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker h_mvpoly_poly_hyp_26)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have h_step_hyp_48448 : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at matrix_linear_eq_lem_12664
      exact hbot matrix_linear_eq_lem_12664.symm
    have := hQ.isMaximal_of_ne_bot h_step_hyp_48448
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [matrix_linear_eq_lem_12664] at hm
    exact coeff_ne_zero_of_val_lem (hm.eq_of_le (RingHom.ker_isPrime h_mem_hyp_3796).ne_top hle)
  have matrix_linear_mem_lem_1702 := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at matrix_linear_mem_lem_1702
  rw [← matrix_linear_mem_lem_1702]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem poly_prop_lem_14 {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem mvpoly_poly_ne_zero_lem_72 {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (matrix_linear_mem_lem_1702 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra coeff_ne_zero_of_val_lem
    apply hcon P coeff_ne_zero_of_val_lem
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← poly_prop_lem_14]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [PolynomialRingsNs360.E.PolynomialRingsNs2138.poly_eq_lem_194] at h2
  have h3 := h2.trans matrix_linear_mem_lem_1702
  norm_num at h3

theorem poly_nat_deg_exists_of_ideal_lem {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have log_height_le_lem_26 : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have h_mem_hyp_2002 : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have IsPolyCoeffNatDegLePred6 : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ IsPolyCoeffNatDegLePred6 H.divX rfl log_height_le_lem_26 h_mem_hyp_2002
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem mvpoly_poly_exists_lem_10 {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (matrix_linear_mem_lem_1702 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := mvpoly_poly_ne_zero_lem_72 p matrix_linear_mem_lem_1702 v F
  obtain ⟨w, G, hw, hG⟩ := poly_nat_deg_exists_of_ideal_lem p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem poly_eq_lem_120 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem matrix_linear_eq_lem_13570 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsMatrixLinearEqPred1664 := by
  intro n k p hp v _ F hF
  have matrix_linear_mem_lem_1702 := mvpoly_poly_le_lem_112 p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := mvpoly_poly_exists_lem_10 p hp.1 matrix_linear_mem_lem_1702 v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [poly_eq_lem_120, Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem mvpoly_poly_eq_lem_2598 {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, poly_eq_lem_120, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem convex_measure_lt_lem_242 (h_step_hyp_23234 : IsMatrixLinearEqPred1664) {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (hp : IsMvpolyPolyIdealEqPred10 p) (F : MvpolyPolyIdealStruct156 n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial PolynomialRingsNs360.AlgebraicNumbers, w ≠ 0 ∧
      ∀ P ∈ MatrixLinearNs838 p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases core_arithmetic_eq_lem_15176 : v ∈ zmodDef_58 p
  · obtain ⟨w, G, hw, hG⟩ := h_step_hyp_23234 n k p hp v core_arithmetic_eq_lem_15176 F hF
    refine ⟨w, hw, fun P hP h_step_hyp_56518 => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [mvpoly_poly_eq_lem_2598, h_step_hyp_56518, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X v - MvPolynomial.C a : MvpolyPolyIdealStruct156 n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact core_arithmetic_eq_lem_15176 hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem poly_abs_eq_zero_lem (w : Polynomial PolynomialRingsNs360.AlgebraicNumbers) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem matrix_linear_prop_of_poly_lem_6 (w : Polynomial PolynomialRingsNs360.AlgebraicNumbers) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := PolynomialRingsNs360.E.PolynomialRingsNs2138.polynomial_rings_eq_of_poly_lem_22 w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem matrix_linear_eq_lem_3870 (h_step_hyp_23234 : IsMatrixLinearEqPred1664) : IsMvpolyPolyIdealEqZeroPred12 := by
  intro n k p hp F hF
  choose w hw hwP using convex_measure_lt_lem_242 h_step_hyp_23234 p hp F hF
  refine ⟨?_, fun P hP h_step_hyp_56518 v => matrix_linear_prop_of_poly_lem_6 (w v) (hw v) _ (hwP v P hP h_step_hyp_56518)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => poly_abs_eq_zero_lem (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem matrix_linear_eq_lem_4388 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsMvpolyPolyIdealEqZeroPred12 := matrix_linear_eq_lem_3870 matrix_linear_eq_lem_13570

theorem matrix_linear_eq_lem_7842 (h_step_hyp_23234 : IsMatrixLinearEqPred1664) : IsIdealAbsExistsPred12 := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : MvpolyPolyIdealStruct156 n k) ∉ p := hi
  by_cases hc : ∃ a : PolynomialRingsNs360.AlgebraicNumbers, algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((matrix_linear_eq_lem_3870 h_step_hyp_23234 n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ MatrixLinearNs838 p, matrixLinearDef_100 P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := h_step_hyp_23234 n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ) (x i)),
        PolynomialRingsNs360.E.PolynomialRingsNs2138.poly_ne_zero_lem_10 Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [mvpoly_poly_eq_lem_2598, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq h_ideal_hyp_104 using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact h_ideal_hyp_104 j P hP.1 hP.2

theorem ideal_exists_lem_80 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsIdealAbsExistsPred12 := matrix_linear_eq_lem_7842 matrix_linear_eq_lem_13570

theorem matrix_linear_eq_of_ideal_lem_88 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ IsMvpolyPolyAbsExistsPred8 p) :
    ∃ x ∈ PolynomialRingsNs360.IsMvpolyPolyIdealEqZeroPred6 (mvpolyPolyIdealDef_20 p), ∀ i : Fin n, algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem matrix_linear_eq_lem_4630 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsIdealEqPred30 := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, coeff_ne_zero_of_val_lem⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := matrix_linear_eq_of_ideal_lem_88 p P hP
    exact ⟨x, hx, by rw [hxP]; exact coeff_ne_zero_of_val_lem⟩
  · obtain ⟨P, hP, coeff_ne_zero_of_val_lem⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := matrix_linear_eq_of_ideal_lem_88 p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact coeff_ne_zero_of_val_lem⟩

theorem mvpoly_poly_exists_lem_46 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsIdealEqPred6 := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : PolynomialRingsNs360.AlgebraicNumbers,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : MvpolyPolyIdealStruct156 n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ IsMvpolyPolyAbsExistsPred8 p, ∀ i, P (Sum.inl i) = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ MatrixLinearNs838 p, ∀ i, P (Sum.inl i) = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold PolynomialRingsNs360.IsMvpolyPolyIdealExistsPred180 at hc1
  split_ifs at hc1 with hii
  · rw [show matrixLinearDef_100 P i = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', coeff_ne_zero_of_val_lem⟩ := hp.1 i _ hc1
    exact coeff_ne_zero_of_val_lem (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show matrixLinearDef_100 P i = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (a i) from hG P hP i,
      show matrixLinearDef_100 P i' = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', coeff_ne_zero_of_val_lem⟩ := hp.2.1 i i' N hii
    apply coeff_ne_zero_of_val_lem
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem matrix_linear_exists_lem_1372 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsArtinGaloisEqPred2038 := by
  intro h_eq_hyp_3170 hcon hns h_step_hyp_6472 h_step_hyp_26934 hconst A B hA hU n k p hp h_step_hyp_42092
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ zmodDef_58 p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := h_eq_hyp_3170 A B hA hU PolynomialRingsNs360.AlgebraicNumbers n (mvpolyPolyIdealDef_20 p) hprime hdim (hns n k p h_step_hyp_42092)
    refine (hfin.biUnion (t := fun x => {P | P ∈ MatrixLinearNs838 p ∧ matrixLinearDef_100 P = x})
      (fun x _ => h_step_hyp_26934 n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨h_step_hyp_10226, core_arithmetic_le_lem_4728, h_eq_hyp_3084, core_arithmetic_le_lem_2850, h_integrable_hyp_156, coeff_ne_zero_of_val_lem, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨matrixLinearDef_100 P, ⟨h_step_hyp_6472 n k p P h_step_hyp_10226, core_arithmetic_le_lem_4728, h_eq_hyp_3084, core_arithmetic_le_lem_2850, h_integrable_hyp_156, coeff_ne_zero_of_val_lem, h1, h2⟩, h_step_hyp_10226, rfl⟩
  · push Not at hi
    rw [hconst n k p h_step_hyp_42092 hi]
    exact Set.finite_empty

theorem matrix_linear_prop_of_mvpoly_poly_lem_396 {σ : Type} (Q : Ideal (MvPolynomial σ PolynomialRingsNs360.AlgebraicNumbers)) (hQ : Q.IsPrime)
    (a : σ → PolynomialRingsNs360.AlgebraicNumbers) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ PolynomialRingsNs360.AlgebraicNumbers, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra coeff_ne_zero_of_val_lem
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 coeff_ne_zero_of_val_lem).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem matrix_linear_prop_of_mvpoly_poly_lem_108 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (hp : IsMvpolyPolyIdealEqPred10 p)
    (Q : Ideal (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers)) (hQ : Q.IsPrime) (hle : mvpolyPolyIdealDef_20 p ≤ Q)
    (f : MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers) (h_mem_hyp_2654 : f ∈ Q) (hfp : f ∉ mvpolyPolyIdealDef_20 p) : Q.IsMaximal := by
  have h_eq_hyp_1296 := mvpoly_poly_le_lem_112 p hp.1 hp.2.1.le
  have hpX := prime_eq_of_ideal_lem_8 p hp
  have h_step_hyp_62764 : Algebra.trdeg PolynomialRingsNs360.AlgebraicNumbers (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := PolynomialRingsNs360.AlgebraicNumbers) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) h_eq_hyp_1296
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := mvpoly_poly_exists_lem_10 (mvpolyPolyIdealDef_20 p) hpX h_step_hyp_62764 i f hfp
    have h_step_hyp_52394 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap PolynomialRingsNs360.AlgebraicNumbers (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers))
          (MvPolynomial.X i)) f) h_mem_hyp_2654
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at h_step_hyp_52394
    rcases hQ.mem_or_mem h_step_hyp_52394 with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, h_step_hyp_4534⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using h_step_hyp_4534
  choose a ha using hx
  exact matrix_linear_prop_of_mvpoly_poly_lem_396 Q hQ a ha

theorem abs_le_lem_342 {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h_eq_hyp_8490 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at h_eq_hyp_8490
      exact ENat.top_ne_one h_eq_hyp_8490.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem matrix_linear_eq_lem_9156 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsMvpolyPolyIdealExistsPred152 := by
  intro n k p hp hex
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hex
  have h_step_hyp_4400 : ∀ a : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : MvpolyPolyIdealStruct156 n k) ∉ p := matrix_linear_eq_zero_lem_1390
  have hpX := prime_eq_of_ideal_lem_8 p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p) := Ideal.Quotient.isDomain _
  have h_val_hyp_138 : Ring.KrullDimLE 1 (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (mvpolyPolyIdealDef_20 p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, h_step_hyp_21172⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h_mem_hyp_2654 : f ∈ Q := hzI
    have hfp : f ∉ mvpolyPolyIdealDef_20 p := fun h => h_step_hyp_21172 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have h_le_hyp_14056 : mvpolyPolyIdealDef_20 p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have h_eq_hyp_5318 := matrix_linear_prop_of_mvpoly_poly_lem_108 p hp Q hQp h_le_hyp_14056 f h_mem_hyp_2654 hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (mvpolyPolyIdealDef_20 p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact h_le_hyp_14056
    have mvpoly_poly_coeff_eq_lem_106 := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (mvpolyPolyIdealDef_20 p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at mvpoly_poly_coeff_eq_lem_106
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p) := by
    intro h0
    have h_step_hyp_18522 := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p)
    have hmax : (mvpolyPolyIdealDef_20 p).IsMaximal := Ideal.Quotient.maximal_of_isField _ h_step_hyp_18522
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := PolynomialRingsNs360.AlgebraicNumbers)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ mvpolyPolyIdealDef_20 p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact h_step_hyp_4400 (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 h_val_hyp_138
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact abs_le_lem_342 h1 h0

theorem matrix_linear_eq_lem_7360 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsArtinGaloisEqPred1416 := fun _ => matrix_linear_eq_lem_9156

theorem matrix_linear_eq_lem_11528 : TensorLiouvilleNs66.CoreArithmeticNs3660 :=
  matrix_linear_exists_lem_1372 PolynomialRingsNs360.Top.core_arithmetic_eq_lem_16898 matrix_linear_eq_lem_9156 matrix_linear_eq_lem_4630 TensorLiouvilleNs66.PolynomialRingsNs1996.mvpoly_poly_eq_zero_lem_44
    ideal_exists_lem_80 mvpoly_poly_exists_lem_46

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530
