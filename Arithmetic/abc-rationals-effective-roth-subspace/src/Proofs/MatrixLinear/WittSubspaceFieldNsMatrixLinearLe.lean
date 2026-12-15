import Proofs.MatrixLinear.MatrixLinearDegreesNsDegreesMatrixLinearMemPart2

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2 MatrixLinearDegreesNs

theorem matrix_linear_le_lem_2228 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * artinGaloisDef_1394 N q d t ≤ polynomialRingsDef_92 N q d t u ∧
    d * (coreArithmeticDef_2268 N q d t + artinGaloisDef_1394 N q d t) ≤ polynomialRingsDef_92 N q d t u ∧
    d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_1994 N q d t + artinGaloisDef_1394 N q d t) + d * wittSubspaceDef_252 N (coreArithmeticDef_1244 N q t) (coreArithmeticDef_1994 N q d t) +
      d * coreArithmeticDef_2502 N q d t ≤ artinGaloisDef_836 N q d t u ∧
    d * ((N + 1) * coreArithmeticDef_2502 N q d t) + d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_2502 N q d t) ≤ artinGaloisDef_836 N q d t u ∧
    coreArithmeticDef_2502 N q d t ≤ polynomialRingsDef_92 N q d t u ∧ prod_eq_lem_196 N q t ≤ polynomialRingsDef_92 N q d t u ∧ 1 ≤ polynomialRingsDef_92 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + coreArithmeticDef_1244 N q t + prod_eq_lem_196 N q t + kappa11 N q d t + coreArithmeticDef_2268 N q d t + coreArithmeticDef_430
      N q d t + coreArithmeticDef_1526 N q t +
    coreArithmeticDef_1994 N q d t + coreArithmeticDef_2502 N q d t + absDef_366 N q d t u + absDef_60 N q d t u (d + 1) + absDef_54 N q d t u (d + 1) +
    coreArithmeticDef_2932 N q d t + coreArithmeticDef_166 N q t + 10 := ⟨_, rfl⟩
  have hk : polynomialRingsDef_92 N q d t u = S ^ 8 := by rw [hS]; rfl
  have h_le_hyp_916 : artinGaloisDef_836 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_le_hyp_10120 : 10 ≤ S := by omega
  have h_le_hyp_12420 : N ≤ S := by omega
  have h_step_hyp_20084 : d ≤ S := by omega
  have hTS : coreArithmeticDef_2268 N q d t ≤ S := by omega
  have h_mem_hyp_3828 : coreArithmeticDef_1994 N q d t ≤ S := by omega
  have h_step_hyp_47196 : coreArithmeticDef_2502 N q d t ≤ S := by omega
  have h_le_hyp_5492 : coreArithmeticDef_1244 N q t ≤ S := by omega
  have hrS : prod_eq_lem_196 N q t ≤ S := by omega
  have hA1 : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
  have norm_le_lem_26 : coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) ≤ absDef_366 N q d t u := by
    unfold absDef_366
    have h1 : coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) ≤
        2 * coreArithmeticDef_2268 N q d t * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) + coreArithmeticDef_2268 N q d t +
          2 * coreArithmeticDef_2502 N q d t * N := by
      have h_step_hyp_62540 : coreArithmeticDef_430 N q d t ≤ 2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t := by
        have : coreArithmeticDef_430 N q d t ≤ kappa11 N q d t * coreArithmeticDef_430 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) ≤
          coreArithmeticDef_2268 N q d t * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) + coreArithmeticDef_2268 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h_step_hyp_62540) _
      have h_step_hyp_59336 : coreArithmeticDef_2268 N q d t * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) ≤
          2 * coreArithmeticDef_2268 N q d t * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) + coreArithmeticDef_1994 N q d t + coreArithmeticDef_1526 N q t + coreArithmeticDef_166 N q t + 4 ≤
      S := by omega
  have h_eq_hyp_4600 : artinGaloisDef_1394 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have supp_coeff_le_of_mvpoly_poly_lem_80 : wittSubspaceDef_252 N (coreArithmeticDef_1244 N q t) (coreArithmeticDef_1994 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : wittSubspaceDef_302 (coreArithmeticDef_1244 N q t) (coreArithmeticDef_1994 N q d t) = coreArithmeticDef_2502 N q d t := rfl
    unfold wittSubspaceDef_252
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_le_hyp_12420) (by omega)) (by omega)
  have h_le_hyp_12214 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ h_le_hyp_10120
  have h_le_hyp_13102 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h_le_hyp_10120
  have h_le_hyp_15220 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h_le_hyp_10120
  have h_le_hyp_1928 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left h_le_hyp_10120 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have val_fld_3424 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * artinGaloisDef_1394 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_step_hyp_20084 h_eq_hyp_4600
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_hyp_12214, h_le_hyp_13102, h_le_hyp_15220, h_le_hyp_1928, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (coreArithmeticDef_2268 N q d t + artinGaloisDef_1394 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_step_hyp_20084 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_hyp_12214, h_le_hyp_13102, h_le_hyp_15220, h_le_hyp_1928, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_hyp_916, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_1994 N q d t + artinGaloisDef_1394 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_step_hyp_20084 (by omega)
    have h2 : d * wittSubspaceDef_252 N (coreArithmeticDef_1244 N q t) (coreArithmeticDef_1994 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul h_step_hyp_20084 supp_coeff_le_of_mvpoly_poly_lem_80
    have h3 : d * coreArithmeticDef_2502 N q d t ≤ S * S := Nat.mul_le_mul h_step_hyp_20084 h_step_hyp_47196
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_le_hyp_12214, h_le_hyp_13102, h_le_hyp_15220, h_le_hyp_1928, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_hyp_916, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * coreArithmeticDef_2502 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_step_hyp_20084 (Nat.mul_le_mul (by omega) h_step_hyp_47196)
    have h2 : d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_2502 N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_step_hyp_20084 (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_le_hyp_12214, h_le_hyp_13102, h_le_hyp_15220, h_le_hyp_1928, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact h_step_hyp_47196.trans val_fld_3424
  · rw [hk]; exact hrS.trans val_fld_3424
  · rw [hk]; exact (by omega : 1 ≤ S).trans val_fld_3424

section h_step_hyp_6596
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem prime_coeff_eq_lem_2 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : IsPolynomialRingsExistsPred102 p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem matrix_linear_eq_lem_12730 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : MatrixLinearNs966 N q d => (l, i)) (mvpolyPolyMatrixDef_156 (N := N) (q := q) (d := d) R j)) =
      mvpolyPolyMatrixDef_100 K (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j := by
  rw [mvpolyPolyMatrixDef_156, mvpolyPolyMatrixDef_100, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem matrix_linear_eq_of_witt_matrix_lem (h_step_hyp_47926 : IsWittMatrixPrimeLePred2) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ polynomialRingsDef_92 N q d t u) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (C (M₀ : MatrixLinearNs370.AlgClosureLoc6 p) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁ -
            X (MatrixLinearNs966.g, i) * X (MatrixLinearNs966.a, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
              (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) ∧
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (C (M₀ : MatrixLinearNs370.AlgClosureLoc6 p) * (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂ +
            C (combinatoricsGraphDef_306 : MatrixLinearNs370.AlgClosureLoc6 p) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) - X (MatrixLinearNs966.g, i) * X
                    (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
              (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) := by
  have key := fun x => h_step_hyp_47926 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, matrix_linear_eq_lem_12730]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, matrix_linear_eq_lem_12730]

end h_step_hyp_6596

section h_step_hyp_17766
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem matrix_linear_prop_of_witt_matrix_lem (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
            (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁ - X (MatrixLinearNs966.g, i) * X (MatrixLinearNs966.a, i)) ∈ submoduleAbsDef_20 p
                (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)))
    (norm_le_lem_480 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
            (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂ + C (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * mvpolyPolyMatrixDef_100
                (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) -
        X (MatrixLinearNs966.g, i) * X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)))
    (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) ^ δ *
            aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)),
                IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i))]
                        (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) h) -
      C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
              (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
                  mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] h) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) * IsSubmoduleAbsLePred p
          (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, prime_coeff_eq_lem_2] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, prime_coeff_eq_lem_2, prime_coeff_eq_lem_2] at norm_le_lem_480
  have artin_galois_le_lem_2990 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
          mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] h) =
      aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁),
              IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                      (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        ((![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
            mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] : Fin 2 →
                    MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j)) =
        ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁),
                IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                        (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_72, artin_galois_le_lem_2990, ← matrix_linear_eq_of_mvpoly_poly_lem_186 hh, ← matrix_linear_eq_of_mvpoly_poly_lem_186 hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p
      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 :=
          fun l => witt_subspace_mem_lem_518 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (coreArithmeticDef_1244 N q t) l
  refine matrix_linear_mem_of_submodule_lem_132 _ (matrix_linear_mem_of_ideal_lem_70 (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine matrix_linear_mem_of_submodule_lem_104 _ le_rfl ?_
      show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) * IsPolynomialRingsExistsPred102 p
          (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)) -
        C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
            (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) ∈ _
      have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X (MatrixLinearNs966.a, i)) -
          C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
              (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                  (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) =
          -(C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
              (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                  (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) - IsPolynomialRingsExistsPred102 p
                  (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                      (X (MatrixLinearNs966.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                          (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine matrix_linear_mem_of_submodule_lem_104 _ le_rfl ?_
      show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p
              (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i))) -
        C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
            (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂) ∈ _
      have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p
              (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i))) -
          C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
              (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                  (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂) =
          -(C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
              (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                  (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂) + C
                  (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                           (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                               (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁)) -
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                    (X (MatrixLinearNs966.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                        (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i))) +
          (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) • (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p
                   (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                       (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) -
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                    (X (MatrixLinearNs966.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                        (X (MatrixLinearNs966.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem norm_le_lem_480) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) * IsPolynomialRingsExistsPred102 p
          (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hX1 _) (hX1 _)) (by linarith)
    · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p
              (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 le_rfl _) (matrix_linear_mem_lem_1508 (coreArithmeticDef_1244 N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 le_rfl _) (matrix_linear_mem_lem_1508 (coreArithmeticDef_1244 N q t) N _ j₂))
          (by linarith)

end h_step_hyp_17766

theorem matrix_linear_mem_lem_890 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω x) (h : y ≤ x) : Q ∈ IsSubmoduleAbsLePred4 p dep K ω y :=
  supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha)

theorem det_coeff_ne_zero_of_witt_matrix_lem_2 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (wittMatrixWittDef_2 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [wittMatrixWittDef_2, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem matrix_linear_eq_of_mvpoly_poly_lem_134 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    IsPolynomialRingsExistsPred102 p dep K (aeval f h) = aeval (fun j => IsPolynomialRingsExistsPred102 p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem matrix_linear_prop_of_witt_mvpoly_lem {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_discr_finrank_eq_hyp_2 : IsWittMatrixPrimeLePred2)
    (schemes_curves_mem_lem_272 : 1 ≤ polynomialRingsDef_92 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ coreArithmeticDef_2502 N q d t) {δ₁ : ℝ}
    (h_eq_hyp_322 : ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
            (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
                    mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] (h i)) ∈
      (submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u) (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h') (absDef_64 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p)
              (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) * IsSubmoduleAbsLePred p
          (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 δ₁) :
    primeDef_78 p N q d t * mvpolyPolyDef_1124 p N q d t (fun i => mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) ∈
      (submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u) (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h') (absDef_64 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p)
              (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) * IsSubmoduleAbsLePred p
          (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        (max (δ₁ + d * coreArithmeticDef_2502 N q d t) (0 + d * ((N + 1) * coreArithmeticDef_2502 N q d t) +
            d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_2502 N q d t))) := by
  classical
  have h_step_hyp_18170 := fun i => matrix_linear_eq_of_witt_matrix_lem h_discr_finrank_eq_hyp_2 σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i schemes_curves_mem_lem_272
  have hX1 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p
      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 :=
          fun l => witt_subspace_mem_lem_518 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (coreArithmeticDef_1244 N q t) l
  have h_le_hyp_5262 : (0 : ℝ) ≤ coreArithmeticDef_2502 N q d t := Nat.cast_nonneg _
  have val_fld_2864 : (0 : ℝ) ≤ coreArithmeticDef_2268 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h_step_hyp_25952 : ∀ i, (δ i : ℝ) ≤ coreArithmeticDef_2502 N q d t := fun i => by exact_mod_cast hle i
  have zmodDef_270 : primeDef_78 p N q d t = ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) ^ coreArithmeticDef_2502 N q d t := by
    simp only [primeDef_78, map_prod, map_mul, map_pow]
  have coreArithmeticDef_660 : mvpolyPolyDef_1124 p N q d t (fun i => mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) =
      ∏ i, aeval (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          ((![X (MatrixLinearNs966.a, i), X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)] : Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j))
        (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) := by
    simp only [mvpolyPolyDef_1124, map_prod, matrix_linear_eq_of_mvpoly_poly_lem_134]
  have eA : ∀ i, (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      ((![X (MatrixLinearNs966.a, i), X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)] : Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j)) =
      ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)),
          IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at coreArithmeticDef_660
  rw [zmodDef_270, coreArithmeticDef_660, ← Finset.prod_mul_distrib]
  have eT : ∀ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) ^ coreArithmeticDef_2502 N q d t *
      aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)),
          IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i))]
                  (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
              (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) ^ (coreArithmeticDef_2502 N q d t - δ i)) *
      (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) ^ δ i *
        aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)),
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i))]
                    (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i))) := by
    intro i
    have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.g, i)) ^ coreArithmeticDef_2502 N q d t =
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (X (MatrixLinearNs966.g, i)) ^ (coreArithmeticDef_2502 N q d t - δ i) * IsPolynomialRingsExistsPred102 p
                (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1 :=
      fun i => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.g, i)) ^ δ i *
    aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)),
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i))]
                (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) with hα
  set β : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1 :=
      fun i => C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i *
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
                mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] (h i)) with hβ
  set PolynomialRingsNs244 : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1 :=
      fun i => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t *
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.g, i)) ^ (coreArithmeticDef_2502 N q d t - δ i) with hP1
  have h_eq_hyp_9566 : ∀ i, α i ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
      (((N : ℝ) + 1) * coreArithmeticDef_2502 N q d t) := by
    intro i
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_32 (p := p) (ω := 1)
        ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.a, i)),
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i))
      (matrix_linear_prop_of_mvpoly_poly_lem_208 _ (hhom i)).totalDegree_le
    refine matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (matrix_linear_mem_lem_530 (coreArithmeticDef_1244 N q t) _ (δ i)) h1) ?_
    nlinarith [h_step_hyp_25952 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_eq_hyp_6626 : ∀ i, β i ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
      (((N : ℝ) + 1) * coreArithmeticDef_2502 N q d t) := by
    intro i
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_32 (p := p) (ω := 1)
        (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            ((![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
                mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁) ∈ _
          exact matrix_linear_mem_lem_1508 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (coreArithmeticDef_1244 N q t) N _ j₁
        · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂) ∈ _
          exact matrix_linear_mem_lem_1508 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (coreArithmeticDef_1244 N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_134] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (supp_coeff_sum_mem_lem_50 le_rfl (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ coreArithmeticDef_2502 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h_step_hyp_25952 i) hN1 (Nat.cast_nonneg _) h_le_hyp_5262
    nlinarith
  have hdiff := sum_prod_mem_of_mvpoly_poly_lem_10 (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
      (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (coreArithmeticDef_2502 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_le_hyp_5262)
    (fun i _ => matrix_linear_mem_of_submodule_lem_132 _ (matrix_linear_prop_of_witt_matrix_lem hN σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (h_step_hyp_18170 i).1 (h_step_hyp_18170 i).2
        (h i) (hhom i))
      (by nlinarith [h_step_hyp_25952 i]))
    (fun i _ => h_eq_hyp_9566 i) (fun i _ => h_eq_hyp_6626 i)
  have h_prod_mem_hyp_6 : ∏ i, PolynomialRingsNs244 i ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
      (∑ _i : Fin d, ((coreArithmeticDef_2268 N q d t : ℝ) + coreArithmeticDef_2502 N q d t)) :=
    sum_prod_mem_lem_224 _ _ _ fun i _ => matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (matrix_linear_mem_lem_530 (coreArithmeticDef_1244 N q t) _ _)
      (matrix_linear_mem_lem_530 (coreArithmeticDef_1244 N q t) _ _)) (by
        have : ((coreArithmeticDef_2502 N q d t - δ i : ℕ) : ℝ) ≤ coreArithmeticDef_2502 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have coreArithmeticDef_1410 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [coreArithmeticDef_1410] at h_prod_mem_hyp_6
  rw [coreArithmeticDef_1410] at hdiff
  have e2 : (∏ i, PolynomialRingsNs244 i) * ∏ i, α i = (∏ i, PolynomialRingsNs244 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.g, i)) ^ (coreArithmeticDef_2502 N q d t - δ i))) *
        ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t *
          IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                  (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
                      mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] (h i)) := by
    have : (∏ i, PolynomialRingsNs244 i) * ∏ i, β i = (∏ i, (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i * IsPolynomialRingsExistsPred102 p
        (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.g, i)) ^ (coreArithmeticDef_2502 N q d t - δ i))) *
        ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                    (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
                        mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂]
                                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 (le_max_of_le_right (le_of_eq (by ring))))
      (witt_subspace_mem_of_submodule_lem_4 _ h_prod_mem_hyp_6 hdiff)
  · have hQ : ∏ i, (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i * IsPolynomialRingsExistsPred102 p
        (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.g, i)) ^ (coreArithmeticDef_2502 N q d t - δ i)) ∈
        IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
                (∑ _i : Fin d, (coreArithmeticDef_2502 N q d t : ℝ)) :=
      sum_prod_mem_lem_224 _ _ _ fun i _ => matrix_linear_mem_lem_974
          (witt_subspace_mem_lem_190 (abs_mem_lem_232 (supp_coeff_sum_mem_lem_50 le_rfl (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p))) (δ i))
        (matrix_linear_mem_lem_530 (coreArithmeticDef_1244 N q t) _ _)) (by
          have : ((coreArithmeticDef_2502 N q d t - δ i : ℕ) : ℝ) ≤ coreArithmeticDef_2502 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [coreArithmeticDef_1410] at hQ
    exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_4 _ hQ h_eq_hyp_322) (le_max_left _ _)

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
