import Proofs.MatrixLinear.MatrixLinearDegreesNsDegreesMatrixLinearMemPart3
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2 MatrixLinearDegreesNs

theorem matrix_linear_le_lem_2228 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * artinGaloisDef_1582 N q d t ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + artinGaloisDef_1582 N q d t) ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + kappa14 N q d t + artinGaloisDef_1582 N q d t) + d * wittSubspaceDef_252 N (kappa10 N q t) (kappa14 N q d
        t) +
      d * kappa16 N q d t ≤ artinGaloisDef_326 N q d t u ∧
    d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) ≤ artinGaloisDef_326 N q d t u ∧
    kappa16 N q d t ≤ kappa22 N q d t u ∧ kappa5 N t ≤ kappa22 N q d t u ∧ 1 ≤ kappa22 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t +
      kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d +
        1) +
    kappa21 N q d t + kappa20 N q t + 10 := ⟨_, rfl⟩
  have hk : kappa22 N q d t u = S ^ 8 := by rw [hS]; rfl
  have h_le_hyp_916 : artinGaloisDef_326 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_le_hyp_10120 : 10 ≤ S := by omega
  have h_le_hyp_12420 : N ≤ S := by omega
  have h_step_hyp_20084 : d ≤ S := by omega
  have hTS : kappa12 N q d t ≤ S := by omega
  have h_mem_hyp_3828 : kappa14 N q d t ≤ S := by omega
  have h_step_hyp_47196 : kappa16 N q d t ≤ S := by omega
  have h_le_hyp_5492 : kappa10 N q t ≤ S := by omega
  have hrS : kappa5 N t ≤ S := by omega
  have hA1 : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
  have norm_le_lem_26 : kappa12 N q d t * (kappa13 N q d t + 1) ≤ kappa17 N q d t u := by
    unfold kappa17
    have h1 : kappa12 N q d t * (kappa13 N q d t + 1) ≤
        2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
          2 * kappa16 N q d t * N := by
      have h_step_hyp_62540 : kappa13 N q d t ≤ 2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t := by
        have : kappa13 N q d t ≤ kappa11 N q d t * kappa13 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : kappa12 N q d t * (kappa13 N q d t + 1) ≤
          kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h_step_hyp_62540) _
      have h_step_hyp_59336 : kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) ≤
          2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4 ≤ S
      := by omega
  have h_eq_hyp_4600 : artinGaloisDef_1582 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have supp_coeff_le_of_mvpoly_poly_lem_80 : wittSubspaceDef_252 N (kappa10 N q t) (kappa14 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : wittSubspaceDef_302 (kappa10 N q t) (kappa14 N q d t) = kappa16 N q d t := rfl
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
    calc d * artinGaloisDef_1582 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_step_hyp_20084 h_eq_hyp_4600
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_hyp_12214, h_le_hyp_13102, h_le_hyp_15220, h_le_hyp_1928, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (kappa12 N q d t + artinGaloisDef_1582 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_step_hyp_20084 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_hyp_12214, h_le_hyp_13102, h_le_hyp_15220, h_le_hyp_1928, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_hyp_916, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (kappa12 N q d t + kappa14 N q d t + artinGaloisDef_1582 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_step_hyp_20084 (by omega)
    have h2 : d * wittSubspaceDef_252 N (kappa10 N q t) (kappa14 N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
      Nat.mul_le_mul h_step_hyp_20084 supp_coeff_le_of_mvpoly_poly_lem_80
    have h3 : d * kappa16 N q d t ≤ S * S := Nat.mul_le_mul h_step_hyp_20084 h_step_hyp_47196
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_le_hyp_12214, h_le_hyp_13102, h_le_hyp_15220, h_le_hyp_1928, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_hyp_916, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * kappa16 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_step_hyp_20084 (Nat.mul_le_mul (by omega) h_step_hyp_47196)
    have h2 : d * (kappa12 N q d t + kappa16 N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_step_hyp_20084 (by omega)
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

omit [Fact p.Prime] in
private theorem prime_coeff_eq_lem_2 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : IsPolynomialRingsExistsPred102 p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem matrix_linear_eq_lem_6044 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : MatrixLinearNs1618 N q d (kappa5 N t) => (l, i)) (mvpolyPolyMatrixDef_48 (N := N) (q := q) (d := d) (r₁
        := kappa5 N t) R j)) =
      mvpolyPolyMatrixDef_100 K (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j := by
  rw [mvpolyPolyMatrixDef_48, mvpolyPolyMatrixDef_100, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem matrix_linear_eq_of_witt_matrix_lem (h_step_hyp_47926 : IsWittMatrixPrimeLePred4) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ kappa22 N q d t u) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀ :
            MatrixLinearNs370.AlgClosureLoc6 p) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N
                t)), i)) j₁ -
            X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.a, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) ∧
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀ :
            MatrixLinearNs370.AlgClosureLoc6 p) * (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N
                t)), i)) j₂ +
            C (combinatoricsGraphDef_306 : MatrixLinearNs370.AlgClosureLoc6 p) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                (kappa5 N t)), i)) j₁) - X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10
                    N q t + 1) (kappa22 N q d t u)
              (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) := by
  have key := fun x => h_step_hyp_47926 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, matrix_linear_eq_lem_6044]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, matrix_linear_eq_lem_6044]

end h_step_hyp_6596

section h_step_hyp_17766
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem matrix_linear_prop_of_witt_matrix_lem (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀
        : (MatrixLinearNs370.AlgClosureLoc6 p)) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N
            t)), i)) j₁ - X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.a, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t +
                1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)))
    (norm_le_lem_480 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀
        : (MatrixLinearNs370.AlgClosureLoc6 p)) * (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5
            N t)), i)) j₂ + C (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y
                b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) -
        X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g,
            i)) ^ δ *
            aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
                (MatrixLinearNs1618.a, i)), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                    1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))] (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) h) -
      C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
          1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q
              d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                  (kappa5 N t)), i)) j₂] h) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) * IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d
              (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, prime_coeff_eq_lem_2] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, prime_coeff_eq_lem_2, prime_coeff_eq_lem_2] at norm_le_lem_480
  have artin_galois_le_lem_2990 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval
      ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100
          (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] h) =
      aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100
          (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)),
              i)) j₁), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                  1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q
                      d (kappa5 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (MatrixLinearNs370.AlgClosureLoc6 p) ((![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N
            t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j)) =
        ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100
            (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)),
                i)) j₁), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                    1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N
                        q d (kappa5 N t)), i)) j₂)] := by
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
  have hX1 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6
      p) (X l) ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6
          p) 1 1 :=
              fun l => MatrixLinearDegreesNs.witt_subspace_mem_lem_518 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (kappa10 N q t) l
  refine matrix_linear_mem_of_submodule_lem_132 _ (matrix_linear_mem_of_ideal_lem_70 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine matrix_linear_mem_of_submodule_lem_104 _ le_rfl ?_
      show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
          (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)) -
        C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                (kappa5 N t)), i)) j₁) ∈ _
      have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
          (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)) -
          C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                  (kappa5 N t)), i)) j₁) =
          -(C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t
              + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                  (kappa5 N t)), i)) j₁) - IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t
                      + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t)
                          × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine matrix_linear_mem_of_submodule_lem_104 _ le_rfl ?_
      show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
          (MatrixLinearNs1618.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
              (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) -
        C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                (kappa5 N t)), i)) j₂) ∈ _
      have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
          (MatrixLinearNs1618.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
              (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) -
          C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                  (kappa5 N t)), i)) j₂) =
          -(C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t
              + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d
                  (kappa5 N t)), i)) j₂) + C (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d
                      (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p)
                          (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁)) -
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
                    (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                        1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))) +
          (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) • (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N
                   t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' =>
                       ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) -
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
                    (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                        1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem norm_le_lem_480) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
        (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hX1 _) (hX1 _)) (by linarith)
    · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
        (MatrixLinearNs1618.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
            (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N
            t)), i)) j₁) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 le_rfl _) (matrix_linear_mem_lem_1508 (kappa10 N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N
            t)), i)) j₂) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 le_rfl _) (matrix_linear_mem_lem_1508 (kappa10 N q t) N _ j₂)) (by
          linarith)

end h_step_hyp_17766

end ExplicitBounds.WittSubspaceNs696
