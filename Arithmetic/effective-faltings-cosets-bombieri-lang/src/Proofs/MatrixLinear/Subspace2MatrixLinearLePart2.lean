module
public import Proofs.MatrixLinear.MatrixLinearDegreesNsDegreesMatrixLinearMem

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2 MatrixLinearDegreesNs

private theorem matrix_linear_le_lem_2228 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * artinGaloisDef_1582 N q d t ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + artinGaloisDef_1582 N q d t) ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + kappa14 N q d t + artinGaloisDef_1582 N q d t) + d * wittSubspaceDef_202 N (kappa10 N q t) (kappa14 N q d t) +
      d * kappa16 N q d t ≤ artinGaloisDef_326 N q d t u ∧
    d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) ≤ artinGaloisDef_326 N q d t u ∧
    kappa16 N q d t ≤ kappa22 N q d t u ∧ kappa5 N t ≤ kappa22 N q d t u ∧ 1 ≤ kappa22 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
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
  have hbase : kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4 ≤ S := by omega
  have h_eq_hyp_4600 : artinGaloisDef_1582 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have supp_coeff_le_of_mvpoly_poly_lem_80 : wittSubspaceDef_202 N (kappa10 N q t) (kappa14 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : kappa2 (kappa10 N q t) (kappa14 N q d t) = kappa16 N q d t := rfl
    unfold wittSubspaceDef_202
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
    have h2 : d * wittSubspaceDef_202 N (kappa10 N q t) (kappa14 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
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

private theorem prime_coeff_eq_lem_2 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : IsPolynomialRingsExistsPred102 p dep K (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem matrix_linear_eq_lem_6044 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : MatrixLinearNs1618 N q d (kappa5 N t) => (l, i)) (mvpolyPolyMatrixDef_48 (N := N) (q := q) (d := d) (r₁ := kappa5 N t) R j)) =
      mvpolyPolyMatrixDef_100 K (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j := by
  rw [mvpolyPolyMatrixDef_48, mvpolyPolyMatrixDef_100, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

private theorem matrix_linear_eq_of_witt_matrix_lem (h_step_hyp_47926 : IsWittMatrixPrimeLePred4) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hk : 1 ≤ kappa22 N q d t u) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀ : MatrixLinearNs370.AlgClosureLoc6 p) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁ -
            X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.a, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) ∧
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀ : MatrixLinearNs370.AlgClosureLoc6 p) * (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂ +
            C (combinatoricsGraphDef_306 : MatrixLinearNs370.AlgClosureLoc6 p) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) - X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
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

private theorem matrix_linear_prop_of_witt_matrix_lem (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hr1 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁ - X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.a, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)))
    (norm_le_lem_480 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂ + C (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) -
        X (MatrixLinearNs1618.g, i) * X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ δ *
            aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))] (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) h) -
      C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] h) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) * IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, prime_coeff_eq_lem_2] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, prime_coeff_eq_lem_2, prime_coeff_eq_lem_2] at norm_le_lem_480
  have artin_galois_le_lem_2990 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] h) =
      aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) ((![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] : Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j)) =
        ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂)] := by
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
  have hX1 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun l => witt_subspace_mem_lem_518 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (kappa10 N q t) l
  refine matrix_linear_mem_of_submodule_lem_132 _ (matrix_linear_mem_of_ideal_lem_70 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine matrix_linear_mem_of_submodule_lem_104 _ le_rfl ?_
      show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)) -
        C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) ∈ _
      have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)) -
          C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) =
          -(C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) - IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine matrix_linear_mem_of_submodule_lem_104 _ le_rfl ?_
      show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) -
        C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂) ∈ _
      have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) -
          C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂) =
          -(C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂) + C (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁)) -
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))) +
          (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) • (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) -
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem norm_le_lem_480) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hX1 _) (hX1 _)) (by linarith)
    · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) * (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)) -
          algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) _ (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 le_rfl _) (matrix_linear_mem_lem_1508 (kappa10 N q t) N _ j₁)) (by linarith)
    · show C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂) ∈ _
      exact matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 le_rfl _) (matrix_linear_mem_lem_1508 (kappa10 N q t) N _ j₂)) (by linarith)

end h_step_hyp_17766

private theorem matrix_linear_mem_lem_890 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω x) (h : y ≤ x) : Q ∈ IsSubmoduleAbsLePred4 p dep K ω y :=
  supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha)

private theorem matrix_linear_mem_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ IsSubmoduleAbsLePred8 p K m N x) (h : y ≤ x) : Q ∈ IsSubmoduleAbsLePred8 p K m N y := by
  rw [IsSubmoduleAbsLePred8, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem det_coeff_ne_zero_of_witt_matrix_lem_4 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (wittMatrixWittDef_6 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [wittMatrixWittDef_6, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem matrix_linear_eq_of_mvpoly_poly_lem_134 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    IsPolynomialRingsExistsPred102 p dep K (aeval f h) = aeval (fun j => IsPolynomialRingsExistsPred102 p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem matrix_linear_prop_of_witt_mvpoly_lem {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_discr_finrank_eq_hyp_2 : IsWittMatrixPrimeLePred4)
    (schemes_curves_mem_lem_272 : 1 ≤ kappa22 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ kappa16 N q d t) {δ₁ : ℝ}
    (h_eq_hyp_322 : ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] (h i)) ∈
      (submoduleWittMvpolyDef_12 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_2 N q d t c h') (absDef_210 N q d t u h') (absDef_462 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))) * IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 δ₁) :
    primeDef_40 p N q d t * mvpolyPolyDef_426 p N q d t (fun i => mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) ∈
      (submoduleWittMvpolyDef_12 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_2 N q d t c h') (absDef_210 N q d t u h') (absDef_462 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))) * IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        (max (δ₁ + d * kappa16 N q d t) (0 + d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t))) := by
  classical
  have h_step_hyp_18170 := fun i => matrix_linear_eq_of_witt_matrix_lem h_discr_finrank_eq_hyp_2 σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i schemes_curves_mem_lem_272
  have hX1 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun l => witt_subspace_mem_lem_518 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (kappa10 N q t) l
  have h_le_hyp_5262 : (0 : ℝ) ≤ kappa16 N q d t := Nat.cast_nonneg _
  have val_fld_2864 : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h_step_hyp_25952 : ∀ i, (δ i : ℝ) ≤ kappa16 N q d t := fun i => by exact_mod_cast hle i
  have zmodDef_270 : primeDef_40 p N q d t = ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ kappa16 N q d t := by
    simp only [primeDef_40, map_prod, map_mul, map_pow]
  have coreArithmeticDef_660 : mvpolyPolyDef_426 p N q d t (fun i => mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) =
      ∏ i, aeval (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) ((![X (MatrixLinearNs1618.a, i), X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)] : Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j))
        (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) := by
    simp only [mvpolyPolyDef_426, map_prod, matrix_linear_eq_of_mvpoly_poly_lem_134]
  have eA : ∀ i, (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) ((![X (MatrixLinearNs1618.a, i), X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)] : Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j)) =
      ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at coreArithmeticDef_660
  rw [zmodDef_270, coreArithmeticDef_660, ← Finset.prod_mul_distrib]
  have eT : ∀ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ kappa16 N q d t *
      aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))] (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ (kappa16 N q d t - δ i)) *
      (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ δ i *
        aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))] (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i))) := by
    intro i
    have e : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ kappa16 N q d t =
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ (kappa16 N q d t - δ i) * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ δ i *
    aeval ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))] (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i)) with hα
  set β : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i *
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] (h i)) with hβ
  set PolynomialRingsNs244 : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t *
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ (kappa16 N q d t - δ i) with hP1
  have h_eq_hyp_9566 : ∀ i, α i ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_32 (p := p) (ω := 1) ![IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.a, i)), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i))
      (matrix_linear_prop_of_mvpoly_poly_lem_208 _ (hhom i)).totalDegree_le
    refine matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (matrix_linear_mem_lem_530 (kappa10 N q t) _ (δ i)) h1) ?_
    nlinarith [h_step_hyp_25952 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_eq_hyp_6626 : ∀ i, β i ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_32 (p := p) (ω := 1) (fun j => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) ((![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (MatrixLinearNs370.AlgClosureLoc6 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁) ∈ _
          exact matrix_linear_mem_lem_1508 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (kappa10 N q t) N _ j₁
        · show IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂) ∈ _
          exact matrix_linear_mem_lem_1508 (p := p) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (kappa10 N q t) N _ j₂) (h i) (hhom i).totalDegree_le
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_134] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (supp_coeff_sum_mem_lem_50 le_rfl (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ kappa16 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h_step_hyp_25952 i) hN1 (Nat.cast_nonneg _) h_le_hyp_5262
    nlinarith
  have hdiff := sum_prod_mem_of_mvpoly_poly_lem_10 (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u) (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) + 1) * (kappa16 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_le_hyp_5262)
    (fun i _ => matrix_linear_mem_of_submodule_lem_132 _ (matrix_linear_prop_of_witt_matrix_lem hN σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (h_step_hyp_18170 i).1 (h_step_hyp_18170 i).2 (h i) (hhom i))
      (by nlinarith [h_step_hyp_25952 i]))
    (fun i _ => h_eq_hyp_9566 i) (fun i _ => h_eq_hyp_6626 i)
  have h_prod_mem_hyp_6 : ∏ i, PolynomialRingsNs244 i ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (∑ _i : Fin d, ((kappa12 N q d t : ℝ) + kappa16 N q d t)) :=
    sum_prod_mem_lem_224 _ _ _ fun i _ => matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (matrix_linear_mem_lem_530 (kappa10 N q t) _ _)
      (matrix_linear_mem_lem_530 (kappa10 N q t) _ _)) (by
        have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have coreArithmeticDef_1410 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [coreArithmeticDef_1410] at h_prod_mem_hyp_6
  rw [coreArithmeticDef_1410] at hdiff
  have e2 : (∏ i, PolynomialRingsNs244 i) * ∏ i, α i = (∏ i, PolynomialRingsNs244 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ (kappa16 N q d t - δ i))) *
        ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t *
          IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] (h i)) := by
    have : (∏ i, PolynomialRingsNs244 i) * ∏ i, β i = (∏ i, (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ (kappa16 N q d t - δ i))) *
        ∏ i, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 (le_max_of_le_right (le_of_eq (by ring))))
      (witt_subspace_mem_of_submodule_lem_4 _ h_prod_mem_hyp_6 hdiff)
  · have hQ : ∏ i, (C (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ δ i * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.g, i)) ^ (kappa16 N q d t - δ i)) ∈
        IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (∑ _i : Fin d, (kappa16 N q d t : ℝ)) :=
      sum_prod_mem_lem_224 _ _ _ fun i _ => matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (supp_coeff_sum_mem_lem_50 le_rfl (M₀ : (MatrixLinearNs370.AlgClosureLoc6 p))) (δ i))
        (matrix_linear_mem_lem_530 (kappa10 N q t) _ _)) (by
          have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [coreArithmeticDef_1410] at hQ
    exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_4 _ hQ h_eq_hyp_322) (le_max_left _ _)

theorem matrix_linear_eq_lem_3168 : IsArtinGaloisEqPred614 := by
  intro h_step_hyp_36448 h_le_hyp_942 h_finite_hyp_38 h_step_hyp_33876 h_discr_finrank_eq_hyp_2 h_step_hyp_17684 hDiv
  intro N q d t u hN hd p _ hp R _ σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ h_step_hyp_38906 hj hM h_step_hyp_8892 diff_det_eq_of_matrix_lem_6 c h' hc hh'
  classical
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, h_le_hyp_11736, norm_sum_eq_lem_28, h_step_hyp_43172⟩ := matrix_linear_le_lem_2228 (N := N) (q := q) (d := d) (t := t) (u := u) hN hd
  have val_fld_2864 : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ kappa10 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ kappa5 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ kappa5 N t := Nat.one_le_iff_ne_zero.2 (by unfold kappa5 kappa4; positivity)
  have h_le_hyp_11558 : (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) ≤ kappa12 N q d t := by unfold kappa12; omega
  have hTm : ((4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) : ℝ) ≤ kappa12 N q d t := by exact_mod_cast h_le_hyp_11558
  have val_fld_1524 : (4 * kappa10 N q t + 1 : ℝ) ≤ kappa12 N q d t := by
    have h1 : 4 * kappa10 N q t + 1 ≤ (4 * kappa10 N q t + 1) * ((kappa10 N q t + 1) * (kappa5 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h_le_hyp_11558
  have h_le_hyp_7224 : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ kappa12 N q d t := by
    have h1 : kappa10 N q t + 2 ≤ (4 * kappa10 N q t + 1) * (kappa5 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (kappa10 N q t), Nat.zero_le (kappa10 N q t * kappa5 N t)]
    have h2 : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) :=
      calc _ ≤ (kappa10 N q t + 1) * ((4 * kappa10 N q t + 1) * (kappa5 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans h_le_hyp_11558
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) ≤ 2 ^ kappa7 N q := by
    have e : 2 ^ kappa7 N q = 2 ^ kappa6 N q * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) := by
      rw [kappa7, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ h_ne_zero_hyp_2072 h_step_hyp_35626 h_step_hyp_38754 h_step_hyp_61438 h_step_hyp_59448 using fun i : Fin d =>
    h_step_hyp_36448 p (MatrixLinearNs370.AlgClosureLoc6 p) N q (kappa5 N t) (kappa6 N q) (kappa7 N q) (kappa9 N q t) (kappa10 N q t) (kappa12 N q d t)
      (wittMatrixWittDef_6 p N q d σ B i) (by omega) (lt_of_le_of_lt norm_sum_eq_lem_28 hp) hb hc' rfl h_le_hyp_7224
  have hds : ∀ i, γ i ≤ kappa14 N q d t := by
    intro i
    have e : ((kappa14 N q d t : ℕ) : ℝ) = N * (kappa9 N q t + 3 + (kappa6 N q + 1 + 2 * kappa7 N q)) * kappa12 N q d t := by
      simp only [kappa14, kappa8]; push_cast; ring
    have := h_step_hyp_38754 i
    rw [e]; linarith
  have h_le_hyp_14380 : ∀ I : CombinatoricsGraphNs4 fun _ : Fin N => kappa10 N q t + 1, 0 ≤ deg_ne_lem p 1 I :=
    fun I => witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : CombinatoricsGraphNs4 fun _ : Fin N => kappa10 N q t + 1), deg_ne_lem p 1 I ≤ 4 * (kappa10 N q t : ℝ) → ∀ j,
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1) (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i f))
          (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) ∈ IsSubmoduleAbsLePred4 p (fun _ : Fin N => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 {j}) (kappa9 N q t * kappa12 N q d t) := by
    intro i f I hI j
    exact matrix_linear_mem_lem_890 (h_finite_hyp_38 p (MatrixLinearNs370.AlgClosureLoc6 p) N _ _ (P0 i) _ _ (det_coeff_ne_zero_of_witt_matrix_lem_4 σ B i f (diff_det_eq_of_matrix_lem_6 i f)) (h_step_hyp_61438 i f) I hI j) (by linarith)
  have h_step_hyp_260 : ∀ i f (I : CombinatoricsGraphNs4 fun _ : Fin N => kappa10 N q t + 1), deg_ne_lem p 1 I ≤ 4 * (kappa10 N q t : ℝ) →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N e)
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i f)) (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i))) ∈
        IsSubmoduleAbsLePred8 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : deg_ne_lem p 1 I ≤ ((4 * kappa10 N q t : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := h_le_hyp_942 p (MatrixLinearNs370.AlgClosureLoc6 p) N (kappa5 N t) (kappa10 N q t) (4 * kappa10 N q t) (wittMatrixWittDef_6 p N q d σ B i f) e (P0 i) _
      (det_coeff_ne_zero_of_witt_matrix_lem_4 σ B i f (diff_det_eq_of_matrix_lem_6 i f)) hle (h_step_hyp_59448 i f e he hle) I hI'
    refine matrix_linear_mem_of_prime_lem_8 h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have h_le_hyp_13608 : (kappa8 N q : ℝ) = kappa6 N q + 2 * kappa7 N q + 4 := by simp [kappa8]
    rw [show ((4 * kappa10 N q t : ℕ) : ℝ) = 4 * (kappa10 N q t : ℝ) by push_cast; ring, h_le_hyp_13608]
    nlinarith [mul_le_mul_of_nonneg_right hE val_fld_2864, hTm]
  have h_step_hyp_19802 : ∀ i (I : CombinatoricsGraphNs4 fun _ : Fin N => kappa10 N q t + 1) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
      deg_ne_lem p 1 I ≤ 4 * (kappa10 N q t : ℝ) →
      (∃ R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1, R' ∈ IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1582 N q d t) ∧
        R' ∈ IsSubmoduleAbsLePred p _ _ (fun x => absSumDef_2 N q d t c h' x.1) (absDef_210 N q d t u h' 0 / d) ∧
        wittDef_80 p N q d t (kappa10 N q t + 1) i a (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) - R' ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1582 N q d t)) ∧
      wittDef_80 p N q d t (kappa10 N q t + 1) i a (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) ∈
        (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.val_exists_lem, i)) ^ kappa12 N q d t} ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1582 N q d t) ∧
      wittDef_80 p N q d t (kappa10 N q t + 1) i a (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) ∈
        IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (kappa12 N q d t + (kappa14 N q d t : ℝ)) := by
    intro i I a hI
    have h_zmod_eq_hyp_14 := witt_subspace_mem_lem_86 I (h_step_hyp_35626 i)
    have hγ' : γ i - deg_ne_lem p 1 I ≤ kappa14 N q d t := by linarith [hds i, h_le_hyp_14380 I]
    exact ⟨h_step_hyp_17684 N q d t u hN hd p hp R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ diff_det_eq_of_matrix_lem_6 c h' hc hh' i a _ _ h_zmod_eq_hyp_14 hγ'
        (fun f j => hframe i f I hI j),
      hDiv h_le_hyp_942 N q d t u hN hd p hp R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ hM diff_det_eq_of_matrix_lem_6 i a _ _ h_zmod_eq_hyp_14 hγ'
        (fun f e he hle => h_step_hyp_260 i f I hI e he hle),
      matrix_linear_mem_lem_974 (matrix_linear_mem_of_witt_lem i a h_zmod_eq_hyp_14) (by linarith [h_le_hyp_14380 I])⟩
  choose R' hR1 h_le_hyp_668 h_le_hyp_13582 using fun i I a hI => (h_step_hyp_19802 i I a hI).1
  have h_le_hyp_3308 : (d : ℝ) * artinGaloisDef_1582 N q d t ≤ kappa22 N q d t u := by exact_mod_cast n1
  have h_le_hyp_6212 : (d : ℝ) * (kappa12 N q d t + artinGaloisDef_1582 N q d t) ≤ kappa22 N q d t u := by exact_mod_cast polynomial_rings_not_lem_24
  have core_arithmetic_exists_lem_630 : ∀ ch : Fin d → (CombinatoricsGraphNs4 (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
      (∀ i, deg_ne_lem p 1 (ch i).1 ≤ 4 * (kappa10 N q t : ℝ)) →
      ∏ i, wittDef_80 p N q d t (kappa10 N q t + 1) i (ch i).2 (D p (MatrixLinearNs370.AlgClosureLoc6 p) (ch i).1 (P0 i)) ∈
        (submoduleWittMvpolyDef_12 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_2 N q d t c h') (absDef_210 N q d t u h') (absDef_462 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))) * IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (d * (kappa12 N q d t + (kappa14 N q d t : ℝ) + artinGaloisDef_1582 N q d t)) := by
    intro ch hch
    exact matrix_linear_prop_of_witt_matrix_lem_2 hd σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ c h' (Nat.cast_nonneg _) h_le_hyp_3308 h_le_hyp_6212 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => h_le_hyp_668 _ _ _ _)
      (fun i => h_le_hyp_13582 _ _ _ _) (fun i => (h_step_hyp_19802 i _ _ (hch i)).2.1) (fun i => (h_step_hyp_19802 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((MatrixLinearNs1618.y x.1 x.2 : MatrixLinearNs1618 N q d (kappa5 N t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [MatrixLinearNs1618.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, h_eq_hyp_322⟩ := matrix_linear_prop_of_mvpoly_poly_lem_298 (p := p) (dep := (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) (K := (MatrixLinearNs370.AlgClosureLoc6 p)) (submoduleWittMvpolyDef_12 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_2 N q d t c h') (absDef_210 N q d t u h') (absDef_462 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)))
    (fun ch : CombinatoricsGraphNs4 (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) =>
      deg_ne_lem p 1 ch.1 ≤ 4 * (kappa10 N q t : ℝ))
    (fun i => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t)
    (fun i ch => ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1) (wittDef_84 p N q d t (kappa10 N q t + 1) i ch.2)
      (D p (MatrixLinearNs370.AlgClosureLoc6 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ kappa16 N q d t})
    (fun i h => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₁, mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs1618.y b j' : MatrixLinearNs1618 N q d (kappa5 N t)), i)) j₂] h))
    (δ₀ := d * (kappa12 N q d t + (kappa14 N q d t : ℝ) + artinGaloisDef_1582 N q d t)) (b := wittSubspaceDef_202 N (kappa10 N q t) (kappa14 N q d t))
    (fun ch hch => core_arithmetic_exists_lem_630 ch hch) ⟨(0, 0), by simp [deg_ne_lem]⟩
    (fun i PolynomialRingsNs1822 hNN => by
      obtain ⟨hb, h_step_hyp_23882, h_step_hyp_9938, h_tendsto_hyp_68, h_step_hyp_28420, artin_galois_exists_lem_376⟩ := h_step_hyp_33876 p (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618 N q d (kappa5 N t) × Fin d) N (kappa10 N q t)
        (kappa14 N q d t) (fun b j => ((MatrixLinearNs1618.y b j : MatrixLinearNs1618 N q d (kappa5 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt h_le_hyp_11736 hp) (P0 i) (γ i) (h_ne_zero_hyp_2072 i) (h_step_hyp_35626 i) (hds i) PolynomialRingsNs1822
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨h_step_hyp_9938, h_step_hyp_23882, h_tendsto_hyp_68, h_step_hyp_28420⟩, artin_galois_exists_lem_376⟩)
  choose δ h_le_hyp_12518 h_le_hyp_10266 using fun i => (hG i).2
  refine ⟨fun i => mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i), δ,
    fun i => ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_24 _ (hG i).1, matrix_linear_prop_of_mvpoly_poly_lem_208 _ (h_le_hyp_12518 i), h_le_hyp_10266 i⟩, ?_⟩
  have key := matrix_linear_prop_of_witt_mvpoly_lem hN σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ c h' h_discr_finrank_eq_hyp_2 h_step_hyp_43172 h δ h_le_hyp_12518 h_le_hyp_10266 h_eq_hyp_322
  refine matrix_linear_mem_of_submodule_lem_132 _ key ?_
  have hn3 : ((d * (kappa12 N q d t + kappa14 N q d t + artinGaloisDef_1582 N q d t) + d * wittSubspaceDef_202 N (kappa10 N q t) (kappa14 N q d t) +
      d * kappa16 N q d t : ℕ) : ℝ) ≤ artinGaloisDef_326 N q d t u := by exact_mod_cast convexMeasureDef_106
  have h_le_hyp_8176 : ((d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) : ℕ) : ℝ) ≤ artinGaloisDef_326 N q d t u := by
    exact_mod_cast polynomial_rings_le_lem_1608
  push_cast at hn3 h_le_hyp_8176
  exact max_le (by linarith) (by linarith)

end Arithmetic2.Roth.Subspace2
