import Proofs.CombinatoricsGraph.PolynomialRingsFieldNsPolyCombinatoricsGraphEqPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial PolynomialRingsFieldNs

section Field
variable {F : Type} [Field F] [NumberField F]

namespace PolynomialRingsFieldNs
variable {σ : Type}

theorem polynomial_rings_le_of_mvpoly_poly_lem_62 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : IsMvpolyPolySuppLePred12 p ≤ a)
    (hq : IsMvpolyPolySuppLePred12 q ≤ b) : IsMvpolyPolySuppLePred12 (p * q) ≤ a * b :=
  (mvpoly_poly_supp_le_lem_64 p q).trans (mul_le_mul hp hq (mvpoly_poly_supp_le_lem_6 q) ((mvpoly_poly_supp_le_lem_6 p).trans
      hp))

theorem polynomial_rings_le_of_mvpoly_poly_lem_74 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : IsMvpolyPolySuppLePred12 p ≤ a)
    (hq : IsMvpolyPolySuppLePred12 q ≤ b) : IsMvpolyPolySuppLePred12 (p + q) ≤ a + b :=
  (mvpoly_poly_supp_le_lem_4 p q).trans (add_le_add hp hq)

theorem polynomial_rings_le_of_mvpoly_poly_lem_202 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : IsMvpolyPolySuppLePred12 p ≤ a)
    (hq : IsMvpolyPolySuppLePred12 q ≤ b) : IsMvpolyPolySuppLePred12 (p - q) ≤ a + b :=
  (mvpoly_poly_sum_le_lem_8 p q).trans (add_le_add hp hq)

theorem polynomial_rings_le_of_mvpoly_poly_lem_116 {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : IsMvpolyPolySuppLePred12 p ≤ a) (n : ℕ) :
    IsMvpolyPolySuppLePred12 (p ^ n) ≤ a ^ n :=
  (mvpoly_poly_abs_le_lem_20 p n).trans (pow_le_pow_left₀ (mvpoly_poly_supp_le_lem_6 p) hp n)

theorem mvpoly_poly_exp_le_lem_14 (v : σ) (n : ℕ) : IsMvpolyPolySuppLePred12 ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (polynomial_rings_le_of_mvpoly_poly_lem_116 (mvpoly_poly_le_lem_342 v) n).trans (by rw [one_pow])

theorem mvpoly_poly_matrix_le_lem_20 (M : ℤ) : IsMvpolyPolySuppLePred12 (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (Arithmetic2.artinGaloisDef M) := by
  rw [mvpoly_poly_le_lem_304]
  exact exp_le_lem_666 M

end PolynomialRingsFieldNs

theorem polynomial_rings_le_of_matrix_lem_2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ matrixMatrixDef_218 B := by
  unfold matrixMatrixDef_218
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem mvpoly_poly_matrix_le_lem {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ matrixMatrixDef_218 B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem mvpoly_poly_le_of_matrix_lem_2 (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    IsMvpolyPolySuppLePred12 (mvpolyPolyMatrixDef_118 (𝓞 F) B f i b : MvPolynomial (MatrixLinearNs1618 N q d r₁) (𝓞 F)) ≤ N * matrixMatrixDef_218 B := by
  unfold mvpolyPolyMatrixDef_118
  refine (sum_le_of_mvpoly_poly_lem_38 _ _).trans ?_
  calc ∑ j : Fin N, IsMvpolyPolySuppLePred12 (C (B f i j) * X (MatrixLinearNs1618.y b j) : MvPolynomial (MatrixLinearNs1618 N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, matrixMatrixDef_218 B * 1 := Finset.sum_le_sum fun j _ =>
        PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (by
            rw [mvpoly_poly_le_lem_304]; exact polynomial_rings_le_of_matrix_lem_2 B f i j)
          (mvpoly_poly_le_lem_342 _)
    _ = N * matrixMatrixDef_218 B := by simp

private theorem mvpoly_poly_le_lem_230 (j : Fin N) :
    IsMvpolyPolySuppLePred12 (mvpolyPolyMatrixDef_48 (𝓞 F) j : MvPolynomial (MatrixLinearNs1618 N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold mvpolyPolyMatrixDef_48
  have h1 : IsMvpolyPolySuppLePred12 ((-1 : MvPolynomial (MatrixLinearNs1618 N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_116 (a := 1) (by
        rw [mvpoly_poly_supp_le_lem_48]; exact mvpoly_poly_le_lem_214) _).trans
      (by rw [one_pow])
  have h2 := det_card_le_of_mvpoly_poly_lem_6 (Matrix.of fun b i : Fin (N - 1) =>
    (X (MatrixLinearNs1618.y b (IsMatrixLinearLtPred40 j i)) : MvPolynomial (MatrixLinearNs1618 N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact mvpoly_poly_le_lem_342 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 h1 h2
    _ = _ := one_mul _

private theorem mvpoly_poly_le_lem_144 (G : MatrixLinearStruct60 N q r₁ → ℕ) (g : MatrixLinearStruct60 N q r₁) :
    IsMvpolyPolySuppLePred12 (X (MatrixLinearNs1618.A g) * mvpolyPolyMatrixDef_30 (𝓞 F) G g : MvPolynomial (MatrixLinearNs1618 N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold mvpolyPolyMatrixDef_30
  calc _ ≤ 1 * 1 := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 _)
        ((prod_le_of_mvpoly_poly_lem_24 _ _).trans (Finset.prod_le_one₀ (fun _ _ => mvpoly_poly_supp_le_lem_6 _)
          (fun g' _ => PolynomialRingsFieldNs.mvpoly_poly_exp_le_lem_14 _ _)))
    _ = 1 := one_mul 1

def IsMatrixExpMatrixLePred (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) * matrixMatrixDef_218 B *
    Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa5 N t + kappa15 N q t) * Real.exp (Arithmetic2.artinGaloisDef M₀)

theorem polynomial_rings_le_of_matrix_lem {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 :
    Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (h_step_hyp_38906 : combinatoricsGraphDef_306 ≤ d) (j₁ j₂ : Fin N) (x : MvpolyPolyMatrixStruct60 N q d (kappa5 N t)) :
    IsMvpolyPolySuppLePred12 (mvpolyPolyMatrixDef_46 N q d t (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x) ≤ 2 * IsMatrixExpMatrixLePred N q d t B M M₀ := by
  have hH : 1 ≤ matrixMatrixDef_218 B := mvpoly_poly_matrix_le_lem B
  have h_step_hyp_480 : 1 ≤ Real.exp (Arithmetic2.artinGaloisDef M) := Real.one_le_exp (PolynomialRingsFieldNs.log_le_lem_1324 M)
  have h_exp_le_hyp_56 : 1 ≤ Real.exp (Arithmetic2.artinGaloisDef M₀) := Real.one_le_exp (PolynomialRingsFieldNs.log_le_lem_1324 M₀)
  have val_fld_1424 : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_eq_hyp_7876 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have val_fld_2760 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h_eq_hyp_7876
  have h_le_hyp_7694 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) := one_le_pow₀ (by linarith)
  have h_step_hyp_47186 : (d : ℝ) ^ (kappa13 N q d t) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (pow_le_pow_left₀ core_arithmetic_exists_lem_828 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h_norm_hyp_46 : (combinatoricsGraphDef_306 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (by have : (combinatoricsGraphDef_306 : ℝ) ≤ d := by exact_mod_cast h_step_hyp_38906
        linarith : (combinatoricsGraphDef_306 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have val_fld_2864 : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have val_fld_5822 : (1 : ℝ) ≤ (kappa20 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa5 N t) ≤ Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ h_step_hyp_480 (Nat.le_add_right _ _)
  have hMg : Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa15 N q t) ≤ Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ h_step_hyp_480 (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa5 N t + kappa15 N q t) := one_le_pow₀ h_step_hyp_480
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) → a₃ ≤ (kappa20 N q t : ℝ) + 1 →
      a₄ ≤ matrixMatrixDef_218 B → a₅ ≤ Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa5 N t + kappa15 N q
          t) → a₆ ≤ Real.exp (Arithmetic2.artinGaloisDef M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ IsMatrixExpMatrixLePred N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ h_le_hyp_6352 h_step_hyp_1334
    unfold IsMatrixExpMatrixLePred
    gcongr
  have hP1 : 1 ≤ IsMatrixExpMatrixLePred N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      val_fld_1424 hD1 val_fld_5822 hH hM1 h_exp_le_hyp_56
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show IsMvpolyPolySuppLePred12 (X (MatrixLinearNs1618.n ρ i b) - X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ) * mvpolyPolyMatrixDef_118 (𝓞 F) B (val_fld_3768 ρ) i b : MvPolynomial
      (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ _
    have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.n ρ i b : MatrixLinearNs1618 N q
        d (kappa5 N t)))
      (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.tensor_liouville_eq_lem ρ : MatrixLinearNs1618 N q d (kappa5 N
          t)))
        (mvpoly_poly_le_of_matrix_lem_2 (d := d) (r₁ := kappa5 N t) B (val_fld_3768 ρ) i b))
    have := hP N 1 1 (matrixMatrixDef_218 B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one h_eq_hyp_7876 hD1 val_fld_5822 le_rfl hM1 h_exp_le_hyp_56
    exact hb.trans (by nlinarith)
  · show IsMvpolyPolySuppLePred12 (X (MatrixLinearNs1618.n' ρ) - X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ) * X MatrixLinearNs1618.mvpolyPolyDef_720 : MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N
      t)) (𝓞 F)) ≤ _
    have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.n' ρ : MatrixLinearNs1618 N q d
        (kappa5 N t)))
      (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.tensor_liouville_eq_lem ρ : MatrixLinearNs1618 N q d (kappa5 N
          t)))
        (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.mvpolyPolyDef_720 : MatrixLinearNs1618 N q d (kappa5 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show IsMvpolyPolySuppLePred12 (X MatrixLinearNs1618.IsSuppAbsLePred - (∑ ρ : Fin d, X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ)) ^ kappa13 N q d t * X MatrixLinearNs1618.mvpolyPolyDef_720 :
        MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : IsMvpolyPolySuppLePred12 (∑ ρ : Fin d, X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ) : MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞
          F)) ≤ d :=
        (sum_le_of_mvpoly_poly_lem_38 _ _).trans ((Finset.sum_le_sum fun ρ _ => mvpoly_poly_le_lem_342 _).trans (by
            simp))
      have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.IsSuppAbsLePred : MatrixLinearNs1618 N q d
          (kappa5 N t)))
        (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_116 hs (kappa13 N q d t))
          (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.mvpolyPolyDef_720 : MatrixLinearNs1618 N q d (kappa5 N t))))
      have := hP 1 ((d : ℝ) ^ kappa13 N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          core_arithmetic_exists_lem_828 _) zero_le_one zero_le_one
        zero_le_one zero_le_one val_fld_1424 h_step_hyp_47186 val_fld_5822 hH hM1 h_exp_le_hyp_56
      exact hb.trans (by nlinarith)
    · show IsMvpolyPolySuppLePred12 (X MatrixLinearNs1618.val_exists_lem - X MatrixLinearNs1618.IsSuppAbsLePred * ∏ g : MatrixLinearStruct60 N q (kappa5 N t), X (MatrixLinearNs1618.u g) ^
        sumDef_402 N q t g :
        MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hp : IsMvpolyPolySuppLePred12 (∏ g : MatrixLinearStruct60 N q (kappa5 N t), X (MatrixLinearNs1618.u g) ^ sumDef_402 N q t g :
          MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ 1 :=
        (prod_le_of_mvpoly_poly_lem_24 _ _).trans (Finset.prod_le_one₀ (fun _ _ => mvpoly_poly_supp_le_lem_6 _)
          (fun g _ => PolynomialRingsFieldNs.mvpoly_poly_exp_le_lem_14 _ _))
      have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.val_exists_lem : MatrixLinearNs1618 N q d
          (kappa5 N t)))
        (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.IsSuppAbsLePred : MatrixLinearNs1618 N q d (kappa5 N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show IsMvpolyPolySuppLePred12 (C (M : 𝓞 F) ^ kappa5 N t * mvpolyPolyMatrixDef_118 (𝓞 F) B g.1 i b -
      X (MatrixLinearNs1618.u g) ^ (g.2 i : ℕ) * X (MatrixLinearNs1618.y' g i b) : MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞
          F)) ≤ _
    have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202
      (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_116
        (PolynomialRingsFieldNs.mvpoly_poly_matrix_le_lem_20 (σ := MatrixLinearNs1618 N q d (kappa5 N t)) M) (kappa5 N t))
        (mvpoly_poly_le_of_matrix_lem_2 (d := d) (r₁ := kappa5 N t) B g.1 i b))
      (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62
        (PolynomialRingsFieldNs.mvpoly_poly_exp_le_lem_14 (F := F) (MatrixLinearNs1618.u g : MatrixLinearNs1618 N q d (kappa5 N t)) (g.2 i : ℕ))
        (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.y' g i b : MatrixLinearNs1618 N q d (kappa5 N t))))
    have := hP N 1 1 (matrixMatrixDef_218 B) (Real.exp (Arithmetic2.artinGaloisDef M) ^ kappa5 N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h_eq_hyp_7876 hD1 val_fld_5822 le_rfl hMr h_exp_le_hyp_56
    have e : Real.exp (Arithmetic2.artinGaloisDef M) ^ kappa5 N t * (N * matrixMatrixDef_218 B) =
        (N : ℝ) * 1 * 1 * matrixMatrixDef_218 B * Real.exp (Arithmetic2.artinGaloisDef M) ^ kappa5 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show IsMvpolyPolySuppLePred12 ((∑ g : MatrixLinearStruct60 N q (kappa5 N t), X (MatrixLinearNs1618.A g) * mvpolyPolyMatrixDef_30 (𝓞 F) (sumDef_402 N q t) g) -
        C (M : 𝓞 F) ^ kappa15 N q t : MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : IsMvpolyPolySuppLePred12 (∑ g : MatrixLinearStruct60 N q (kappa5 N t), X (MatrixLinearNs1618.A g) * mvpolyPolyMatrixDef_30 (𝓞 F) (sumDef_402 N q t)
          g :
          MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ kappa20 N q t :=
        (sum_le_of_mvpoly_poly_lem_38 _ _).trans ((Finset.sum_le_sum fun g _ =>
            mvpoly_poly_le_lem_144 _ _).trans
          (by simp [kappa20, MatrixLinearStruct60, Fintype.card_prod, Fintype.card_fun]))
      have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202 hs (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_116
        (PolynomialRingsFieldNs.mvpoly_poly_matrix_le_lem_20 (σ := MatrixLinearNs1618 N q d (kappa5 N t)) M) (kappa15 N q t))
      have h1 := hP 1 1 (kappa20 N q t) 1 1 1 zero_le_one zero_le_one val_fld_2864 zero_le_one zero_le_one
          zero_le_one
        val_fld_1424 hD1 (by linarith) hH hM1 h_exp_le_hyp_56
      have h2 := hP 1 1 1 1 (Real.exp (Arithmetic2.artinGaloisDef M) ^ kappa15 N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one val_fld_1424 hD1 val_fld_5822 hH hMg h_exp_le_hyp_56
      exact hb.trans (by nlinarith)
    · show IsMvpolyPolySuppLePred12 (C (M₀ : 𝓞 F) * mvpolyPolyMatrixDef_48 (𝓞 F) j₁ - X MatrixLinearNs1618.g * X MatrixLinearNs1618.a : MvPolynomial (MatrixLinearNs1618 N q
        d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202
        (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (PolynomialRingsFieldNs.mvpoly_poly_matrix_le_lem_20 (σ := MatrixLinearNs1618 N q d (kappa5
            N t)) M₀)
          (mvpoly_poly_le_lem_230 (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
        (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.g : MatrixLinearNs1618 N q d (kappa5 N t)))
          (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.a : MatrixLinearNs1618 N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (Arithmetic2.artinGaloisDef
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h_le_hyp_7694 hD1 val_fld_5822 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show IsMvpolyPolySuppLePred12 (C (M₀ : 𝓞 F) * (mvpolyPolyMatrixDef_48 (𝓞 F) j₂ + C (combinatoricsGraphDef_306 : 𝓞 F) * mvpolyPolyMatrixDef_48 (𝓞 F) j₁) -
        X MatrixLinearNs1618.g * X MatrixLinearNs1618.mvpoly_poly_eq_lem_10 : MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hx := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_74 (mvpoly_poly_le_lem_230 (F := F) (q := q) (d := d)
          (r₁ := kappa5 N t) j₂)
        (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (p := (C (combinatoricsGraphDef_306 : 𝓞 F) : MvPolynomial (MatrixLinearNs1618 N q d (kappa5 N
            t)) (𝓞 F))) (a := (combinatoricsGraphDef_306 : ℝ))
          (by rw [mvpoly_poly_le_lem_304]; exact matrix_linear_le_lem_1658 (F := F) combinatoricsGraphDef_306)
          (mvpoly_poly_le_lem_230 (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
      have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202
        (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (PolynomialRingsFieldNs.mvpoly_poly_matrix_le_lem_20 (σ := MatrixLinearNs1618 N q d (kappa5
            N t)) M₀) hx)
        (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.g : MatrixLinearNs1618 N q d (kappa5 N t)))
          (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.mvpoly_poly_eq_lem_10 : MatrixLinearNs1618 N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) ((combinatoricsGraphDef_306 : ℝ) + 1) 1 1 1 (Real.exp (Arithmetic2.artinGaloisDef
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le h_le_hyp_7694 h_norm_hyp_46 val_fld_5822 hH
            hM1 le_rfl
      have e : Real.exp (Arithmetic2.artinGaloisDef M₀) * (((N - 1).factorial : ℝ) + (combinatoricsGraphDef_306 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((combinatoricsGraphDef_306 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (Arithmetic2.artinGaloisDef M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show IsMvpolyPolySuppLePred12 (X MatrixLinearNs1618.coreArithmeticDef_32 * X MatrixLinearNs1618.a + X MatrixLinearNs1618.absDef_12 * X MatrixLinearNs1618.mvpoly_poly_eq_lem_10 - C (M₀ : 𝓞 F) : MvPolynomial
        (MatrixLinearNs1618 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_202 (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_74
          (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.coreArithmeticDef_32 : MatrixLinearNs1618 N q d (kappa5 N
              t)))
            (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.a : MatrixLinearNs1618 N q d (kappa5 N t))))
          (PolynomialRingsFieldNs.polynomial_rings_le_of_mvpoly_poly_lem_62 (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.absDef_12 : MatrixLinearNs1618 N q d (kappa5 N
              t)))
            (mvpoly_poly_le_lem_342 (F := F) (MatrixLinearNs1618.mvpoly_poly_eq_lem_10 : MatrixLinearNs1618 N q d (kappa5 N t)))))
        (PolynomialRingsFieldNs.mvpoly_poly_matrix_le_lem_20 (σ := MatrixLinearNs1618 N q d (kappa5 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (Arithmetic2.artinGaloisDef M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le val_fld_2760 hD1 val_fld_5822 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem log_exp_le_of_matrix_lem_2 {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * IsMatrixExpMatrixLePred N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) + Real.log (matrixMatrixDef_218 B) +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.artinGaloisDef M + Arithmetic2.artinGaloisDef M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h_cont_hyp_256 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) ≤ Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ kappa6 N q := by
    have h_dvd_hyp_98 : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt h_dvd_hyp_98 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (kappa20 N q t : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) := by
    have hr : ((kappa5 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * kappa5 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (kappa5 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((kappa5 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (kappa5 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ kappa6 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ kappa6 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (kappa20 N q t : ℝ) = q * ((kappa5 N t : ℝ) + 1) ^ N := by
        unfold kappa20; push_cast; ring
    rw [hn, Real.exp_add]
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((kappa5 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((kappa5 N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : matrixMatrixDef_218 B ≤ Real.exp (Real.log (matrixMatrixDef_218 B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (mvpoly_poly_matrix_le_lem B))).ge
  have h_ne_zero_hyp_280 : 0 ≤ matrixMatrixDef_218 B := le_trans zero_le_one (mvpoly_poly_matrix_le_lem B)
  have hMk : Real.exp (Arithmetic2.artinGaloisDef M) ^ (kappa5 N t + kappa15 N q t) =
      Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.artinGaloisDef M) := (Real.exp_nat_mul _ _).symm
  unfold IsMatrixExpMatrixLePred
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) *
         matrixMatrixDef_218 B *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.artinGaloisDef M) * Real.exp (Arithmetic2.artinGaloisDef M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) * Real.exp (Real.log (matrixMatrixDef_218
            B)) *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.artinGaloisDef M) * Real.exp (Arithmetic2.artinGaloisDef M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def polynomialRingsDef_760 (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d +
        1) +
    kappa21 N q d t + kappa20 N q t + 10

theorem polynomial_rings_le_lem_686 (N q d t u : ℕ) : kappa22 N q d t u = polynomialRingsDef_760 N q d t u ^ 8 := rfl

theorem polynomial_rings_le_lem_1626 (N q d t u : ℕ) :
    N ≤ polynomialRingsDef_760 N q d t u ∧ q ≤ polynomialRingsDef_760 N q d t u ∧ d ≤ polynomialRingsDef_760 N q d t u ∧ kappa11 N q d t ≤ polynomialRingsDef_760 N q
        d t u ∧
      kappa13 N q d t ≤ polynomialRingsDef_760 N q d t u ∧ kappa21 N q d t ≤ polynomialRingsDef_760 N q d t u ∧ 10 ≤ polynomialRingsDef_760 N q d t u := by
  unfold polynomialRingsDef_760
  omega

theorem polynomial_rings_le_lem_714 (N q d t u : ℕ) : 20 * polynomialRingsDef_760 N q d t u ^ 4 ≤ kappa22 N q d t u := by
  rw [polynomial_rings_le_lem_686]
  have h := (polynomial_rings_le_lem_1626 N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ polynomialRingsDef_760 N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * polynomialRingsDef_760 N q d t u ^ 4 ≤ polynomialRingsDef_760 N q d t u ^ 4 * polynomialRingsDef_760 N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = polynomialRingsDef_760 N q d t u ^ 8 := by ring

end Field
end ExplicitBounds.WittSubspaceNs696
