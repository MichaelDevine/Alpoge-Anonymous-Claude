import Proofs.NumberField.NumberFieldMvpolyMatrixLe43
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167 MvPolynomial AuxNs3117

section Field
variable {F : Type} [Field F] [NumberField F]

namespace AuxNs3117
variable {σ : Type}

theorem le_of_mvpoly_lem_70 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : mvpolyCoeffSumDef_12 p ≤ a)
    (hq : mvpolyCoeffSumDef_12 q ≤ b) : mvpolyCoeffSumDef_12 (p * q) ≤ a * b :=
  (le_of_mvpoly_lem_54 p q).trans (mul_le_mul hp hq (le_of_mvpoly_lem_5 q) ((le_of_mvpoly_lem_5 p).trans
      hp))

theorem le_of_mvpoly_lem_80 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : mvpolyCoeffSumDef_12 p ≤ a)
    (hq : mvpolyCoeffSumDef_12 q ≤ b) : mvpolyCoeffSumDef_12 (p + q) ≤ a + b :=
  (le_of_mvpoly_lem_2 p q).trans (add_le_add hp hq)

theorem le_of_mvpoly_lem_177 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : mvpolyCoeffSumDef_12 p ≤ a)
    (hq : mvpolyCoeffSumDef_12 q ≤ b) : mvpolyCoeffSumDef_12 (p - q) ≤ a + b :=
  (le_of_mvpoly_lem_112 p q).trans (add_le_add hp hq)

theorem le_of_mvpoly_lem_119 {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : mvpolyCoeffSumDef_12 p ≤ a) (n : ℕ) :
    mvpolyCoeffSumDef_12 (p ^ n) ≤ a ^ n :=
  (le_of_mvpoly_lem_100 p n).trans (pow_le_pow_left₀ (le_of_mvpoly_lem_5 p) hp n)

theorem mvpoly_le_lem_134 (v : σ) (n : ℕ) : mvpolyCoeffSumDef_12 ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (le_of_mvpoly_lem_119 (mvpoly_le_lem_346 v) n).trans (by rw [one_pow])

theorem mvpoly_exp_le_lem_6 (M : ℤ) : mvpolyCoeffSumDef_12 (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (aux_sym_5167.aux_sym_17 M) := by
  rw [mvpoly_eq_lem_209]
  exact exp_le_lem_347 M

end AuxNs3117

theorem le_of_matrix_lem_58 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ matrixISupDef_3 B := by
  unfold matrixISupDef_3
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem le_of_matrix_lem_15 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ matrixISupDef_3 B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem mvpoly_le_of_matrix_lem_8 (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    mvpolyCoeffSumDef_12 (mvpolyMatrixSumDef_12 (𝓞 F) B f i b : MvPolynomial (AuxNs4022 N q d r₁) (𝓞 F)) ≤ N * matrixISupDef_3 B := by
  unfold mvpolyMatrixSumDef_12
  refine (sum_le_of_mvpoly_finset_lem_11 _ _).trans ?_
  calc ∑ j : Fin N, mvpolyCoeffSumDef_12 (C (B f i j) * X (AuxNs4022.y b j) : MvPolynomial (AuxNs4022 N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, matrixISupDef_3 B * 1 := Finset.sum_le_sum fun j _ =>
        AuxNs3117.le_of_mvpoly_lem_70 (by
            rw [mvpoly_eq_lem_209]; exact le_of_matrix_lem_58 B f i j)
          (mvpoly_le_lem_346 _)
    _ = N * matrixISupDef_3 B := by simp

private theorem mvpoly_le_lem_213 (j : Fin N) :
    mvpolyCoeffSumDef_12 (mvpolyMatrixDetDef_10 (𝓞 F) j : MvPolynomial (AuxNs4022 N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold mvpolyMatrixDetDef_10
  have h1 : mvpolyCoeffSumDef_12 ((-1 : MvPolynomial (AuxNs4022 N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (AuxNs3117.le_of_mvpoly_lem_119 (a := 1) (by
        rw [eq_of_mvpoly_lem_61]; exact mvpoly_le_lem_200) _).trans
      (by rw [one_pow])
  have h2 := det_card_le_of_mvpoly_lem_2 (Matrix.of fun b i : Fin (N - 1) =>
    (X (AuxNs4022.y b (auxDef_7887 j i)) : MvPolynomial (AuxNs4022 N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact mvpoly_le_lem_346 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := AuxNs3117.le_of_mvpoly_lem_70 h1 h2
    _ = _ := one_mul _

private theorem mvpoly_le_lem_156 (G : auxDef_1885 N q r₁ → ℕ) (g : auxDef_1885 N q r₁) :
    mvpolyCoeffSumDef_12 (X (AuxNs4022.A g) * mvpolyFinsetProdDef_4 (𝓞 F) G g : MvPolynomial (AuxNs4022 N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold mvpolyFinsetProdDef_4
  calc _ ≤ 1 * 1 := AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 _)
        ((prod_le_of_mvpoly_finset_lem_8 _ _).trans (Finset.prod_le_one₀ (fun _ _ => le_of_mvpoly_lem_5 _)
          (fun g' _ => AuxNs3117.mvpoly_le_lem_134 _ _)))
    _ = 1 := one_mul 1

def matrixExpDef (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (aux_sym_9509 N q d t + 1) * ((aux_decl_917 N q t : ℝ) + 1) * matrixISupDef_3 B *
    Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_916 N t + aux_decl_847 N q t) * Real.exp (aux_sym_5167.aux_sym_17 M₀)

theorem le_of_matrix_lem_56 {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_30785 :
    Fin d → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (h_step_34372 : aux_sym_4775 ≤ d) (j₁ j₂ : Fin N) (x : auxDef_11688 N q d (aux_decl_916 N t)) :
    mvpolyCoeffSumDef_12 (mvpolyMatrixDef_10 N q d t (𝓞 F) B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x) ≤ 2 * matrixExpDef N q d t B M M₀ := by
  have hH : 1 ≤ matrixISupDef_3 B := le_of_matrix_lem_15 B
  have h_step_388 : 1 ≤ Real.exp (aux_sym_5167.aux_sym_17 M) := Real.one_le_exp (AuxNs3117.aux_le_lem_8631 M)
  have h_step_26832 : 1 ≤ Real.exp (aux_sym_5167.aux_sym_17 M₀) := Real.one_le_exp (AuxNs3117.aux_le_lem_8631 M₀)
  have aux_sym_2568 : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_step_45346 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have aux_sym_4641 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h_step_45346
  have h_step_27551 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (aux_sym_9509 N q d t + 1) := one_le_pow₀ (by linarith)
  have h_step_41706 : (d : ℝ) ^ (aux_sym_9509 N q d t) ≤ ((d : ℝ) + 1) ^ (aux_sym_9509 N q d t + 1) :=
    (pow_le_pow_left₀ aux_sym_6653 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h_step_17915 : (aux_sym_4775 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (aux_sym_9509 N q d t + 1) :=
    (by have : (aux_sym_4775 : ℝ) ≤ d := by exact_mod_cast h_step_34372
        linarith : (aux_sym_4775 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have aux_sym_4786 : (0 : ℝ) ≤ aux_decl_917 N q t := Nat.cast_nonneg _
  have aux_sym_9572 : (1 : ℝ) ≤ (aux_decl_917 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_916 N t) ≤ Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_916 N t + aux_decl_847 N q t) :=
    pow_le_pow_right₀ h_step_388 (Nat.le_add_right _ _)
  have hMg : Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_847 N q t) ≤ Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_916 N t + aux_decl_847 N q t) :=
    pow_le_pow_right₀ h_step_388 (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_916 N t + aux_decl_847 N q t) := one_le_pow₀ h_step_388
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (aux_sym_9509 N q d t + 1) → a₃ ≤ (aux_decl_917 N q t : ℝ) + 1 →
      a₄ ≤ matrixISupDef_3 B → a₅ ≤ Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_916 N t + aux_decl_847 N q
          t) → a₆ ≤ Real.exp (aux_sym_5167.aux_sym_17 M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ matrixExpDef N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ h_step_22847 h_step_1136
    unfold matrixExpDef
    gcongr
  have hP1 : 1 ≤ matrixExpDef N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      aux_sym_2568 hD1 aux_sym_9572 hH hM1 h_step_26832
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show mvpolyCoeffSumDef_12 (X (AuxNs4022.n ρ i b) - X (AuxNs4022.aux_sym_2 ρ) * mvpolyMatrixSumDef_12 (𝓞 F) B (h_step_30785 ρ) i b : MvPolynomial
      (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ _
    have hb := AuxNs3117.le_of_mvpoly_lem_177 (mvpoly_le_lem_346 (F := F) (AuxNs4022.n ρ i b : AuxNs4022 N q
        d (aux_decl_916 N t)))
      (AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_2 ρ : AuxNs4022 N q d (aux_decl_916 N
          t)))
        (mvpoly_le_of_matrix_lem_8 (d := d) (r₁ := aux_decl_916 N t) B (h_step_30785 ρ) i b))
    have := hP N 1 1 (matrixISupDef_3 B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one h_step_45346 hD1 aux_sym_9572 le_rfl hM1 h_step_26832
    exact hb.trans (by nlinarith)
  · show mvpolyCoeffSumDef_12 (X (AuxNs4022.n' ρ) - X (AuxNs4022.aux_sym_2 ρ) * X AuxNs4022.aux_sym_5344 : MvPolynomial (AuxNs4022 N q d (aux_decl_916 N
      t)) (𝓞 F)) ≤ _
    have hb := AuxNs3117.le_of_mvpoly_lem_177 (mvpoly_le_lem_346 (F := F) (AuxNs4022.n' ρ : AuxNs4022 N q d
        (aux_decl_916 N t)))
      (AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_2 ρ : AuxNs4022 N q d (aux_decl_916 N
          t)))
        (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_5344 : AuxNs4022 N q d (aux_decl_916 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show mvpolyCoeffSumDef_12 (X AuxNs4022.aux_sym_18 - (∑ ρ : Fin d, X (AuxNs4022.aux_sym_2 ρ)) ^ aux_sym_9509 N q d t * X AuxNs4022.aux_sym_5344 :
        MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ _
      have hs : mvpolyCoeffSumDef_12 (∑ ρ : Fin d, X (AuxNs4022.aux_sym_2 ρ) : MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞
          F)) ≤ d :=
        (sum_le_of_mvpoly_finset_lem_11 _ _).trans ((Finset.sum_le_sum fun ρ _ => mvpoly_le_lem_346 _).trans (by
            simp))
      have hb := AuxNs3117.le_of_mvpoly_lem_177 (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_18 : AuxNs4022 N q d
          (aux_decl_916 N t)))
        (AuxNs3117.le_of_mvpoly_lem_70 (AuxNs3117.le_of_mvpoly_lem_119 hs (aux_sym_9509 N q d t))
          (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_5344 : AuxNs4022 N q d (aux_decl_916 N t))))
      have := hP 1 ((d : ℝ) ^ aux_sym_9509 N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          aux_sym_6653 _) zero_le_one zero_le_one
        zero_le_one zero_le_one aux_sym_2568 h_step_41706 aux_sym_9572 hH hM1 h_step_26832
      exact hb.trans (by nlinarith)
    · show mvpolyCoeffSumDef_12 (X AuxNs4022.aux_decl_26 - X AuxNs4022.aux_sym_18 * ∏ g : auxDef_1885 N q (aux_decl_916 N t), X (AuxNs4022.u g) ^
        sumDef_151 N q t g :
        MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ _
      have hp : mvpolyCoeffSumDef_12 (∏ g : auxDef_1885 N q (aux_decl_916 N t), X (AuxNs4022.u g) ^ sumDef_151 N q t g :
          MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ 1 :=
        (prod_le_of_mvpoly_finset_lem_8 _ _).trans (Finset.prod_le_one₀ (fun _ _ => le_of_mvpoly_lem_5 _)
          (fun g _ => AuxNs3117.mvpoly_le_lem_134 _ _))
      have hb := AuxNs3117.le_of_mvpoly_lem_177 (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_decl_26 : AuxNs4022 N q d
          (aux_decl_916 N t)))
        (AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_18 : AuxNs4022 N q d (aux_decl_916 N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show mvpolyCoeffSumDef_12 (C (M : 𝓞 F) ^ aux_decl_916 N t * mvpolyMatrixSumDef_12 (𝓞 F) B g.1 i b -
      X (AuxNs4022.u g) ^ (g.2 i : ℕ) * X (AuxNs4022.y' g i b) : MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞
          F)) ≤ _
    have hb := AuxNs3117.le_of_mvpoly_lem_177
      (AuxNs3117.le_of_mvpoly_lem_70 (AuxNs3117.le_of_mvpoly_lem_119
        (AuxNs3117.mvpoly_exp_le_lem_6 (σ := AuxNs4022 N q d (aux_decl_916 N t)) M) (aux_decl_916 N t))
        (mvpoly_le_of_matrix_lem_8 (d := d) (r₁ := aux_decl_916 N t) B g.1 i b))
      (AuxNs3117.le_of_mvpoly_lem_70
        (AuxNs3117.mvpoly_le_lem_134 (F := F) (AuxNs4022.u g : AuxNs4022 N q d (aux_decl_916 N t)) (g.2 i : ℕ))
        (mvpoly_le_lem_346 (F := F) (AuxNs4022.y' g i b : AuxNs4022 N q d (aux_decl_916 N t))))
    have := hP N 1 1 (matrixISupDef_3 B) (Real.exp (aux_sym_5167.aux_sym_17 M) ^ aux_decl_916 N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h_step_45346 hD1 aux_sym_9572 le_rfl hMr h_step_26832
    have e : Real.exp (aux_sym_5167.aux_sym_17 M) ^ aux_decl_916 N t * (N * matrixISupDef_3 B) =
        (N : ℝ) * 1 * 1 * matrixISupDef_3 B * Real.exp (aux_sym_5167.aux_sym_17 M) ^ aux_decl_916 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show mvpolyCoeffSumDef_12 ((∑ g : auxDef_1885 N q (aux_decl_916 N t), X (AuxNs4022.A g) * mvpolyFinsetProdDef_4 (𝓞 F) (sumDef_151 N q t) g) -
        C (M : 𝓞 F) ^ aux_decl_847 N q t : MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ _
      have hs : mvpolyCoeffSumDef_12 (∑ g : auxDef_1885 N q (aux_decl_916 N t), X (AuxNs4022.A g) * mvpolyFinsetProdDef_4 (𝓞 F) (sumDef_151 N q t)
          g :
          MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ aux_decl_917 N q t :=
        (sum_le_of_mvpoly_finset_lem_11 _ _).trans ((Finset.sum_le_sum fun g _ =>
            mvpoly_le_lem_156 _ _).trans
          (by simp [aux_decl_917, auxDef_1885, Fintype.card_prod, Fintype.card_fun]))
      have hb := AuxNs3117.le_of_mvpoly_lem_177 hs (AuxNs3117.le_of_mvpoly_lem_119
        (AuxNs3117.mvpoly_exp_le_lem_6 (σ := AuxNs4022 N q d (aux_decl_916 N t)) M) (aux_decl_847 N q t))
      have h1 := hP 1 1 (aux_decl_917 N q t) 1 1 1 zero_le_one zero_le_one aux_sym_4786 zero_le_one zero_le_one
          zero_le_one
        aux_sym_2568 hD1 (by linarith) hH hM1 h_step_26832
      have h2 := hP 1 1 1 1 (Real.exp (aux_sym_5167.aux_sym_17 M) ^ aux_decl_847 N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one aux_sym_2568 hD1 aux_sym_9572 hH hMg h_step_26832
      exact hb.trans (by nlinarith)
    · show mvpolyCoeffSumDef_12 (C (M₀ : 𝓞 F) * mvpolyMatrixDetDef_10 (𝓞 F) j₁ - X AuxNs4022.g * X AuxNs4022.a : MvPolynomial (AuxNs4022 N q
        d (aux_decl_916 N t)) (𝓞 F)) ≤ _
      have hb := AuxNs3117.le_of_mvpoly_lem_177
        (AuxNs3117.le_of_mvpoly_lem_70 (AuxNs3117.mvpoly_exp_le_lem_6 (σ := AuxNs4022 N q d (aux_decl_916
            N t)) M₀)
          (mvpoly_le_lem_213 (F := F) (q := q) (d := d) (r₁ := aux_decl_916 N t) j₁))
        (AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 (F := F) (AuxNs4022.g : AuxNs4022 N q d (aux_decl_916 N t)))
          (mvpoly_le_lem_346 (F := F) (AuxNs4022.a : AuxNs4022 N q d (aux_decl_916 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (aux_sym_5167.aux_sym_17
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h_step_27551 hD1 aux_sym_9572 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show mvpolyCoeffSumDef_12 (C (M₀ : 𝓞 F) * (mvpolyMatrixDetDef_10 (𝓞 F) j₂ + C (aux_sym_4775 : 𝓞 F) * mvpolyMatrixDetDef_10 (𝓞 F) j₁) -
        X AuxNs4022.g * X AuxNs4022.aux_sym_135 : MvPolynomial (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ _
      have hx := AuxNs3117.le_of_mvpoly_lem_80 (mvpoly_le_lem_213 (F := F) (q := q) (d := d)
          (r₁ := aux_decl_916 N t) j₂)
        (AuxNs3117.le_of_mvpoly_lem_70 (p := (C (aux_sym_4775 : 𝓞 F) : MvPolynomial (AuxNs4022 N q d (aux_decl_916 N
            t)) (𝓞 F))) (a := (aux_sym_4775 : ℝ))
          (by rw [mvpoly_eq_lem_209]; exact aux_le_lem_7142 (F := F) aux_sym_4775)
          (mvpoly_le_lem_213 (F := F) (q := q) (d := d) (r₁ := aux_decl_916 N t) j₁))
      have hb := AuxNs3117.le_of_mvpoly_lem_177
        (AuxNs3117.le_of_mvpoly_lem_70 (AuxNs3117.mvpoly_exp_le_lem_6 (σ := AuxNs4022 N q d (aux_decl_916
            N t)) M₀) hx)
        (AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 (F := F) (AuxNs4022.g : AuxNs4022 N q d (aux_decl_916 N t)))
          (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_135 : AuxNs4022 N q d (aux_decl_916 N t))))
      have := hP ((N - 1).factorial) ((aux_sym_4775 : ℝ) + 1) 1 1 1 (Real.exp (aux_sym_5167.aux_sym_17
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le h_step_27551 h_step_17915 aux_sym_9572 hH
            hM1 le_rfl
      have e : Real.exp (aux_sym_5167.aux_sym_17 M₀) * (((N - 1).factorial : ℝ) + (aux_sym_4775 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((aux_sym_4775 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (aux_sym_5167.aux_sym_17 M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show mvpolyCoeffSumDef_12 (X AuxNs4022.aux_decl_149 * X AuxNs4022.a + X AuxNs4022.aux_decl_148 * X AuxNs4022.aux_sym_135 - C (M₀ : 𝓞 F) : MvPolynomial
        (AuxNs4022 N q d (aux_decl_916 N t)) (𝓞 F)) ≤ _
      have hb := AuxNs3117.le_of_mvpoly_lem_177 (AuxNs3117.le_of_mvpoly_lem_80
          (AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_decl_149 : AuxNs4022 N q d (aux_decl_916 N
              t)))
            (mvpoly_le_lem_346 (F := F) (AuxNs4022.a : AuxNs4022 N q d (aux_decl_916 N t))))
          (AuxNs3117.le_of_mvpoly_lem_70 (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_decl_148 : AuxNs4022 N q d (aux_decl_916 N
              t)))
            (mvpoly_le_lem_346 (F := F) (AuxNs4022.aux_sym_135 : AuxNs4022 N q d (aux_decl_916 N t)))))
        (AuxNs3117.mvpoly_exp_le_lem_6 (σ := AuxNs4022 N q d (aux_decl_916 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (aux_sym_5167.aux_sym_17 M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le aux_sym_4641 hD1 aux_sym_9572 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem exp_log_le_of_matrix_lem_6 {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * matrixExpDef N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((aux_sym_9509 N q d t + 1 : ℕ) : ℝ) * d +
      (((aux_sym_949 N q : ℕ) : ℝ) * 1 + (N : ℝ) * aux_decl_916 N t) + Real.log (matrixISupDef_3 B) +
      ((aux_decl_916 N t + aux_decl_847 N q t : ℕ) : ℝ) * aux_sym_5167.aux_sym_17 M + aux_sym_5167.aux_sym_17 M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h_step_49158 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (aux_sym_9509 N q d t + 1) ≤ Real.exp (((aux_sym_9509 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ aux_sym_949 N q := by
    have h_step_21241 : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt h_step_21241 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (aux_decl_917 N q t : ℝ) + 1 ≤ Real.exp (((aux_sym_949 N q : ℕ) : ℝ) * 1 + (N : ℝ) * aux_decl_916 N t) := by
    have hr : ((aux_decl_916 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * aux_decl_916 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (aux_decl_916 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((aux_decl_916 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (aux_decl_916 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((aux_sym_949 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ aux_sym_949 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ aux_sym_949 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (aux_decl_917 N q t : ℝ) = q * ((aux_decl_916 N t : ℝ) + 1) ^ N := by
        unfold aux_decl_917; push_cast; ring
    rw [hn, Real.exp_add]
    have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((aux_decl_916 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((aux_decl_916 N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : matrixISupDef_3 B ≤ Real.exp (Real.log (matrixISupDef_3 B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (le_of_matrix_lem_15 B))).ge
  have h_step_8519 : 0 ≤ matrixISupDef_3 B := le_trans zero_le_one (le_of_matrix_lem_15 B)
  have hMk : Real.exp (aux_sym_5167.aux_sym_17 M) ^ (aux_decl_916 N t + aux_decl_847 N q t) =
      Real.exp (((aux_decl_916 N t + aux_decl_847 N q t : ℕ) : ℝ) * aux_sym_5167.aux_sym_17 M) := (Real.exp_nat_mul _ _).symm
  unfold matrixExpDef
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (aux_sym_9509 N q d t + 1) * ((aux_decl_917 N q t : ℝ) + 1) *
         matrixISupDef_3 B *
        Real.exp (((aux_decl_916 N t + aux_decl_847 N q t : ℕ) : ℝ) * aux_sym_5167.aux_sym_17 M) * Real.exp (aux_sym_5167.aux_sym_17 M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((aux_sym_9509 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((aux_sym_949 N q : ℕ) : ℝ) * 1 + (N : ℝ) * aux_decl_916 N t) * Real.exp (Real.log (matrixISupDef_3
            B)) *
        Real.exp (((aux_decl_916 N t + aux_decl_847 N q t : ℕ) : ℝ) * aux_sym_5167.aux_sym_17 M) * Real.exp (aux_sym_5167.aux_sym_17 M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def auxDef_8422 (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + aux_sym_10064 N q t + aux_decl_916 N t + aux_sym_5748 N q d t + aux_decl_672 N q d t + aux_sym_9509 N q d t + aux_decl_847 N q t +
    aux_decl_663 N q d t + aux_decl_701 N q d t + aux_decl_753 N q d t u + aux_decl_731 N q d t u (d + 1) + aux_decl_1010 N q d t u (d +
        1) +
    aux_sym_10538 N q d t + aux_decl_917 N q t + 10

theorem aux_eq_lem_5855 (N q d t u : ℕ) : aux_decl_965 N q d t u = auxDef_8422 N q d t u ^ 8 := rfl

theorem aux_le_lem_8867 (N q d t u : ℕ) :
    N ≤ auxDef_8422 N q d t u ∧ q ≤ auxDef_8422 N q d t u ∧ d ≤ auxDef_8422 N q d t u ∧ aux_sym_5748 N q d t ≤ auxDef_8422 N q
        d t u ∧
      aux_sym_9509 N q d t ≤ auxDef_8422 N q d t u ∧ aux_sym_10538 N q d t ≤ auxDef_8422 N q d t u ∧ 10 ≤ auxDef_8422 N q d t u := by
  unfold auxDef_8422
  omega

theorem aux_le_lem_3876 (N q d t u : ℕ) : 20 * auxDef_8422 N q d t u ^ 4 ≤ aux_decl_965 N q d t u := by
  rw [aux_eq_lem_5855]
  have h := (aux_le_lem_8867 N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ auxDef_8422 N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * auxDef_8422 N q d t u ^ 4 ≤ auxDef_8422 N q d t u ^ 4 * auxDef_8422 N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = auxDef_8422 N q d t u ^ 8 := by ring

end Field
end aux_sym_4781.AuxNs4098
