import Proofs.AbelianHeights.AbelianHeightsNs16DefsAbelianHeightsExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.M
open Polynomial

section WittSubspaceWeightsNs4
variable {E : Type} [Field E]

def sum_eq_lem_32 (de : ℕ) (a : Fin (de + 1) → E) : MvPolynomial (Fin 2) E :=
  ∑ k : Fin (de + 1), MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (de - k)

theorem mvpoly_poly_eq_lem_1394 (de : ℕ) (a : Fin (de + 1) → E) : (sum_eq_lem_32 de a).IsHomogeneous de := by
  unfold sum_eq_lem_32
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have hk := k.isLt
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (a k)).mul
    ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow (k : ℕ))).mul
    ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow (de - k))
  convert h using 1
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_116 {A : Type} [CommRing A] [Algebra E A] (de : ℕ) (a : Fin (de + 1) → E)
    (v : Fin 2 → A) : MvPolynomial.aeval v (sum_eq_lem_32 de a) =
      ∑ k : Fin (de + 1), algebraMap E A (a k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [sum_eq_lem_32, map_sum, mul_assoc]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_26 (de : ℕ) (a : Fin (de + 1) → E) (v : Fin 2 → E) :
    MvPolynomial.eval v (sum_eq_lem_32 de a) = ∑ k : Fin (de + 1), a k * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [sum_eq_lem_32, map_sum, mul_assoc]

theorem mvpoly_poly_eq_lem_366 {E' : Type} [Field E'] (s : E →+* E') (de : ℕ) (a : Fin (de + 1) → E) :
    MvPolynomial.map s (sum_eq_lem_32 de a) = sum_eq_lem_32 de (fun k => s (a k)) := by
  simp [sum_eq_lem_32, map_sum]

theorem norm_eq_lem_112 (de : ℕ) (μ : E) (a : Fin (de + 1) → E) :
    sum_eq_lem_32 de (fun k => μ * a k) = MvPolynomial.C μ * sum_eq_lem_32 de a := by
  simp only [sum_eq_lem_32, Finset.mul_sum, MvPolynomial.C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem polynomial_rings_eq_lem_900 (m0 : AbelianHeightsNs16.MatrixLinearNs14) {K : Type} [Field K] [Infinite K] {de : ℕ} (g : AbelianHeightsNs180 K de) (i : Fin 2) :
    ![g.F, g.G] i = sum_eq_lem_32 de (fun k => mvpolyPolyDef_92 de ![g.F, g.G] (i, k)) := by
  obtain ⟨-, -, -, -, -, hact, -⟩ := m0 K de g
  apply MvPolynomial.funext
  intro v
  have e1 : MvPolynomial.eval v (![g.F, g.G] i) = g.arithmeticAction v i := by fin_cases i <;> rfl
  rw [e1, hact v i, polynomial_rings_prop_of_mvpoly_poly_lem_26]

def matrix_linear_eq_of_mvpoly_poly_lem_274 (de : ℕ) (a : Fin (de + 1) → E) : E[X] := ∑ k : Fin (de + 1), C (a k) * X ^ (k : ℕ)

theorem coeff_nat_deg_le_lem_76 (de : ℕ) (a : Fin (de + 1) → E) (k : Fin (de + 1)) : (matrix_linear_eq_of_mvpoly_poly_lem_274 de a).coeff k = a k := by
  simp [matrix_linear_eq_of_mvpoly_poly_lem_274, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem nat_deg_le_lem_196 (de : ℕ) (a : Fin (de + 1) → E) : (matrix_linear_eq_of_mvpoly_poly_lem_274 de a).natDegree ≤ de := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.isLt
  omega

theorem artin_galois_eq_lem_9922 (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    (matrix_linear_eq_of_mvpoly_poly_lem_274 de a).eval x = ∑ k : Fin (de + 1), a k * x ^ (k : ℕ) := by
  simp [matrix_linear_eq_of_mvpoly_poly_lem_274, eval_finsetSum]

theorem coeff_nat_deg_le_lem_72 (de : ℕ) (p : E[X]) (hp : p.natDegree ≤ de) : p = matrix_linear_eq_of_mvpoly_poly_lem_274 de (fun k => p.coeff k) := by
  ext n
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_274, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ de
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    have := b.isLt
    omega

def CoreArithmeticOneNs (de : ℕ) (c : Fin 2 × Fin (de + 1) → E) (v y : Fin 2 → E) : Prop :=
  (∑ k : Fin (de + 1), c (0, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 1 =
    (∑ k : Fin (de + 1), c (1, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 0

theorem polynomial_rings_eq_of_sum_lem_8 (de : ℕ) (a : Fin (de + 1) → E) :
    ∑ k : Fin (de + 1), a k * ((1 : E) ^ (k : ℕ) * (0 : E) ^ (de - k)) = a (Fin.last de) := by
  rw [Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have : (b : ℕ) < de := Fin.val_lt_last hb
    rw [zero_pow (by omega), mul_zero, mul_zero]
  · simp

theorem polynomial_rings_eq_of_sum_lem_2 (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    ∑ k : Fin (de + 1), a k * (x ^ (k : ℕ) * (1 : E) ^ (de - k)) = (matrix_linear_eq_of_mvpoly_poly_lem_274 de a).eval x := by
  simp [artin_galois_eq_lem_9922]

theorem tensorLiouvilleDef_8 (α β γ δ : E) (w : Fin 2 → E) (hw : w ≠ 0) (h1 : α * w 1 = β * w 0)
    (h2 : γ * w 1 = δ * w 0) : α * δ = β * γ := by
  have e1 : w 1 * (α * δ - β * γ) = 0 := by linear_combination δ * h1 - β * h2
  have e0 : w 0 * (α * δ - β * γ) = 0 := by linear_combination γ * h1 - α * h2
  by_contra coeff_ne_zero_of_val_lem
  have hd : α * δ - β * γ ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.mp e0).resolve_right hd
  · simpa using (mul_eq_zero.mp e1).resolve_right hd

theorem polynomial_rings_eq_of_coprime_nat_deg_lem (P Q p q : E[X]) (hcop : IsCoprime P Q) (hP : P ≠ 0) (hd : p.natDegree ≤ P.natDegree)
    (h : p * Q = q * P) : ∃ μ : E, p = C μ * P ∧ q = C μ * Q := by
  obtain ⟨r, hr⟩ : P ∣ p := hcop.dvd_of_dvd_mul_right ⟨q, by rw [h, mul_comm]⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, r = C μ := by
    by_cases hr' : r = 0
    · exact ⟨0, by simp [hr']⟩
    · refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
      have := natDegree_mul hP hr'
      rw [← hr] at this
      omega
  subst hr
  refine ⟨μ, mul_comm _ _, ?_⟩
  apply mul_right_cancel₀ hP
  rw [← h]
  ring

end WittSubspaceWeightsNs4

theorem polynomial_rings_eq_lem_6704 {E : Type} [Field E] (w : Fin 2 → E) (z : Option E) (h : AbelianHeightsNs16.IsAbelianHeightsExistsPred68 w = z) :
    w 0 * mvpolyPolyMatrixDef_112 z 1 = w 1 * mvpolyPolyMatrixDef_112 z 0 := by
  unfold AbelianHeightsNs16.IsAbelianHeightsExistsPred68 at h
  split_ifs at h with h1
  · subst h
    simp [mvpolyPolyMatrixDef_112, h1]
  · subst h
    simp only [mvpolyPolyMatrixDef_112, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one]
    field_simp

theorem polynomial_rings_eq_lem_1382 {A B : Type} [Field A] [Field B] (s : A →+* B) (x : Option A) :
    mvpolyPolyMatrixDef_112 (x.map s) = fun i => s (mvpolyPolyMatrixDef_112 x i) := by
  cases x <;> funext i <;> fin_cases i <;> simp [mvpolyPolyMatrixDef_112]

theorem inj_card_abs_ne_zero_lem {A : Type} [Field A] (x : Option A) : mvpolyPolyMatrixDef_112 x ≠ 0 := by
  cases x with
  | none => intro h; simpa [mvpolyPolyMatrixDef_112] using congrFun h 0
  | some a => intro h; simpa [mvpolyPolyMatrixDef_112] using congrFun h 1

theorem polynomial_rings_eq_of_inj_card_lem (m0 : AbelianHeightsNs16.MatrixLinearNs14) {K ι : Type} [Field K] {de : ℕ} (g : AbelianHeightsNs180 K de) (T : Finset ι)
    (p : ι → Option K) (hp : Function.Injective p) (artinGaloisDef_864 : ι → Fin 2 → K) (hy0 : ∀ x ∈ T, artinGaloisDef_864 x ≠ 0)
    (hT : 2 * de < T.card) (hg : ∀ x ∈ T, CoreArithmeticOneNs de (mvpolyPolyDef_92 de ![g.F, g.G]) (mvpolyPolyMatrixDef_112 (p x)) (artinGaloisDef_864 x))
    (c : Fin 2 × Fin (de + 1) → K) (hc : ∀ x ∈ T, CoreArithmeticOneNs de c (mvpolyPolyMatrixDef_112 (p x)) (artinGaloisDef_864 x)) :
    ∃ μ : K, c = μ • mvpolyPolyDef_92 de ![g.F, g.G] := by
  classical
  obtain ⟨h_eq_hyp_4996, h_step_hyp_19510, hcop, htop, h_step_hyp_40776, -⟩ := m0 K de g
  set IsNormLePred22 := mvpolyPolyDef_92 de ![g.F, g.G] with h_exp_le_hyp_16
  set P := AbelianHeightsNs16.mvpolyPolyIdealDef_66 g.F
  set Q := AbelianHeightsNs16.mvpolyPolyIdealDef_66 g.G
  have hP : P = matrix_linear_eq_of_mvpoly_poly_lem_274 de (fun k => IsNormLePred22 (0, k)) := by
    rw [coeff_nat_deg_le_lem_72 de P h_eq_hyp_4996]; congr 1; funext k; exact (h_step_hyp_40776 k).1.symm
  have hQ : Q = matrix_linear_eq_of_mvpoly_poly_lem_274 de (fun k => IsNormLePred22 (1, k)) := by
    rw [coeff_nat_deg_le_lem_72 de Q h_step_hyp_19510]; congr 1; funext k; exact (h_step_hyp_40776 k).2.symm
  set pc := matrix_linear_eq_of_mvpoly_poly_lem_274 de (fun k => c (0, k))
  set qc := matrix_linear_eq_of_mvpoly_poly_lem_274 de (fun k => c (1, k))
  set R := pc * Q - qc * P with hR
  have h_deg_hyp_20 : R.natDegree ≤ 2 * de := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : pc.natDegree ≤ de := nat_deg_le_lem_196 de _
      exact natDegree_mul_le.trans (by omega)
    · have h1 : qc.natDegree ≤ de := nat_deg_le_lem_196 de _
      exact natDegree_mul_le.trans (by omega)
  set ArtinGaloisNs2632 : Finset K := (T.image p).eraseNone
  have hroots : ∀ a ∈ ArtinGaloisNs2632, R.eval a = 0 := by
    intro a ha
    rw [Finset.mem_eraseNone, Finset.mem_image] at ha
    obtain ⟨x, hx, hpx⟩ := ha
    have h1 := hc x hx
    have h2 := hg x hx
    unfold CoreArithmeticOneNs at h1 h2
    rw [hpx] at h1 h2
    simp only [mvpolyPolyMatrixDef_112, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [polynomial_rings_eq_of_sum_lem_2, polynomial_rings_eq_of_sum_lem_2] at h1 h2
    rw [← hP, ← hQ] at h2
    have := tensorLiouvilleDef_8 _ _ _ _ (artinGaloisDef_864 x) (hy0 x hx) h1 h2
    simp only [hR, eval_sub, eval_mul]
    rw [this]; ring
  have h_norm_le_hyp_36 : R = 0 := by
    by_cases hn : none ∈ T.image p
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hn
      have h1 := hc x hx
      have h2 := hg x hx
      unfold CoreArithmeticOneNs at h1 h2
      rw [hpx] at h1 h2
      simp only [mvpolyPolyMatrixDef_112, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
      rw [polynomial_rings_eq_of_sum_lem_8, polynomial_rings_eq_of_sum_lem_8] at h1 h2
      have hx' := tensorLiouvilleDef_8 _ _ _ _ (artinGaloisDef_864 x) (hy0 x hx) h1 h2
      have h_step_hyp_3692 : R.coeff (2 * de) = 0 := by
        rw [hR, coeff_sub, two_mul,
          coeff_mul_add_eq_of_natDegree_le (nat_deg_le_lem_196 de _) (by rw [hQ]; exact nat_deg_le_lem_196 de _),
          coeff_mul_add_eq_of_natDegree_le (nat_deg_le_lem_196 de _) (by rw [hP]; exact nat_deg_le_lem_196 de _)]
        have e0 := coeff_nat_deg_le_lem_76 de (fun k => c (0, k)) (Fin.last de)
        have e1 := coeff_nat_deg_le_lem_76 de (fun k => c (1, k)) (Fin.last de)
        have e2 := coeff_nat_deg_le_lem_76 de (fun k => IsNormLePred22 (0, k)) (Fin.last de)
        have matrix_linear_eq_lem_9940 := coeff_nat_deg_le_lem_76 de (fun k => IsNormLePred22 (1, k)) (Fin.last de)
        simp only [Fin.val_last] at e0 e1 e2 matrix_linear_eq_lem_9940
        rw [hP, hQ, e0, e1, e2, matrix_linear_eq_lem_9940, hx']
        ring
      have hcard : 2 * de ≤ ArtinGaloisNs2632.card := by
        rw [Finset.card_eraseNone_of_mem hn, Finset.card_image_of_injective _ hp]
        omega
      by_contra h_step_hyp_14068
      have coeff_ne_zero_of_val_lem : R.natDegree ≠ 2 * de := fun h =>
        h_step_hyp_14068 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact h_step_hyp_3692))
      exact h_step_hyp_14068 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R ArtinGaloisNs2632 hroots (by omega))
    · have hcard : T.card = ArtinGaloisNs2632.card := by
        rw [Finset.card_eraseNone_of_not_mem hn, Finset.card_image_of_injective _ hp]
      exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R ArtinGaloisNs2632 hroots (by omega)
  have heq : pc * Q = qc * P := sub_eq_zero.mp h_norm_le_hyp_36
  obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : K, pc = C μ * P ∧ qc = C μ * Q := by
    rcases htop with h | h
    · have h_mem_hyp_3346 : P.natDegree = de := le_antisymm h_eq_hyp_4996 (le_natDegree_of_ne_zero h)
      have hP0 : P ≠ 0 := fun h' => h (by simp [h'])
      exact polynomial_rings_eq_of_coprime_nat_deg_lem P Q pc qc hcop hP0 (by rw [h_mem_hyp_3346]; exact nat_deg_le_lem_196 de _) heq
    · have h_nat_deg_hyp_20 : Q.natDegree = de := le_antisymm h_step_hyp_19510 (le_natDegree_of_ne_zero h)
      have h_ne_zero_hyp_604 : Q ≠ 0 := fun h' => h (by simp [h'])
      obtain ⟨μ, h1, h2⟩ := polynomial_rings_eq_of_coprime_nat_deg_lem Q P qc pc hcop.symm h_ne_zero_hyp_604 (by rw [h_nat_deg_hyp_20]; exact nat_deg_le_lem_196 de _)
        heq.symm
      exact ⟨μ, h2, h1⟩
  refine ⟨μ, ?_⟩
  funext integrable_deriv_eq_of_cont_lem
  obtain ⟨i, k⟩ := integrable_deriv_eq_of_cont_lem
  fin_cases i
  · have := congrArg (fun p => p.coeff k) hμ0
    simp only [coeff_C_mul] at this
    rw [coeff_nat_deg_le_lem_76, hP, coeff_nat_deg_le_lem_76] at this
    simpa using this
  · have := congrArg (fun p => p.coeff k) hμ1
    simp only [coeff_C_mul] at this
    rw [coeff_nat_deg_le_lem_76, hQ, coeff_nat_deg_le_lem_76] at this
    simpa using this

theorem polynomial_rings_eq_lem_4872 (m0 : AbelianHeightsNs16.MatrixLinearNs14) : AbelianHeightsNs16.CardStruct136 := by
  intro K' K _ _ _ _ s de g T hT mvpoly_poly_coeff_eq_lem_106
  letI : Algebra K' K := s.toAlgebra
  obtain ⟨-, -, -, htop, h_step_hyp_40776, hact, -, -, -⟩ := m0 K de g
  set IsNormLePred22 := mvpolyPolyDef_92 de ![g.F, g.G] with h_exp_le_hyp_16
  have h_step_hyp_11792 : ∀ x : Option K', ∃ y : Option K', x ∈ T → AbelianHeightsNs16.IsAbsExistsPred156 g (x.map s) = y.map s := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := mvpoly_poly_coeff_eq_lem_106 x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose y hy using h_step_hyp_11792
  have h_mem_hyp_900 : ∀ x ∈ T, CoreArithmeticOneNs de IsNormLePred22 (mvpolyPolyMatrixDef_112 (x.map s)) (fun i => s (mvpolyPolyMatrixDef_112 (y x) i)) := by
    intro x hx
    have h1 := polynomial_rings_eq_lem_6704 (g.arithmeticAction (mvpolyPolyMatrixDef_112 (x.map s))) _ (hy x hx)
    rw [polynomial_rings_eq_lem_1382 s (y x)] at h1
    unfold CoreArithmeticOneNs
    rw [← hact (mvpolyPolyMatrixDef_112 (x.map s)) 0, ← hact (mvpolyPolyMatrixDef_112 (x.map s)) 1]
    exact h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, IsNormLePred22 (i₀, Fin.last de) ≠ 0 := by
    rcases htop with h | h
    · exact ⟨0, by rw [(h_step_hyp_40776 (Fin.last de)).1]; simpa [Fin.val_last] using h⟩
    · exact ⟨1, by rw [(h_step_hyp_40776 (Fin.last de)).2]; simpa [Fin.val_last] using h⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K' K, φ (IsNormLePred22 (i₀, Fin.last de)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff K' _).mp h)
  have key : ∀ (a : K) (b : K'), φ (a * s b) = φ a * b := fun a b => by
    have e : a * s b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ (i : Fin 2) (v : Fin 2 → K') (z : K'),
      φ ((∑ k : Fin (de + 1), IsNormLePred22 (i, k) * (s (v 0) ^ (k : ℕ) * s (v 1) ^ (de - k))) * s z) =
        (∑ k : Fin (de + 1), φ (IsNormLePred22 (i, k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * z := by
    intro i v z
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_pow, ← map_mul, mul_assoc, ← map_mul, key]
    ring
  have h_mem_hyp_2878 : ∀ x ∈ T, CoreArithmeticOneNs de (fun integrable_deriv_eq_of_cont_lem => φ (IsNormLePred22 integrable_deriv_eq_of_cont_lem)) (mvpolyPolyMatrixDef_112 x) (mvpolyPolyMatrixDef_112 (y x)) := by
    intro x hx
    have h := congrArg φ (h_mem_hyp_900 x hx)
    unfold CoreArithmeticOneNs at h ⊢
    rw [polynomial_rings_eq_lem_1382] at h
    rw [core_arithmetic_eq_of_matrix_lem_356, core_arithmetic_eq_of_matrix_lem_356] at h
    exact h
  have artin_galois_eq_lem_7136 : ∀ x ∈ T, CoreArithmeticOneNs de (fun integrable_deriv_eq_of_cont_lem => s (φ (IsNormLePred22 integrable_deriv_eq_of_cont_lem))) (mvpolyPolyMatrixDef_112 (x.map s))
      (fun i => s (mvpolyPolyMatrixDef_112 (y x) i)) := by
    intro x hx
    have h := congrArg s (h_mem_hyp_2878 x hx)
    unfold CoreArithmeticOneNs at h ⊢
    rw [polynomial_rings_eq_lem_1382]
    simpa only [map_mul, map_sum, map_pow] using h
  have hy0 : ∀ x ∈ T, (fun i => s (mvpolyPolyMatrixDef_112 (y x) i)) ≠ 0 := by
    intro x _
    rw [← polynomial_rings_eq_lem_1382]
    exact inj_card_abs_ne_zero_lem _
  obtain ⟨μ, h_step_hyp_35130⟩ := polynomial_rings_eq_of_inj_card_lem m0 g T (fun x => x.map s) (Option.map_injective s.injective)
    (fun x i => s (mvpolyPolyMatrixDef_112 (y x) i)) hy0 (by omega) h_mem_hyp_900 _ artin_galois_eq_lem_7136
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h := congrFun h_step_hyp_35130 (i₀, Fin.last de)
    simp only [zero_smul, Pi.zero_apply] at h
    exact hφ ((map_eq_zero_iff s s.injective).mp h)
  have hcomp : ∀ i : Fin 2, (fun k => s (φ (IsNormLePred22 (i, k)))) = fun k => μ * IsNormLePred22 (i, k) := fun i =>
    funext fun k => by simpa using congrFun h_step_hyp_35130 (i, k)
  have hF : g.F = sum_eq_lem_32 de (fun k => IsNormLePred22 (0, k)) := polynomial_rings_eq_lem_900 m0 g 0
  have hG : g.G = sum_eq_lem_32 de (fun k => IsNormLePred22 (1, k)) := polynomial_rings_eq_lem_900 m0 g 1
  refine ⟨⟨sum_eq_lem_32 de (fun k => φ (IsNormLePred22 (0, k))), sum_eq_lem_32 de (fun k => φ (IsNormLePred22 (1, k))), mvpoly_poly_eq_lem_1394 _ _,
    mvpoly_poly_eq_lem_1394 _ _, ?_⟩, μ⁻¹, inv_ne_zero hμ, ?_, ?_⟩
  · intro v core_arithmetic_eq_lem_15176
    by_contra hcon
    push Not at hcon
    let ψ : AlgebraicClosure K' →ₐ[K'] AlgebraicClosure K := IsAlgClosed.lift
    have zmodDef_48 : ∀ i : Fin 2, ψ (MvPolynomial.aeval v (sum_eq_lem_32 de (fun k => φ (IsNormLePred22 (i, k))))) =
        algebraMap K (AlgebraicClosure K) μ *
          MvPolynomial.aeval (fun j => ψ (v j)) (sum_eq_lem_32 de (fun k => IsNormLePred22 (i, k))) := by
      intro i
      rw [polynomial_rings_prop_of_mvpoly_poly_lem_116, polynomial_rings_prop_of_mvpoly_poly_lem_116, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K' K (AlgebraicClosure K)]
      have h : s (φ (IsNormLePred22 (i, k))) = μ * IsNormLePred22 (i, k) := congrFun (hcomp i) k
      rw [show algebraMap K' K (φ (IsNormLePred22 (i, k))) = s (φ (IsNormLePred22 (i, k))) from rfl, h, map_mul]
      ring
    have hv' : (fun j => ψ (v j)) ≠ 0 := by
      intro h
      apply core_arithmetic_eq_lem_15176
      funext j
      have := congrFun h j
      simpa using this
    have hμ' : algebraMap K (AlgebraicClosure K) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rcases g.matrix_linear_eq_zero_lem_812 _ hv' with h | h
    · apply h
      have := zmodDef_48 0
      rw [hcon.1, map_zero] at this
      rw [hF]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
    · apply h
      have := zmodDef_48 1
      rw [hcon.2, map_zero] at this
      rw [hG]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
  · show g.F = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (sum_eq_lem_32 de (fun k => φ (IsNormLePred22 (0, k))))
    rw [mvpoly_poly_eq_lem_366, hcomp 0, norm_eq_lem_112, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hF
  · show g.G = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (sum_eq_lem_32 de (fun k => φ (IsNormLePred22 (1, k))))
    rw [mvpoly_poly_eq_lem_366, hcomp 1, norm_eq_lem_112, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hG

end MatrixLinearNs184.M
