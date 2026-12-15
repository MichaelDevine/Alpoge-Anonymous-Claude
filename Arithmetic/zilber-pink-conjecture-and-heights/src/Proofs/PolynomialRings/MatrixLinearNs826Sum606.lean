import Proofs.PolynomialRings.MatrixLinearNs826MatrixLinearNs1734

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs826
open Matrix Filter Topology MatrixLinearNs2372.Count2 MvPolynomial

variable {g r K : ℕ}

def sumDef_606 (M : ℕ) (IsCoreArithmeticLePred110 : Fin g → ℤ) (m : Fin r → ℤ) (n : Fin g → ℤ) : Fin (g + r) → ℂ :=
  Fin.addCases (fun i => (n i : ℂ) - IsCoreArithmeticLePred110 i / M) fun j => (m j : ℂ)

def IsNormSumExistsPred2 (M : ℕ) (φ : MatrixLinearNs1734 (g + r) → ℂ) : Prop :=
  ∃ (IsCoreArithmeticLePred110 : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ), (∀ j, m j = 0 ∨ m j = 1) ∧ (∀ n, ‖co n‖ ≤ 1) ∧
    ∀ T, φ T = ∑' n, co n * Complex.exp (2 * Real.pi * Complex.I * ((sumDef_606 M IsCoreArithmeticLePred110 m n ⬝ᵥ T *ᵥ sumDef_606 M IsCoreArithmeticLePred110 m n) / 2))

theorem abs_sum_mem_of_norm_lem (ha : IsNormSumProdLtPred) (M : ℕ) (hM : 0 < M) (w : Fin K → Fin (g + r) → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (IsCoreArithmeticLePred110 : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ)
    (matrix_linear_eq_lem_10524 : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (polynomial_rings_eq_lem_5644 ζ) = ∑' n, co n * Complex.exp
      (2 * Real.pi * Complex.I * ((sumDef_606 M IsCoreArithmeticLePred110 m n ⬝ᵥ tau_2 w ζ *ᵥ sumDef_606 M IsCoreArithmeticLePred110 m n) / 2))) ∧
      ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' {ζ | AbelianHeightsNs112 c (tau_2 w ζ)}), AnalyticAt ℂ F q := by
  classical
  obtain ⟨F, h1, h2⟩ := PolynomialRingsNs1066.matrix_linear_dvd_of_ideal_prime_lem ha M hM w hw (Fin.addCases IsCoreArithmeticLePred110 fun _ => 0)
    (fun n => if (fun j => n (Fin.natAdd g j)) = m then co fun i => n (Fin.castAdd r i) else 0)
    (fun n => by split_ifs; exacts [matrix_linear_eq_lem_10524 _, by simp]) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans ?_, h2⟩
  have inj : Function.Injective fun n : Fin g → ℤ => (Fin.addCases n m : Fin (g + r) → ℤ) := fun n n' e =>
    funext fun i => by simpa using congrFun e (Fin.castAdd r i)
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have : (fun a => (((Fin.addCases n m : Fin (g + r) → ℤ) a : ℤ) : ℂ) -
        ((Fin.addCases IsCoreArithmeticLePred110 fun _ => 0 : Fin (g + r) → ℤ) a : ℤ) / M) = sumDef_606 M IsCoreArithmeticLePred110 m n := by
      funext a
      induction a using Fin.addCases <;> simp [sumDef_606]
    rw [this]
    simp
  · intro n hn
    have : (fun j => n (Fin.natAdd g j)) = m := by
      by_contra k
      exact hn (by simp [k])
    refine ⟨fun i => n (Fin.castAdd r i), funext fun a => ?_⟩
    induction a using Fin.addCases <;> simp [← this]

def primeDef_258 (K : ℕ) (p : Fin r × Fin r) : Fin (K + r * r) := Fin.natAdd K (finProdFinEquiv p)
def sumDef_8 (b : Bool) : ℤ := cond b 1 (-1)
def towerBound (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : MatrixLinearNs1734 r :=
  Matrix.of fun a b => (sumDef_8 (s (a, b)) : ℂ) * ζ (primeDef_258 K (a, b))
def norm_ne_zero_of_deriv_inj_lem (ζ : Fin (K + r * r) → ℂ) : Fin K → ℂ := fun j => ζ (Fin.castAdd _ j)
def MatrixLinearNs2444 (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : MatrixLinearNs1734 (g + r) :=
  tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ) + combinatoricsGraphDef_36 g (towerBound s ζ + (towerBound s ζ)ᵀ)
def IsTensorLiouvilleEqPred (k : ℕ) (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : Prop :=
  (∀ i j, tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ) (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then matrix_linear_eq_of_mvpoly_poly_lem_4 k (tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ)) else 0) ∧
    (towerBound s ζ).IsSymm

theorem core_arithmetic_lt_lem_512 (b : Bool) : (sumDef_8 b : ℂ) * sumDef_8 b = 1 := by cases b <;> simp [sumDef_8]

theorem polynomial_rings_eq_lem_2728 (w : Fin K → Fin (g + r) → ℤ) (a b : Fin (g + r)) :
    PolynomialRingsNs740 fun ζ : Fin (K + r * r) → ℂ => tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ) a b := by
  have := sum_mem_lem_1068 Finset.univ _ fun j => (sum_mem_lem_944 (K := K + r * r) (Fin.castAdd _ j)).mul (w j a * w j b)
  simpa [tau_2, norm_ne_zero_of_deriv_inj_lem, mul_comm] using this

theorem inj_lt_lem_22 (s : Fin r × Fin r → Bool) (a b : Fin r) : PolynomialRingsNs740 fun ζ : Fin (K + r * r) → ℂ => towerBound s ζ a b :=
  (sum_mem_lem_944 _).mul _

theorem abs_prop_of_matrix_inj_lem (h0 : IsMvpolyPolyAbsExistsPred20) (ha : IsNormSumProdLtPred) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type) [Fintype ι] [Fintype L]
    [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : MatrixLinearNs1734 (g + r) → α → ℂ) (hθ : ∀ k, IsNormSumExistsPred2 M fun T => θ T k)
    {ε : ℝ} (hε : 0 < ε) (w : Fin K → Fin (g + r) → ℤ) (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a)
    (hi : Function.Injective (tau_2 w)) (s : Fin r × Fin r → Bool) (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    MatrixLinearNs2450 δ ι L κ β θ ε (MatrixLinearNs2444 w s '' {ζ | IsTensorLiouvilleEqPred k w s ζ ∧ AbelianHeightsNs112 c (tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ)) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  have l1 : ∀ p : Fin (g + r) × Fin (g + r), PolynomialRingsNs740 fun ζ => matrix_linear_eq_lem_166 (MatrixLinearNs2444 w s ζ) p := by
    rintro ⟨a, b⟩
    refine (polynomial_rings_eq_lem_2728 w a b).add (ψ := fun ζ => combinatoricsGraphDef_36 g (towerBound s ζ + (towerBound s ζ)ᵀ) a b) ?_
    induction a using Fin.addCases with
    | left a => simpa only [polynomial_rings_eq_zero_lem_92] using polynomial_rings_eq_lem_302
    | right i =>
      induction b using Fin.addCases with
      | left b => simpa only [polynomial_rings_eq_zero_lem_340] using polynomial_rings_eq_lem_302
      | right j =>
        simp only [sum_eq_lem_2578]
        exact (inj_lt_lem_22 s i j).add (inj_lt_lem_22 s j i)
  choose MatrixLinearNs1892 hB using l1
  choose C1 val_fld_5610 using fun p : Fin r × Fin r => (polynomial_rings_eq_lem_2728 w (Fin.natAdd g p.1) (Fin.natAdd g p.2)).core_arithmetic_prop_lem_12
    ((sum_mem_lem_1068 Finset.univ _ fun a : Fin g => polynomial_rings_eq_lem_2728 w (Fin.castAdd r a) (Fin.castAdd r a)).mul
      (if p.1 = p.2 then k else 0))
  choose ArtinGaloisNs674 val_fld_1540 using fun p : Fin r × Fin r => (inj_lt_lem_22 (K := K) s p.2 p.1).core_arithmetic_prop_lem_12 (inj_lt_lem_22 s p.1 p.2)
  have con : ∀ ζ, matrix_linear_prop_of_mvpoly_poly_lem_16 (Sum.elim C1 ArtinGaloisNs674) ζ =
      Sum.elim (fun p : Fin r × Fin r => if p.1 = p.2 then k * Complex.I else 0) 0 ↔ IsTensorLiouvilleEqPred k w s ζ := by
    intro ζ
    rw [funext_iff, Sum.forall, IsTensorLiouvilleEqPred, Matrix.IsSymm.ext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
    · simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Sum.elim_inl, ← val_fld_5610, matrix_linear_eq_of_mvpoly_poly_lem_4]
      split_ifs
      · push_cast
        constructor <;> intro h <;> linear_combination h
      · simp
    · simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Sum.elim_inr, ← val_fld_1540, Pi.zero_apply, sub_eq_zero]
  have IsMatrixSumEqPred2 : ∀ ζ, (MatrixLinearNs2444 w s ζ).IsSymm := fun ζ => by
    refine (matrix_inj_lt_lem_2 _ _).add (Matrix.IsSymm.ext fun a b => ?_)
    induction a using Fin.addCases with
    | left a => rw [polynomial_rings_eq_zero_lem_92, polynomial_rings_eq_zero_lem_340]
    | right i =>
      induction b using Fin.addCases with
      | left b => rw [polynomial_rings_eq_zero_lem_92, polynomial_rings_eq_zero_lem_340]
      | right j => simp [sum_eq_lem_2578, add_comm]
  refine polynomial_rings_prop_of_abs_lem h0 δ L κ β θ hε (MatrixLinearNs2444 w s) MatrixLinearNs1892 (Sum.elim C1 ArtinGaloisNs674) _ (fun ζ => funext fun p => hB p ζ) IsMatrixSumEqPred2
    (fun ζ a ζ' b e => ?_) _ B (fun ζ h => ⟨(con ζ).2 h.1, h.2.2⟩) (fun x => ∏ p, x (primeDef_258 K p))
    (fun q => Finset.analyticAt_fun_prod _ fun p _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (primeDef_258 K p)).analyticAt q)
    (fun ζ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) fun j => ?_
  · obtain ⟨a1, a2⟩ := (con ζ).1 a
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (con ζ').1 b
    have e1 : ∀ a b, tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ) (Fin.castAdd r a) b = tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ') (Fin.castAdd r a) b := fun a b => by
      simpa [MatrixLinearNs2444, polynomial_rings_eq_zero_lem_92] using congrFun (congrFun e (Fin.castAdd r a)) b
    have e2 : tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ) = tau_2 w (norm_ne_zero_of_deriv_inj_lem ζ') := by
      ext a b
      induction a using Fin.addCases with
      | left a => exact e1 a b
      | right i =>
        induction b using Fin.addCases with
        | left b => simpa [MatrixLinearNs2444, polynomial_rings_eq_zero_lem_340] using congrFun (congrFun e (Fin.natAdd g i)) (Fin.castAdd r b)
        | right j => simp only [a1, mvpoly_poly_eq_lem_1986, matrix_linear_eq_of_mvpoly_poly_lem_4, e1]
    funext j
    induction j using Fin.addCases with
    | left j => exact congrFun (hi e2) j
    | right j =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      have matrix_linear_eq_lem_9940 := congrFun (congrFun e (Fin.natAdd g i)) (Fin.natAdd g j)
      simp only [MatrixLinearNs2444, e2, a2.eq, polynomial_rings_eq_lem_4406.eq, Matrix.add_apply, sum_eq_lem_2578] at matrix_linear_eq_lem_9940
      simp only [towerBound, Matrix.of_apply] at matrix_linear_eq_lem_9940
      show ζ (primeDef_258 K (i, j)) = ζ' (primeDef_258 K (i, j))
      linear_combination (sumDef_8 (s (i, j)) : ℂ) / 2 * matrix_linear_eq_lem_9940 - (ζ (primeDef_258 K (i, j)) - ζ' (primeDef_258 K (i, j))) * core_arithmetic_lt_lem_512 (s (i, j))
  · obtain ⟨IsCoreArithmeticLePred110, m, co, m1, c1, hT⟩ := hθ j
    obtain ⟨F, f1, f2⟩ := abs_sum_mem_of_norm_lem ha M hM w hw IsCoreArithmeticLePred110 m co c1 c hc
    have : ∀ p : Fin r × Fin r, ∃ n : ℕ, (n : ℂ) = 1 + m p.1 * m p.2 * sumDef_8 (s p) := fun p => by
      rcases m1 p.1 with a | a <;> rcases m1 p.2 with b | b <;> rw [a, b]
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · cases s p
        · exact ⟨0, by simp [sumDef_8]⟩
        · exact ⟨2, by simp [sumDef_8]; norm_num⟩
    choose n hn using this
    have pf : ∀ q, AnalyticAt ℂ (norm_ne_zero_of_deriv_inj_lem : (Fin (K + r * r) → ℂ) → _) q := fun q => AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd _ j)).analyticAt q
    refine ⟨fun x => F (norm_ne_zero_of_deriv_inj_lem x) * ∏ p, x (primeDef_258 K p) ^ n p, fun ζ => ?_, fun q hq => AnalyticAt.fun_mul
      ((f2 _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (pf q).continuousAt) hq ?_)).comp (pf q))
      (Finset.analyticAt_fun_prod _ fun p _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (primeDef_258 K p)).analyticAt q).fun_pow _)⟩
    · show F (polynomial_rings_eq_lem_5644 (norm_ne_zero_of_deriv_inj_lem ζ)) * _ = _
      rw [f1, show θ (MatrixLinearNs2444 w s ζ) j = _ from hT _, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simp only [polynomial_rings_eq_lem_5644, ← Complex.exp_nat_mul, ← Complex.exp_sum, mul_assoc (co a), ← Complex.exp_add, hn, MatrixLinearNs2444,
        add_mulVec, dotProduct_add, sum_eq_lem_1726]
      congr 2
      have e : ∑ i, ∑ j, sumDef_606 M IsCoreArithmeticLePred110 m a (Fin.natAdd g i) * (towerBound s ζ + (towerBound s ζ)ᵀ) i j * sumDef_606 M IsCoreArithmeticLePred110 m a (Fin.natAdd g j) =
          2 * ∑ p : Fin r × Fin r, m p.1 * m p.2 * sumDef_8 (s p) * ζ (primeDef_258 K p) := by
        simp only [sumDef_606, Fin.addCases_right, Matrix.add_apply, transpose_apply, mul_add, add_mul,
          Finset.sum_add_distrib, towerBound, Matrix.of_apply, Fintype.sum_prod_type, two_mul]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, add_div, mul_add, add_assoc, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    · rintro _ ⟨ζ, h, rfl⟩
      exact ⟨norm_ne_zero_of_deriv_inj_lem ζ, h.2.1, rfl⟩

theorem abs_prop_lem_62 (h0 : IsMvpolyPolyAbsExistsPred20) (hch : IsPolynomialRingsExistsPred436) (ha : IsNormSumProdLtPred) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type)
    [Fintype ι] [Fintype L] [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : MatrixLinearNs1734 (g + r) → α → ℂ)
    (hθ : ∀ k, IsNormSumExistsPred2 M fun T => θ T k) {ε : ℝ} (hε : 0 < ε) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    MatrixLinearNs2450 δ ι L κ β θ ε {T | MatrixLinearNs1060 c B T} := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (g * r) / c + 1 : ℝ)
  have c1 : 0 < min (c / 2) 1 := by positivity
  have c2 : 0 < min c 1 := by positivity
  obtain ⟨n, K, w, B₁, h1, h2, h3⟩ := hch (g + r) (2 * M) _ ((g + 1) / c + k) (by omega) c1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + k * (g * B) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ k * (g * B) := by positivity
  have CoreArithmeticNs646 : 0 < D := by linarith
  refine polynomial_rings_exists_lem_576 _ (fun x : Fin n × (Fin r × Fin r → Bool) => abs_prop_of_matrix_inj_lem h0 ha M hM δ ι L κ β θ hθ hε (w x.1)
    (h1 x.1) (h2 x.1) x.2 k (mul_pos c1 c2) (max (D * B₁) D)) _ fun T hT => ?_
  have hT : MatrixLinearNs1060 c B T := hT
  let Ω : MatrixLinearNs1734 r := Matrix.of fun i j =>
    (T (Fin.natAdd g i) (Fin.natAdd g j) - if i = j then matrix_linear_eq_of_mvpoly_poly_lem_4 k T else 0) / 2
  have h_step_hyp_13562 : Ω.IsSymm := Matrix.IsSymm.ext fun i j => by simp [Ω, hT.IsMatrixSumEqPred2.apply, eq_comm]
  let T' := T - combinatoricsGraphDef_36 g (Ω + Ωᵀ)
  have t1 : ∀ a b, T' (Fin.castAdd r a) b = T (Fin.castAdd r a) b := fun a b => by simp [T', polynomial_rings_eq_zero_lem_92]
  have t2 : ∀ a b, T' a (Fin.castAdd r b) = T a (Fin.castAdd r b) := fun a b => by simp [T', polynomial_rings_eq_zero_lem_340]
  have matrix_linear_le_lem_2088 : matrix_linear_eq_of_mvpoly_poly_lem_4 k T' = matrix_linear_eq_of_mvpoly_poly_lem_4 k T := by simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, t1]
  have matrix_linear_lt_lem_352 : ∀ i j, T' (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then matrix_linear_eq_of_mvpoly_poly_lem_4 k T' else 0 := fun i j => by
    rw [matrix_linear_le_lem_2088]
    simp only [T', h_step_hyp_13562.eq, Matrix.sub_apply, sum_eq_lem_2578, Matrix.add_apply]
    simp [Ω]
  have matrix_linear_eq_lem_12402 : polynomialRingsDef_766 T' = polynomialRingsDef_766 T := by simp only [polynomialRingsDef_766, t1]
  have matrix_linear_prop_lem_1706 : ∀ i j : Fin r, |(if i = j then matrix_linear_eq_of_mvpoly_poly_lem_4 k T else 0).re| ≤ k * (g * B) := fun i j => by
    split_ifs
    · have : (matrix_linear_eq_of_mvpoly_poly_lem_4 k T).re = k * ∑ a, (T (Fin.castAdd r a) (Fin.castAdd r a)).re := by simp [matrix_linear_eq_of_mvpoly_poly_lem_4]
      rw [this, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg k)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (a : Fin g) _ => hT.re (Fin.castAdd r a) (Fin.castAdd r a)
    · simpa using p1
  have coreArithmeticDef_2634 : MatrixLinearNs1060 c D T' := by
    refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b => ?_, matrix_linear_eq_lem_12402 ▸ hT.lo, matrix_linear_eq_lem_12402 ▸ hT.off, matrix_linear_eq_lem_12402 ▸ hT.q, by
      simpa only [matrix_linear_eq_lem_12402, t1] using hT.v⟩
    · induction a using Fin.addCases with
      | left a => rw [t1, t2, hT.IsMatrixSumEqPred2.apply]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t1, t2, hT.IsMatrixSumEqPred2.apply]
        | right j => simp only [matrix_linear_lt_lem_352, eq_comm]
    · induction a using Fin.addCases with
      | left a => rw [t1]; linarith [hT.re (Fin.castAdd r a) b]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t2]; linarith [hT.re (Fin.natAdd g i) (Fin.castAdd r b)]
        | right j => rw [matrix_linear_lt_lem_352, matrix_linear_le_lem_2088]; linarith [matrix_linear_prop_lem_1706 i j]
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := sum_le_of_abs_lem_4 hc k hk T' coreArithmeticDef_2634 matrix_linear_lt_lem_352
  have i0 := inv_pos.2 CoreArithmeticNs646
  obtain ⟨i, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := h3 (((D⁻¹ : ℝ) : ℂ) • T') (fun a => D⁻¹ * y a) (coreArithmeticDef_2634.IsMatrixSumEqPred2.smul _)
    (fun a => mul_pos i0 (c2.trans_le (core_arithmetic_le_lem_1694 a)))
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos i0, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (y2 a b) i0.le)
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos i0, inv_mul_le_iff₀ CoreArithmeticNs646, mul_one]
      exact coreArithmeticDef_2634.re a b)
    (fun m => by
      have := mul_le_mul_of_nonneg_left (h_val_hyp_172 m) i0.le
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, Finset.mul_sum] at this ⊢
      convert this using 2 with a _ a _
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
  let s : Fin r × Fin r → Bool := fun p => decide (0 ≤ (Ω p.1 p.2).im)
  let ξ : Fin (K i + r * r) → ℂ := Fin.addCases (fun j => D * ζ j) fun j =>
    sumDef_8 (s (finProdFinEquiv.symm j)) * Ω (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have x1 : tau_2 (w i) (norm_ne_zero_of_deriv_inj_lem ξ) = T' := by
    ext a b
    have := congrFun (congrFun matrix_linear_mem_lem_1776 a) b
    have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast CoreArithmeticNs646.ne'
    simp only [tau_2, norm_ne_zero_of_deriv_inj_lem, ξ, Fin.addCases_left, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.ofReal_inv] at this ⊢
    rw [this, mul_inv_cancel_left₀ D1]
  have core_arithmetic_le_lem_5742 : towerBound s ξ = Ω := by
    ext a b
    simp only [towerBound, ξ, primeDef_258, Fin.addCases_right, Matrix.of_apply, Equiv.symm_apply_apply, ← mul_assoc, core_arithmetic_lt_lem_512, one_mul]
  refine ⟨(i, s), ξ, ⟨⟨x1 ▸ matrix_linear_lt_lem_352, core_arithmetic_le_lem_5742 ▸ h_step_hyp_13562⟩, fun m => ?_, fun j => ?_⟩, by simp only [MatrixLinearNs2444, x1, core_arithmetic_le_lem_5742, T', sub_add_cancel]⟩
  · rw [x1, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c1.le) ((h_val_hyp_172 m).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1694 a) (sq_nonneg _)
    · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]
  · induction j using Fin.addCases with
    | left j =>
      simp only [ξ, Fin.addCases_left, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos CoreArithmeticNs646]
      exact ⟨mul_nonneg CoreArithmeticNs646.le (matrix_linear_ne_zero_lem_38 j).1, le_max_of_le_left (mul_le_mul_of_nonneg_left (matrix_linear_ne_zero_lem_38 j).2 CoreArithmeticNs646.le)⟩
    | right j =>
      simp only [ξ, Fin.addCases_right]
      generalize finProdFinEquiv.symm j = p
      have b : |(Ω p.1 p.2).re| ≤ max (D * B₁) D := by
        refine le_max_of_le_right ?_
        have mvpoly_poly_eq_lem_1986 := abs_le.1 (hT.re (Fin.natAdd g p.1) (Fin.natAdd g p.2))
        have polynomial_rings_eq_lem_4406 := abs_le.1 (matrix_linear_prop_lem_1706 p.1 p.2)
        simp only [Ω, Matrix.of_apply, Complex.div_ofNat_re, Complex.sub_re]
        rw [abs_le]
        constructor <;> linarith [mvpoly_poly_eq_lem_1986.1, mvpoly_poly_eq_lem_1986.2, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_4406.2]
      by_cases h : 0 ≤ (Ω p.1 p.2).im
      · have : sumDef_8 (s p) = 1 := by simp [s, sumDef_8, h]
        rw [this, Int.cast_one, one_mul]
        exact ⟨h, b⟩
      · have : sumDef_8 (s p) = -1 := by simp [s, sumDef_8, h]
        rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg]
        exact ⟨by linarith, b⟩

end OptimalSubvarieties.MatrixLinearNs826
