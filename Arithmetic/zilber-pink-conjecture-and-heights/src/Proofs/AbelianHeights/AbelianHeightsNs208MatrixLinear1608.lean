import Proofs.AbelianHeights.ZSchemesCurvesExists
import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.WittSubspace.KMatrix10

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.AbelianHeightsNs208
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 Indep)
open OptimalSubvarieties.MatrixLinearNs1842 (discrFinrankLogDef_6)
open Module (finrank)
open Height (logHeight logHeight₁)

theorem matrixLinearDef_1608 {ι F : Type} [Fintype ι] [CommRing F] (x u : ι → F) (j : ι) :
    ∑ l, u l * aeval x (pderiv l (X j : MvPolynomial ι ℤ)) = u j := by
  rw [Finset.sum_eq_single j (fun l _ n => by rw [pderiv_X_of_ne n.symm, map_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
theorem log_card_sum_le_lem {τ ι F : Type} [Fintype τ] [Fintype ι] [CommRing F] (f : τ → ι) (x v : ι → F) (P : MvPolynomial τ ℤ) :
    ∑ l, v l * aeval x (pderiv l (rename f P)) = ∑ o, v (f o) * aeval (x ∘ f) (pderiv o P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [rename_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add P Q h k => simp only [map_add, mul_add, Finset.sum_add_distrib, h, k]
  | mul_X P o h =>
    simp only [map_mul, rename_X, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib, aeval_X, ← mul_assoc, ← Finset.sum_mul, h,
      aeval_rename, matrixLinearDef_1608, Function.comp_apply]
theorem core_arithmetic_eq_lem_22754 {σ τ : Type} {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : MatrixLinearNs1270 f D B) (e : σ → τ) : MatrixLinearNs1270 (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem abs_le_lem_1170 (k x : ℕ) : CoreArithmeticNs1418.absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    show 2 ^ CoreArithmeticNs1418.absDef_436 k x ≤ _
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, pow_add]
    have h1 : 2 ^ CoreArithmeticNs1418.absDef_436 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem core_arithmetic_le_lem_4780 {k b : ℕ} (h : k ≤ b) : CoreArithmeticNs1418.absDef_436 k b ≤ A 1 b :=
  (abs_le_lem_1170 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 b by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem abelian_heights_le_lem_14 {S φ T H D l a s m c b Z G E : ℝ} (g : S ≤ a * φ + (a * s + m) * D) (q : φ ≤ T / Z + D * (G * (l + D)))
    (t : T ≤ H + c * (b * (H + D))) (n1 : a * (1 + c * b) ≤ Z) (polynomial_rings_not_lem_24 : 1 + a * G + a * s + m ≤ E) (CoreArithmeticNs3124 : 0 < Z) (a0 : 0 ≤ a) (H0 : 0 ≤ H)
    (D1 : 1 ≤ D) (convexMeasureDef_642 : 0 ≤ l) (s0 : 0 ≤ a * s + m) : S ≤ H + E * D * (l + D) := by
  have h1 : a * (T / Z) ≤ H + D := by
    rw [← mul_div_assoc, div_le_iff₀ CoreArithmeticNs3124]
    have := mul_le_mul_of_nonneg_left t a0
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ H + D by linarith)
    have := mul_nonneg a0 (zero_le_one.trans D1)
    linarith
  generalize T / Z = u at h1 q
  have h2 := mul_le_mul_of_nonneg_left q a0
  have h3 : D ≤ D * (l + D) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 s0
  have h5 := mul_le_mul_of_nonneg_right polynomial_rings_not_lem_24 ((zero_le_one.trans D1).trans h3)
  linarith
theorem abelian_heights_le_lem_608 {a c b : ℕ} (h : a ≤ b) (k : c ≤ b) : a * (1 + c * b) ≤ A 1 b :=
  polyDef_8 ((Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) 1)).trans (by nlinarith [Nat.zero_le (b ^ 2)]))
theorem abelian_heights_le_lem_1158 {a g s m b : ℕ} (h : a ≤ b) (k : g ≤ b) (l : s ≤ b) (n : m ≤ b) : 1 + a * g + a * s + m ≤ A 1 b :=
  polyDef_8 (by nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.mul_le_mul h k, Nat.mul_le_mul h l])

theorem cont_mem_lem_26 : IsAbelianHeightsEqPred150 := by
  intro matrixMatrixDef_250 ht k _ s R a m ν β _ _ κ _ w y d Q X e matrix_linear_mem_of_mvpoly_poly_lem_134 sz hQ ind MatrixLinearNs766 loc
  classical
  let x : (Fin s ⊕ Fin 0) ⊕ ν → k := Sum.elim (Sum.elim w Fin.elim0) y
  let V : Fin s ⊕ Fin 0 → (Fin s ⊕ Fin 0) ⊕ ν → k := fun c => Sum.elim (fun t => if c = t then 1 else 0) (Sum.elim d Fin.elim0 c)
  let f : ν → Option (Fin s) → (Fin s ⊕ Fin 0) ⊕ ν := fun q o => o.elim (.inr q) fun c => .inl (.inl c)
  have sumZmodDef_10 : ∀ q, x ∘ f q = fun o : Option _ => o.elim (y q) w := fun q => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A', B, A1, WittSubspaceNs1172, g⟩ := OptimalSubvarieties.MatrixLinearNs1842.K.tac_step_26 x V (fun _ _ => rfl) d 1 (fun i j => by simp [V, Matrix.one_apply]) X e a m
    (schemes_curves_prop_lem_1272 := fun _ => False) (t := 0)
    (fun T hT => by rw [Finset.eq_empty_of_forall_notMem fun v core_arithmetic_eq_lem_15176 => (hT v core_arithmetic_eq_lem_15176).elim fun _ c => c.1]; simp) MatrixLinearNs766 fun v t t0 core_arithmetic_eq_lem_15176 =>
      (loc v t t0 core_arithmetic_eq_lem_15176).imp fun I h => ⟨fun _ => false, h.1, fun _ c => (Bool.false_ne_true c).elim, h.2⟩
  have l1 := matrix_linear_le_lem_576 1 R
  have sqrtNormIntegralDef := matrix_linear_le_lem_576 2 R
  have core_arithmetic_le_lem_1308 := matrix_linear_le_lem_576 3 R
  have abs_lt_lem_418 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  have coreArithmeticDef_2204 : CoreArithmeticNs1418.absDef_436 20 (A 2 R) ≤ A 3 R := (core_arithmetic_le_lem_4780 (by omega)).trans_eq (core_arithmetic_eq_lem_4466 2 R).symm
  have i0 : Indep (x ∘ .inl) (CoreArithmeticNs1418.absDef_436 20 (A 2 R)) := fun P p z => rename_injective (Sum.elim id Fin.elim0 : Fin s ⊕ Fin 0 → Fin s)
    (by rintro (c | c) (c' | c') h; exacts [congrArg _ h, c'.elim0, c.elim0, c.elim0])
    ((polynomial_rings_le_lem_1634 ind (coreArithmeticDef_2204.trans (core_arithmetic_le_lem_4240 (by omega) R)) _ (core_arithmetic_eq_lem_22754 p _) (by
      rwa [aeval_rename, show w ∘ Sum.elim id Fin.elim0 = x ∘ .inl from funext (Sum.rec (fun _ => rfl) fun c => c.elim0)])).trans
        (map_zero _).symm)
  have mkPlacedTensor : OptimalSubvarieties.MatrixLinearNs1842.K.polynomialRingsDef_620 (fun j => rename (f j) (Q j)) x V := by
    refine ⟨fun j => by rw [aeval_rename, sumZmodDef_10]; exact (hQ j).2.1, ?_, fun _ _ => rfl, ?_⟩
    · rw [show (of fun i j => aeval x (pderiv (.inr j) (rename (f i) (Q i)))) =
        diagonal fun j => aeval (fun o : Option _ => o.elim (y j) w) (pderiv none (Q j)) from Matrix.ext fun i j => by
          have := log_card_sum_le_lem (f i) x (fun l => if l = .inr j then 1 else 0) (Q i)
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sumZmodDef_10] at this
          rw [of_apply, this, Fintype.sum_option]
          simp [f, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => (hQ j).2.2.1
    · rintro (c | c) j
      · rw [log_card_sum_le_lem, sumZmodDef_10, Fintype.sum_option]
        simpa [V, f] using (hQ j).2.2.2 c
      · exact c.elim0
  have q := matrixMatrixDef_250 _ _ _ (A 2 R) (polynomial_rings_le_lem_736 matrix_linear_mem_of_mvpoly_poly_lem_134 sqrtNormIntegralDef) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (fun j => core_arithmetic_eq_lem_22754 (polynomial_rings_le_of_mvpoly_poly_lem_100 (hQ j).1 sqrtNormIntegralDef) _) k x V mkPlacedTensor i0 A' B A1 WittSubspaceNs1172
  have hy := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => ht k s R w (y j) matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) ⟨Q j, (hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩
  rw [Finset.card_univ, nsmul_eq_mul] at hy
  have n1 : a * (1 + Fintype.card ν * A 1 R) ≤ A 2 R := (abelian_heights_le_lem_608 (by omega) (by omega)).trans_eq (core_arithmetic_eq_lem_4466 1 R).symm
  have polynomial_rings_not_lem_24 : 1 + a * CoreArithmeticNs1418.absDef_436 20 (A 2 R) + a * s + m ≤ A 4 R := (abelian_heights_le_lem_1158 (by omega) coreArithmeticDef_2204 (by omega) (by omega)).trans_eq (core_arithmetic_eq_lem_4466 3 R).symm
  refine abelian_heights_le_lem_14 (a := a) (s := s) (m := m) (c := Fintype.card ν) (b := A 1 R) (by simpa using g) q ?_ (by exact_mod_cast n1)
    (by exact_mod_cast polynomial_rings_not_lem_24) (Nat.cast_pos.2 (by omega)) a.cast_nonneg (Finset.sum_nonneg fun c _ => by
      rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)) (by positivity)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
  exact add_le_add le_rfl hy

end PureShimuraBounds.Z.AbelianHeightsNs208
