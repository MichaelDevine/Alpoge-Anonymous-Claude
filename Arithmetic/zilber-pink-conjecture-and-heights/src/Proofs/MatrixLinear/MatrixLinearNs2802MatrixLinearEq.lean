import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.LinearRecurrence.LinearRecurrenceNs146ComplexAnalyticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2802
open PureShimura Matrix PureShimura.LT PureShimura.LT.A PureShimura.L Complex Submodule PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 PureShimura.MatrixLinearNs832.LinearRecurrenceNs146
variable {F G : Sc} {R : ℕ} {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 U : MatrixLinearNs1520 D.n}
open MvPolynomial (C X eval eval_X eval_C)

theorem matrix_linear_eq_lem_7558 {n : ℕ} {ι : Type} (e : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 n ℂ)) {M N : CoreArithmeticNs1920 n ℂ} (h : ∀ i, M *ᵥ e i = N *ᵥ e i) : M = N :=
  toLin'.injective (e.ext fun i => by rw [toLin'_apply, toLin'_apply, h i])

def row {n : ℕ} (p : Fin n) (y : IsPolynomialRingsEqPred490 n ℂ) (w : Fin n × Fin n) : ℂ := if w.1 = p then y w.2 else 0
def matrixDef {n : ℕ} (x : Fin n × Fin n → ℂ) : CoreArithmeticNs1920 n ℂ := of fun u v => x (u, v)
theorem coeff_sum_eq_lem_40 {n : ℕ} (p : Fin n) (y : IsPolynomialRingsEqPred490 n ℂ) (x : Fin n × Fin n → ℂ) : row p y ⬝ᵥ x = (matrixDef x *ᵥ y) p := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p (fun u _ d => by simp [row, d]) (by simp)]
  simp [row, matrixDef, mulVec, dotProduct, mul_comm]

theorem artinGaloisDef_26 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (n : D.n ≤ R) (ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱) (s : ∀ i, LinearRecurrenceNs128 R (ρ.e i)) : ∃ (ω : CoreArithmeticNs1920 D.n ℤ) (a : Fin ρ.r → ℂ),
    CoreArithmeticNs3798 (F^[3] R) ω ∧ Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ ρ.e i = a i.1 • ρ.e i := by
  classical
  choose q hq using fun σ => Function.ne_iff.1 (ρ.e.ne_zero (σ, 1))
  replace hq : ∀ σ, ρ.e (σ, 1) (q σ) ≠ 0 := hq
  have combinatoricsGraphDef_88 : ρ.r ≤ R := by
    have := Module.finrank_eq_card_basis ρ.e
    rw [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    omega
  have sq : ∀ {m}, m ≤ R → m * m ≤ F (F R) := fun h => (sq _).symm.trans_le
    ((PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (h.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)).trans ((artin_galois_le_lem_2222 (k := 1) g b).trans (witt_subspace_le_of_fin_place_ideal_lem_2 g _)))
  let l : (Fin ρ.r × Fin 3) × Fin D.n → Fin D.n × Fin D.n → ℂ := fun i =>
    row i.2 (ρ.e (i.1.1, 1) (q i.1.1) • ρ.e i.1) - row (q i.1.1) (ρ.e i.1 i.2 • ρ.e (i.1.1, 1))
  let a : (Fin D.n × Fin D.n → ℂ) → Fin ρ.r → ℂ := fun x σ => (matrixDef x *ᵥ ρ.e (σ, 1)) (q σ) / ρ.e (σ, 1) (q σ)
  have hl : ∀ x, (∀ k ∈ Set.range l, k ⬝ᵥ x = 0) ↔ ∀ i, matrixDef x *ᵥ ρ.e i = a x i.1 • ρ.e i := fun x => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun i => Iff.trans (forall_congr' fun p => ?_) funext_iff.symm
    simp only [l, a, sub_dotProduct, coeff_sum_eq_lem_40, mulVec_smul, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    rw [div_mul_eq_mul_div, eq_div_iff (hq _), mul_comm, mul_comm (ρ.e i p)]
  let P : Fin ρ.r → MvPolynomial (Fin D.n × Fin D.n) ℂ := fun σ => ∑ v, C (ρ.e (σ, 1) v / ρ.e (σ, 1) (q σ)) * X (q σ, v)
  have p1 : ∀ σ, (P σ).totalDegree ≤ 1 := fun σ => (MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ =>
    (MvPolynomial.isHomogeneous_X _ _).C_mul _).totalDegree_le
  have p2 : ∀ x, eval x (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ≠ 0 ↔ Function.Injective (a x) := fun x => by
    have : ∀ σ, eval x (P σ) = a x σ := fun σ => by
      simp only [P, a, map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct, Finset.sum_div, matrixDef, of_apply]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [map_prod, map_sub, this, Finset.prod_ne_zero_iff, Finset.mem_offDiag, Finset.mem_univ, true_and, sub_ne_zero]
    exact ⟨fun h σ τ e => of_not_not fun d => h (σ, τ) d e, fun h t d e => d (h e)⟩
  have core_arithmetic_iff_lem_702 : ∀ (p : Fin D.n) (t : ℂ) (y : IsPolynomialRingsEqPred490 D.n ℂ), PolynomialRingsNs410 R t → LinearRecurrenceNs128 R y → LinearRecurrenceNs128 (F R) (row p (t • y)) := fun p t y u v w => by
    unfold row
    split_ifs
    exacts [artin_galois_eq_lem_796 g b u (v _), PolynomialRingsNs274.polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (abs_lt_lem_418 g b))]
  have e0 : matrixDef (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.ω.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
  have a0 : a (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.a := funext fun σ => by
    simp only [a]
    rw [e0, ρ.cen.2.2, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hq σ)]
  obtain ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩ := (K.CoreArithmeticNs186.core_arithmetic_eq_lem_4304 (Fin D.n × Fin D.n) (F (F R)) (Set.range l) (artin_galois_le_lem_900 g b 2)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq n)
    (by rintro _ ⟨i, rfl⟩; exact matrix_linear_iff_lem_164.2 fun w => artin_galois_eq_lem_6822 g (abs_lt_lem_418 g b) (core_arithmetic_iff_lem_702 _ _ _ (s _ _) (s _) w) (core_arithmetic_iff_lem_702 _ _ _ (s _ _) (s _) w))).2
    (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ((MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun t _ => (MvPolynomial.totalDegree_sub _ _).trans (max_le (p1 _) (p1 _))).trans (by
        rw [smul_eq_mul, mul_one]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq combinatoricsGraphDef_88))))
    ⟨fun w => (ρ.ω w.1 w.2 : ℤ), (hl _).2 (by rw [e0, a0]; exact ρ.cen.2.2), (p2 _).2 (by rw [a0]; exact ρ.cen.1)⟩
  replace x1 := (hl _).1 x1
  have e1 : (of fun u v => (x (u, v)).num).map (Int.castRingHom ℂ) = matrixDef fun w => (x w : ℂ) := Matrix.ext fun u v =>
    (Rat.cast_intCast _).symm.trans (congrArg _ (Rat.coe_int_num_of_den_eq_one (core_arithmetic_le_lem_5742 _).1))
  refine ⟨of fun u v => (x (u, v)).num, _, fun u v => ?_, (p2 _).1 core_arithmetic_le_lem_5916, fun z => ?_, fun i => (congrArg (· *ᵥ _) e1).trans (x1 i)⟩
  · have := (core_arithmetic_le_lem_5742 (u, v)).2
    rw [← Rat.coe_int_num_of_den_eq_one (core_arithmetic_le_lem_5742 _).1] at this
    exact PolynomialRingsNs274.polynomial_rings_le_lem_1476 (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (K := ℤ) (by exact_mod_cast this) (polynomial_rings_eq_lem_4406 ((artin_galois_le_lem_900 g b 2).trans (K.P.matrix_linear_le_lem_576 1 _)))) (artin_galois_le_lem_1810 g _)
  · refine Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective ?_
    have t := congrArg (·.map (Int.castRingHom ℂ)) (ρ.cen.2.1 z)
    simp only [Matrix.map_mul] at t ⊢
    rw [e1]
    generalize (ad D.L ℤ z).map (Int.castRingHom ℂ) = T at t
    refine matrix_linear_eq_lem_7558 ρ.e fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, x1, mulVec_smul]
    refine Module.End.mem_eigenspace_iff.1 (coeff_mem_of_mvpoly_poly_lem ρ.e (W := Module.End.eigenspace (matrixDef fun w => (x w : ℂ)).mulVecLin _) fun j d =>
      Module.End.mem_eigenspace_iff.2 ?_)
    rw [← ρ.cen.1 (complex_analytic_eq_lem_226 ρ.e (f := (ρ.ω.map (Int.castRingHom ℂ)).mulVecLin) ρ.cen.2.2 (l := ρ.a i.1) (by
      rw [mulVecLin_apply, mulVec_mulVec, t, ← mulVec_mulVec, ← mulVec_smul]; exact congrArg _ (ρ.cen.2.2 i)) d)]
    exact x1 j
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2802
