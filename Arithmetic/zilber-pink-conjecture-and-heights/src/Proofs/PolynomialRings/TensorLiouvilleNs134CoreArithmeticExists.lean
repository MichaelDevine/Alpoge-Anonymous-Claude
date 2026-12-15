import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.PolynomialRings.TensorLiouvilleNs134AbelianHeightsNs314

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs134
open Polynomial PureShimuraBounds.K
variable {V : ValuationSubring ℂ} {R p : ℕ} {z : ℂ}

theorem core_arithmetic_exists_lem_6 (hp : p.Prime) (l : V.valuation p < 1) : V ≠ ⊤ := by
  rintro rfl
  have := (ValuationSubring.valuation_le_one_iff ⊤ (p : ℂ)⁻¹).2 trivial
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)))] at this
  exact l.not_ge this
open Classical in
theorem val_eq_zero_of_prime_lem (norm_le_lem_130 : IsNormAbsNeZeroPred) (hp : p.Prime) (b : R < p) (l : V.valuation p < 1) (h : PolynomialRingsNs410 R z) : V.valuation z = if z = 0 then 0 else 1 := by
  split_ifs with e
  · simp [e]
  have := (V.valuation_le_one_iff _).2 ((norm_le_lem_130 R _ (norm_le_lem_130 R z h).2.2.1).2.2.2.2.2.1 p hp b V l)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 e))] at this
  exact le_antisymm ((V.valuation_le_one_iff _).2 ((norm_le_lem_130 R z h).2.2.2.2.2.1 p hp b V l)) this
theorem matrix_linear_ne_zero_lem_16 (norm_le_lem_130 : IsNormAbsNeZeroPred) : PolynomialRingsNs1990 := by
  intro R S _ d h p hp b V l
  obtain ⟨q, hq, c, W, m, s⟩ := h R
  have k : ∀ P : MvPolynomial (MatrixLinearNs44.ι ℂ Unit) ℂ, PolynomialRingsNs8 R P → PolynomialRingsNs410 R (ev () P) := fun P h => by
    have : IsEmpty (MatrixLinearNs44.ι ℂ Unit) := inferInstanceAs (IsEmpty Empty)
    rw [ev, MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]; exact h.2 0
  refine d ⟨W, core_arithmetic_exists_lem_6 hq m⟩ () ⟨V, core_arithmetic_exists_lem_6 hp l⟩ () (fun P Q u v => ?_) s
  show W.valuation _ ≤ W.valuation _ ↔ V.valuation _ ≤ V.valuation _
  rw [val_eq_zero_of_prime_lem norm_le_lem_130 hq c m (k P u), val_eq_zero_of_prime_lem norm_le_lem_130 hq c m (k Q v), val_eq_zero_of_prime_lem norm_le_lem_130 hp b l (k P u), val_eq_zero_of_prime_lem norm_le_lem_130 hp b l (k Q v)]
  split_ifs <;> simp
theorem poly_abs_le_lem_6 (R : ℕ) : {z : ℂ | PolynomialRingsNs410 R z}.Finite := by
  classical
  refine (bUnion_roots_finite (Int.castRingHom ℂ) R (Set.finite_Icc (-R : ℤ) R)).subset fun z ⟨P, a, b, c, d⟩ =>
    Set.mem_iUnion₂.2 ⟨P, ⟨b, fun i => abs_le.1 (c i)⟩, Multiset.mem_toFinset.2 ((mem_roots
      ((Polynomial.map_ne_zero_iff Int.cast_injective).2 a)).2 ((eval_map _ _).trans d))⟩
theorem matrix_linear_lt_lem_10 (norm_le_lem_130 : IsNormAbsNeZeroPred) : MatrixLinearNs1474 := by
  intro R S V c r d un h x xV y s
  by_contra n
  obtain ⟨x0, y2, core_arithmetic_le_lem_1694⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (R := R) xV (le_trans (by norm_num) (show 65536 ≤ R from r)) (show R ≤ A 1 R from (lt_ack_right 6 R).le) n
  obtain ⟨u, u1, k⟩ := matrix_linear_prop_of_matrix_lem (poly_abs_le_lem_6 R) (fun z t => ⟨artin_galois_mem_lem_808 (norm_le_lem_130 R z t).2.2.2.2.1, artin_galois_mem_lem_808 (norm_le_lem_130 R _ (norm_le_lem_130 R z t).2.2.1).2.2.2.2.1⟩) xV x0 y2.le core_arithmetic_le_lem_1694
  have h_step_hyp_23610 : u * x ∈ V := mul_mem ((V.valuation_le_one_iff u).1 u1.le) xV
  have t0 : ((c.factorial : ℂ) * (u * x)) ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 c.factorial_ne_zero)
    (mul_ne_zero (by rintro rfl; simp at u1) x0))
  have matrix_linear_eq_zero_lem_172 : V ≠ ⊤ := by rintro rfl; exact n trivial
  have s' : S V (u * x, y) := by simpa using un x y u 1 u1 (map_one _) s
  have := h _ h_step_hyp_23610 _ (d ⟨V, matrix_linear_eq_zero_lem_172⟩ (u * x, y) ⟨V, matrix_linear_eq_zero_lem_172⟩ (u * x, ((c.factorial * (u * x)) ^ c)⁻¹ * y)
    (k _ (log_eventually_lem_8 (pow_mem (mul_mem (natCast_mem V _) h_step_hyp_23610) c) t0)) s')
  rw [mul_inv_cancel_left₀ t0] at this
  exact y2.not_ge ((V.valuation_le_one_iff y).2 this)

end PureShimuraBounds.TensorLiouvilleNs134
