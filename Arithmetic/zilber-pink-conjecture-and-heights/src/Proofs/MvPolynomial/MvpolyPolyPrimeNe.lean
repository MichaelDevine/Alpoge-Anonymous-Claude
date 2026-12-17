import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Valuation.ValuationMvpolyPoly16

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4118
open Polynomial aux_sym_4729.K
variable {V : ValuationSubring ℂ} {R p : ℕ} {z : ℂ}

theorem aux_lem_149 (hp : p.Prime) (l : V.valuation p < 1) : V ≠ ⊤ := by
  rintro rfl
  have := (ValuationSubring.valuation_le_one_iff ⊤ (p : ℂ)⁻¹).2 trivial
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)))] at this
  exact l.not_ge this
open Classical in
theorem eq_zero_of_prime_lem_11 (aux_sym_1298 : ringHomComplexNormDef) (hp : p.Prime) (b : R < p) (l : V.valuation p < 1) (h : aux_sym_1701 R z) : V.valuation z = if z = 0 then 0 else 1 := by
  split_ifs with e
  · simp [e]
  have := (V.valuation_le_one_iff _).2 ((aux_sym_1298 R _ (aux_sym_1298 R z h).2.2.1).2.2.2.2.2.1 p hp b V l)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 e))] at this
  exact le_antisymm ((V.valuation_le_one_iff _).2 ((aux_sym_1298 R z h).2.2.2.2.2.1 p hp b V l)) this
theorem aux_decl_395 (aux_sym_1298 : ringHomComplexNormDef) : aux_sym_9435 := by
  intro R S _ d h p hp b V l
  obtain ⟨q, hq, c, W, m, s⟩ := h R
  have k : ∀ P : MvPolynomial (AuxNs165.ι ℂ Unit) ℂ, AuxNs30 R P → aux_sym_1701 R (ev () P) := fun P h => by
    have : IsEmpty (AuxNs165.ι ℂ Unit) := inferInstanceAs (IsEmpty Empty)
    rw [ev, MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]; exact h.2 0
  refine d ⟨W, aux_lem_149 hq m⟩ () ⟨V, aux_lem_149 hp l⟩ () (fun P Q u v => ?_) s
  show W.valuation _ ≤ W.valuation _ ↔ V.valuation _ ≤ V.valuation _
  rw [eq_zero_of_prime_lem_11 aux_sym_1298 hq c m (k P u), eq_zero_of_prime_lem_11 aux_sym_1298 hq c m (k Q v), eq_zero_of_prime_lem_11 aux_sym_1298 hp b l (k P u), eq_zero_of_prime_lem_11 aux_sym_1298 hp b l (k Q v)]
  split_ifs <;> simp
theorem aux_lem_8175 (R : ℕ) : {z : ℂ | aux_sym_1701 R z}.Finite := by
  classical
  refine (bUnion_roots_finite (Int.castRingHom ℂ) R (Set.finite_Icc (-R : ℤ) R)).subset fun z ⟨P, a, b, c, d⟩ =>
    Set.mem_iUnion₂.2 ⟨P, ⟨b, fun i => abs_le.1 (c i)⟩, Multiset.mem_toFinset.2 ((mem_roots
      ((Polynomial.map_ne_zero_iff Int.cast_injective).2 a)).2 ((eval_map _ _).trans d))⟩
theorem aux_decl_397 (aux_sym_1298 : ringHomComplexNormDef) : aux_sym_5670 := by
  intro R S V c r d un h x xV y s
  by_contra n
  obtain ⟨x0, y2, aux_sym_2778⟩ := aux_sym_7269 (R := R) xV (le_trans (by norm_num) (show 65536 ≤ R from r)) (show R ≤ A 1 R from (lt_ack_right 6 R).le) n
  obtain ⟨u, u1, k⟩ := aux_sym_216 (aux_lem_8175 R) (fun z t => ⟨aux_lem_19358 (aux_sym_1298 R z t).2.2.2.2.1, aux_lem_19358 (aux_sym_1298 R _ (aux_sym_1298 R z t).2.2.1).2.2.2.2.1⟩) xV x0 y2.le aux_sym_2778
  have h_step_20920 : u * x ∈ V := mul_mem ((V.valuation_le_one_iff u).1 u1.le) xV
  have t0 : ((c.factorial : ℂ) * (u * x)) ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 c.factorial_ne_zero)
    (mul_ne_zero (by rintro rfl; simp at u1) x0))
  have aux_sym_1489 : V ≠ ⊤ := by rintro rfl; exact n trivial
  have s' : S V (u * x, y) := by simpa using un x y u 1 u1 (map_one _) s
  have := h _ h_step_20920 _ (d ⟨V, aux_sym_1489⟩ (u * x, y) ⟨V, aux_sym_1489⟩ (u * x, ((c.factorial * (u * x)) ^ c)⁻¹ * y)
    (k _ (aux_sym_3399 (pow_mem (mul_mem (natCast_mem V _) h_step_20920) c) t0)) s')
  rw [mul_inv_cancel_left₀ t0] at this
  exact y2.not_ge ((V.valuation_le_one_iff y).2 this)

end aux_sym_4729.AuxNs4118
