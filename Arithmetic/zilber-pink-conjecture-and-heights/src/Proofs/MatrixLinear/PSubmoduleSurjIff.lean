import Proofs.CoreArithmetic.PCoreArithmeticEqPart7

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open PureShimura.ArtinGaloisNs1350 Matrix Polynomial
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'}
theorem submodule_surj_iff_lem {χ : κ' →+* κ} : PolynomialRingsLemmasNs χ.fieldRange ⊤ 1 ↔ Function.Surjective χ := by
  refine ⟨fun ⟨_, b, h⟩ y => ?_, fun h => ⟨le_top, fun _ => 1, fun y _ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => ⟨y, h y⟩, (Fin.sum_univ_one _).trans (mul_one y)⟩⟩⟩
  have k : ∀ y, ∃ c, χ c * b 0 = y := fun y => ((Submodule.mem_span_range_iff_exists_fun _).1 (h y trivial)).elim fun c e =>
    (c 0).2.imp fun a q => by rw [q, ← e, Fin.sum_univ_one]; rfl
  obtain ⟨⟨c, e⟩, c', rfl⟩ := k 1, k y
  exact ⟨c' / c, by rw [map_div₀, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]⟩
theorem matrix_linear_prop_lem_304 {A : Type} [CommRing A] (r : A →+* κ) {b : κ} : r.IsIntegralElem b ↔ ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → b ∈ O :=
  let _ := r.toAlgebra
  ⟨fun h O => TensorLiouvilleNs16.T.core_arithmetic_mem_lem_168 h O, TensorLiouvilleNs16.T.polynomial_rings_prop_lem_1192⟩
theorem IsMatrixLinearLePred76 {ι : Type} [Fintype ι] (O : ValuationSubring κ) (u : ι → κ) (h : ∃ i, u i ≠ 0) {y : κ} (e : O.valuation y = 1) :
    ∃ l, u l ≠ 0 ∧ O.valuation (u l * (y / u l)) = 1 ∧ ∀ i, u i * (y / u l) ∈ O :=
  (tensorLiouvilleDef_6 O u h).imp fun l a => ⟨a.1, by rwa [mul_div_cancel₀ _ a.1], fun i => by
    rw [mul_div_left_comm]; exact mul_mem (mvpoly_poly_tot_deg_iff_lem_10.1 e).2.1 (a.2 i)⟩

theorem tac_step_26 (G : ArtinGaloisNs636 m V p) (R : ConvexMeasureNs1340 r) (cp : m.IsDiffMatrixExistsPred6 V) {j : ℕ} {b : κ} (d : idealDerivDef_2 r j b)
    (h : ∀ c ∈ m.χ, ∀ I, ∃ (N : ℕ) (a : m.A V ⊤), r ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ ^ N * b = r a) : r.IsIntegralElem b := (matrix_linear_prop_lem_304 r).2 fun O o => by
  obtain ⟨l, convexMeasureDef_642, l1, sqrtNormIntegralDef⟩ := IsMatrixLinearLePred76 O (fun i => r (zmodZmodDef_140 m V i)) (polynomial_rings_iff_lem_164 R G) (map_one _)
  obtain ⟨c, hc, I, k, -⟩ := val_exists_lem_60 G cp (.id κ) _ (fun a _ => o a) sqrtNormIntegralDef l l1
  obtain ⟨N, a, e⟩ := h c hc I
  have := submodule_eq_lem_242 (O := O.toSubring) (.id κ) _ (fun a _ => o a) sqrtNormIntegralDef a
  rw [(combinatorics_graph_iff_lem_396 R).1 d a (_ ^ N) (by rw [map_pow, mul_comm, e]), eval₂_mul, mul_comm, map_pow, eval₂_pow, eval₂_monomial] at this
  simpa [mul_assoc, convexMeasureDef_642] using mul_mem (polynomial_rings_eq_lem_18 (by rw [map_pow, k, one_pow]) this) (pow_mem (o (zmodZmodDef_140 m V l)) j)

theorem artin_galois_prop_of_mvpoly_poly_lem_186 (matrix_linear_exists_lem_470 : IsMatrixLinearExistsPred316) (norm_sum_eq_lem_28 : MatrixLinearNs2598) : IsPolynomialRingsNeZeroPred12 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp h_step_hyp_26930 χ g
  have IsPrimeCoprimeNormExistsPred := fun c hc I => matrix_linear_exists_lem_470 T m m V p κ κ r r G G R R can c hc I ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ rfl
  obtain ⟨c₀, hc₀, I₀, h₀⟩ := schemes_curves_eventually_of_mvpoly_poly_lem G R
  obtain ⟨c₁, hc₁, I₁, h₁⟩ := schemes_curves_eventually_of_mvpoly_poly_lem G' R'
  obtain ⟨D₀, d₀⟩ := IsPrimeCoprimeNormExistsPred c₀ hc₀ I₀ h₀
  obtain ⟨D₁, d₁⟩ := matrix_linear_exists_lem_470 T m' m' V p κ' κ' r' r' G' G' R' R' can c₁ hc₁ I₁ _ rfl h₁
  have j₀ := right_ne_zero_of_mul (right_ne_zero_of_mul (det_eq_lem_86 (r := r) G c₀ I₀ ▸ h₀))
  have j₁ := (_root_.map_ne_zero χ).2 (right_ne_zero_of_mul (right_ne_zero_of_mul (det_eq_lem_86 (r := r') G' c₁ I₁ ▸ h₁)))
  obtain ⟨θ, e₀⟩ : ∃ θ, θ = r ⟨_, schemes_curves_mem_lem_16 G I₀⟩ * (of fun i b => D₀ i (χ (r' (zmodZmodDef_140 m' V (I₁ b))))).det ^ T.k / χ (r' ⟨_, schemes_curves_mem_lem_16 G' I₁⟩) :=
    ⟨_, rfl⟩
  have key : ∀ {c I D}, MatrixLinearRingNs4 p r c I D → ∀ I', θ * χ (r' ⟨_, schemes_curves_mem_lem_16 G' I'⟩) =
      r ⟨_, schemes_curves_mem_lem_16 G I⟩ * (of fun i b => D i (χ (r' (zmodZmodDef_140 m' V (I' b))))).det ^ T.k := fun {c I D} d I' => by
    have a := mvpoly_poly_deriv_eq_lem_24 d (.id κ) D₀ fun b => χ (r' (zmodZmodDef_140 m' V (I' b)))
    simp only [RingHom.id_apply] at a
    rw [d₁.jac I' ⟨_, schemes_curves_mem_lem_16 G' I₁⟩ _ rfl rfl, d₀.jac I ⟨_, schemes_curves_mem_lem_16 G I₀⟩ _ rfl rfl, mul_assoc, ← mul_pow, ← a, mvpoly_poly_deriv_eq_lem_24 d₁ χ D₀, map_mul,
      ← mul_assoc, e₀, div_mul_cancel₀ _ j₁, map_pow, mul_pow, mul_assoc]
  have prop_fld_2294 : idealDerivDef_2 r 0 θ := e₀ ▸ abs_eq_lem_1480 (core_arithmetic_eq_lem_22508 (core_arithmetic_eq_lem_11858 (core_arithmetic_eq_lem_18068 I₀)) (zero_mul T.k ▸ matrix_det_eq_lem_50 (det_ne_zero_of_matrix_lem_56 fun i b =>
    core_arithmetic_prop_lem_202 d₀ G R hc₀ h₀ (g.1 _) i) T.k)) (core_arithmetic_eq_lem_13248 R g (core_arithmetic_eq_lem_11858 (core_arithmetic_eq_lem_18068 I₁)))
  refine ⟨θ, ?_, prop_fld_2294, fun j => tac_step_26 G R cp (core_arithmetic_eq_lem_22508 prop_fld_2294 (g.1 j)) fun c hc I => (norm_sum_eq_lem_28 T m m V p κ κ r r G G R R c hc I _ rfl _
    fun O o u f => ?_).elim fun N a => ⟨_, a⟩⟩
  · choose u hu using fun b => submodule_surj_iff_lem.1 g.2.1 (r (zmodZmodDef_140 m V (I₀ b)))
    have := mvpoly_poly_deriv_eq_lem_24 d₁ χ D₀ u
    simp only [hu, d₀.dual, det_one] at this
    exact e₀ ▸ div_ne_zero (mul_ne_zero j₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one this.symm))) j₁
  obtain ⟨D, d⟩ := IsPrimeCoprimeNormExistsPred c hc I (mvpoly_poly_tot_deg_iff_lem_10.1 u).1
  have artin_galois_eq_lem_276 : ∀ i a, D i (r a) ∈ O := fun i a => (d.reg i a ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ rfl).elim fun N ⟨b, e, _⟩ =>
    polynomial_rings_eq_lem_18 (by rw [map_pow, u, one_pow]) (e ▸ o b)
  have h_step_hyp_47284 : ∀ i, ∀ y ∈ O, D i y ∈ O := fun i y a => by
    obtain ⟨b, b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := f y a
    have := artin_galois_eq_lem_276 i b
    rw [← polynomial_rings_eq_lem_4406, Derivation.leibniz] at this
    exact polynomial_rings_eq_lem_18 mvpoly_poly_eq_lem_1986 (by simpa using sub_mem this (mul_mem a (artin_galois_eq_lem_276 i b')))
  rw [det_eq_lem_86 G] at u
  obtain ⟨l, convexMeasureDef_642, l1, sqrtNormIntegralDef⟩ := IsMatrixLinearLePred76 O (fun i => χ (r' (zmodZmodDef_140 m' V i))) ((polynomial_rings_iff_lem_164 R' G').imp fun _ => (_root_.map_ne_zero χ).2)
    (polynomial_rings_eq_of_matrix_lem_20 (o _) (o _) (polynomial_rings_eq_of_matrix_lem_20 (o _) (mul_mem (o _) (o _)) u).2).1
  have t0 : idealDerivDef_2 r 0 _ := abs_eq_lem_1480 (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m V (I 0)) (m.matrix_linear_mem_lem_1776 _)) (g.1 l)
  generalize r (zmodZmodDef_140 m V (I 0)) / χ (r' (zmodZmodDef_140 m' V l)) = t at l1 sqrtNormIntegralDef t0
  obtain ⟨-, -, I', -, k⟩ := val_exists_lem_60 G' h_step_hyp_26930 χ t (fun a c => (g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim fun b e => e.2 ▸ o b) sqrtNormIntegralDef l l1
  refine polynomial_rings_eq_lem_18 k ?_
  convert mul_mem (mul_mem (sqrtNormIntegralDef j) (o ⟨_, schemes_curves_mem_lem_16 G I⟩)) (pow_mem (det_card_mem_of_submodule_matrix_lem (A := of fun i b => D i (χ (r' (zmodZmodDef_140 m' V (I' b))) * t))
    fun i b => h_step_hyp_47284 i _ (sqrtNormIntegralDef _)) T.k) using 1
  rw [det_eq_lem_282 d t0 fun b => g.1 _]
  linear_combination t ^ (T.k * (T.n + 1) + 1) * χ (r' (zmodZmodDef_140 m' V j)) * key d I'

end PureShimura.SchemesCurvesNs.P
