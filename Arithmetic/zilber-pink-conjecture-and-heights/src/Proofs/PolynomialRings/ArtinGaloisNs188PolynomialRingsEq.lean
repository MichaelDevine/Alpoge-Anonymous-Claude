import Proofs.PolynomialRings.ArtinGaloisNs188PolynomialRingsEqPart3
import Proofs.MatrixLinear.ArtinGaloisNs188MvpolyPolyIdeal

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
open PureShimura PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 Matrix MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {κ κ' Y : Type} {a a' : κ → ℂ} {b b' c c' : κ' → ℂ} {R R' : ℕ}
theorem polynomial_rings_eq_lem_360 (h : PolynomialRingsNs402 R a) (l : R ≤ R') : PolynomialRingsNs402 R' a := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => polynomial_rings_le_lem_1476 (u.2 i) l⟩⟩
theorem polynomial_rings_eq_lem_6634 (h : PolynomialRingsNs402 R a) (p : ConvexMeasureNs1122 a a') : PolynomialRingsNs402 R a' := by
  obtain ⟨n, s, s0, h⟩ := h
  refine ⟨suppCoeffSumDef_2 p n, ?_⟩
  obtain ⟨t, t0, rfl⟩ := p
  exact ⟨s / t, div_ne_zero s0 t0, fun i => (congrArg _ (by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ s t0])).mpr (h i)⟩
theorem polynomial_rings_eq_lem_1606 (h : ConvexMeasureNs1122 a a') (k : ConvexMeasureNs1122 b b') (l : ConvexMeasureNs1122 c c') : ConvexMeasureNs1122 (sumDef_8 a b c) (sumDef_8 a' b' c') := by
  obtain ⟨⟨s, s0, rfl⟩, ⟨t, t0, rfl⟩, u, u0, rfl⟩ := And.intro h (And.intro k l)
  exact ⟨s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), funext fun i => by simp only [sumDef_8, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem polynomial_rings_eq_lem_2316 (g : ContainsSpecialLinear R) (n : sumDef_8 a b c ≠ 0) (h : PolynomialRingsNs402 R a) (k : PolynomialRingsNs402 R b) (l : PolynomialRingsNs402 R c) : PolynomialRingsNs402 (A 1 R) (sumDef_8 a b c) := by
  obtain ⟨⟨s, s0, h⟩, ⟨t, t0, k⟩, u, u0, l⟩ := And.intro h.2 (And.intro k.2 l.2)
  refine ⟨n, s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), fun i => ?_⟩
  have := prod_le_of_card_lem_2 (s := Finset.univ) (f := ![s * a i.1, t * b i.2.1, u * c i.2.2]) (le_trans (by simp) g) fun j _ => by
    fin_cases j; exacts [h _, k _, l _]
  refine polynomial_rings_le_lem_1476 ((congrArg _ ?_).mp this) (mvpoly_poly_le_lem_174 g)
  simp only [sumDef_8, Fin.prod_univ_three, Matrix.cons_val]; ring
theorem polynomial_rings_eq_lem_2314 {X : Set Y} {s : Y → κ → ℂ} {y : Y} (hy : y ∈ X) (p : ConvexMeasureNs1122 (s y) a) : CoreArithmeticNs1934 X s a := fun j P h v => by
  obtain ⟨t, -, rfl⟩ := p
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 h, v y hy, mul_zero]
theorem polynomial_rings_exists_lem_338 (n : a ≠ 0) : ∃ i p, ConvexMeasureNs1122 a p ∧ p i = 1 ∧ ∀ q, ConvexMeasureNs1122 a q → q i = 1 → q = p := by
  obtain ⟨i, h : a i ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨i, _, ⟨_, inv_ne_zero h, rfl⟩, inv_mul_cancel₀ h, ?_⟩
  rintro _ ⟨t, -, rfl⟩ e
  rw [eq_inv_of_mul_eq_one_left e]
variable [Fintype κ] [Fintype κ'] (g : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (n' : Fintype.card κ' ≤ R)
include g n n'
theorem polynomial_rings_prop_lem_1014 (iso : CardStruct2) {T : (κ × κ' × κ' → ℂ) → Prop} (d : IsArtinGaloisEqPred1512 R T) (a0 : a ≠ 0) (matrix_linear_eq_lem_4104 : b ≠ 0) (h : ∀ p₁ p, ConvexMeasureNs1122 a p₁ → ConvexMeasureNs1122 b p →
    T (sumDef_8 p₁ p p) ∧ ∀ᶠ q in 𝓝 (p₁, p), T (sumDef_8 q.1 q.2 q.2) → ConvexMeasureNs1122 a q.1 ∧ ConvexMeasureNs1122 b q.2) : PolynomialRingsNs402 (A 16 R) b := by
  obtain ⟨⟨i, p₁, witt_subspace_eq_lem_336, e1, u1⟩, j, p, q, e, u⟩ := And.intro (polynomial_rings_exists_lem_338 a0) (polynomial_rings_exists_lem_338 matrix_linear_eq_lem_4104)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 g) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 g) (Fintype.card κ') 0 := ⟨n'⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 g) d).comp
  have k : IsArtinGaloisEqPred1512 (A 1 R) fun x : κ ⊕ κ' → ℂ => x (.inl i) = 1 ∧ x (.inr j) = 1 ∧
      T fun o => x (.inl o.1) * (x (.inr o.2.1) * x (.inr o.2.2)) := polynomial_rings_prop_of_abs_lem_6 g
  have c : Continuous fun x : κ ⊕ κ' → ℂ => (x ∘ Sum.inl, x ∘ Sum.inr) := by fun_prop
  have := iso _ _ _ (Sum.elim p₁ p) (g.trans (P.matrix_linear_le_lem_576 1 R)) (polynomial_rings_le_of_abs_lem_2 g _) k ⟨e1, e, (h _ _ witt_subspace_eq_lem_336 q).1⟩ (eventually_nhdsWithin_iff.2
    (((c.tendsto (Sum.elim p₁ p)).eventually (h _ _ witt_subspace_eq_lem_336 q).2).mono fun x v m w => m (funext (Sum.rec
      (congrFun (u1 _ (v w.2.2).1 w.1)) (congrFun (u _ (v w.2.2).2 w.2.1))))))
  exact polynomial_rings_eq_lem_6634 ⟨suppCoeffSumDef_2 q matrix_linear_eq_lem_4104, 1, one_ne_zero, fun l => (one_mul (p l)).symm ▸ this (.inr l, ())⟩ (mvpolyPolyIdealDef_138 q)
theorem matrix_ne_zero_lem_58 {S : Set Y} {z : Y → κ → ℂ} {z' : Y → κ' → ℂ} (h : ∀ y ∈ S, PolynomialRingsNs402 R (z y) ∧ PolynomialRingsNs402 R (z' y)) {L : Matrix κ κ' ℂ} (h_eq_hyp_7516 : L ≠ 0)
    (e : ∀ y ∈ S, z y = L *ᵥ z' y) : ∃ L : Matrix κ κ' ℂ, L ≠ 0 ∧ IsArtinGaloisEqPred1018 ℂ (A 4 R) L ∧
      ∀ y ∈ S, ∀ i j, (L *ᵥ z' y) i * z y j = (L *ᵥ z' y) j * z y i := by
  choose s s0 polynomialRingsDef_692 using fun y : S => (h y y.2).1.2
  choose t t0 ta using fun y : S => (h y y.2).2.2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = s y • z y := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x : S → κ' → ℂ, ∀ y, x y = t y • z' y := ⟨_, fun _ => rfl⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 g) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 g) (x y) 0 := fun y => ⟨fun i => hx y ▸ polynomialRingsDef_692 y i.1⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 g) (x' y) 0 := fun y => ⟨fun i => hx' y ▸ ta y i.1⟩
  have k : IsArtinGaloisEqPred1512 (A 1 R) fun p : Unit × Matrix κ κ' ℂ => p.2 ≠ 0 ∧ ∀ y i j, (p.2 *ᵥ x' y) i * x y j = (p.2 *ᵥ x' y) j * x y i := polynomial_rings_prop_of_abs_lem_6 g
  have c1 : diff_deriv_eq_lem ℂ Unit ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 g _
  have c2 : diff_deriv_eq_lem ℂ (Matrix κ κ' ℂ) ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 g _
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (A 1 R) := g.trans (P.matrix_linear_le_lem_576 1 R)
  have l := P.matrix_linear_le_lem_576 2 (A 1 R)
  obtain ⟨L', ⟨l1, sqrtNormIntegralDef⟩, core_arithmetic_le_lem_1308⟩ := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ mvpoly_poly_eq_lem_1986 c1 c2 _ k () () L ⟨h_eq_hyp_7516, fun y i j => by
    simp only [hx, hx', mulVec_smul, ← e y y.2, Pi.smul_apply, smul_eq_mul]; ring⟩).1
  refine ⟨L', l1, CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 _ _ _ (mvpoly_poly_eq_lem_1986.trans l) (c1.trans l) (c2.trans l) () L' (·.elim) core_arithmetic_le_lem_1308, fun y hy i j => ?_⟩
  have := sqrtNormIntegralDef ⟨y, hy⟩ i j
  simp only [hx, hx', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero (s0 ⟨y, hy⟩) (t0 ⟨y, hy⟩)) (by linear_combination this)
omit n in
theorem polynomial_rings_eq_of_matrix_lem_14 {L : Matrix κ κ' ℂ} (l : IsArtinGaloisEqPred1018 ℂ R L) (h : PolynomialRingsNs402 R b) (z : L *ᵥ b ≠ 0) : PolynomialRingsNs402 (A 1 R) (L *ᵥ b) := by
  obtain ⟨-, s, s0, h⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = s • b := ⟨_, rfl⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 g) x 0 := ⟨fun i => hx ▸ h i.1⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 g) L 0 := ⟨l⟩
  have k : IsArtinGaloisEqPred1018 ℂ ((witt_subspace_le_lem_560 g).convex_measure_le_lem_54 9) (L *ᵥ x) := core_arithmetic_le_lem _ _
  rw [hx, mulVec_smul] at k
  exact ⟨z, s, s0, fun i => polynomial_rings_le_lem_1476 (k (i, ())) (polynomial_rings_le_lem_248 g 9)⟩

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
