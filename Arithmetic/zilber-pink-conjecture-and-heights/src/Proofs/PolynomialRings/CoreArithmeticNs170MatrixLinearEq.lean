import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open Matrix Module MvPolynomial PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsAbsExistsPred156)
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x y : IsPolynomialRingsEqPred490 D.n α} {x' y' : IsPolynomialRingsEqPred490 D'.n α}
theorem matrix_linear_eq_lem_11444 (a) : card_abs_prod_le_lem e x x' (e a) = Sum.elim x x' a := by simp only [card_abs_prod_le_lem, Function.comp_apply, Equiv.symm_apply_apply]
theorem matrix_linear_eq_lem_8066 (a) : card_abs_prod_le_lem e x x' (e (.inl a)) = x a := matrix_linear_eq_lem_11444 _
theorem matrix_linear_exists_lem_1056 (a) : card_abs_prod_le_lem e x x' (e (.inr a)) = x' a := matrix_linear_eq_lem_11444 _
variable (e) in
theorem abs_exists_lem_418 (u : IsPolynomialRingsEqPred490 E.n α) : ∃ x x', u = card_abs_prod_le_lem e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]⟩
theorem schemes_curves_eq_of_inj_lem_14 : card_abs_prod_le_lem e x x' = card_abs_prod_le_lem e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [matrix_linear_eq_lem_8066] using congrFun h (e (.inl a)),
    funext fun a => by simpa only [matrix_linear_exists_lem_1056] using congrFun h (e (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem matrix_linear_eq_lem_12088 (f : α → β) : f ∘ card_abs_prod_le_lem e x x' = card_abs_prod_le_lem e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]
theorem core_arithmetic_eq_lem_3704 (P : α → Prop) : (∀ i, P (card_abs_prod_le_lem e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056])
end
section
variable {R : Type} [CommRing R] {x y : IsPolynomialRingsEqPred490 D.n R} {x' y' : IsPolynomialRingsEqPred490 D'.n R} {A A' : CoreArithmeticNs1920 D.n R} {B B' : CoreArithmeticNs1920 D'.n R}
theorem convex_measure_ne_of_zmod_lem_2 : card_abs_prod_le_lem e x x' - card_abs_prod_le_lem e y y' = card_abs_prod_le_lem e (x - y) (x' - y') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Pi.sub_apply, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]
theorem matrix_linear_iff_lem_894 : card_abs_prod_le_lem e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((core_arithmetic_eq_lem_3704 (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem matrix_linear_eq_lem_4802 (a b) : matrixLinearDef_486 e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [matrixLinearDef_486, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem abs_eq_lem_874 : matrixLinearDef_486 e A B *ᵥ card_abs_prod_le_lem e x x' = card_abs_prod_le_lem e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056, matrix_linear_eq_lem_4802, Fintype.sum_sum_type] <;> simp
theorem core_arithmetic_eq_of_matrix_lem_746 : matrixLinearDef_486 e A B * matrixLinearDef_486 e A' B' = matrixLinearDef_486 e (A * A') (B * B') := by
  simp only [matrixLinearDef_486, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem matrix_eq_lem_1240 : matrixLinearDef_486 e (1 : CoreArithmeticNs1920 D.n R) 1 = 1 := by rw [matrixLinearDef_486, fromBlocks_one, reindex_apply, submatrix_one_equiv]
theorem inj_abs_eq_lem : matrixLinearDef_486 e A B = matrixLinearDef_486 e A' B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => let k := fromBlocks_inj.1 ((reindex e e).injective h); ⟨k.1, k.2.2.2⟩, fun h => by rw [h.1, h.2]⟩
theorem matrix_eq_lem_2328 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (matrixLinearDef_486 e A B).map f = matrixLinearDef_486 e (A.map f) (B.map f) := by
  rw [matrixLinearDef_486, matrixLinearDef_486, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
end
theorem polynomial_rings_iff_lem_108 {N : ℕ} {A A' : CoreArithmeticNs1920 D.n ℤ} {B B' : CoreArithmeticNs1920 D'.n ℤ} : MatrixLinearNs774 N (matrixLinearDef_486 e A B) (matrixLinearDef_486 e A' B') ↔ MatrixLinearNs774 N A A' ∧ MatrixLinearNs774 N B B' := by
  rw [matrix_norm_iff_of_prime_lem, matrix_norm_iff_of_prime_lem, matrix_norm_iff_of_prime_lem, matrix_eq_lem_2328 _ (map_zero _), matrix_eq_lem_2328 _ (map_zero _), inj_abs_eq_lem]
theorem polynomial_rings_eq_lem_2014 {N : ℕ} {A : CoreArithmeticNs1920 D.n ℤ} {B : CoreArithmeticNs1920 D'.n ℤ} (a : MatrixLinearNs774 N A 1) (b : MatrixLinearNs774 N B 1) : MatrixLinearNs774 N (matrixLinearDef_486 e A B) 1 := by
  rw [← matrix_eq_lem_1240 (e := e)]; exact polynomial_rings_iff_lem_108.2 ⟨a, b⟩
theorem polynomial_rings_eq_lem_6360 {N : ℕ} {A B : CoreArithmeticNs1920 D.n ℤ} (h : MatrixLinearNs774 N A B) (a : IsPolynomialRingsEqPred490 D.n ℤ) : MatrixLinearNs774 N (ad D.L ℤ (A *ᵥ a)) (ad D.L ℤ (B *ᵥ a)) :=
  matrix_norm_iff_of_prime_lem.2 (by
    rw [matrix_eq_lem_2750, matrix_eq_lem_2750]
    exact congrArg _ (funext fun i => ((RingHom.map_mulVec _ A a i).trans (by rw [matrix_norm_iff_of_prime_lem.1 h])).trans
      (RingHom.map_mulVec _ B a i).symm))
theorem polynomial_rings_eq_lem_3518 (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (v : ℕ → CoreArithmeticNs1920 D'.n ℤ) : artinGaloisDef_8 (fun N => matrixLinearDef_486 e (u N) (v N)) = matrixLinearDef_486 e (artinGaloisDef_8 u) (artinGaloisDef_8 v) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [matrix_linear_eq_lem_4802]
  refine (congrArg hat (funext fun N => matrix_linear_eq_lem_4802 (e := e) (A := u N) (B := v N) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, map_zero hat, map_zero hat, rfl]

variable {x y : IsPolynomialRingsEqPred490 D.n ℝ} {x' y' : IsPolynomialRingsEqPred490 D'.n ℝ}
theorem polynomial_rings_eq_lem_1488 {γ : matrixLinearDef_768 E.n} {a : matrixLinearDef_768 D.n} {b : matrixLinearDef_768 D'.n} (h : γ.1 = matrixLinearDef_486 e a.1 b.1) :
    arithmeticAction γ (card_abs_prod_le_lem e x x') = card_abs_prod_le_lem e (arithmeticAction a x) (arithmeticAction b x') := by rw [arithmeticAction, h, matrix_eq_lem_2328 _ Int.cast_zero, abs_eq_lem_874]; rfl
theorem polynomial_rings_iff_lem_450 (h : MatrixLinearStruct24 e) {a : IsPolynomialRingsEqPred490 D.n ℚ} {a' : IsPolynomialRingsEqPred490 D'.n ℚ} : CoreArithmeticNs3214 E (card_abs_prod_le_lem e x x') (card_abs_prod_le_lem e a a') ↔ CoreArithmeticNs3214 D x a ∧ CoreArithmeticNs3214 D' x' a' := by
  rw [CoreArithmeticNs3214, show matrix_linear_prop_of_prime_lem_26 (card_abs_prod_le_lem e a a') = card_abs_prod_le_lem e (matrix_linear_prop_of_prime_lem_26 a) (matrix_linear_prop_of_prime_lem_26 a') from matrix_linear_eq_lem_12088 Rat.cast, h.1, abs_eq_lem_874, matrix_linear_iff_lem_894]; rfl
theorem polynomial_rings_eq_lem_6248 {κ κ' : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ) :
    artin_galois_exists_lem_240 e θ θ' (card_abs_prod_le_lem e x x') = fun p => θ x p.1 * θ' x' p.2 := funext fun p => by simp only [artin_galois_exists_lem_240, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]

theorem pm (lp : IsMatrixLinearIffPred88) : PolynomialRingsRingNs := fun D D' E e h T T' => by
  obtain ⟨l1, sqrtNormIntegralDef, -⟩ := lp D D' E e h
  refine ⟨⟨fun σ z z' w => ∃ x y u x' y' u', T.SchemesCurvesNs244 σ x y u ∧ T'.SchemesCurvesNs244 σ x' y' u' ∧ z = card_abs_prod_le_lem e x x' ∧ z' = card_abs_prod_le_lem e y y' ∧
    ∀ N, 0 < N → MatrixLinearNs774 N (w N) (matrixLinearDef_486 e (u N) (u' N)), ?_, fun z hz z' w => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := T.wf _ _ _ _ m
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := T'.wf _ _ _ _ m'
    refine ⟨(h.2.1 _ _).2 ⟨a1, mvpoly_poly_eq_lem_1986⟩, (h.2.1 _ _).2 ⟨a2, polynomial_rings_eq_lem_4406⟩, core_arithmetic_dvd_lem_168 (c 3 three_pos) (polynomial_rings_eq_lem_2014 a3 polynomial_rings_eq_lem_3516), fun N N' p d =>
      core_arithmetic_dvd_lem_168 (c N (Nat.pos_of_dvd_of_pos d p)) (core_arithmetic_dvd_lem_168 (polynomial_rings_iff_lem_108.2 ⟨polynomial_rings_le_lem_1128 N N' p d, polynomial_rings_exists_lem_690 N N' p d⟩) (matrix_eq_lem_450 (core_arithmetic_eq_lem_21510 d (c N' p)))),
      fun N p a => ?_⟩
    obtain ⟨a, a', rfl⟩ := abs_exists_lem_418 e a
    refine ⟨core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (c N p) artin_galois_eq_lem_6518) (core_arithmetic_dvd_lem_168 ?_ (matrix_eq_lem_450 (matrix_dvd_lem_12 (polynomial_rings_eq_lem_6360 (c N p) _) (c N p)))), fun k i => ?_⟩
    · rw [abs_eq_lem_874, h.1, h.1, core_arithmetic_eq_of_matrix_lem_746, core_arithmetic_eq_of_matrix_lem_746]; exact polynomial_rings_iff_lem_108.2 ⟨(polynomial_rings_le_lem_1056 N p a).1, (core_arithmetic_le_lem_4402 N p a').1⟩
    · rw [show submoduleDef_248 (card_abs_prod_le_lem e a a') = card_abs_prod_le_lem e (submoduleDef_248 a) (submoduleDef_248 a') from matrix_linear_eq_lem_12088 Int.cast] at k
      have k' := fun z s z' s' => (polynomial_rings_iff_lem_450 h).1 (k (card_abs_prod_le_lem e z z') ((h.2.1 _ _).2 ⟨s, s'⟩))
      have : ∀ i, (N : ℤ) ∣ (matrixLinearDef_486 e (u N) (u' N) *ᵥ card_abs_prod_le_lem e a a' - card_abs_prod_le_lem e a a') i := by
        rw [abs_eq_lem_874, convex_measure_ne_of_zmod_lem_2]
        exact (core_arithmetic_eq_lem_3704 _).2 ⟨(polynomial_rings_le_lem_1056 N p a).2 fun z s => (k' z s x' mvpoly_poly_eq_lem_1986).1, (core_arithmetic_le_lem_4402 N p a').2 fun z s => (k' x a1 z s).2⟩
      have := dvd_add (core_arithmetic_dvd_lem_190 (c N p) (card_abs_prod_le_lem e a a') i) (this i)
      rwa [← Pi.add_apply, sub_add_sub_cancel] at this
  · obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 e z
    obtain ⟨s, s'⟩ := (h.2.1 _ _).1 hz
    constructor
    · rintro ⟨_, y, u, _, y', u', m, m', q, rfl, c⟩
      obtain ⟨rfl, rfl⟩ := schemes_curves_eq_of_inj_lem_14.1 q
      obtain ⟨a, a1, rfl, a2⟩ := (T.one _ s _ _).1 m
      obtain ⟨b, mvpoly_poly_eq_lem_1986, rfl, polynomial_rings_eq_lem_4406⟩ := (T'.one _ s' _ _).1 m'
      obtain ⟨γ, g⟩ := sqrtNormIntegralDef a b
      exact ⟨γ, (l1 3 γ dvd_rfl).2 ⟨a, a1, b, mvpoly_poly_eq_lem_1986, g⟩, (polynomial_rings_eq_lem_1488 g).symm, fun N p =>
        core_arithmetic_dvd_lem_168 (c N p) (by rw [g]; exact polynomial_rings_iff_lem_108.2 ⟨a2 N p, polynomial_rings_eq_lem_4406 N p⟩)⟩
    · rintro ⟨γ, g, rfl, c⟩
      obtain ⟨a, a1, b, mvpoly_poly_eq_lem_1986, g⟩ := (l1 3 γ dvd_rfl).1 g
      rw [g] at c
      exact ⟨x, _, fun _ => a.1, x', _, fun _ => b.1, (T.one _ s _ _).2 ⟨a, a1, rfl, fun _ _ => artin_galois_eq_lem_6518⟩,
        (T'.one _ s' _ _).2 ⟨b, mvpoly_poly_eq_lem_1986, rfl, fun _ _ => artin_galois_eq_lem_6518⟩, rfl, polynomial_rings_eq_lem_1488 g, c⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨v, a, a'⟩ := T.inv _ _ _ _ m
    obtain ⟨v', b, b'⟩ := T'.inv _ _ _ _ m'
    exact ⟨fun N => matrixLinearDef_486 e (v N) (v' N), ⟨y, x, v, y', x', v', a, b, rfl, rfl, fun _ _ => artin_galois_eq_lem_6518⟩, fun N p =>
      core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 artin_galois_eq_lem_6518 (c N p)) (by rw [core_arithmetic_eq_of_matrix_lem_746]; exact polynomial_rings_eq_lem_2014 (a' N p) (b' N p))⟩
  · rintro σ σ' _ _ _ w w' ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ ⟨_, z, v, _, z', v', k, k', q, rfl, c'⟩
    obtain ⟨rfl, rfl⟩ := schemes_curves_eq_of_inj_lem_14.1 q
    exact ⟨x, z, _, x', z', _, T.mul _ _ _ _ _ _ _ m k, T'.mul _ _ _ _ _ _ _ m' k', rfl, rfl, fun N p => by
      rw [← core_arithmetic_eq_of_matrix_lem_746]; exact matrix_dvd_lem_12 (c' N p) (c N p)⟩
  · rintro M σ _ _ w p d ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ z hz
    obtain ⟨z, z', rfl⟩ := abs_exists_lem_418 e z
    obtain ⟨t, v, a, a'⟩ := T.tot M _ _ _ _ p d m z ((h.2.1 _ _).1 hz).1
    obtain ⟨t', v', b, b'⟩ := T'.tot M _ _ _ _ p d m' z' ((h.2.1 _ _).1 hz).2
    exact ⟨_, fun N => matrixLinearDef_486 e (v N) (v' N), ⟨z, t, v, z', t', v', a, b, rfl, rfl, fun _ _ => artin_galois_eq_lem_6518⟩,
      core_arithmetic_dvd_lem_168 (polynomial_rings_iff_lem_108.2 ⟨a', b'⟩) (matrix_eq_lem_450 (c M p))⟩

theorem polynomial_rings_prop_lem_390 {T : MatrixLinearNs1490 D} {T' : MatrixLinearNs1490 D'} {P : MatrixLinearNs1490 E} (i : ConvexMeasureNs2172 e T T' P) {σ u v w} {N : ℕ} (p : 0 < N)
    (c : MatrixLinearNs774 N (w N) (matrixLinearDef_486 e (u N) (v N))) (h : P.IsMatrixLinearExistsPred124 σ w N (card_abs_prod_le_lem e x x') (card_abs_prod_le_lem e y y')) : T.IsMatrixLinearExistsPred124 σ u N x y ∧ T'.IsMatrixLinearExistsPred124 σ v N x' y' := by
  obtain ⟨w', m, c'⟩ := h
  obtain ⟨_, _, u', _, _, v', a, b, q, q', k⟩ := (i _ _ _ _).1 m
  obtain ⟨rfl, rfl⟩ := schemes_curves_eq_of_inj_lem_14.1 q
  obtain ⟨rfl, rfl⟩ := schemes_curves_eq_of_inj_lem_14.1 q'
  have := polynomial_rings_iff_lem_108.1 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (k N p)) (core_arithmetic_dvd_lem_168 c' c))
  exact ⟨⟨u', a, this.1⟩, v', b, this.2⟩
theorem polynomial_rings_exists_lem_554 (m0 : MatrixLinearNs14) {T : MatrixLinearNs1490 D} {σ u} {M : ℕ} (m : T.SchemesCurvesNs244 σ x y u) (p : 0 < M) (d : 3 ∣ M) :
    ∀ z' ∈ D.X, ∃ z, T.IsMatrixLinearExistsPred124 σ u M z z' := fun z' s =>
  let ⟨_, _, a, b⟩ := (m0 D T σ x y u m).1
  (T.tot M _ _ _ _ p d a z' s).imp fun z => (b M p z z').2
theorem mvpolyPolyDef_18 {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (B : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ a b : κ → ℂ, ConvexMeasureNs1122 (fun i => σ (a i)) (B *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  have q := h.eval₂ (C.comp σ.toRingHom) (fun i => ∑ j, C (B i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at q
  refine ⟨_, q, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e1 : (eval b).comp (C.comp σ.toRingHom) = σ.toRingHom := RingHom.ext fun _ => eval_C _
  have e2 : (fun i => eval b (∑ j, C (B i j) * MvPolynomial.X j)) = fun i => s * (σ.toRingHom ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e1, e2, MatrixLinearNs2372.PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← eval₂_comp]
  exact σ.map_eq_zero_iff.symm
theorem polynomial_rings_prop_of_matrix_lem_36 {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {R : A → A → Prop} {σ : ℂ ≃+* ℂ} (B : Matrix κ κ ℂ)
    (h : ∀ x x', R x x' → x ∈ X ∧ x' ∈ X ∧ ConvexMeasureNs1122 (fun i => σ (θ x i)) (B *ᵥ θ x')) (o : ∀ x' ∈ X, ∃ x, R x x')
    (w : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) W) : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) (IsAbsExistsPred156 R W) := by
  obtain ⟨S, a, rfl⟩ := w
  refine ⟨{g ∈ polynomial_rings_iff_lem_218 θ | ∃ f ∈ S, ∀ x x', R x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left, Set.ext fun x' =>
    ⟨fun ⟨x, b, r⟩ => ⟨(h _ _ r).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩, fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := o x' b.1
  refine ⟨x, ⟨(h _ _ r).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := mvpolyPolyDef_18 σ B h1
  exact (e _ _ (h _ _ r).2.2).2 (b.2 (fun z => eval (θ z) Q) ⟨⟨k, Q, q, fun _ => trivial, rfl⟩, _, c,
    fun _ _ r => e _ _ (h _ _ r).2.2⟩)
theorem artin_galois_prop_lem_1230 {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : ℂ ≃+* ℂ} {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {a a' : κ → ℂ}
    {b b' : κ' → ℂ} (h : ConvexMeasureNs1122 (fun i => σ (a i)) (A *ᵥ a')) (h' : ConvexMeasureNs1122 (fun i => σ (b i)) (B *ᵥ b')) :
    ConvexMeasureNs1122 (fun p : κ × κ' => σ (a p.1 * b p.2)) ((of fun p q => A p.1 q.1 * B p.2 q.2) *ᵥ fun q : κ × κ' => a' q.1 * b' q.2) := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨t, t0, e'⟩ := h'
  refine ⟨s * t, mul_ne_zero s0 t0, funext fun p => .trans (b := (A *ᵥ a') p.1 * (B *ᵥ b') p.2) ?_ ?_⟩
  · simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [e, e', Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem poly_coeff_mem_of_mvpoly_lem (pd : ArtinGaloisNs40) (pm : PolynomialRingsRingNs) (polynomial_rings_eq_lem_6206 : IsMatrixLinearIffPred40) (m0 : MatrixLinearNs14) : TensorLiouvilleNs122 := fun D D' C C' => by
  obtain ⟨E, e, h⟩ := pd D D'
  obtain ⟨P, i⟩ := pm D D' E e h (matrixLinearDef_1564 C) (matrixLinearDef_1564 C')
  refine ⟨E, e, P, h, i, fun M σ z z' w p d m W => ?_⟩
  have k := polynomial_rings_eq_lem_6206 D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨x, y, u, x', y', v, a, b, -, -, c⟩ := (i _ _ _ _).1 m
  obtain ⟨A, -, a'⟩ := C.lin M σ x y u p d a
  obtain ⟨B, -, b'⟩ := C'.lin M σ x' y' v p d b
  rw [k, k]
  refine polynomial_rings_prop_of_matrix_lem_36 (σ := σ) (of fun p q => A p.1 q.1 * B p.2 q.2) (fun s t r =>
    ⟨(P.wf _ _ _ _ r.choose_spec.1).1, (P.wf _ _ _ _ r.choose_spec.1).2.1, ?_⟩) (polynomial_rings_exists_lem_554 m0 m p d)
  obtain ⟨s, s', rfl⟩ := abs_exists_lem_418 e s
  obtain ⟨t, t', rfl⟩ := abs_exists_lem_418 e t
  obtain ⟨⟨u', r1, r2⟩, v', matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := polynomial_rings_prop_lem_390 i p (c M p) r
  rw [polynomial_rings_eq_lem_6248, polynomial_rings_eq_lem_6248]
  exact artin_galois_prop_lem_1230 ((a' s (C.wf _ _ _ _ r1).1).2 t u' r1 r2) ((b' s' (C'.wf _ _ _ _ matrix_linear_le_lem_238).1).2 t' v' matrix_linear_le_lem_238 matrix_linear_le_lem_1950)

end PureShimura.MatrixLinearNs806.CoreArithmeticNs170
