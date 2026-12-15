import Proofs.MatrixLinear.TPolyNatDeg
import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
import Proofs.PolynomialRings.PolynomialRingsNs762CountMvpolyPolySum

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.T
open ArtinGaloisNs2890.K
open PolynomialRingsNs (ArtinGaloisStruct462 PolynomialRingsNs232)
open MvPolynomial hiding funext
open Matrix hiding map
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 MvpolyPolyStruct118 IsAnalyticExistsPred8)
variable {K L : Type} [Field K] [Field L] {N e M : ℕ} {H : ℝ}

theorem ConvexMeasureNs1540.matrix_det_sum_eq_lem {v : AbsoluteValue L ℝ} {w : ℝ} (h : ConvexMeasureNs1540 v w) (x y : ArtinGaloisStruct14 L 1) :
    v (matrix_det_sum_eq_lem x y) ≤ w * ((⨆ s, v (x s)) * ⨆ s, v (y s)) := by
  have a : ∀ i j, v (x i * y j) ≤ (⨆ s, v (x s)) * ⨆ s, v (y s) := fun i j => (map_mul v _ _).trans_le (mul_le_mul
    (Finite.le_ciSup (fun s => v (x s)) i) (Finite.le_ciSup (fun s => v (y s)) j) (v.nonneg _)
    (Real.iSup_nonneg fun _ => v.nonneg _))
  rw [ArtinGaloisNs2890.T.matrix_det_sum_eq_lem, sub_eq_add_neg]
  exact h.add (a 0 1) ((v.map_neg _).trans_le (a 1 0))
theorem prod_le_lem_146 (y : Fin M × Fin 4 → ArtinGaloisStruct14 ArtinGaloisStruct462 1) (sumDef_200 : ∀ p, y p ≠ 0) (h : ∀ p, complexAnalyticDef (y p) ≤ H) :
    complexAnalyticDef ![∏ j, matrix_det_sum_eq_lem (y (j, 0)) (y (j, 2)) * matrix_det_sum_eq_lem (y (j, 1)) (y (j, 3)),
      ∏ j, matrix_det_sum_eq_lem (y (j, 0)) (y (j, 3)) * matrix_det_sum_eq_lem (y (j, 1)) (y (j, 2))] ≤ M * (2 + 4 * H) := by
  obtain ⟨L, _, _, j, x, -, e, -⟩ := ArtinGaloisNs2890.X.ArtinGaloisStruct398 (Function.uncurry y) (Function.uncurry y)
  obtain ⟨x, rfl⟩ : ∃ x : Fin M × Fin 4 → ArtinGaloisStruct14 L 1, y = fun p => j ∘ x p :=
    ⟨fun p i => x (p, i), funext fun p => funext fun i => congrFun e (p, i)⟩
  have a := IsCombinatoricsGraphNePred ![∏ l, matrix_det_sum_eq_lem (x (l, 0)) (x (l, 2)) * matrix_det_sum_eq_lem (x (l, 1)) (x (l, 3)),
      ∏ l, matrix_det_sum_eq_lem (x (l, 0)) (x (l, 3)) * matrix_det_sum_eq_lem (x (l, 1)) (x (l, 2))] x
    (fun p z => sumDef_200 p (funext fun i => (congrArg j (congrFun z i)).trans (map_zero j))) (fun _ => 1) (2 * M) fun v w a => by
      have b : w ^ (2 * M) * ∏ p, (⨆ s, v (x p s)) ^ 1 = ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := by
        simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.prod_prod_type, pow_mul]
      rw [b]
      have k : ∀ a1 a2 a3 polynomial_rings_le_lem_1128 : Fin 4, (∀ u : Fin 4 → ℝ, ∏ k, u k = u a1 * u a2 * (u a3 * u polynomial_rings_le_lem_1128)) →
          v (∏ l, matrix_det_sum_eq_lem (x (l, a1)) (x (l, a2)) * matrix_det_sum_eq_lem (x (l, a3)) (x (l, polynomial_rings_le_lem_1128))) ≤
            ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := fun _ _ _ _ e => by
        rw [map_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
        rw [map_mul, e]
        exact (mul_le_mul (a.matrix_det_sum_eq_lem _ _) (a.matrix_det_sum_eq_lem _ _) (v.nonneg _) ((v.nonneg _).trans (a.matrix_det_sum_eq_lem _ _))).trans_eq (by ring)
      exact Fin.forall_fin_two.2 ⟨k 0 2 1 3 fun u => by rw [Fin.prod_univ_four]; ring,
        k 0 3 1 2 fun u => by rw [Fin.prod_univ_four]; ring⟩
  refine le_trans (le_of_eq (congrArg complexAnalyticDef (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) (((ArtinGaloisNs2890.X.log_height_finrank_le_lem_64 j _).trans_le a).trans
    ((add_le_add_right (Finset.sum_le_card_nsmul _ _ H fun p _ => ?_) _).trans_eq ?_))
  · simp [matrix_det_sum_eq_lem]
  · simp [matrix_det_sum_eq_lem]
  · rw [Nat.cast_one, one_mul]
    exact (ArtinGaloisNs2890.X.log_height_finrank_le_lem_64 j _).symm.trans_le (h p)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
theorem polynomial_rings_le_lem_296 {A B : MatrixLinearNs70 ArtinGaloisStruct462 1} (a : A.IsHomogeneous M) (b : B.IsHomogeneous M)
    (h : ∀ r, eval r A * eval r B = 0 → complexAnalyticDef r ≤ H) {t t' : ArtinGaloisStruct14 ArtinGaloisStruct462 1} (t0 : t ≠ 0) (t1 : t' ≠ 0) (ht : complexAnalyticDef t ≤ H)
    (ht' : complexAnalyticDef t' ≤ H) : complexAnalyticDef ![1, eval t A * eval t' B / (eval t B * eval t' A)] ≤ M * (2 + 4 * H) := by
  have H0 := (ArtinGaloisNs2890.X.log_height_le_lem_108 t).trans ht
  obtain z | z := eq_or_ne (eval t B * eval t' A) 0
  · rw [z, div_zero, show ![(1 : ArtinGaloisStruct462), 0] = algebraMap ℚ ArtinGaloisStruct462 ∘ ![1, 0] from
      funext (Fin.forall_fin_two.2 ⟨(map_one _).symm, (map_zero _).symm⟩), ArtinGaloisNs2890.X.log_height_finrank_le_lem_64]
    refine (abelian_heights_exists_lem_170 (x := (0 : Unit → ℚ) ^ 0) (Fin.forall_fin_two.2 ⟨.inr ⟨(), .inl (pow_zero _).symm⟩, .inl rfl⟩)).trans ?_
    rw [log_height_eq_lem_48, Nat.cast_zero, zero_mul]
    positivity
  have s : ∀ {G : MatrixLinearNs70 ArtinGaloisStruct462 1} {u}, G.IsHomogeneous M → eval u G ≠ 0 → ∃ (c : ArtinGaloisStruct462) (r : Fin M → ArtinGaloisStruct14 ArtinGaloisStruct462 1), c ≠ 0 ∧
      (∀ j, r j ≠ 0 ∧ eval (r j) G = 0) ∧ ∀ t, eval t G = c * ∏ j, matrix_det_sum_eq_lem t (r j) := fun {G u} g n => by
    obtain ⟨c, α, β, e⟩ := split g
    replace e : ∀ t, eval t G = c * ∏ j, matrix_det_sum_eq_lem t ![-β j, α j] := fun t =>
      (e t).trans (congrArg _ (Finset.prod_congr rfl fun j _ => by simp [matrix_det_sum_eq_lem, mul_comm]))
    exact ⟨c, _, fun w => n (by rw [e, w, zero_mul]), fun j => ⟨fun w => n (by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w]; simp [matrix_det_sum_eq_lem]), mul_zero]), by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (mul_comm _ _)), mul_zero]⟩, e⟩
  obtain ⟨c, r, c0, abelianHeightsDef_526, e⟩ := s a (right_ne_zero_of_mul z)
  obtain ⟨c', r', c1, r1, e'⟩ := s b (left_ne_zero_of_mul z)
  refine le_of_eq_of_le ?_ (prod_le_lem_146 (fun p => ![t, t', r' p.1, r p.1] p.2) (fun ⟨j, k⟩ => ?_) fun ⟨j, k⟩ => ?_)
  · rw [← ArtinGaloisNs2890.X.artin_galois_eq_lem_3654 _ z, ← ArtinGaloisNs2890.X.artin_galois_eq_lem_3654 ![∏ _, _, _] (mul_ne_zero c0 c1)]
    refine congrArg complexAnalyticDef (funext (Fin.forall_fin_two.2 ⟨(mul_one _).trans ?_, (mul_div_cancel₀ _ z).trans ?_⟩))
    · change _ = c * c' * ∏ j, matrix_det_sum_eq_lem t (r' j) * matrix_det_sum_eq_lem t' (r j)
      rw [e, e', Finset.prod_mul_distrib]; ring
    · change _ = c * c' * ∏ j, matrix_det_sum_eq_lem t (r j) * matrix_det_sum_eq_lem t' (r' j)
      rw [e, e', Finset.prod_mul_distrib]; ring
  · fin_cases k
    exacts [t0, t1, (r1 j).1, (abelianHeightsDef_526 j).1]
  · fin_cases k
    exacts [ht, ht', h _ (mul_eq_zero_of_right _ (r1 j).2), h _ (mul_eq_zero_of_left (abelianHeightsDef_526 j).2 _)]

theorem abs_le_lem_1552 (F : ArtinGaloisNs82 K N e) (s : K →+* L) (l : ℕ) : ∀ i, map s ((F.abs_le_lem_10 l).F i) = ((F.map s).abs_le_lem_10 l).F i := by
  induction l with
  | zero => exact fun i => (map_pow _ _ _).trans (congrArg (· ^ 1) (map_X _ _))
  | succ l ih => exact fun i => (map_bind₁ _ _ _).trans (congrArg (bind₁ · _) (funext ih))
theorem convex_measure_eq_lem_4656 (F : ArtinGaloisNs82 K N e) (h : 2 ≤ e) : ArtinGaloisNs2840.ArtinGaloisNs82 e F.F := ⟨h, F.hom, fun _ a => by_contra fun n => F.polynomial_rings_ne_zero_lem_482 n (funext a)⟩
theorem prime_eq_lem_256 [Infinite K] (g : GL (Fin (N + 1)) K) {q : MatrixLinearNs70 K N} (h : Prime q) : Prime (bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g).F q) :=
  have a : ∀ u v : GL (Fin (N + 1)) K, u.1 * v.1 = 1 → (bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 v).F).comp (bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 u).F) = AlgHom.id K _ :=
    fun u v w => AlgHom.ext fun A => MvPolynomial.funext fun y => by
      rw [AlgHom.comp_apply, ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.matrix_linear_eq_lem_10858, ArtinGaloisNs82.matrix_linear_eq_lem_10858, mulVec_mulVec, w, one_mulVec]; rfl
  (MulEquiv.prime_iff (AlgEquiv.ofAlgHom _ _ (a _ _ g.inv_mul) (a _ _ g.mul_inv))).2 h
def CutOutInWeight (k₀ : Subfield L) (g : GL (Fin 3) L) (p : ArtinGaloisStruct14 L 2 → Prop) : Prop :=
  ∃ G : MatrixLinearNs70 k₀ 2, PolynomialRingsNs232 G ∧ ∀ y, eval (g.1 *ᵥ y) (map k₀.subtype G) = 0 ↔ p y
variable {k₀ : Subfield L} {g : GL (Fin 3) L}
theorem polynomial_rings_eq_lem_5078 : CutOutInWeight k₀ g fun _ => False :=
  ⟨1, (PolynomialRingsNs232.tot_deg_eq_lem_24 (isHomogeneous_one _ _) one_ne_zero).1, fun _ => by simp⟩
theorem CutOutInWeight.core_arithmetic_eq_lem_128 {p q : ArtinGaloisStruct14 L 2 → Prop} : CutOutInWeight k₀ g p → CutOutInWeight k₀ g q → CutOutInWeight k₀ g fun y => p y ∨ q y := fun ⟨G, a, b⟩ ⟨G', c, d⟩ =>
  ⟨G * G', a.mul c, fun y => by rw [map_mul, map_mul, mul_eq_zero, b, d]⟩
theorem polynomial_rings_exists_of_prime_lem_16 (den : MvpolyPolyStruct118) (convex_measure_exists_lem_240 : IsAnalyticExistsPred8) [IsAlgClosed K] [IsAlgClosed L] [CharZero L] [Algebra K L] (c : ArtinGaloisNs1262 k₀)
    (f : PolynomialRingsNs.ArtinGaloisNs82 K 2) (d2 : 2 ≤ f.d)
    (h : ∀ (y : ArtinGaloisStruct14 L 2) a b, b < a → f.matrix_linear_exists_lem_20^[a] y = f.matrix_linear_exists_lem_20^[b] y → ∀ i j, (g.1 *ᵥ y) i / (g.1 *ᵥ y) j ∈ k₀)
    (A : MatrixLinearNs70 K 2) (PolynomialRingsNs498 : A ≠ 0) (hA : ∀ E, Prime E → E ∣ A → ∃ q m, PolynomialRingsNs1370.ConvexMeasureNs2114 f q ∧ E ∣ (f.pow m).pull q) :
    ∃ p, CutOutInWeight k₀ g p ∧ (∀ y, p y → p (f.matrix_linear_exists_lem_20 y)) ∧ ∀ y, aeval y A = 0 → p y := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ArtinGaloisNs82 L 2 f.d, Φ.arithmeticAction = f.matrix_linear_exists_lem_20 := ⟨ArtinGaloisNs82.map ⟨f.F, f.hom, fun y a => by_contra fun n =>
    f.matrix_linear_ne_zero_lem_514 n (funext a)⟩ (algebraMap K L), funext fun y => funext fun i => eval_map _ _ _⟩
  have h' : ∀ (y : ArtinGaloisStruct14 L 2) a b, b < a → Φ.arithmeticAction^[a] y = Φ.arithmeticAction^[b] y →
      ∃ (u : L) (x : ArtinGaloisStruct14 k₀ 2), u ≠ 0 ∧ g.1 *ᵥ y = u • k₀.subtype ∘ x := fun y a b w w' => by
    obtain z | z := eq_or_ne (g.1 *ᵥ y) 0
    · exact ⟨1, 0, one_ne_zero, z.trans (one_smul _ _).symm⟩
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    exact ⟨_, fun i => ⟨_, h y a b w (hΦ ▸ w') i j⟩, z, funext fun i => (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨F, t, t0, hF⟩ := (Φ.conj g g).core_arithmetic_prop_lem_28 k₀.subtype (prime_iff_lem_2.2 fun G m u _ w => by_contra fun n => by
    obtain ⟨y, a, b, matrixLinearDef_184, e, z⟩ := den L _ _ _ (convex_measure_eq_lem_4656 Φ d2) _ ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g).matrix_linear_ne_zero_lem_328 one_pos
      ((map_ne_zero_iff _ (map_injective k₀.subtype k₀.subtype.injective)).2 n))
    obtain ⟨r, x, abelianHeightsDef_526, hx⟩ := h' y a b matrixLinearDef_184 e
    obtain ⟨r', x', -, hx'⟩ := h' (Φ.arithmeticAction y) a b matrixLinearDef_184 (by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact congrArg _ e)
    rw [← ArtinGaloisNs82.matrix_eq_lem_2412 Φ g g, hx, ArtinGaloisNs82.convex_measure_eq_lem_5700] at hx'
    exact z (by rw [ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.matrix_linear_eq_lem_10858, hx, matrix_linear_eq_lem_136 (u.map _), matrix_linear_iff_of_mvpoly_poly_lem_4, w x ⟨_, x',
      ((eq_inv_smul_iff₀ (pow_ne_zero _ abelianHeightsDef_526)).2 hx').trans (smul_smul _ _ _)⟩, map_zero, mul_zero])) fun _ a => a
  replace hF : ∀ y, (F.map k₀.subtype).arithmeticAction (g.1 *ᵥ y) = t • g.1 *ᵥ f.matrix_linear_exists_lem_20 y := fun y => funext fun i => by
    rw [← hΦ, ← ArtinGaloisNs82.matrix_eq_lem_2412 Φ g g]
    exact (congrArg _ (hF i)).trans ((map_mul _ _ _).trans (congrArg (· * _) (eval_C _)))
  have pre : ∀ p, CutOutInWeight k₀ g p → ∀ n, CutOutInWeight k₀ g fun y => ∃ i < n, p (f.matrix_linear_exists_lem_20^[i] y) := fun p a n => by
    induction n with
    | zero => simpa using polynomial_rings_eq_lem_5078
    | succ n ih =>
      obtain ⟨G, b, b'⟩ := ih
      simp only [Nat.exists_lt_succ_left]
      refine a.core_arithmetic_eq_lem_128 ⟨bind₁ F.F G, (PolynomialRingsNs232.tot_deg_eq_lem_24 (b.2.aeval _ F.hom) (F.matrix_linear_ne_zero_lem_328 f.d_pos b.1)).1, fun y => ?_⟩
      refine Iff.trans ?_ (b' (f.matrix_linear_exists_lem_20 y))
      rw [show map k₀.subtype (bind₁ F.F G) = bind₁ (F.map k₀.subtype).F (map k₀.subtype G) from map_bind₁ _ _ _,
        ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, hF, matrix_linear_eq_lem_136 (b.2.map _), mul_eq_zero, or_iff_right (pow_ne_zero _ t0)]
  have it : ∀ l, ∃ u : L, ∀ y, (F.map k₀.subtype).arithmeticAction^[l] (g.1 *ᵥ y) = u • g.1 *ᵥ f.matrix_linear_exists_lem_20^[l] y := fun l => by
    induction l with
    | zero => exact ⟨1, fun y => (one_smul _ _).symm⟩
    | succ l ih => exact ih.elim fun u e => ⟨_, fun y => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, ArtinGaloisNs82.convex_measure_eq_lem_5700, hF, smul_smul]⟩
  have ev : ∀ y (q : MatrixLinearNs70 K 2), eval (g.1 *ᵥ y) (bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g⁻¹).F (map (algebraMap K L) q)) = aeval y q := fun y q => by
    rw [ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.matrix_linear_eq_lem_10858, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map, aeval_def]
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (PolynomialRingsNs498 rfl).elim
  | h₂ A u => exact ⟨_, polynomial_rings_eq_lem_5078, fun _ => id, fun y => (u.map _).ne_zero⟩
  | h₃ A E a pE ih =>
    obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := ih a fun E' b b' => hA E' b (b'.mul_left _)
    obtain ⟨q, m, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, l, convexMeasureDef_642, s, matrix_linear_ne_zero_lem_334⟩, s', core_arithmetic_exists_lem_1208⟩ := hA E pE (dvd_mul_right _ _)
    have val_iff_lem_160 : ∀ n (x s : MatrixLinearNs70 K 2), (f.pow n).pull q = x * s → ∀ y : ArtinGaloisStruct14 L 2,
        aeval (f.matrix_linear_exists_lem_20^[n] y) q = aeval y x * aeval y s := fun n x s e y => by
      rw [← f.abs_eq_lem_822, ← PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_eq_lem_7390, e, map_mul]
    have u : (bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g⁻¹).F (map (algebraMap K L) q)).IsHomogeneous (1 * q.totalDegree) :=
      (core_arithmetic_exists_lem_182.2.map (algebraMap K L)).aeval _ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g⁻¹).hom
    have v := prime_eq_lem_256 g⁻¹ (ArtinGaloisNs3042.PolynomialRingsNs762.irred_prop_of_mvpoly_poly_lem_2 (L := L) witt_subspace_eq_lem_336.irreducible).prime
    obtain ⟨w, hw⟩ := it l
    obtain ⟨r, abelianHeightsDef_526, hr⟩ := convex_measure_exists_lem_240 L _ k₀ _ c v (.inr ⟨_, _, convex_measure_eq_lem_4656 ((F.map k₀.subtype).abs_le_lem_10 l)
      (d2.trans (Nat.le_self_pow convexMeasureDef_642.ne' _)), fun i α => by rw [← abs_le_lem_1552, coeff_map]; exact Subtype.prop _,
      C (w ^ (1 * q.totalDegree)) * bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g⁻¹).F (map (algebraMap K L) s), MvPolynomial.funext fun y => by
        obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
        rw [ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.abs_eq_lem_86, hw, matrix_linear_eq_lem_136 u, ev, val_iff_lem_160 _ _ _ matrix_linear_ne_zero_lem_334,
          map_mul, map_mul, ev, ev, eval_C, mul_left_comm]⟩)
    obtain ⟨G, hG⟩ : ∃ G, map k₀.subtype G = r • bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g⁻¹).F (map (algebraMap K L) q) :=
      mem_range_map_iff_coeffs_subset.2 fun x b => (mem_coeffs_iff.1 b).elim fun α e => ⟨⟨_, hr α⟩, e.2.symm⟩
    refine ⟨_, (pre (fun y => aeval y q = 0) ⟨G, (PolynomialRingsNs232.tot_deg_eq_lem_24 (IsHomogeneous.of_map k₀.subtype.injective
      (hG ▸ (homogeneousSubmodule _ L _).smul_mem r u)) fun z => smul_ne_zero abelianHeightsDef_526 v.ne_zero (by rw [← hG, z, map_zero])).1,
      fun y => by rw [hG, smul_eval, ev, mul_eq_zero, or_iff_right abelianHeightsDef_526]⟩ (m + l)).core_arithmetic_eq_lem_128 p1,
      fun y => Or.imp ?_ (p2 y), fun y z => ?_⟩
    · rintro ⟨_ | i, b, z⟩
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 convexMeasureDef_642
        exact ⟨l, by omega, (val_iff_lem_160 _ _ _ matrix_linear_ne_zero_lem_334 y).trans (mul_eq_zero_of_left z _)⟩
      · exact ⟨i, by omega, z⟩
    · exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).imp
        (fun z => ⟨m, by omega, (val_iff_lem_160 _ _ _ core_arithmetic_exists_lem_1208 y).trans (mul_eq_zero_of_left z _)⟩) (core_arithmetic_ne_zero_lem_70 y)

end ArtinGaloisNs2890.T
