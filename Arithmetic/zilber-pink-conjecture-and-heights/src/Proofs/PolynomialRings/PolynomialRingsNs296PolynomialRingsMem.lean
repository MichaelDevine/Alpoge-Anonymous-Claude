import Proofs.PolynomialRings.PolynomialRingsNs2178MvpolyPolyAbs
import Proofs.ArtinGalois.ArtinGaloisNs2130ComplexAnalytic130

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs296
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H.PolynomialRingsNs2178 PureShimura.H.ArtinGaloisNs2130 PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {τ K F : Type} [Field K] [Field F] {A : Subring K}

theorem polynomial_rings_mem_lem_548 {f : ℕ → ℕ} (k : ℕ) (h : PolynomialRingsNs220.PolynomialRingsNs1260 f) : PolynomialRingsNs220.PolynomialRingsNs1260 fun X => f X ^ k := MatrixLinearNs2372.CurveReduction.PolynomialRingsNs1260.pow k h
theorem val_eq_lem_260 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) {p : Polynomial (MvPolynomial τ ℤ)}
    (e : p.eval₂ (mvpolyPolyDef_146 w) a = 0) : p.eval₂ (mvpolyPolyDef_146 fun i => val φ (w i)) (val φ a) = 0 := by
  have m : ∀ k, mvpolyPolyDef_146 w (p.coeff k) ∈ A := fun k => artin_galois_mem_of_mvpoly_poly_lem_90 A hw _
  rw [← artin_galois_eq_zero_lem_6 φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, sum_mem_lem_4 φ _ fun k _ => mul_mem (m k) (pow_mem ha k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [artin_galois_mem_lem_24 φ (m k) (pow_mem ha k), artin_galois_eq_zero_lem_8 φ ha]; exact congrArg (· * _) (mvpoly_poly_mem_lem_304 φ hw _).symm
theorem polynomial_rings_mem_lem_394 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) (h : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 w) :
    val φ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 fun i => val φ (w i) :=
  let ⟨p, m, e⟩ := poly_coeff_iff_lem_4.1 h
  poly_coeff_iff_lem_4.2 ⟨p, m, val_eq_lem_260 φ hw ha e⟩
theorem val_lt_lem_80 {F' : Type} [Field F'] (φ : A →+* F) (s : F →+* F') (a : K) : val (s.comp φ) a = s (val φ a) := by
  unfold val; split_ifs <;> simp
theorem polynomial_rings_prop_of_supp_lem_6 {O : ValuationSubring K} {a N : ℕ} (d : a ∣ N) (h : O.valuation (N : K) = 1) : O.valuation (a : K) = 1 := by
  obtain ⟨b, rfl⟩ := d
  have := fun n : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O n)
  rw [Nat.cast_mul, map_mul] at h
  exact (this a).antisymm (h.ge.trans (mul_le_of_le_one_right' (this b)))
theorem card_prod_exists_lem_4 {ι : Type*} [Fintype ι] {N : ι → ℕ} {Y : ℕ} (h : ∀ i, N i ≤ 2 ^ Y) : ∏ i, N i ≤ 2 ^ (Fintype.card ι * Y) := by
  rw [pow_mul']; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i
theorem polynomial_rings_mem_lem_2 {ι : Type*} [Finite ι] {α : ℕ → Type} {P : ι → ∀ Y, α Y → ℕ → Prop}
    (h : ∀ i, ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ P i Y a N) :
    ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ i, ∃ N', N' ∣ N ∧ P i Y a N' := by
  have := Fintype.ofFinite ι
  choose c h using h
  obtain ⟨e, he⟩ := (PolynomialRingsNs220.PolynomialRingsNs1260.const (Fintype.card ι)).mul (polynomial_rings_mem_lem_548 (Finset.univ.sup c) PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6)
  refine ⟨e, fun Y a hY => ?_⟩
  choose N n0 n1 polynomial_rings_not_lem_24 using fun i => h i Y a hY
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => n0 i, polynomial_rings_le_lem_1166 (card_prod_exists_lem_4 fun i => polynomial_rings_le_lem_1166 (n1 i) (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (Finset.mem_univ i)))) (he Y hY), fun i => ⟨_, Finset.dvd_prod_of_mem N (Finset.mem_univ i), polynomial_rings_not_lem_24 i⟩⟩

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m l Y : ℕ} {c₀ : Fin (C.r 3)} {p x : IsPolynomialRingsEqPred490 D.n ℝ}
abbrev mvpolyPolyDef_1280 (C : D.LinearRecurrenceNs6) (ζ : ℂ) (c₀ : Fin (C.r 3)) (x : IsPolynomialRingsEqPred490 D.n ℝ) (o : Option (Fin (C.r 3))) : ℂ := o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ x)
theorem matrix_linear_eq_lem_3166 (j : K →+* F) (w : τ → K) (f : MvPolynomial τ ℤ) : j (aeval w f) = aeval (fun i => j (w i)) f :=
  RingHom.congr_fun (ringHom_ext' (f := j.comp (mvpolyPolyDef_146 w)) (g := mvpolyPolyDef_146 fun i => j (w i)) (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyDef_146]) f
theorem spec (hm : IsMvpolyPolyExistsPred98) (hz : IsArtinGaloisMemPred14 C ζ) (Λ : CoreArithmeticNs428 C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0)
    (j : K →+* ℂ) {ξ : _ → K} {V : _ → K} (h1 : ∀ o, j (ξ o) = mvpolyPolyDef_1280 C ζ c₀ p o) (h2 : ∀ a, j (V a) = Λ.U c₀ p a) (φ : A →+* ℂ) (m1 : ∀ o, ξ o ∈ A)
    (log_sum_prod_exists_lem : ∀ a, V a ∈ A) (h : ∀ o, val φ (ξ o) = mvpolyPolyDef_1280 C ζ c₀ x o) : ∃ g, ∀ a, val φ (V a) = Λ.absDef_436 g (Λ.U c₀ x) a := by
  refine (hm D C ζ hz m l Y Λ c₀ p hp x hx (fun a => val φ (V a)) p0 x0 fun f e => ?_).imp fun g => congrFun
  have z : aeval (Sum.elim ξ V) f = 0 := j.injective (by
    rw [matrix_linear_eq_lem_3166, map_zero, ← e]; congr 2; funext i; cases i <;> simp [h1, h2])
  rw [← artin_galois_eq_zero_lem_6 φ, ← z, mvpoly_poly_mem_lem_304 φ (Sum.forall.2 ⟨m1, log_sum_prod_exists_lem⟩)]
  congr 2; funext i; cases i <;> simp [h]
theorem polynomial_rings_exists_lem_492 [IsAlgClosed K] (Λ : CoreArithmeticNs428 C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (j : K →+* ℂ) {u : _ → K}
    (h1 : ∀ c, j (u c) = linear_recurrence_le_lem (C.θ 3) c₀ p c) : ∃ (q : _) (V : _ → K), IsCoeffNatDegMvpolyLePred q Y ∧ ∀ a, j (V a) = Λ.U c₀ p a ∧ q.eval₂ (mvpolyPolyDef_146 u) (V a) = 0 := by
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Λ.small c₀
  have e : j.comp (mvpolyPolyDef_146 u) = mvpolyPolyDef_146 (linear_recurrence_le_lem (C.θ 3) c₀ p) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyDef_146, h1]
  choose V hV using fun a => (IsAlgClosed.splits (q.map (mvpolyPolyDef_146 u))).mem_range_of_isRoot (witt_subspace_eq_lem_336.1.map _).ne_zero (i := j)
    (x := Λ.U c₀ p a) (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, e]; exact core_arithmetic_exists_lem_182 p hp p0 a)
  exact ⟨q, V, witt_subspace_eq_lem_336, fun a => ⟨hV a, j.injective (by rw [Polynomial.hom_eval₂, e, hV, map_zero]; exact core_arithmetic_exists_lem_182 p hp p0 a)⟩⟩
theorem polyDef_130 (Λ : CoreArithmeticNs428 C ζ m l Y) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0) {ω ω'} (h : ∀ a, Λ.U c₀ x (a, ω) = Λ.U c₀ x (a, ω')) : ω = ω' :=
  Λ.sep x hx _ _ fun a => (div_left_inj' (pow_ne_zero _ x0)).1 (h a)

theorem polynomial_rings_prop_lem_1586 (hm : IsMvpolyPolyExistsPred98) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : IsAbsNeZeroPred40) (hz : IsArtinGaloisMemPred14 C ζ) (m : ℕ) (G : MatrixLinearNs556 (Option (Option (Fin (C.r 3))))) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = mvpolyPolyDef_1280 C ζ c₀ x o) : ∃ c : ℕ, ∀ Y (Λ : Σ l, CoreArithmeticNs428 C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : mvpolyPolyDef_588 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = mvpolyPolyDef_1280 C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← matrix_linear_eq_lem_3166, e, map_zero]
  obtain ⟨q, c1, hq, eq⟩ := poly_supp_coeff_exists_lem fun c => G.int (some (some c))
  obtain ⟨c2, matrix_linear_eq_zero_of_mvpoly_poly_lem_124⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_124 G.n
  have y := (PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add (PolynomialRingsNs220.PolynomialRingsNs1260.const c1)).add (PolynomialRingsNs220.PolynomialRingsNs1260.const G.M)
  obtain ⟨e, he⟩ := (PolynomialRingsNs220.PolynomialRingsNs1260.const G.M).add ((PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6).mul (polynomial_rings_mem_lem_548 c2 (((PolynomialRingsNs220.PolynomialRingsNs1260.const (m + 2)).add
    ((polynomial_rings_le_lem_1260 (polynomial_rings_le_lem_1260 y)).add (PolynomialRingsNs220.PolynomialRingsNs1260.const 1))).add (polynomial_rings_mem_lem_548 m (polynomial_rings_mem_lem_548 2 (PolynomialRingsNs220.PolynomialRingsNs1260.mul (polynomial_rings_mem_lem_548 (Fintype.card (Fin (C.r 3)))
      ((PolynomialRingsNs220.PolynomialRingsNs1260.const (G.n ^ G.n)).mul y)) y))))))
  refine ⟨e, fun Y ⟨l, Λ⟩ hY => ?_⟩
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := polynomial_rings_exists_lem_492 Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := polynomial_rings_prop_of_card_lem_8 G.bas (Y := Y + c1 + G.M) (polynomial_rings_eq_lem_1980 hq' (by omega)) (polynomial_rings_eq_lem_1980 hq (by omega)) G.pos
    (polynomial_rings_le_lem_1166 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(CoreArithmeticNs1650.polynomialRingsDef_42 i).mono (by omega) (polynomial_rings_le_lem_1470 _), artin_galois_mem_lem_278 _ i⟩) eq
  dsimp only at he
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ IsMvpolyPolyCoeffNeZeroPred Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have polynomialRingsDef_1212 : ∀ a, V a ∈ mvpolyPolyDef_588 G.x := fun a => polynomial_rings_mem_lem_74 (pow_pos G.pos (IsMvpolyPolyCoeffNeZeroPred Y')) (artin_galois_mem_lem_1018 (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : mvpolyPolyDef_588 G.x →+* ℂ) a b, val φ (G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (V a - V b)) = G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [artin_galois_mem_lem_24 φ (pow_mem (natCast_mem _ _) _) (sub_mem (polynomialRingsDef_1212 a) (polynomialRingsDef_1212 b)), artin_galois_eq_zero_lem_8 φ (natCast_mem _ _), sum_mem_lem,
      artin_galois_mem_lem_14 φ (polynomialRingsDef_1212 a) (polynomialRingsDef_1212 b)]
  have sp := fun x a b => spec (x := x) (A := mvpolyPolyDef_588 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (IsMvpolyPolyCoeffNeZeroPred (IsMvpolyPolyCoeffNeZeroPred Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 G.K G.x (Fin m) (fun a => G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => polynomial_rings_eq_lem_5032 ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((finrank_card_le_lem_12 G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have matrix_linear_iff_lem_120 : ∀ (φ : mvpolyPolyDef_588 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← mvpoly_poly_mem_lem_304 φ G.artin_galois_le_lem_2152, e, artin_galois_eq_zero_lem_6]
    obtain ⟨s, hs⟩ := polynomial_rings_eq_of_poly_lem_24 hz.1 (b := val φ (G.ξ (some none))) (by
      have := matrix_linear_iff_lem_120 φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [matrix_linear_eq_lem_3166, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_lt_lem_80 φ s.toRingHom _).trans hs) (matrix_linear_iff_lem_120 _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.artin_galois_le_lem_2152 _) polynomialRingsDef_1212 c
    by_contra! z
    refine ne (g.1.injective (polyDef_130 Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_lt_lem_80, val_lt_lem_80, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 polynomial_rings_not_lem_24 using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), polynomial_rings_le_lem_1166 (abs_le_of_matrix_lem_44 Nat.lt_two_pow_self.le (card_prod_exists_lem_4 n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.artin_galois_le_lem_2152 _) polynomialRingsDef_1212 c
  have IsArtinGaloisEventuallyPred10 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) u
  have h_mem_hyp_4180 : ∀ y : polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x, val φ y ∈ O := fun y => artin_galois_iff_lem_48.1 (polynomial_rings_mem_lem_394 φ (artin_galois_mem_lem_198 _) (artin_galois_mem_lem_1018 y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.matrix_linear_eq_of_mvpoly_poly_lem_274 i
    refine val_ne_zero_lem_78 IsArtinGaloisEventuallyPred10 ?_
    rw [← sum_mem_lem φ, ← artin_galois_mem_lem_24 φ (natCast_mem _ _) (artin_galois_mem_lem_198 _ i), ← hf]
    exact (mvpoly_poly_mem_lem_304 φ G.artin_galois_le_lem_2152 f).symm ▸ artin_galois_mem_of_mvpoly_poly_lem_90 O d f
  let ψ : polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x →+* O := (φ.comp (Subring.inclusion fun _ => artin_galois_mem_lem_1018)).codRestrict O fun y => artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_1018 y.2) ▸ h_mem_hyp_4180 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_1018 y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (polynomial_rings_not_lem_24 (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, IsArtinGaloisEventuallyPred10, one_pow, one_mul, hg, hg]
    simpa [CoreArithmeticNs428.absDef_436] using h i))
  rw [SubringClass.coe_natCast, sum_mem_lem] at this
  exact this.ne (polynomial_rings_prop_of_supp_lem_6 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)

theorem ncard_supp_eq_zero_of_lin_indep_lem (core_arithmetic_eq_lem_22208 : IsPolynomialRingsExistsPred142) : IsPolynomialRingsEqPred238 := by
  intro eqn hm matrix_linear_eq_zero_of_mvpoly_poly_lem_124 D C ζ hz m
  choose ℒ l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 using fun w : Fin (C.r 3) × C.𝒯 3 => matrix_linear_eq_zero_lem_982 core_arithmetic_eq_lem_22208 hz.1 (some none) {s | ∃ x ∈ D.X, C.θ 3 x w.1 ≠ 0 ∧
    (∀ o, s (some o) = mvpolyPolyDef_1280 C ζ w.1 x o) ∧ s none * ∏ c ∈ w.2.1, s (some (some c)) = 1} (fun s ⟨_, _, _, h, _⟩ => h none) (fun _ => 1)
    fun _ => by simp
  have := fun w => (l1 w).to_subtype
  obtain ⟨c, h⟩ := polynomial_rings_mem_lem_2 fun i : Σ w, ℒ w => polynomial_rings_prop_lem_1586 (c₀ := i.1.1) hm matrix_linear_eq_zero_of_mvpoly_poly_lem_124 hz m i.2.1 (sqrtNormIntegralDef _ _ i.2.2).1 fun s s1 s2 => by
    obtain ⟨𝓔, e⟩ := eqn D C ζ hz i.1.1
    have u : s none * ∏ c ∈ i.1.2.1, s (some (some c)) = 1 := by
      simpa [sub_eq_zero] using s2 (X none * ∏ c ∈ i.1.2.1, X (some (some c)) - 1) ((sqrtNormIntegralDef _ _ i.2.2).2 _ fun s ⟨_, _, _, _, h⟩ => by
        simpa [sub_eq_zero] using h)
    obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, i.1.2.2, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
      have := s2 (rename some f) ((sqrtNormIntegralDef _ _ i.2.2).2 _ fun s' ⟨x, a, b, d, u⟩ => by
        rw [aeval_rename, show s' ∘ some = mvpolyPolyDef_1280 C ζ i.1.1 x from _root_.funext d]
        exact (e _ ⟨_, i.1.2.2, by simp only [d] at u; exact right_ne_zero_of_mul_eq_one u⟩).2 ⟨x, a, b, rfl⟩ f hf)
      rw [← this, aeval_rename]
      congr 2; funext o; cases o <;> simp [s1]
    exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩
  refine ⟨c, fun l Y Λ hY => (h Y ⟨l, Λ⟩ hY).imp fun N h => ⟨h.1, h.2.1, fun x a c₀ O b u d ⟨T, t1, t2⟩ => ?_⟩⟩
  have t0 : ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ x c ≠ 0 := fun e => by simp [e] at t2
  obtain ⟨G, g, -, φ, e⟩ := core_arithmetic_le_lem_1308 (c₀, ⟨T, t1⟩) (fun o => o.elim (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ x c)⁻¹ (mvpolyPolyDef_1280 C ζ c₀ x))
    ⟨x, a, b, fun _ => rfl, inv_mul_cancel₀ t0⟩
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := h.2.2 ⟨(c₀, ⟨T, t1⟩), G, g⟩
  refine polynomial_rings_not_lem_24 x a b O φ (fun o => e _) (fun i => e i ▸ ?_) (polynomial_rings_prop_of_supp_lem_6 n1 u)
  rcases i with _ | _ | c
  · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
  · exact (artin_galois_iff_lem_806 (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
  · exact d c

end PureShimura.H.PolynomialRingsNs296
