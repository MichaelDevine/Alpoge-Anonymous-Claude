import Proofs.ArtinGalois.UniformPoints2SuppSum
import Proofs.PolynomialRings.PolynomialRingsNs614MvpolyPolyIff
import Proofs.CoreArithmetic.PolynomialRingsNs614CoreArithmetic72
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.MatrixLinearNs786
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262 UniformPoints2.PolynomialRingsNs614
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056)
open SmoothHypersurfaces.EffectiveForm.ConvexMeasureNs988 (core_arithmetic_le_lem_4224 pm)
def CoreArithmeticNs820 {s r : ℕ} (n : ℕ) (y : Fin n → ℂ) (u v : Fin s ⊕ Fin r → ℂ) : Prop :=
  (∃ a : Fin n → ℂ, (∀ l, WittSubspaceNs1056 n y (a l)) ∧ ∀ o, IsArtinGaloisExistsPred460 n (Sum.elim a u) (v o) ∧ IsArtinGaloisExistsPred460 n (Sum.elim a v) (u o)) ∧ (u = v ∨ ∃ P, MatrixLinearNs730 n y P ∧ eval u P = 0 ∧ eval v P ≠ 0)
def ConvexMeasureNs1344 {N s r : ℕ} (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) (i : ℕ) : Prop :=
  ¬ PolynomialRingsNs2228 m (suppSumDef C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, MatrixLinearNs730 n (pre e n) A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, PolynomialRingsNs1260 n (pre e n) (η i) m (f i o)) ∨
    ∃ j ≤ n, j ≠ i ∧ CoreArithmeticNs820 n (pre e n) (η i) (η j)
section
variable {Γ : CoreArithmeticNs2664} {n m C N s r i : Γ.α → ℕ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, ℕ → Fin (s a) ⊕ Fin (r a) → ℂ} {f : ∀ a, ℕ → Option (Fin (r a)) → ℂ} (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206)
include K
theorem polynomial_rings_eq_lem_4854 {y : ∀ a, Fin (n a) → ℂ} {u v : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} (hn : PolynomialRingsNs1072 Γ n) (hs : PolynomialRingsNs1072 Γ s) (hr : PolynomialRingsNs1072 Γ r) (hy : IsPolynomialRingsEqPred490 Γ y) (hu : IsPolynomialRingsEqPred490 Γ u) (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ v) :
    PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs820 (n a) (y a) (u a) (v a) := by
  have matrix_linear_eq_lem_762 := polynomial_rings_eq_lem_6518 K hn
  have ye := matrix_linear_le_lem_2338 K (polynomial_rings_eq_lem_6518 K hs) (polynomial_rings_eq_lem_6518 K hr)
  have a1 := artin_galois_iff_of_mvpoly_poly_lem_62 K matrix_linear_eq_lem_762 (Φ := fun a c => (∀ l, WittSubspaceNs1056 (n a) (y a) (c l)) ∧ ∀ o, IsArtinGaloisExistsPred460 (n a) (Sum.elim c (u a)) (v a o) ∧ IsArtinGaloisExistsPred460 (n a) (Sum.elim c (v a)) (u a o)) fun Δ σ μ c hc => by
    have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
    have t₁ := polynomial_rings_eq_lem_72 K μ matrix_linear_eq_lem_762
    have t₂ := polynomial_rings_eq_lem_72 K μ ye
    have y₁ := polynomialRingsDef_562 K μ hy
    have u₁ := polynomialRingsDef_562 K μ hu
    have v₁ := polynomialRingsDef_562 K μ core_arithmetic_eq_lem_15176
    have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_6124 K t₁ t₁ n₁ y₁ hc
    have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_7098 K (matrix_linear_le_lem_2338 K t₁ t₂) t₂ n₁ (linearRecurrenceDef K t₁ hc u₁) v₁
    have polynomial_rings_eq_lem_3516 := polynomial_rings_eq_lem_7098 K (matrix_linear_le_lem_2338 K t₁ t₂) t₂ n₁ (linearRecurrenceDef K t₁ hc v₁) u₁
    have b := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 (matrix_linear_eq_lem_6810 K polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)
    exact polynomial_rings_eq_lem_78 b fun _ => and_congr_right' forall_and.symm
  have a2 := abs_ne_zero_lem_124 K ye hu core_arithmetic_eq_lem_15176
  have a3 := polynomial_rings_exists_of_mvpoly_poly_lem_10 K matrix_linear_eq_lem_762 ye hn hy (Φ := fun a P => eval (u a) P = 0 ∧ eval (v a) P ≠ 0) fun Δ σ μ P hP => by
    have t₂ := polynomial_rings_eq_lem_72 K μ ye
    have u₁ := polynomialRingsDef_562 K μ hu
    have v₁ := polynomialRingsDef_562 K μ core_arithmetic_eq_lem_15176
    have b := matrix_linear_eq_lem_6810 K (MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K t₂ hP u₁)) (polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K t₂ hP v₁)))
    exact b
  have a := matrix_linear_eq_lem_6810 K a1 (polynomial_rings_iff_lem_22 K a2 a3)
  exact a
theorem polynomial_rings_eq_lem_2600 (he : IsPolynomialRingsEqPred490 Γ e) (hi : PolynomialRingsNs1072 Γ i) : IsPolynomialRingsEqPred490 Γ fun a => suppSumDef (C a) (e a) (i a) :=
  polynomial_rings_mem_lem_382 K (x := fun a => suppSumDef (C a) (e a) (i a)) fun Δ σ μ l hl => by
    have l' : PolynomialRingsNs1072 Δ fun z => (l z).1 := (polynomial_rings_iff_lem_508 K (n := fun z => C (σ z))).1 hl
    have p := polynomial_rings_lt_lem_78 K (mvpoly_poly_eq_lem_1152 K μ hi) l'
    have a := polynomial_rings_eq_lem_126 K μ he p
    exact a
variable (hn : PolynomialRingsNs1072 Γ n) (hm : PolynomialRingsNs1072 Γ m) (hC : PolynomialRingsNs1072 Γ C) (hN : PolynomialRingsNs1072 Γ N) (hs : PolynomialRingsNs1072 Γ s) (hr : PolynomialRingsNs1072 Γ r) (he : IsPolynomialRingsEqPred490 Γ e) (hξ : IsPolynomialRingsEqPred490 Γ ξ) (hη : CombinatoricsGraphNs978 Γ η) (hf : CombinatoricsGraphNs978 Γ f)
include hn hm hC hN hs hr he hξ hη hf
theorem polynomial_rings_eq_lem_480 (hi : PolynomialRingsNs1072 Γ i) : PolynomialRingsNs1076 Γ fun a => ConvexMeasureNs1344 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) (i a) := by
  have t := polynomial_rings_eq_lem_6518 K hn
  have y := polynomial_rings_eq_lem_4558 K (n := n) he
  have u := polynomial_rings_eq_lem_1592 K hη hi
  have g := polynomial_rings_eq_lem_1592 K hf hi
  have a0 := polynomial_rings_eq_lem_2 K (polynomial_rings_eq_lem_5492 K hm hC hN hs hr (polynomial_rings_eq_lem_2600 K he hi) hξ u g)
  have a1 := polynomial_rings_exists_lem_508 K t hn y hr g
  have a2 := polynomial_rings_exists_lem_38 K t hn y hm hs hr u g
  have a3 := polynomial_rings_exists_lem_118 K hn (Φ := fun a j => j ≠ i a ∧ CoreArithmeticNs820 (n a) (pre (e a) (n a)) (η a (i a)) (η a j)) fun Δ σ μ j hj => by
    have i₁ := mvpoly_poly_eq_lem_1152 K μ hi
    have y₁ := polynomialRingsDef_562 K μ y
    have u₁ := polynomialRingsDef_562 K μ u
    have η₁ := polynomial_rings_eq_lem_6344 K μ hη
    have v₁ := polynomial_rings_eq_lem_1592 K η₁ hj
    have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_2 K (polynomial_rings_eq_lem_1208 K hj i₁)
    have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_4854 K (mvpoly_poly_eq_lem_1152 K μ hn) (mvpoly_poly_eq_lem_1152 K μ hs) (mvpoly_poly_eq_lem_1152 K μ hr) y₁ u₁ v₁
    have b := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    exact b
  have a := polynomial_rings_iff_lem_22 K a0 (polynomial_rings_iff_lem_22 K a1 (polynomial_rings_iff_lem_22 K a2 a3))
  exact a
theorem polynomial_rings_eq_lem_3016 : PolynomialRingsNs1076 Γ fun a => IsArtinGaloisExistsPred330 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) := by
  have a := polynomial_rings_exists_lem_118 K hn (Φ := fun a i => ConvexMeasureNs1344 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) i) fun Δ σ μ i hi => by
    have e₁ := polynomialRingsDef_562 K μ he
    have ξ₁ := polynomialRingsDef_562 K μ hξ
    have η₁ := polynomial_rings_eq_lem_6344 K μ hη
    have f₁ := polynomial_rings_eq_lem_6344 K μ hf
    have b := polynomial_rings_eq_lem_480 K (mvpoly_poly_eq_lem_1152 K μ hn) (mvpoly_poly_eq_lem_1152 K μ hm) (mvpoly_poly_eq_lem_1152 K μ hC) (mvpoly_poly_eq_lem_1152 K μ hN) (mvpoly_poly_eq_lem_1152 K μ hs) (mvpoly_poly_eq_lem_1152 K μ hr) e₁ ξ₁ η₁ f₁ hi
    exact b
  exact a
end
def MatrixLinearNs2734 (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  IsArtinGaloisExistsPred330 n m C (coreArithmeticDef_72 0 t ℕ) (coreArithmeticDef_72 1 t (Fin N)) (Function.curry (coreArithmeticDef_72 2 t (ℕ × (Fin s ⊕ Fin r)))) (Function.curry (coreArithmeticDef_72 3 t (ℕ × Option (Fin r))))
def Sc (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  MatrixLinearNs2734 c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem polynomial_rings_eq_lem_3038 (m C N s r : ℕ) : Sc (m.pair (C.pair (N.pair (s.pair r)))) = MatrixLinearNs2734 m C N s r := by
  simp only [Sc, Nat.unpair_pair]
theorem polynomial_rings_eq_lem_2116 (K : ArtinGaloisNs206) (Γ : CoreArithmeticNs2664) {n m C N s r : Γ.α → ℕ} (hn : PolynomialRingsNs1072 Γ n) (hm : PolynomialRingsNs1072 Γ m) (hC : PolynomialRingsNs1072 Γ C) (hN : PolynomialRingsNs1072 Γ N) (hs : PolynomialRingsNs1072 Γ s) (hr : PolynomialRingsNs1072 Γ r) :
    PolynomialRingsNs1076 Γ fun a => MatrixLinearNs2734 (m a) (C a) (N a) (s a) (r a) (Γ.arr a) (n a) := by
  have v2 : CombinatoricsGraphNs978 Γ fun a => Function.curry (coreArithmeticDef_72 2 (Γ.arr a) (ℕ × (Fin (s a) ⊕ Fin (r a)))) := core_arithmetic_eq_lem_7316 K Γ 2 fun a => ℕ × (Fin (s a) ⊕ Fin (r a))
  have v3 : CombinatoricsGraphNs978 Γ fun a => Function.curry (coreArithmeticDef_72 3 (Γ.arr a) (ℕ × Option (Fin (r a)))) := core_arithmetic_eq_lem_7316 K Γ 3 fun a => ℕ × Option (Fin (r a))
  have a := polynomial_rings_eq_lem_3016 K hn hm hC hN hs hr (core_arithmetic_eq_lem_7316 K Γ 0 fun _ => ℕ) (core_arithmetic_eq_lem_7316 K Γ 1 fun a => Fin (N a)) v2 v3
  exact a
theorem polynomial_rings_eq_lem_5656 (K : ArtinGaloisNs206) (Γ : CoreArithmeticNs2664) {c n : Γ.α → ℕ} (hc : PolynomialRingsNs1072 Γ c) (hn : PolynomialRingsNs1072 Γ n) : PolynomialRingsNs1076 Γ fun a => Sc (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have core_arithmetic_eq_lem_20322 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 hc
  have c2 := core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 c1
  have matrix_linear_eq_lem_12938 := core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 c2
  have a := polynomial_rings_eq_lem_2116 K Γ hn (core_arithmetic_le_lem_4224 u1 hc) (core_arithmetic_le_lem_4224 u1 c1) (core_arithmetic_le_lem_4224 u1 c2) (core_arithmetic_le_lem_4224 u1 matrix_linear_eq_lem_12938) (core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 matrix_linear_eq_lem_12938)
  exact a
theorem polynomial_rings_eq_lem_7240 (log : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred1598) (matrix_linear_eq_lem_7804 : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) (core_arithmetic_iff_lem_270 : PolynomialRingsNs1080.MatrixLinearNs1998.IsComputableMonoExistsPred4) : UniformPoints2.IsArtinGaloisEqPred1948 := by
  intro schemesCurvesDef_666
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : PolynomialRingsNs1072 (((top L).primeDef_258 fun _ => ℕ).primeDef_258 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := polynomial_rings_eq_lem_5656 matrix_linear_eq_lem_7804 _ k (matrix_linear_eq_lem_7804.mor ((top L).primeDef_258 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (matrix_linear_eq_lem_7804.bdd ((top L).primeDef_258 fun _ => ℕ) (fun _ => Unit) (matrix_linear_eq_lem_7804.core_arithmetic_eq_lem_18274 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (matrix_linear_eq_lem_7804.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Sc z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, MatrixLinearNs2734 m C N s r t n := fun m C N s r t => schemesCurvesDef_666 m C N s r _ _ _ _
  obtain ⟨G, c, h⟩ := core_arithmetic_iff_lem_270 L (fun a M => ∃ b ≤ M, Sc a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r e ξ η v l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend InjTypeclass.cd e 0 ∧ W 1 = Function.extend InjTypeclass.cd ξ 0 ∧ W 2 = Function.extend InjTypeclass.cd (Function.uncurry η) 0 ∧
      W 3 = Function.extend InjTypeclass.cd (Function.uncurry v) 0 :=
    ⟨fun j => [Function.extend InjTypeclass.cd e 0, Function.extend InjTypeclass.cd ξ 0, Function.extend InjTypeclass.cd (Function.uncurry η) 0, Function.extend InjTypeclass.cd (Function.uncurry v) 0].getD j 0,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : Sc (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [polynomial_rings_eq_lem_3038, MatrixLinearNs2734, core_arithmetic_eq_lem_2130 W 0 e polynomial_rings_lt_lem_158, core_arithmetic_eq_lem_2130 W 1 ξ abelianHeightsDef_260, core_arithmetic_eq_lem_2130 W 2 _ complexAnalyticDef_38, core_arithmetic_eq_lem_2130 W 3 _ complexAnalyticDef_128, Function.curry_uncurry, Function.curry_uncurry] at q'
  exact ⟨b, lb, q'⟩
end UniformPoints2.MatrixLinearNs786
