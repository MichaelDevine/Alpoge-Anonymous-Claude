import Proofs.PolynomialRings.PolynomialRingsNs2262Submodule248
import Proofs.PolynomialRings.PolynomialRingsNs2262PolynomialRingsEq
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998
variable {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] {n b : Γ.α → ℕ} {F G : Γ.α → ℂ} {x y : ∀ a, ι a → ℂ}
def IsMvpolyPolyEqPred104 (Γ : CoreArithmeticNs2664) {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] (c : ∀ a, ι a → ℤ) : Prop := IsPolynomialRingsEqPred490 Γ fun a i => (c a i : ℂ)
def CoreArithmeticNs2170 (Γ : CoreArithmeticNs2664) {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] (P : ∀ a, MvPolynomial (ι a) ℤ) : Prop := CoreArithmeticNs1462 Γ fun a => submoduleDef_248 (P a)
theorem polynomial_rings_eq_lem_5966 (h : WittSubspaceNs282 Γ F) (e : ∀ a, F a = G a) : WittSubspaceNs282 Γ G := (_root_.funext e : F = G) ▸ h
theorem polynomial_rings_eq_of_mvpoly_poly_lem_658 {A B : ∀ a, MvPolynomial (ι a) ℂ} (h : CoreArithmeticNs1462 Γ A) (e : ∀ a, A a = B a) : CoreArithmeticNs1462 Γ B := (_root_.funext e : A = B) ▸ h
variable (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206)
include K
theorem complexAnalyticDef_68 (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a + G a := (K.core_arithmetic_eq_lem_20320.1 Γ F G h h').2.1
theorem polynomial_rings_eq_lem_4400 : WittSubspaceNs282 Γ fun _ => (1 : ℂ) := polynomial_rings_eq_lem_5966 (K.core_arithmetic_eq_lem_20320.2.1 Γ (fun _ => 1) (supp_coeff_eq_lem_16 (1 : ℤ))) fun _ => Int.cast_one
theorem polynomial_rings_eq_lem_1208 {i j : ∀ a, ι a} (h : PolynomialRingsNs280 Γ i) (h' : PolynomialRingsNs280 Γ j) : PolynomialRingsNs1076 Γ fun a => i a = j a :=
  K.core_arithmetic_eq_lem_18562.2.1 Γ _ (((K.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.1 j h')
theorem polynomial_rings_eq_lem_7198 : PolynomialRingsNs280 Γ fun a => (none : Option (ι a)) := (K.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.2.2.2.2.2
theorem polynomial_rings_eq_lem_6412 {i : ∀ a, ι a} (h : PolynomialRingsNs280 Γ i) : PolynomialRingsNs280 Γ fun a => some (i a) := ((K.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).1
theorem polynomial_rings_eq_lem_5432 {i : ∀ a, ι a} (h : PolynomialRingsNs280 Γ i) (h' : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => ((mvpoly_poly_tot_deg_le_lem_236 (n a) (i a) : ℤ) : ℂ) :=
  K.core_arithmetic_eq_lem_20320.2.1 Γ _ (((K.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.2 n h')
theorem polynomial_rings_eq_lem_4446 (h' : PolynomialRingsNs1072 Γ n) : IsMvpolyPolyEqPred104 Γ fun a (i : ι a) => mvpoly_poly_tot_deg_le_lem_236 (n a) i :=
  polynomial_rings_mem_lem_382 K (x := fun a (i : ι a) => ((mvpoly_poly_tot_deg_le_lem_236 (n a) i : ℤ) : ℂ)) fun _ _ m _ hi => (polynomial_rings_eq_lem_5432 K hi (mvpoly_poly_eq_lem_1152 K m h') :)
theorem polynomial_rings_exists_of_mvpoly_poly_lem_92 (m : ArtinGaloisNs82 Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℤ} (h : CoreArithmeticNs2170 Γ P) : CoreArithmeticNs2170 Δ fun c => P (σ c) := by
  unfold CoreArithmeticNs2170 at h ⊢
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_1356 K m h :)
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem polynomial_rings_le_lem_1728 (hn : PolynomialRingsNs1072 Γ n) {Φ : ∀ a, (ι a → ℤ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ c : ∀ b, ι (σ b) → ℤ, IsMvpolyPolyEqPred104 Δ c → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (c b)) :
    PolynomialRingsNs1076 Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ n a) ∧ Φ a c := by
  have d := polynomial_rings_eq_lem_7058 K (Γ := Γ) (ι := fun _ => ℕ)
  have z := polynomial_rings_eq_lem_4446 K (Γ := Γ.primeDef_258 fun _ => ℕ) (ι := fun z => ι z.1) d
  have f := h (Γ.primeDef_258 fun _ => ℕ) Sigma.fst (polynomial_rings_eq_lem K) _ z
  exact (K.bdd Γ ι t n hn).2 Φ f
theorem polynomial_rings_eq_lem_680 (hn : PolynomialRingsNs1072 Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℂ} (h : IsPolynomialRingsEqPred490 Γ c) : CoreArithmeticNs1462 Γ fun a => mvpolyPolySumDef_2 (c a) := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ ι t).1 n hn).2.1 c h
theorem polynomial_rings_eq_lem_5530 (hn : PolynomialRingsNs1072 Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℤ} (h : IsMvpolyPolyEqPred104 Γ c) : CoreArithmeticNs2170 Γ fun a => deriv_coeff_abs_mem_lem (c a) :=
  polynomial_rings_eq_of_mvpoly_poly_lem_658 (polynomial_rings_eq_lem_680 K t hn (c := fun a w => (c a w : ℂ)) h) fun a => mvpoly_poly_iff_lem_38 (c a)
theorem polynomial_rings_exists_of_mvpoly_poly_lem_112 (hb : PolynomialRingsNs1072 Γ b) {Φ : ∀ a, MvPolynomial (ι a) ℤ → Prop}
    (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ P : ∀ c, MvPolynomial (ι (σ c)) ℤ, CoreArithmeticNs2170 Δ P → PolynomialRingsNs1076 Δ fun c => Φ (σ c) (P c)) : PolynomialRingsNs1076 Γ fun a => ∃ P, ArtinGaloisJoinNs (b a) P ∧ Φ a P := by
  have y := polynomial_rings_iff_lem_472 K (polynomial_rings_eq_lem_3542 K t) hb
  refine polynomial_rings_eq_lem_78 (polynomial_rings_le_lem_1728 K y hb (Φ := fun a c => Φ a (deriv_coeff_abs_mem_lem c)) fun Δ σ m c hc => ?_) fun a => polynomial_rings_iff_of_mvpoly_poly_lem_64 (Φ a)
  have t' := polynomial_rings_eq_lem_72 K m t
  have b' := mvpoly_poly_eq_lem_1152 K m hb
  have p := polynomial_rings_eq_lem_5530 K t' b' hc
  exact h Δ σ m _ p
theorem mvpolyPolyIdealDef_180 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : CoreArithmeticNs1462 Γ A) (hx : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => eval (x a) (A a) :=
  (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x hx).2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem mvpoly_poly_deriv_eq_lem_36 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : CoreArithmeticNs1462 Γ A) {i : ∀ a, ι a} (hi : PolynomialRingsNs280 Γ i) : CoreArithmeticNs1462 Γ fun a => pderiv (i a) (A a) := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ ι t).2 A h).1 i hi
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1216 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : CoreArithmeticNs2170 Γ P) (hx : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => aeval (x a) (P a) :=
  polynomial_rings_eq_lem_5966 (mvpolyPolyIdealDef_180 K t (A := fun a => submoduleDef_248 (P a)) h hx) fun a => mvpoly_poly_deriv_eq_lem_58 (x a) (P a)
theorem deriv_eq_of_mvpoly_poly_lem_38 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : CoreArithmeticNs2170 Γ P) {i : ∀ a, ι a} (hi : PolynomialRingsNs280 Γ i) : CoreArithmeticNs2170 Γ fun a => pderiv (i a) (P a) :=
  polynomial_rings_eq_of_mvpoly_poly_lem_658 (mvpoly_poly_deriv_eq_lem_36 K t (A := fun a => submoduleDef_248 (P a)) h hi) fun a => mvpoly_poly_deriv_iff_lem (i a) (P a)
theorem coeff_exists_of_mvpoly_poly_lem_10 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : CoreArithmeticNs1462 Γ A) (h' : WittSubspaceNs282 Γ F) : PolynomialRingsNs1076 Γ fun a => ∃ m, (A a).coeff m = F a := by
  have s := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ ι t).2 A h).2.1
  have v : IsPolynomialRingsEqPred490 Γ fun a (_ : Unit) => F a := (polynomial_rings_eq_lem_48 K (polynomial_rings_eq_lem K (Γ := Γ) (ι := fun _ => Unit)) h' :)
  exact (polynomial_rings_mem_lem_312 K (subsetEqualIndicator K) s v :)
theorem polynomial_rings_eq_lem_7252 (h : WittSubspaceNs282 Γ F) (hx : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  classical
  have v : IsPolynomialRingsEqPred490 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x hx).2.2.1
  refine polynomial_rings_mem_lem_382 K (x := fun a (o : Option (ι a)) => o.elim (F a) (x a)) fun Δ σ m o ho => ?_
  have a1 := polynomial_rings_eq_lem_48 K m h
  have a2 := polynomial_rings_eq_lem_126 K m v ho
  have a3 := polynomial_rings_eq_lem_1208 K ho (polynomial_rings_eq_lem_7198 K (Γ := Δ) (ι := fun c => ι (σ c)))
  refine polynomial_rings_eq_lem_5966 ((K.core_arithmetic_eq_lem_20320.1 Δ _ _ a1 a2).2.2.2.2.2 _ a3) fun c => ?_
  show (if o c = none then F (σ c) else (o c).elim 1 (x (σ c))) = (o c).elim (F (σ c)) (x (σ c))
  cases o c <;> simp

theorem polynomial_rings_eq_lem_1898 (hb : PolynomialRingsNs1072 Γ b) (hy : IsPolynomialRingsEqPred490 Γ y) (h : WittSubspaceNs282 Γ F) : PolynomialRingsNs1076 Γ fun a => Val (b a) (y a) (F a) :=
  polynomial_rings_exists_of_mvpoly_poly_lem_112 K t hb (Φ := fun a P => aeval (y a) P = F a) fun Δ σ m P hP => by
    have t' := polynomial_rings_eq_lem_72 K m t
    have y' := polynomialRingsDef_562 K m hy
    have a1 := polynomial_rings_eq_of_mvpoly_poly_lem_1216 K t' hP y'
    have a2 := polynomial_rings_eq_lem_48 K m h
    exact (polynomial_rings_eq_lem_3544 K a1 a2 :)
theorem polynomial_rings_eq_lem_4564 (hb : PolynomialRingsNs1072 Γ b) (hy : IsPolynomialRingsEqPred490 Γ y) (h : WittSubspaceNs282 Γ F) : PolynomialRingsNs1076 Γ fun a => IsArtinGaloisExistsPred460 (b a) (y a) (F a) :=
  polynomial_rings_exists_lem_512 K (Φ := fun a s => s ≠ 0 ∧ Val (b a) (y a) s ∧ Val (b a) (y a) (s * F a)) fun Δ σ m s hs => by
    have t' := polynomial_rings_eq_lem_72 K m t
    have b' := mvpoly_poly_eq_lem_1152 K m hb
    have y' := polynomialRingsDef_562 K m hy
    have f := polynomial_rings_eq_lem_5404 K hs (polynomial_rings_eq_lem_48 K m h)
    have a := matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K hs)) (matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_1898 K t' b' y' hs) (polynomial_rings_eq_lem_1898 K t' b' y' f))
    exact a
theorem polynomial_rings_eq_lem_2796 (hb : PolynomialRingsNs1072 Γ b) (hy : IsPolynomialRingsEqPred490 Γ y) (h : WittSubspaceNs282 Γ F) : PolynomialRingsNs1076 Γ fun a => WittSubspaceNs1056 (b a) (y a) (F a) :=
  artin_galois_iff_of_mvpoly_poly_lem_62 K (polynomial_rings_eq_lem_6518 K hb) (Φ := fun a c => c ≠ 0 ∧ (∀ k, Val (b a) (y a) (c k)) ∧ ∑ k, c k * F a ^ (k : ℕ) = 0) fun Δ σ m c hc => by
    have b' := mvpoly_poly_eq_lem_1152 K m hb
    have f := polynomial_rings_eq_lem_6518 K b'
    have a1 := polynomial_rings_eq_lem_2 K (polynomial_rings_eq_zero_lem_130 K f hc)
    have a2 : PolynomialRingsNs1076 Δ fun z => ∀ k, Val (b (σ z)) (y (σ z)) (c z k) :=
      polynomial_rings_exists_lem_342 K f (Φ := fun z k => Val (b (σ z)) (y (σ z)) (c z k)) fun Θ τ m' k hk => by
        have M := computable_eq_lem_48 K m m'
        have t₂ := polynomial_rings_eq_lem_72 K M t
        have b₂ := mvpoly_poly_eq_lem_1152 K M hb
        have y₂ := polynomialRingsDef_562 K M hy
        have c₂ := polynomial_rings_eq_lem_126 K m' hc hk
        exact (polynomial_rings_eq_lem_1898 K t₂ b₂ y₂ c₂ :)
    have a3 : WittSubspaceNs282 Δ fun z => ∑ k, c z k * F (σ z) ^ (k : ℕ) :=
      sum_prod_eq_lem_114 K f (Φ := fun z k => c z k * F (σ z) ^ (k : ℕ)) fun Θ τ m' k hk => by
        have M := computable_eq_lem_48 K m m'
        have c₂ := polynomial_rings_eq_lem_126 K m' hc hk
        have k' : PolynomialRingsNs1072 Θ fun z => (k z).1 := (polynomial_rings_iff_lem_508 K (n := fun z => b (σ (τ z)))).1 hk
        have f₂ := polynomial_rings_eq_lem_48 K M h
        exact (polynomial_rings_eq_lem_5404 K c₂ (polynomial_rings_eq_lem_6250 K f₂ k') :)
    have a := matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K a2 (MatrixLinearSizeNs K a3))
    exact a
theorem polynomial_rings_eq_lem_4142 (hb : PolynomialRingsNs1072 Γ b) (hy : IsPolynomialRingsEqPred490 Γ y) : PolynomialRingsNs1076 Γ fun a => WittSubspaceNs64 (b a) (y a) := by
  refine polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2 K (polynomial_rings_exists_of_mvpoly_poly_lem_112 K t hb (Φ := fun a P => aeval (y a) P = 0 ∧ ¬ ∀ x : ι a → ℂ, aeval x P = 0) fun Δ σ m P hP => ?_)) fun a => tot_deg_iff_lem_4 (b a) (y a)
  have t' := polynomial_rings_eq_lem_72 K m t
  have y' := polynomialRingsDef_562 K m hy
  have a1 := MatrixLinearSizeNs K (polynomial_rings_eq_of_mvpoly_poly_lem_1216 K t' hP y')
  have a2 : PolynomialRingsNs1076 Δ fun z => ∀ x : ι (σ z) → ℂ, aeval x (P z) = 0 :=
    sum_eq_lem_680 K t' (Φ := fun z x => aeval x (P z) = 0) fun Θ τ m' x hx => by
      have t₂ := polynomial_rings_eq_lem_72 K m' t'
      have P₂ := polynomial_rings_exists_of_mvpoly_poly_lem_92 K m' hP
      exact (MatrixLinearSizeNs K (polynomial_rings_eq_of_mvpoly_poly_lem_1216 K t₂ P₂ hx) :)
  exact (matrix_linear_eq_lem_6810 K a1 (polynomial_rings_eq_lem_2 K a2) :)
theorem polynomial_rings_eq_lem_5422 (hb : PolynomialRingsNs1072 Γ b) (hy : IsPolynomialRingsEqPred490 Γ y) (h : WittSubspaceNs282 Γ F) (hx : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun a => ComplexAnalyticNs2 (b a) (y a) (F a) (x a) := by
  have o := polynomial_rings_eq_lem_3542 K t
  have e := polynomial_rings_eq_lem_7252 K t h hy
  obtain ⟨z, hz, complexAnalyticDef_58⟩ : ∃ z : ∀ a, Option (ι a) → ℂ, IsPolynomialRingsEqPred490 Γ z ∧ ∀ a, z a = fun o : Option (ι a) => o.elim (F a) (y a) := ⟨_, e, fun _ => rfl⟩
  refine polynomial_rings_eq_lem_78 (polynomial_rings_exists_of_mvpoly_poly_lem_112 K o hb (Φ := fun a R => aeval (z a) R = 0 ∧ aeval (z a) (pderiv none R) ≠ 0 ∧
    ∀ i, aeval (z a) (pderiv (some i) R) + x a i * aeval (z a) (pderiv none R) = 0) fun Δ σ m R hR => ?_) fun a => by rw [complexAnalyticDef_58]; exact Iff.rfl
  have t' := polynomial_rings_eq_lem_72 K m t
  have o' := polynomial_rings_eq_lem_3542 K t'
  have z' := polynomialRingsDef_562 K m hz
  have a1 := MatrixLinearSizeNs K (polynomial_rings_eq_of_mvpoly_poly_lem_1216 K o' hR z')
  have d := polynomial_rings_eq_of_mvpoly_poly_lem_1216 K o' (deriv_eq_of_mvpoly_poly_lem_38 K o' hR (polynomial_rings_eq_lem_7198 K (Γ := Δ) (ι := fun c => ι (σ c)))) z'
  have a3 : PolynomialRingsNs1076 Δ fun c => ∀ i, aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0 :=
    polynomial_rings_exists_lem_342 K t' (Φ := fun c i => aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0) fun Θ τ m' i hi => by
      have M := computable_eq_lem_48 K m m'
      have o₂ := polynomial_rings_eq_lem_72 K M o
      have z₂ := polynomialRingsDef_562 K M hz
      have R₂ := polynomial_rings_exists_of_mvpoly_poly_lem_92 K m' hR
      have s := polynomial_rings_eq_lem_6412 K hi
      have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_of_mvpoly_poly_lem_1216 K o₂ (deriv_eq_of_mvpoly_poly_lem_38 K o₂ R₂ s) z₂
      have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_126 K M hx hi
      have polynomial_rings_eq_lem_3516 := polynomial_rings_eq_lem_48 K m' d
      exact (MatrixLinearSizeNs K (complexAnalyticDef_68 K mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_5404 K polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)) :)
  have a := matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K d)) a3)
  exact a
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262

namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998
variable (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) {Γ : CoreArithmeticNs2664} {n : Γ.α → ℕ} (hn : PolynomialRingsNs1072 Γ n)
include K hn

theorem polynomial_rings_eq_lem_6826 {d N : Γ.α → ℕ} (hd : PolynomialRingsNs1072 Γ d) {y : ∀ a, MatrixLinearNs1568 (n a) (d a) (N a) → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y) : CoreArithmeticNs1462 Γ fun a => mvpolyPolySumDef_66 (y a) := by
  refine ⟨⟨d, hd, fun a => tot_deg_le_lem_124 (y a)⟩, ?_⟩
  have m := matrix_linear_eq_lem_120 K (Γ := Γ) (ι := fun a => Fin (n a))
  have f := polynomial_rings_eq_lem_72 K m (polynomial_rings_eq_lem_6518 K hn)
  have d' := mvpoly_poly_eq_lem_1152 K m hd
  have c := polynomialRingsDef_562 K m (polynomial_rings_eq_lem_1228 K hy)
  have x := polynomial_rings_eq_lem_2610 K (Γ := Γ) (ι := fun a => Fin (n a))
  have a := sum_prod_eq_lem_72 K f d' x c
  exact polynomial_rings_eq_lem_5966 a fun z => deriv_sum_prod_iff_lem (y z.1) z.2

theorem polynomial_rings_eq_lem_2826 {d N : Γ.α → ℕ} (hd : PolynomialRingsNs1072 Γ d) (hN : PolynomialRingsNs1072 Γ N) {y : ∀ a, MatrixLinearNs1568 (n a) (d a) (N a) → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y) : PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs1422 (y a) := by
  have f := polynomial_rings_eq_lem_6518 K hn
  have p := polynomial_rings_eq_lem_6826 K hn hd hy
  have r := combinatoricsGraphDef_34 K hy
  refine polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_342 K f (Φ := fun a i => ∀ x : Fin (n a) → ℂ, x i ^ N a = ∑ j, eval x (mvpolyPolySumDef_2 fun w => y a (.inr ((i, j), w))) * eval x (pderiv j (mvpolyPolySumDef_66 (y a))))
    fun Δ σ m i hi => ?_) fun a => deriv_sum_iff_lem_2 (y a)
  have f₁ := polynomial_rings_eq_lem_72 K m f
  refine sum_eq_lem_680 K f₁ (Φ := fun c x => x (i c) ^ N (σ c) = ∑ j, eval x (mvpolyPolySumDef_2 fun w => y (σ c) (.inr ((i c, j), w))) * eval x (pderiv j (mvpolyPolySumDef_66 (y (σ c)))))
    fun Θ τ m' x hx => ?_
  have M := computable_eq_lem_48 K m m'
  have f₂ := polynomial_rings_eq_lem_72 K M f
  have i₂ := polynomial_rings_eq_lem_3682 K m' hi
  have N₂ := mvpoly_poly_eq_lem_1152 K M hN
  have a1 := polynomial_rings_eq_lem_6250 K (polynomial_rings_eq_lem_6170 K hx i₂) N₂
  have a2 : WittSubspaceNs282 Θ fun c => ∑ j, eval (x c) (mvpolyPolySumDef_2 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (mvpolyPolySumDef_66 (y (σ (τ c))))) :=
    sum_prod_eq_lem_114 K f₂ (Φ := fun c j => eval (x c) (mvpolyPolySumDef_2 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (mvpolyPolySumDef_66 (y (σ (τ c))))))
      fun Λ ρ m'' j hj => by
        have M' := computable_eq_lem_48 K M m''
        have f₃ := polynomial_rings_eq_lem_72 K M' f
        have N₃ := mvpoly_poly_eq_lem_1152 K M' hN
        have x₃ := polynomialRingsDef_562 K m'' hx
        have i₃ := polynomial_rings_eq_lem_3682 K m'' i₂
        have r₃ := polynomialRingsDef_562 K M' r
        have p₃ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M' p
        have q := polynomial_rings_eq_lem_32 K i₃ hj
        have c := polynomial_rings_eq_lem_5014 K r₃ q
        have mvpoly_poly_eq_lem_1986 := mvpolyPolyIdealDef_180 K f₃ (polynomial_rings_eq_lem_680 K f₃ N₃ c) x₃
        have polynomial_rings_eq_lem_4406 := mvpolyPolyIdealDef_180 K f₃ (mvpoly_poly_deriv_eq_lem_36 K f₃ p₃ hj) x₃
        exact (polynomial_rings_eq_lem_5404 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
  exact (polynomial_rings_eq_lem_3544 K a1 a2 :)

theorem matrix_eq_of_mvpoly_poly_lem {g : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : CombinatoricsGraphNs978 Γ g) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : CoreArithmeticNs1462 Γ F) :
    CoreArithmeticNs1462 Γ fun a => subst (Matrix.of (g a)) (F a) := by
  have f := polynomial_rings_eq_lem_6518 K hn
  obtain ⟨N, hN, h⟩ := hF.1
  refine ⟨⟨N, hN, fun a => (mvpoly_poly_tot_deg_le_lem_244 _ _).trans (h a)⟩, ?_⟩
  have m := matrix_linear_eq_lem_120 K (Γ := Γ) (ι := fun a => Fin (n a))
  have f₁ := polynomial_rings_eq_lem_72 K m f
  have g₁ := polynomial_rings_eq_lem_6344 K m hg
  have F₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K m hF
  have x := polynomial_rings_eq_lem_2610 K (Γ := Γ) (ι := fun a => Fin (n a))
  have v : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 fun a => Fin (n a)) fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j :=
    polynomial_rings_mem_lem_382 K (Γ := Γ.polynomialRingsDef_562 fun a => Fin (n a)) (x := fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j) fun Δ σ m' i hi => by
      have f₂ := polynomial_rings_eq_lem_72 K m' f₁
      have r := polynomial_rings_eq_lem_1592 K (polynomial_rings_eq_lem_6344 K m' g₁) hi
      have x₂ := polynomialRingsDef_562 K m' x
      refine sum_prod_eq_lem_114 K f₂ (Φ := fun c j => g (σ c).1 (i c) j * (σ c).2 j) fun Θ τ m'' j hj => ?_
      have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_126 K m'' r hj
      have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_126 K m'' x₂ hj
      exact (polynomial_rings_eq_lem_5404 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
  have a := mvpolyPolyIdealDef_180 K f₁ F₁ v
  exact polynomial_rings_eq_lem_5966 a fun z => matrix_sum_eq_of_mvpoly_poly_lem_2 (g z.1) (F z.1) z.2

theorem sum_eq_zero_lem_244 {g g' : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : CombinatoricsGraphNs978 Γ g) (hg' : CombinatoricsGraphNs978 Γ g') :
    PolynomialRingsNs1076 Γ fun a => ∀ i k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0) := by
  have f := polynomial_rings_eq_lem_6518 K hn
  refine polynomial_rings_exists_lem_342 K f (Φ := fun a i => ∀ k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0)) fun Δ σ m i hi => ?_
  have f₁ := polynomial_rings_eq_lem_72 K m f
  refine polynomial_rings_exists_lem_342 K f₁ (Φ := fun c k => (i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 1) ∧ (¬ i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 0))
    fun Θ τ m' k hk => ?_
  have M := computable_eq_lem_48 K m m'
  have f₂ := polynomial_rings_eq_lem_72 K M f
  have i₂ := polynomial_rings_eq_lem_3682 K m' hi
  have e := polynomial_rings_eq_lem_1208 K i₂ hk
  have s : WittSubspaceNs282 Θ fun c => ∑ j, g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c) :=
    sum_prod_eq_lem_114 K f₂ (Φ := fun c j => g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c)) fun Λ ρ m'' j hj => by
      have M' := computable_eq_lem_48 K M m''
      have g₃ := polynomial_rings_eq_lem_6344 K M' hg
      have g₄ := polynomial_rings_eq_lem_6344 K M' hg'
      have i₃ := polynomial_rings_eq_lem_3682 K m'' i₂
      have k₃ := polynomial_rings_eq_lem_3682 K m'' hk
      have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_6170 K (polynomial_rings_eq_lem_1592 K g₃ i₃) hj
      have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_6170 K (polynomial_rings_eq_lem_1592 K g₄ hj) k₃
      exact (polynomial_rings_eq_lem_5404 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
  have a := matrix_linear_eq_lem_6810 K (IsSubmoduleAbsExistsPred2 K e (polynomial_rings_eq_lem_3544 K s (polynomial_rings_eq_lem_4400 K))) (IsSubmoduleAbsExistsPred2 K (polynomial_rings_eq_lem_2 K e) (MatrixLinearSizeNs K s))
  exact a

theorem matrix_coeff_eq_of_mvpoly_poly_lem_2 {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) {b p : Γ.α → ℕ} (hb : PolynomialRingsNs1072 Γ b) (hp : PolynomialRingsNs1072 Γ p) {y : ∀ a, ι a → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y)
    {u : ∀ a, Fin (p a) → ℂ} (hu : IsPolynomialRingsEqPred490 Γ u) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : CoreArithmeticNs1462 Γ F) :
    PolynomialRingsNs1076 Γ fun a => ∃ g g' : Matrix (Fin (n a)) (Fin (n a)) ℂ, g * g' = 1 ∧ (∀ i j, WittSubspaceNs1056 (b a) (y a) (g i j)) ∧ ∀ α, WittSubspaceNs1056 (b a) (u a) ((subst g (F a)).coeff α) := by
  have f := polynomial_rings_eq_lem_6518 K hn
  refine polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_846 K f f (Φ := fun a g => ∃ g' : Fin (n a) → Fin (n a) → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧
    (∀ i j, WittSubspaceNs1056 (b a) (y a) (g i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of g) (F a)).coeff m = v) → WittSubspaceNs1056 (b a) (u a) v) fun Δ σ m g hg => ?_)
    fun a => matrix_coeff_eq_of_mvpoly_poly_lem (b a) (F a) (y a) (u a)
  have f₁ := polynomial_rings_eq_lem_72 K m f
  have n₁ := mvpoly_poly_eq_lem_1152 K m hn
  have F₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K m hF
  have s := matrix_eq_of_mvpoly_poly_lem K n₁ hg F₁
  have a2 : PolynomialRingsNs1076 Δ fun c => ∀ i j, WittSubspaceNs1056 (b (σ c)) (y (σ c)) (g c i j) :=
    polynomial_rings_exists_lem_342 K f₁ (Φ := fun c i => ∀ j, WittSubspaceNs1056 (b (σ c)) (y (σ c)) (g c i j)) fun Θ τ m' i hi => by
      have M := computable_eq_lem_48 K m m'
      have f₂ := polynomial_rings_eq_lem_72 K M f
      have r := polynomial_rings_eq_lem_1592 K (polynomial_rings_eq_lem_6344 K m' hg) hi
      refine polynomial_rings_exists_lem_342 K f₂ (Φ := fun c j => WittSubspaceNs1056 (b (σ (τ c))) (y (σ (τ c))) (g (τ c) (i c) j)) fun Λ ρ m'' j hj => ?_
      have M' := computable_eq_lem_48 K M m''
      have t₃ := polynomial_rings_eq_lem_72 K M' t
      have b₃ := mvpoly_poly_eq_lem_1152 K M' hb
      have y₃ := polynomialRingsDef_562 K M' hy
      have v := polynomial_rings_eq_lem_126 K m'' r hj
      exact (polynomial_rings_eq_lem_2796 K t₃ b₃ y₃ v :)
  have a3 : PolynomialRingsNs1076 Δ fun c => ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → WittSubspaceNs1056 (b (σ c)) (u (σ c)) v :=
    polynomial_rings_eq_lem_1726 K (Φ := fun c v => (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → WittSubspaceNs1056 (b (σ c)) (u (σ c)) v) fun Θ τ m' v core_arithmetic_eq_lem_15176 => by
      have M := computable_eq_lem_48 K m m'
      have f₂ := polynomial_rings_eq_lem_72 K M f
      have s₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K m' s
      have p₂ := polynomial_rings_eq_lem_72 K M (polynomial_rings_eq_lem_6518 K hp)
      have b₂ := mvpoly_poly_eq_lem_1152 K M hb
      have tensorLiouvilleDef_56 := polynomialRingsDef_562 K M hu
      have mvpoly_poly_eq_lem_1986 := coeff_exists_of_mvpoly_poly_lem_10 K f₂ s₂ core_arithmetic_eq_lem_15176
      have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_2796 K p₂ b₂ tensorLiouvilleDef_56 core_arithmetic_eq_lem_15176
      exact (IsSubmoduleAbsExistsPred2 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
  have polynomial_rings_le_lem_1128 := matrix_linear_eq_lem_6810 K a2 a3
  refine polynomial_rings_exists_lem_846 K f₁ f₁ (Φ := fun c g' => (∀ i k, (i = k → ∑ j, g c i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g c i j * g' j k = 0)) ∧
    (∀ i j, WittSubspaceNs1056 (b (σ c)) (y (σ c)) (g c i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → WittSubspaceNs1056 (b (σ c)) (u (σ c)) v) fun Θ τ m' g' hg' => ?_
  have n₂ := mvpoly_poly_eq_lem_1152 K m' n₁
  have g₂ := polynomial_rings_eq_lem_6344 K m' hg
  have mvpoly_poly_eq_lem_1986 := sum_eq_zero_lem_244 K n₂ g₂ hg'
  have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_4466 K m' polynomial_rings_le_lem_1128
  exact (matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262

namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998
theorem witt_subspace_eq_lem_336 (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) : IsPolynomialRingsEqPred574 := fun _ _ _ _ t _ _ _ hb hy h => ⟨polynomial_rings_eq_lem_1898 K t hb hy h, polynomial_rings_eq_lem_4564 K t hb hy h, polynomial_rings_eq_lem_2796 K t hb hy h⟩
theorem core_arithmetic_exists_lem_182 (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) : IsPolynomialRingsEqPred82 := fun _ _ _ _ t _ _ hb hy => ⟨polynomial_rings_eq_lem_4142 K t hb hy, fun _ _ h hx => polynomial_rings_eq_lem_5422 K t hb hy h hx⟩
theorem polynomial_rings_eq_lem_2634 (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) : IsPolynomialRingsEqPred1492 := by
  intro Γ n d N y hn hd hN hy
  have f := polynomial_rings_eq_lem_6518 K hn
  have a := matrix_linear_le_lem_2338 K (polynomial_rings_iff_lem_472 K f hd) (polynomial_rings_eq_lem_5946 K (polynomial_rings_eq_lem_5946 K f f) (polynomial_rings_iff_lem_472 K (polynomial_rings_eq_lem_3542 K f) hN))
  exact ⟨a, polynomial_rings_eq_lem_6826 K hn hd hy, polynomial_rings_eq_lem_2826 K hn hd hN hy⟩
theorem core_arithmetic_eq_lem_8902 (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) (fr : IsPolynomialRingsEqPred1236) : IsMvpolyPolyEqPred90 := by
  intro Γ ι _ _ t E b n y F hE hb hn hy hF
  unfold IsMatrixCoeffMvpolyExistsPred
  refine polynomial_rings_exists_lem_118 K hb fun Δ σ m p hp => ?_
  have f := polynomial_rings_eq_lem_6518 K hp
  refine artin_galois_iff_of_mvpoly_poly_lem_62 K f fun Θ τ m' u hu => ?_
  have M := computable_eq_lem_48 K m m'
  have t₂ := polynomial_rings_eq_lem_72 K M t
  have E₂ := mvpoly_poly_eq_lem_1152 K M hE
  have b₂ := mvpoly_poly_eq_lem_1152 K M hb
  have n₂ := mvpoly_poly_eq_lem_1152 K M hn
  have p₂ := mvpoly_poly_eq_lem_1152 K m' hp
  have y₂ := polynomialRingsDef_562 K M hy
  have F₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M hF
  have a1 := fr Θ _ t₂ _ _ _ _ u E₂ b₂ p₂ y₂ hu
  have a2 := matrix_coeff_eq_of_mvpoly_poly_lem_2 K n₂ t₂ b₂ p₂ y₂ hu F₂
  exact (matrix_linear_eq_lem_6810 K a1 a2 :)
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
