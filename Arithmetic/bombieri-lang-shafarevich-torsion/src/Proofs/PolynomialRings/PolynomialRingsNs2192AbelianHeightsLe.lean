import Proofs.PolynomialRings.PolynomialRingsNs918PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918

variable (K : ArtinGaloisNs206) {Γ Δ Θ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)]
  {n n' : Γ.α → ℕ} {x : ∀ a, ι a → ℂ} {F : Γ.α → ℂ}

theorem IsAbelianHeightsLePred24 (c : ℕ) : PolynomialRingsNs1072 Γ fun _ => c := supp_coeff_eq_lem_16 Γ c
include K
theorem computable_eq_lem_48 (m : ArtinGaloisNs82 Γ Δ σ) (m' : ArtinGaloisNs82 Δ Θ τ) : ArtinGaloisNs82 Γ Θ fun c => σ (τ c) := polynomial_rings_eq_of_matrix_lem_166 K m m'
theorem mvpoly_poly_eq_lem_1152 (m : ArtinGaloisNs82 Γ Δ σ) (h : PolynomialRingsNs1072 Γ n) : PolynomialRingsNs1072 Δ fun b => n (σ b) := (coeffDef_22 K m h :)
theorem polynomial_rings_eq_lem_4506 (h : SchemesCurvesNs588 Γ ι) (h' : SchemesCurvesNs588 Γ κ) : SchemesCurvesNs588 Γ fun a => ι a ⊕ κ a := (((K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem polynomial_rings_eq_lem_7340 (h : SchemesCurvesNs588 Γ ι) : SchemesCurvesNs588 Γ fun a => Option (ι a) := ((K.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.1 h).1
theorem polynomial_rings_eq_lem_2716 (t : SchemesCurvesNs588 Γ ι) (hn : PolynomialRingsNs1072 Γ n) : SchemesCurvesNs588 Γ fun a => Fin (n a) → ι a := ((K.core_arithmetic_eq_lem_18274 Γ ι ι n).2.2.1 t).2.1 hn
theorem polynomial_rings_eq_lem_5398 {v : ∀ a, ι a × κ a} (h : PolynomialRingsNs280 Γ v) : (PolynomialRingsNs280 Γ fun a => (v a).1) ∧ PolynomialRingsNs280 Γ fun a => (v a).2 :=
  ((K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.2.2.1 _).1 h
theorem complexAnalyticDef_4 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (hw : PolynomialRingsNs280 Γ w) (hi : PolynomialRingsNs280 Γ i) : PolynomialRingsNs280 Γ fun a => w a (i a) :=
  (K.core_arithmetic_eq_lem_18274 Γ ι (fun _ => Unit) n).2.2.2.2.2.1 w i hw hi
theorem polynomial_rings_eq_lem_6780 (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun b => x (σ b) (i b)) : IsPolynomialRingsEqPred490 Γ x :=
  h _ _ (polynomial_rings_eq_lem_68 K Γ ι) _ (polynomial_rings_eq_lem_96 K Γ ι)
theorem polynomial_rings_ne_zero_lem_414 {p : ∀ a, κ a × ι a → ℂ} {r : ∀ a, κ a} (hp : IsPolynomialRingsEqPred490 Γ p) (hr : PolynomialRingsNs280 Γ r) : IsPolynomialRingsEqPred490 Γ fun a k => p a (r a, k) :=
  polynomial_rings_eq_lem_6780 K fun _ _ m _ hi => polynomial_rings_eq_lem_1446 K m hp (coeffDef_30 K (coeffDef_22 K m hr) hi)
theorem polynomial_rings_ne_zero_lem_12 (h : WittSubspaceNs282 Γ F) : PolynomialRingsNs1076 Γ fun a => F a ≠ 0 := matrix_linear_not_lem K (eq K h (absDef_12 K Γ))
theorem polynomial_rings_eq_lem_4660 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ n') : PolynomialRingsNs1072 Γ fun a => n a ^ n' a := (K.num.1 Γ n n' h h').2.1
theorem mkPlacedTensor (h : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => (n a : ℂ) :=
  polynomial_rings_eq_lem_5966 (K.core_arithmetic_eq_lem_20320.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1) fun a => (Int.cast_natCast (n a)).symm
theorem submoduleDef_8 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 (Γ.polynomialRingsDef_562 fun _ => Unit) fun z => z.2 () :=
  (core_arithmetic_eq_lem_4396 K (artin_galois_eq_zero_lem K Γ fun _ => Unit) (supp_coeff_eq_lem_16 (Γ.polynomialRingsDef_562 fun _ => Unit) ()) :)
theorem polynomial_rings_exists_lem_116 (hn : PolynomialRingsNs1072 Γ n) {Φ : Γ.α → ℕ → Prop}
    (h : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ m : Δ.α → ℕ, PolynomialRingsNs1072 Δ m → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (m b)) :
    PolynomialRingsNs1076 Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ (fun _ => Unit) (polynomial_rings_eq_lem_2682 K Γ) n hn).1 Φ
    (h (Γ.primeDef_258 fun _ => ℕ) Sigma.fst (polynomial_rings_eq_lem_68 K Γ fun _ => ℕ) (fun z => z.2) (polynomial_rings_eq_lem_96 K Γ fun _ => ℕ))
theorem wittSubspaceDef_1026 {Φ : Γ.α → ℂ → Prop}
    (h : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ c : Δ.α → ℂ, WittSubspaceNs282 Δ c → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (c b)) :
    PolynomialRingsNs1076 Γ fun a => ∃ c, Φ a c :=
  polynomial_rings_eq_lem_78 (norm_exists_lem_136 K (polynomial_rings_eq_lem_2682 K Γ) (P := fun z => Φ z.1 (z.2 ()))
    (h (Γ.polynomialRingsDef_562 fun _ => Unit) Sigma.fst (IsMvpolyPolyLtPred22 K Γ fun _ => Unit) (fun z => z.2 ()) (submoduleDef_8 K Γ)))
    fun _ => ⟨fun ⟨c, h⟩ => ⟨fun _ => c, h⟩, fun ⟨x, h⟩ => ⟨x (), h⟩⟩

variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem IsIntegralExistsPred {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b)) :
    PolynomialRingsNs1076 Γ fun a => ∀ x, Φ a x :=
  polynomial_rings_exists_lem_538 K t (P := fun z => Φ z.1 z.2) (h _ _ (IsMvpolyPolyLtPred22 K Γ ι) _ (artin_galois_eq_zero_lem K Γ ι))
theorem convexMeasureDef_152 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b)) :
    PolynomialRingsNs1076 Γ fun a => ∃ x, Φ a x :=
  norm_exists_lem_136 K t (P := fun z => Φ z.1 z.2) (h _ _ (IsMvpolyPolyLtPred22 K Γ ι) _ (artin_galois_eq_zero_lem K Γ ι))
theorem polynomial_rings_eq_lem_3548 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (i b)) :
    PolynomialRingsNs1076 Γ fun a => ∀ i, Φ a i :=
  polynomial_rings_eq_lem_2910 K t (P := fun z => Φ z.1 z.2) (h _ _ (polynomial_rings_eq_lem_68 K Γ ι) _ (polynomial_rings_eq_lem_96 K Γ ι))
theorem derivCoeffSumDef {z : ∀ a, κ a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) (hz : IsPolynomialRingsEqPred490 Γ z) : IsPolynomialRingsEqPred490 Γ fun a => Sum.elim (x a) (z a) :=
  (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x hx).2.2.2.1 κ z hz
theorem polynomial_rings_eq_lem_1552 (hx : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x hx).2.2.1
theorem polynomial_rings_eq_lem_5970 (hx : IsPolynomialRingsEqPred490 Γ x) (hu : WittSubspaceNs282 Γ F) : IsPolynomialRingsEqPred490 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  have s := ad K (polynomial_rings_eq_lem_1552 K t hx) (core_arithmetic_le_lem_90 K (mvpolyPolyIdealDef_116 K (polynomial_rings_eq_lem_68 K Γ fun a => Option (ι a)) (mvpoly_poly_ideal_mem_lem_34 K hu (lin_indep_iff_of_mvpoly_poly_lem K Γ)))
    (polynomial_rings_eq_lem_1552 K t (x := fun _ _ => 0) (absDef_12 K _)))
  exact polynomial_rings_eq_lem_5966 s (by rintro ⟨a, _ | i⟩ <;> simp)

end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
