import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs692PolynomialRings1072

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
attribute [local irreducible] IsSumExistsPred2 mvpolyPolyMvpolyDef ArtinGaloisNs1088 CoreArithmeticNs1462 WittSubspaceNs282 PolynomialRingsNs1076 PolynomialRingsNs280 SchemesCurvesNs588 ArtinGaloisNs82

theorem PolynomialRingsNs692.polynomial_rings_prop_lem_2012 (K : ArtinGaloisNs206) (supp_coeff_eq_lem_2 : IsMvpolyPolyCoeffEqZeroPred) {Γ : CoreArithmeticNs2664} {J : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, Fintype (J a)] (t : SchemesCurvesNs588 Γ J) {N b : Γ.α → ℕ} (hN : PolynomialRingsNs1072 Γ N) (hb : PolynomialRingsNs1072 Γ b)
    (Φ : ∀ a, (J a → CombinatoricsGraphNs8 (N a) ℂ) → Prop) (h : ∀ Δ σ (q : ∀ z, J (σ z) → CombinatoricsGraphNs8 (N (σ z)) ℂ), ArtinGaloisNs82 Γ Δ σ → CombinatoricsGraphNs812 Δ q → PolynomialRingsNs1076 Δ fun z => Φ (σ z) (q z)) :
    PolynomialRingsNs1076 Γ fun a => ∀ g : J a → CombinatoricsGraphNs8 (N a) ℂ, (∀ l, (g l).IsHomogeneous (b a)) → Φ a g := by
  have s := supp_coeff_eq_lem_2.2.2 Γ J t N b (fun a q => (∀ l, (q l).IsHomogeneous (b a)) ∧ ¬ Φ a q) hN hb fun Δ σ q m hq =>
    matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K m t) (Φ := fun z l => (q z l).IsHomogeneous (b (σ z))) fun Θ τ m' l hl =>
      ((supp_coeff_eq_lem_2.1 Θ (fun z => Fin (N (σ (τ z)))) (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K m m') hN) :)).2 (fun _ => Set.univ) (fun z => q (τ z) (l z)) (fun z => b (σ (τ z))) (PolynomialRingsNs692.mvpoly_poly_abs_mem_lem_22 K Θ)
        (PolynomialRingsNs692.polynomialRingsDef_1072 K m' (G := q) hq hl :) (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K m m') hb :)).2.2.1) (matrix_linear_not_lem K (h Δ σ q m hq))
  exact polynomial_rings_eq_lem_78 (matrix_linear_not_lem K s) fun a => ⟨fun H ⟨q, _, u, v⟩ => v (H q u), fun H g u => by_contra fun v => H ⟨g, fun l => (u l).totalDegree_le, u, v⟩⟩

section
variable (K : ArtinGaloisNs206) (supp_coeff_eq_lem_2 : IsMvpolyPolyCoeffEqZeroPred) (pf : IsMvpolyPolyEqPred120) {Γ : CoreArithmeticNs2664} {J : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, Fintype (J a)] (t : SchemesCurvesNs588 Γ J) {N c d e : Γ.α → ℕ}
  {G : ∀ a, J a → CombinatoricsGraphNs8 (N a) ℂ} (hN : PolynomialRingsNs1072 Γ N) (hG : CombinatoricsGraphNs812 Γ G)
include K t hN hG
include supp_coeff_eq_lem_2 in
theorem PolynomialRingsNs692.polynomial_rings_eq_lem_28 {J' : Γ.α → Type} [∀ a, InjTypeclass (J' a)] [∀ a, Fintype (J' a)] (t' : SchemesCurvesNs588 Γ J') (H : ∀ a, J' a → CombinatoricsGraphNs8 (N a) ℂ) (hH : CombinatoricsGraphNs812 Γ H) (he : PolynomialRingsNs1072 Γ e) :
    PolynomialRingsNs1076 Γ fun a => ∀ j, IsSumExistsPred2 Set.univ (e a) (H a) (G a j) := by
  have m := polynomial_rings_eq_lem_68 K Γ J
  have a1 := supp_coeff_eq_lem_2.2.1 (Γ.primeDef_258 J) (fun z => J' z.1) (polynomial_rings_eq_lem_6492 K m t') (fun z => N z.1) (fun z => H z.1) (mvpoly_poly_eq_lem_1152 K m hN) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K m (G := H) hH :) (fun _ => Set.univ) (fun z => e z.1)
    (fun z => G z.1 z.2) (PolynomialRingsNs692.mvpoly_poly_abs_mem_lem_22 K _) (mvpoly_poly_eq_lem_1152 K m he) hG
  exact (polynomial_rings_eq_lem_2910 K t a1 :)
include supp_coeff_eq_lem_2 pf in
theorem PolynomialRingsNs692.primeZmodDef_38 (hc : PolynomialRingsNs1072 Γ c) (hd : PolynomialRingsNs1072 Γ d) (he : PolynomialRingsNs1072 Γ e) {x : ∀ a, Fin (N a) → ℂ} {ι : ∀ a, Fin (c a) → J a} {κ : ∀ a, Fin (c a) → Fin (N a)} (hx : IsPolynomialRingsEqPred490 Γ x) (hι : PolynomialRingsNs280 Γ ι)
    (hκ : PolynomialRingsNs280 Γ κ) : PolynomialRingsNs1076 Γ fun a => eval (x a) (mvpolyPolyMvpolyDef (G a) (ι a) (κ a)) ≠ 0 ∧ ∀ j, IsSumExistsPred2 Set.univ (e a + d a)
      (Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) (G a j) := by
  have y := artinGaloisDef_1050 K hN
  have d1 := PolynomialRingsNs692.derivDef_48 K (J := J) (coeffDef_30 K hι hκ)
  have p1 := PolynomialRingsNs692.polynomial_rings_eq_lem_2434 K (G := fun a => artinGaloisDef_1548 (c a) (G a)) ((pf.2 Γ J t N G hN hG).2 c hc) d1
  have p2 := polynomial_rings_ne_zero_lem_12 K (poly_eq_of_mvpoly_lem_20 K (x := x) y p1 hx)
  have s1 : CombinatoricsGraphNs812 Γ fun a => G a ∘ ι a := (PolynomialRingsNs692.IsCoreArithmeticExistsPred526 K (G := G) hG hι :)
  have s2 : CombinatoricsGraphNs812 Γ fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : CombinatoricsGraphNs8 (N a) ℂ) := (PolynomialRingsNs692.matrix_linear_eq_lem_3254 K (x := x) he hx :)
  have a1 := (pf.1 Γ (fun a => Fin (N a)) y).2.2.2.2 (fun a => Fin (c a)) (fun a => G a ∘ ι a) (artinGaloisDef_1050 K hc) s1
  have a2 := a1.2.2.2 (fun a => Fin (e a) → Fin (N a)) (fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : CombinatoricsGraphNs8 (N a) ℂ)) s2
  have y2 := polynomial_rings_eq_lem_4506 K (artinGaloisDef_1050 K hc) (polynomial_rings_eq_lem_2716 K y he)
  have a3 := PolynomialRingsNs692.polynomial_rings_eq_lem_28 K supp_coeff_eq_lem_2 t hN hG y2 (fun a => Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) a2 (polynomial_rings_eq_lem_2428 K he hd)
  exact polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K p2 a3) fun a => and_congr (by rw [artinGaloisDef_1548, Sum.elim_inr]) Iff.rfl
include supp_coeff_eq_lem_2 pf in
theorem PolynomialRingsNs692.has_deriv_deriv_eq_lem_10 (hc : PolynomialRingsNs1072 Γ c) (hd : PolynomialRingsNs1072 Γ d) (he : PolynomialRingsNs1072 Γ e) : PolynomialRingsNs1076 Γ fun z => IsProdExistsPred14 (c z) (d z) (e z) (G z) := by
  have y := artinGaloisDef_1050 K hN
  refine PolynomialRingsNs692.polynomial_rings_mem_lem_360 K y (S := fun a => {x | ArtinGaloisNs1088 (G a) x}) (pf.2 Γ J t N G hN hG).1 (Φ := fun a x => ∃ (ι : Fin (c a) → J a) (κ : Fin (c a) → Fin (N a)), eval x (mvpolyPolyMvpolyDef (G a) ι κ) ≠ 0 ∧ ∀ j, IsSumExistsPred2 Set.univ (e a + d a)
    (Sum.elim (G a ∘ ι) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x (w i)))) (G a j)) fun Δ σ m x hx => ?_
  refine PolynomialRingsNs692.IsMvpolyPolyMvpolyLePred2 K (polynomial_rings_eq_lem_6492 K m (polynomial_rings_eq_lem_2716 K t hc)) fun Θ τ m₁ ι hι => PolynomialRingsNs692.IsMvpolyPolyMvpolyLePred2 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m₁) (polynomial_rings_eq_lem_2716 K y hc)) fun Ξ ρ m₂ κ hκ => ?_
  have M := computable_eq_lem_48 K (computable_eq_lem_48 K m m₁) m₂
  have core_arithmetic_le_lem_5742 := polynomial_rings_eq_lem_934 K (x := x) (computable_eq_lem_48 K m₁ m₂) hx
  have core_arithmetic_le_lem_2850 := coeffDef_22 K m₂ hι
  have g2 := PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K M (G := G) hG
  exact (PolynomialRingsNs692.primeZmodDef_38 K supp_coeff_eq_lem_2 pf (polynomial_rings_eq_lem_6492 K M t) (G := fun z => G (σ (τ (ρ z)))) (mvpoly_poly_eq_lem_1152 K M hN) g2 (mvpoly_poly_eq_lem_1152 K M hc) (mvpoly_poly_eq_lem_1152 K M hd) (mvpoly_poly_eq_lem_1152 K M he) (x := fun z => x (τ (ρ z))) core_arithmetic_le_lem_5742 core_arithmetic_le_lem_2850 hκ :)
include supp_coeff_eq_lem_2 pf in
theorem PolynomialRingsNs692.matrix_linear_prop_lem_2132 (hd : PolynomialRingsNs1072 Γ d) (he : PolynomialRingsNs1072 Γ e) : PolynomialRingsNs1076 Γ fun z => IsSumExistsPred10 (d z) (e z) (G z) := by
  have y := artinGaloisDef_1050 K hN
  have s := (pf.2 Γ J t N G hN hG).1
  have a1 := PolynomialRingsNs692.polynomial_rings_prop_lem_2012 K supp_coeff_eq_lem_2 y hN (polynomial_rings_eq_lem_2428 K he (IsAbelianHeightsLePred24 1)) (fun a g => (∀ x, ArtinGaloisNs1088 (G a) x → ∀ l l', x l' ^ e a * eval x (g l) = x l ^ e a * eval x (g l')) →
    ∃ f : Fin (N a) → ℂ, ∀ x, ArtinGaloisNs1088 (G a) x → ∀ l, eval x (g l) = x l ^ e a * ∑ i, f i * x i) fun Δ σ q m hq =>
      (PolynomialRingsNs692.matrix_linear_prop_of_mvpoly_poly_lem_16 K (S := fun z => {x | ArtinGaloisNs1088 (G (σ z)) x}) (polynomial_rings_eq_lem_6492 K m y) (pS K m (S := fun a => {x | ArtinGaloisNs1088 (G a) x}) s) (mvpoly_poly_eq_lem_1152 K m he) (g := q) hq :)
  have a2 := PolynomialRingsNs692.polynomial_rings_prop_lem_2012 K supp_coeff_eq_lem_2 (polynomial_rings_eq_lem_2682 K Γ) hN hd (fun a g => (∀ x, ArtinGaloisNs1088 (G a) x → eval x (g ()) = 0) → IsSumExistsPred2 Set.univ 0 (G a) (g ())) fun Δ σ q m hq => by
    have q0 := PolynomialRingsNs692.polynomial_rings_eq_lem_2434 K (G := q) hq (supp_coeff_eq_lem_16 Δ ())
    have mvpoly_poly_eq_lem_1986 := PolynomialRingsNs692.matrix_det_eq_lem_252 K (S := fun z => {x | ArtinGaloisNs1088 (G (σ z)) x}) (polynomial_rings_eq_lem_6492 K m y) (pS K m (S := fun a => {x | ArtinGaloisNs1088 (G a) x}) s) q0
    have polynomial_rings_eq_lem_4406 := supp_coeff_eq_lem_2.2.1 Δ (fun z => J (σ z)) (polynomial_rings_eq_lem_6492 K m t) (fun z => N (σ z)) (fun z => G (σ z)) (mvpoly_poly_eq_lem_1152 K m hN) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K m (G := G) hG :) (fun _ => Set.univ) (fun _ => 0)
      (fun z => q z ()) (PolynomialRingsNs692.mvpoly_poly_abs_mem_lem_22 K Δ) (IsAbelianHeightsLePred24 0) q0
    exact (IsSubmoduleAbsExistsPred2 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
  have a0 := PolynomialRingsNs692.artin_galois_le_of_submodule_sum_lem K y (S := fun a => {x | ArtinGaloisNs1088 (G a) x}) s
  exact polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K a0 (matrix_linear_eq_lem_6810 K a1 a2)) fun a => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H g u => H (g ()) (u ()), fun H g u => H (fun _ => g) fun _ => u⟩)
end

theorem polynomial_rings_eq_lem_2528 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsEqPred96 := fun f supp_coeff_eq_lem_2 pf _ _ _ _ t _ _ hN hG _ _ _ hc hd he =>
  ⟨PolynomialRingsNs692.has_deriv_deriv_eq_lem_10 f.toArtinGaloisNs206 supp_coeff_eq_lem_2 pf t hN hG hc hd he, PolynomialRingsNs692.matrix_linear_prop_lem_2132 f.toArtinGaloisNs206 supp_coeff_eq_lem_2 pf t hN hG hd he⟩

end ProjectiveVarieties.E
