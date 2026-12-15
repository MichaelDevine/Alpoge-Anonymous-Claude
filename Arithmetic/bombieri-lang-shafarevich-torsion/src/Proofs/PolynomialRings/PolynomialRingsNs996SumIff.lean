import Proofs.PolynomialRings.PolynomialRingsNs96WittSubspaceNs1102
import Proofs.PolynomialRings.PolynomialRingsNs918PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs996
open MvPolynomial PolynomialRingsNs2250.A PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918
section
variable (K : ArtinGaloisNs206) {Γ Δ Θ : CoreArithmeticNs2664} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {n : Γ.α → ℕ} {σ : Δ.α → Γ.α}
include K
theorem sum_iff_lem (s : ArtinGaloisNs82 Γ Δ σ) {τ : Θ.α → Δ.α} (t : ArtinGaloisNs82 Δ Θ τ) : ArtinGaloisNs82 Γ Θ fun b => σ (τ b) := polynomial_rings_eq_of_matrix_lem_166 K s t
theorem polynomial_rings_eq_lem_4420 (s : ArtinGaloisNs82 Γ Δ σ) {v : ∀ b, ι (σ b)} (h : PolynomialRingsNs280 Δ v) : ArtinGaloisNs82 (Γ.primeDef_258 ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ s).2.1 v h
theorem polynomial_rings_eq_lem_2716 (t : SchemesCurvesNs588 Γ ι) (h : PolynomialRingsNs1072 Γ n) : SchemesCurvesNs588 Γ fun a => Fin (n a) → Option (ι a) := ((K.core_arithmetic_eq_lem_18274 Γ _ ι n).2.2.1 ((K.core_arithmetic_eq_lem_18274 Γ ι ι n).2.2.1 t).1).2.1 h
theorem row {x : ∀ a, κ a × ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 (Γ.primeDef_258 κ) fun z i => x z.1 (z.2, i) := by
  have s := polynomial_rings_eq_lem_68 K (Γ.primeDef_258 κ) fun z => ι z.1
  exact (polynomial_rings_eq_lem_1446 K (sum_iff_lem K (polynomial_rings_eq_lem_68 K Γ κ) s) h (v := fun b => (b.1.2, b.2)) (coeffDef_30 K (coeffDef_22 K s (polynomial_rings_eq_lem_96 K Γ κ)) (polynomial_rings_eq_lem_96 K (Γ.primeDef_258 κ) fun z => ι z.1) :) :)
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ)
include t t'
theorem polynomial_rings_eq_lem_776 {P : ∀ a, κ a → CoreArithmeticNs226 (ι a)} (p : CoreArithmeticNs1462 (Γ.primeDef_258 κ) fun z => P z.1 z.2) : AbelianHeightsNs16 Γ fun a => {x | ∀ i, eval x (P a i) = 0} := by
  have s := IsMvpolyPolyLtPred22 K Γ ι
  have s' := polynomial_rings_eq_lem_68 K (Γ.polynomialRingsDef_562 ι) fun z => κ z.1
  have q := polynomial_rings_eq_lem_3520 K (polynomial_rings_eq_lem_4420 K (sum_iff_lem K s s') (polynomial_rings_eq_lem_96 K (Γ.polynomialRingsDef_562 ι) fun z => κ z.1)) p
  have x := polynomial_rings_eq_lem_934 K s' (artin_galois_eq_zero_lem K Γ ι)
  have y := polynomial_rings_eq_lem_6492 K (sum_iff_lem K s s') t
  have z := eq K (poly_eq_of_mvpoly_lem_20 K y q x) (absDef_12 K _)
  exact (polynomial_rings_eq_lem_2910 K (polynomial_rings_eq_lem_6492 K s t') z :)
theorem tot_deg_le_lem_108 (hn : PolynomialRingsNs1072 Γ n) (Φ : ∀ a, (κ a → CoreArithmeticNs226 (ι a)) → Prop)
    (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ P : ∀ b, κ (σ b) → CoreArithmeticNs226 (ι (σ b)), (CoreArithmeticNs1462 (Δ.primeDef_258 fun b => κ (σ b)) fun z => P z.1 z.2) → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (P b)) :
    PolynomialRingsNs1076 Γ fun a => ∃ P : κ a → CoreArithmeticNs226 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P := by
  have w := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ ι t).1 n hn).1
  have s := IsMvpolyPolyLtPred22 K Γ fun a => κ a × (Fin (n a) → Option (ι a))
  have s' := sum_iff_lem K s (polynomial_rings_eq_lem_68 K (Γ.polynomialRingsDef_562 fun a => κ a × (Fin (n a) → Option (ι a))) fun z => κ z.1)
  have x := row K (κ := fun z => κ z.1) (ι := fun z => Fin (n z.1) → Option (ι z.1)) (Γ := Γ.polynomialRingsDef_562 fun a => κ a × (Fin (n a) → Option (ι a))) (artin_galois_eq_zero_lem K Γ _)
  have q := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 _ _ (polynomial_rings_eq_lem_6492 K s' t)).1 _ (coeffDef_22 K s' hn)).2.1 _ x
  have r := h _ _ s (fun z k => mvpolyPolySumDef_2 fun u => z.2 (k, u)) q
  refine polynomial_rings_eq_lem_78 (norm_exists_lem_136 K (mvpolyPolyIdealDef_200 K t' (polynomial_rings_eq_lem_2716 K t hn)) r) fun a => ⟨fun ⟨P, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun k => (w a _).2 ⟨_, rfl⟩, e⟩⟩
  choose c hc using fun k => (w a (P k)).1 (d k)
  exact ⟨fun q => c q.1 q.2, (congrArg (Φ a) (_root_.funext hc)).mp e⟩
end

theorem polynomial_rings_prop_of_surj_lem : PolynomialRingsNs96.IsPolynomialRingsExistsPred184 := by
  intro K Γ ι _ _ t n hn
  refine ⟨fun Φ h => (K.bdd Γ ι t n hn).1 Φ (h _ _ (polynomial_rings_eq_lem_68 K Γ fun _ => ℕ) _ (polynomial_rings_eq_lem_96 K Γ fun _ => ℕ)), fun κ _ _ Φ t' => tot_deg_le_lem_108 K t t' hn Φ, fun U Φ u h => ?_⟩
  exact polynomial_rings_eq_lem_78 (tot_deg_le_lem_108 K t (artinGaloisDef_1050 K hn) hn (fun a A => Φ a {x ∈ U a | ∀ i, eval x (A i) = 0}) fun Δ σ s P p =>
    h Δ σ s (fun b => {x ∈ U (σ b) | ∀ i, eval x (P b i) = 0}) (matrix_linear_eq_lem_6810 K (pS K s u) (polynomial_rings_eq_lem_776 K (polynomial_rings_eq_lem_6492 K s t) (polynomial_rings_eq_lem_6492 K s (artinGaloisDef_1050 K hn)) (P := P) p) :)) fun a => ⟨fun ⟨_, ⟨A, d, e⟩, f⟩ => ⟨A, d, e ▸ f⟩, fun ⟨A, d, f⟩ => ⟨_, ⟨A, d, rfl⟩, f⟩⟩
end PolynomialRingsNs1080.PolynomialRingsNs996
