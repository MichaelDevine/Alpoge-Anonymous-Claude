import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveForm
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 PolynomialRingsNs2192
namespace CoreArithmeticNs3668
variable (K : ArtinGaloisNs206) (V : IsPolynomialRingsEqPred574) {Γ : CoreArithmeticNs2664} {J κ : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, Fintype (J a)] [∀ a, InjTypeclass (κ a)]
  {b c N : Γ.α → ℕ} {Y : ∀ a, J a → ℂ} {z Q : ∀ a, Fin (c a) → ℂ}
include K

theorem IsCoreArithmeticExistsPred526 {h : ∀ a, Fin (c a) → κ a → ℂ} {k : ∀ a, Fin (c a) → κ a}
    (hh : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) (hk : PolynomialRingsNs280 Γ k) : IsPolynomialRingsEqPred490 Γ fun a j => h a j (k a j) :=
  polynomial_rings_eq_lem_6780 K fun _ _ m _ hj => (polynomial_rings_eq_lem_1446 K m hh (coeffDef_30 K hj (complexAnalyticDef_4 K (coeffDef_22 K m hk :) hj :) :) :)

include V
theorem sum_eq_lem_2390 (t : SchemesCurvesNs588 Γ J) (hb : PolynomialRingsNs1072 Γ b) (hc : PolynomialRingsNs1072 Γ c) (hN : PolynomialRingsNs1072 Γ N) (hY : IsPolynomialRingsEqPred490 Γ Y) (hz : IsPolynomialRingsEqPred490 Γ z) (hQ : IsPolynomialRingsEqPred490 Γ Q) :
    PolynomialRingsNs1076 Γ fun a => (∀ j, Val (b a) (Y a) (Q a j)) ∧ (N a : ℂ) = ∑ j, z a j * Q a j := by
  have s1 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K hc) (Φ := fun a j => Val (b a) (Y a) (Q a j)) fun Δ σ m j hj =>
    (V Δ (fun e => J (σ e)) (polynomial_rings_eq_lem_6492 K m t) (fun e => b (σ e)) (fun e => Y (σ e)) (fun e => Q (σ e) (j e)) (mvpoly_poly_eq_lem_1152 K m hb)
      (polynomial_rings_eq_lem_934 K m hY :) (polynomial_rings_eq_lem_1446 K m hQ hj :)).1
  have s2 := eq K (mkPlacedTensor K hN) (matrix_linear_le_lem_2338 K (artinGaloisDef_1050 K hc) (core_arithmetic_le_lem_90 K hz hQ))
  exact matrix_linear_eq_lem_6810 K s1 s2

theorem sum_eq_lem_2244 (t : SchemesCurvesNs588 Γ J) (hb : PolynomialRingsNs1072 Γ b) (hc : PolynomialRingsNs1072 Γ c) (hY : IsPolynomialRingsEqPred490 Γ Y) (hz : IsPolynomialRingsEqPred490 Γ z) :
    PolynomialRingsNs1076 Γ fun a => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j :=
  polynomial_rings_exists_lem_116 K hb (Φ := fun a N => 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j)
    fun _ σ m N hN => matrix_linear_eq_lem_6810 K (norm_le_lem_1184 K (IsAbelianHeightsLePred24 1) hN :) (convexMeasureDef_152 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K m hc))
      (Φ := fun e Q => (∀ j, Val (b (σ e)) (Y (σ e)) (Q j)) ∧ (N e : ℂ) = ∑ j, z (σ e) j * Q j) fun _ _ m' _ hQ =>
        (sum_eq_lem_2390 K V (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t :) (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K m m') hb) (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K m m') hc) (mvpoly_poly_eq_lem_1152 K m' hN) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K m m') hY :)
          (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K m m') hz :) hQ :))
end CoreArithmeticNs3668

theorem core_arithmetic_eq_lem_1020 : ArtinGaloisNs206 → IsFinrankLePred56 → IsPolynomialRingsEqPred574 → IsPolynomialRingsEqPred924 := by
  intro K _ V Γ ι _ _ t κ _ _ b c y h h' u hb hc hy hh hh'
  refine polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_2716 K u hc) (Φ := fun a k => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ,
    (∀ j, Val (b a) (Sum.elim (y a) (Sum.elim (fun j => h a j (k j)) fun j => h' a j (k j))) (Q j)) ∧
      (N : ℂ) = ∑ j, h a j (k j) * Q j) fun Δ σ m k hk => ?_
  have f := artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K m hc)
  have z := CoreArithmeticNs3668.IsCoreArithmeticExistsPred526 K (h := fun e => h (σ e)) (polynomial_rings_eq_lem_934 K m hh :) hk
  have z' := CoreArithmeticNs3668.IsCoreArithmeticExistsPred526 K (h := fun e => h' (σ e)) (polynomial_rings_eq_lem_934 K m hh' :) hk
  have s := CoreArithmeticNs3668.sum_eq_lem_2244 K V (polynomial_rings_eq_lem_4506 K (polynomial_rings_eq_lem_6492 K m t) (polynomial_rings_eq_lem_4506 K f f)) (mvpoly_poly_eq_lem_1152 K m hb) (mvpoly_poly_eq_lem_1152 K m hc)
    (derivCoeffSumDef K (polynomial_rings_eq_lem_6492 K m t) (polynomial_rings_eq_lem_934 K m hy :) (derivCoeffSumDef K f z z')) z
  exact s

end SmoothHypersurfaces.EffectiveForm
