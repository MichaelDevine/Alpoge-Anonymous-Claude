module
public import Proofs.CoreArithmetic.CoreArithmeticNs562Lam
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)


namespace PolynomialRingsNs112

theorem core_arithmetic_eq_lem_5924 (q : ℕ) (x y : 𝓞 L) : zmodDef_370 b q (x - y) = zmodDef_370 b q x - zmodDef_370 b q y := by
  simpa [ideal_iff_lem_4 b] using (coreArithmeticDef_320 b q).map_sub x y

theorem combinatorics_graph_eq_lem_5852 (q : ℕ) (x y : 𝓞 L) :
    zmodDef_370 b q x = zmodDef_370 b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← combinatorics_graph_eq_lem_5302 b, core_arithmetic_eq_lem_5924, sub_eq_zero]

theorem ideal_mem_lem_112 (q : ℕ) [NeZero q] (r : convexMeasureDef_696 D q) (ρ : 𝓞 L) :
    core_arithmetic_iff_lem_206 b r + ρ - core_arithmetic_iff_lem_206 b (r + zmodDef_370 b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← combinatorics_graph_eq_lem_5302 b, core_arithmetic_eq_lem_5924, combinatorics_graph_eq_lem_3650 b, zmod_eq_lem_198 b, zmod_eq_lem_198 b, sub_self]

def polynomial_rings_ne_zero_of_card_lem (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : convexMeasureDef_696 D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (ideal_mem_lem_112 (b := b) q r ρ)).choose

theorem core_arithmetic_eq_lem_23584 (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : convexMeasureDef_696 D q) :
    polynomial_rings_ne_zero_of_card_lem b q ρ r * (q : 𝓞 L) = core_arithmetic_iff_lem_206 b r + ρ - core_arithmetic_iff_lem_206 b (r + zmodDef_370 b q ρ) :=
  (Ideal.mem_span_singleton'.1 (ideal_mem_lem_112 (b := b) q r ρ)).choose_spec

def coreArithmeticDef_2178 (ρ ζ : 𝓞 L) : convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀ ≃ convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (zmodDef_370 b G.PolynomialRingsNs134 ρ))
    fun r => Equiv.addRight (zmodDef_370 b G.B₀ (ζ + (G.R' : 𝓞 L) * G.artinGaloisDef_44 * polynomial_rings_ne_zero_of_card_lem b G.PolynomialRingsNs134 ρ r))

theorem core_arithmetic_eq_lem_10974 (ρ ζ l : 𝓞 L) (p : convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀) :
    zmodDef_370 b (G.M 0) (l + G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b (coreArithmeticDef_2178 G ρ ζ p).1 + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (coreArithmeticDef_2178 G ρ ζ p).2) =
      zmodDef_370 b (G.M 0) (l + G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b p.1 + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b p.2) +
        zmodDef_370 b (G.M 0) (ρ * G.artinGaloisDef_44 + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [coreArithmeticDef_2178, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := polynomial_rings_ne_zero_of_card_lem b G.PolynomialRingsNs134 ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.artinGaloisDef_44 * κ
  have h1 := core_arithmetic_eq_lem_23584 (b := b) G.PolynomialRingsNs134 ρ r
  have h2 : core_arithmetic_iff_lem_206 b (z + zmodDef_370 b G.B₀ w) - (core_arithmetic_iff_lem_206 b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← combinatorics_graph_eq_lem_5852 (b := b), zmod_eq_lem_198 b, combinatorics_graph_eq_lem_3650 b _ (core_arithmetic_iff_lem_206 b z) w, zmod_eq_lem_198 b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.PolynomialRingsNs134 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [CoreArithmeticNs3528.PolynomialRingsNs134, CoreArithmeticNs3528.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [CoreArithmeticNs3528.M, CoreArithmeticNs3528.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← combinatorics_graph_eq_lem_3650 b, combinatorics_graph_eq_lem_5852 (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.artinGaloisDef_44 * h1

end PolynomialRingsNs112

open PolynomialRingsNs112 in
theorem core_arithmetic_mem_of_ideal_lem_8 {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → convexMeasureDef_696 D (G.M 0))) :
    card_abs_prod_le_lem (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      card_abs_prod_le_lem (fun ω => (fun j : Fin G.N => top G j ω + zmodDef_370 b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ h_norm_le_hyp_2 using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k))).prodCongr
    ((Equiv.refl (convexMeasureDef_696 D G.B₀)).prodCongr ((Equiv.refl (convexMeasureDef_696 D G.PolynomialRingsNs134)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => coreArithmeticDef_2178 G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) × convexMeasureDef_696 D G.B₀ × convexMeasureDef_696 D G.PolynomialRingsNs134 ×
      (Fin G.N → convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀) → Fin G.N → convexMeasureDef_696 D (G.M 0) := fun y j =>
    zmodDef_370 b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * core_arithmetic_iff_lem_206 b (y.1 k)) +
      G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b (y.2.2.2 j).1 + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have h_step_hyp_39738 : ∀ y, F (Φ y) = fun j => F y j + zmodDef_370 b (G.M 0) (t j) := by
    intro y; funext j
    rw [← h_norm_le_hyp_2 j]
    exact core_arithmetic_eq_lem_10974 G _ _ _ _
  have hU : MatrixLinearNs1134 Y := G.deriv_norm_eventually_lem
  have hU' : MatrixLinearNs1134 fun ω => Φ (Y ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU Φ
  have e1 := ConvexMeasureNs72.convex_measure_eq_lem_3454 hU (fun y => F y ∈ S')
  have e2 := ConvexMeasureNs72.convex_measure_eq_lem_3454 hU' (fun y => F y ∈ S')
  have l1 : card_abs_prod_le_lem (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = card_abs_prod_le_lem (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have sqrtNormIntegralDef : card_abs_prod_le_lem (fun ω => (fun j : Fin G.N => top G j ω + zmodDef_370 b (G.M 0) (t j)) ∈ S') =
      card_abs_prod_le_lem (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [h_step_hyp_39738]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans sqrtNormIntegralDef.symm))

end AnalyticZeroFree.Field.CoreArithmeticNs562
