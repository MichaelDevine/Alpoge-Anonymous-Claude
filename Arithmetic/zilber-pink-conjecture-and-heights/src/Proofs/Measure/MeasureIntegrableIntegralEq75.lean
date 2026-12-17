module

public import Proofs.General.AuxModule28
public import Proofs.General.AuxModule7
public import Proofs.Measure.MeasurableMeasureIntegrable61
import Proofs.Measure.MeasurableMeasureIntegral88
import Proofs.Measure.MeasureIntegrableIntegral56
import Proofs.Convex.ConvexMeasurableMeasureLe3

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs5595
open aux_sym_10020
universe u

theorem aux_eq_lem_410 (p q r : ℝ) :
    (measureProdDef p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  rw [measureProdDef, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun z : ℝ × ℝ => (p * z.1, q * z.1 + r * z.2)) = (fun z => p * z) ∘ Prod.fst
      from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem integral_lem_22 {K : Type} [Field K] {M : aux_sym_3844.{u} K} (hm : M.aux_sym_127 = 1) (y : M.F)
    {y' : M.F} (h0 : y'.aux_sym_181 = 0) (ϑ : ℝ) :
    aux_sym_1282 (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y)
      (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂aux_sym_6440.aux_decl_825 y y' := by
  have hX : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (aux_sym_6440.aux_decl_825 y y') :=
    (aux_sym_6440.integrable_lem_87 y y').sub (aux_sym_6440.integrable_lem_50 y y')
  have pt : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) = fun p => p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 :=
    by
    funext p; rw [max_def, max_def]; split_ifs <;> linarith
  rw [integral_lem_16 hm, pt, integral_add (f := fun p : ℝ × ℝ => p.2 + ϑ)
    ((aux_sym_6440.integrable_lem_50 y y').add (integrable_const ϑ))
    (AuxNs3710.integrable_lem_31 hX ϑ), integral_add (aux_sym_6440.integrable_lem_50 y y') (integrable_const ϑ),
    ← aux_sym_6440.integral_eq_lem_87 y y', h0, integral_const, aux_sym_6440.aux_eq_lem_11026, aux_sym_3844.aux_sym_10508, hm]
  simp

variable {N : Type} [AuxClass N] [DecidableEq N] {K : Type} [Field K] {M : aux_sym_3844.{u} K}
  {Q : aux_sym_1917 N → Prop} {F : aux_sym_1917 N → M.F} (h : AuxNs1559 Q F) {I : Finset N} {x x' : aux_sym_1917 N}
include h

theorem norm_eq_lem_35 (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    ∃ q r, aux_sym_6440.aux_decl_825 (F x) (F x') = measureProdDef x.norm q r ∧
      aux_sym_1917.integralFinsetDef I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have hA := hc.1.norm_eq_lem_3
  obtain ⟨-, h2, h3⟩ := AuxNs640.aux_eq_lem_8572 (hA ▸ sq_nonneg _)
    (hc.2.1.norm_eq_lem_3 ▸ sq_nonneg _) (aux_sym_1917.aux_le_lem_9773 hc.1 hc.2.1)
  rw [← hA, Real.sqrt_sq (aux_sym_1917.norm_le_lem_4 x)] at h2 h3
  refine ⟨_, _, aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b =>
    (aux_eq_lem_11806 _ _ _ a b).trans (h I x x' hx hx' hc _ _ _ hA h2 h3 a b).symm, ?_⟩
  linear_combination aux_sym_1917.aux_eq_lem_11929 hc.1 hc.2.1 + 2 * h2 - hA - h3

theorem aux_lem_575 (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    dist (F x) (F x') = aux_sym_1917.integralFinsetDef I x x' := by
  obtain ⟨q, r, hl, hd⟩ := norm_eq_lem_35 h hx hx' hc
  rw [← sq_eq_sq₀ dist_nonneg (show 0 ≤ aux_sym_1917.integralFinsetDef I x x' from Real.sqrt_nonneg _), aux_sym_6440.aux_sym_4449,
    hl, integral_eq_lem_6, hd]

theorem norm_eq_lem_133 (hx : Q x) (hI : x.AuxNs6217 I) :
    (F x).aux_decl_3 = (gaussianReal 0 1).map fun z => x.norm * z := by
  have hc := hI.aux_lem_26652 one_pos one_pos
  rw [aux_sym_1917.aux_eq_lem_15952] at hc
  obtain ⟨q, r, hl, -⟩ := norm_eq_lem_35 h hx hx hc
  rw [aux_sym_6440.aux_decl_3, hl, aux_eq_lem_410]

theorem aux_sym_5814 (hx : Q x) (hI : x.AuxNs6217 I) : (F x).aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_sym_181, norm_eq_lem_133 h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem aux_sym_4301 (hx : Q x) (hI : x.AuxNs6217 I) : aux_sym_2804 (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_1917.norm_le_lem_4 x), aux_sym_6440.integral_eq_lem_94, norm_eq_lem_133 h hx hI,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem aux_eq_lem_13720 (hx : Q x) (hI : x.AuxNs6217 I) (b : ℝ) :
    aux_sym_3844.aux_sym_6360 ((F x).step b) = auxDef_3573 x.norm b := by
  rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_3850, norm_eq_lem_133 h hx hI, AuxNs4004.aux_eq_lem_8694]

theorem aux_sym_7334 (h₀ : Q aux_sym_1917.aux_sym_256) : F aux_sym_1917.aux_sym_256 = 0 := by
  exact aux_iff_lem_479.1 ((aux_sym_4301 h h₀ (aux_sym_1917.aux_lem_14245 (I := ∅))).trans aux_sym_1917.norm_eq_zero_lem_5)

theorem aux_sym_4277 (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    aux_sym_6129 (F x) (F x') = aux_sym_1917.aux_sym_4755 I x x' := by
  rw [aux_sym_6129, aux_sym_4301 h hx hc.1, aux_sym_4301 h hx' hc.2.1, aux_lem_575 h hx hx' hc, aux_sym_1917.aux_eq_lem_11929 hc.1 hc.2.1,
    hc.1.norm_eq_lem_3, hc.2.1.norm_eq_lem_3]
  ring

theorem aux_sym_4900 (hQ : AuxNs3830 Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) :
    F (x.aux_sym_226 ξ) = ξ • F x := by
  obtain ⟨J, aux_sym_5952⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hc := aux_sym_5952.aux_lem_26652 pos one_pos
  have d := aux_sym_5952.norm_eq_lem_123 pos one_pos
  rw [aux_sym_1917.aux_eq_lem_15952] at hc d
  exact AuxNs4004.eq_of_dist_nnreal_lem_3
    (by rw [aux_sym_4301 h (hQ.scale hx pos) (aux_sym_5952.aux_sym_226 pos), aux_sym_4301 h hx aux_sym_5952,
      (hQ.plus hx).norm_eq_lem_136 pos])
    (by rw [aux_lem_575 h (hQ.scale hx pos) hx hc, d, aux_sym_4301 h hx aux_sym_5952])

theorem aux_eq_lem_8557 (hm : M.aux_sym_127 = 1) (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x')
    (ϑ : ℝ) :
    integralCardDef F (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ := by
  obtain ⟨q, r, hl, hd⟩ := norm_eq_lem_35 h hx hx' hc
  simp only [aux_eq_lem_11755, aux_sym_10109.aux_sym_352, apply_ite F]
  rw [integral_lem_22 hm (F x) (aux_sym_5814 h hx' hc.2.1) ϑ, hl, integral_eq_lem_37 hd]

theorem eq_of_nnreal_lem_52 {w y z : aux_sym_1917 N} (hw : Q w) (hy : Q y) (hz : Q z)
    (aux_sym_10634 : aux_sym_1917.AuxNs6159 I w y) (wz : aux_sym_1917.AuxNs6159 I w z) (yz : aux_sym_1917.AuxNs6159 I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.AuxNs6217 I →
      aux_sym_1917.aux_sym_4755 I w u = ϱ * aux_sym_1917.aux_sym_4755 I z u + aux_sym_1917.aux_sym_4755 I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have aux_sym_7481 := add w aux_sym_10634.1
  rw [aux_sym_1917.eq_of_finset_lem_175 I z w, aux_sym_1917.eq_of_finset_lem_175 I y w] at aux_sym_7481
  have box : aux_sym_2804 ((ϱ • F z) ⊞₂ F y) ^ 2 = aux_sym_1917.aux_sym_4755 I w w := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, aux_sym_1725, aux_sym_4301 h hz yz.2.1, aux_sym_4301 h hy yz.1,
      aux_sym_4277 h hz hy yz.symm]
    linear_combination (ϱ : ℝ) ^ 2 * yz.2.1.norm_eq_lem_3 + yz.1.norm_eq_lem_3 - aux_sym_7481 - ϱ * add z yz.2.1 -
      add y yz.1 - ϱ * aux_sym_1917.eq_of_finset_lem_175 I y z
  refine aux_eq_lem_16131 (le_of_eq ((sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1
    (by rw [box, aux_sym_4301 h hw aux_sym_10634.1, aux_sym_10634.1.norm_eq_lem_3]))) (le_of_eq ?_)
  rw [box, eq_of_nnreal_lem_359, aux_sym_4277 h hw hz wz, aux_sym_4277 h hw hy aux_sym_10634]
  linear_combination aux_sym_7481

end aux_sym_4249.AuxNs5595
