import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18
import Proofs.Measure.MeasureNumberFieldPlaceEq5

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem sum_eq_of_place_complex_lem (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : aux_sym_153 S w A Y = ∑' a : S, w a * aux_sym_8395 A (a : K) Y := by
  unfold aux_sym_153 aux_sym_8395
  exact tsum_congr fun a => by ring

theorem of_place_finset_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    auxDef_3914 A y * aux_sym_8395 A ((ε : K) * a) (fun v ↦ t * aux_sym_9940 y v) =
      aux_sym_2475 A ((ε : 𝓞 K) : K) * (auxDef_3914 A (y + logEmbedding K (Additive.ofMul ε)) *
        aux_sym_8395 A a (fun v ↦ t * aux_sym_9940 (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hε : (ε : K) ≠ 0 := coe_ne_zero ε
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v => pos_iff.mpr hε
  have hu : ∀ v, aux_sym_9940 (y + logEmbedding K (Additive.ofMul ε)) v =
      aux_sym_9940 y v * v (ε : K) ^ 2 := by
    intro v
    unfold aux_sym_9940
    rw [log_eq_of_place_lem_8, Real.exp_add, two_mul, Real.exp_add, Real.exp_log (hpos v)]
    ring
  have hU : auxDef_3914 A (y + logEmbedding K (Additive.ofMul ε)) =
      auxDef_3914 A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold auxDef_3914
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [log_eq_of_place_lem_8, add_div, Real.exp_add]
    congr 1
    rw [show 2 * Real.log (v.1 (ε : K)) / 2 = Real.log (v.1 (ε : K)) by ring,
      Real.exp_log (hpos v.1)]
  have h_step_56076 : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      aux_sym_2475 A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold aux_sym_2475
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs]
    unfold complexDef_348
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  have aux_sym_8200 : (∏ v ∈ A, ((embedding_of_isReal v.2 ((ε : K) * a) : ℝ) : ℂ)) =
      (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) *
        ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul]
    push_cast
    ring
  have aux_sym_4200 : (∑ v : InfinitePlace K, (v.mult : ℝ) * (t * aux_sym_9940 y v) * v ((ε : K) * a) ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) *
        (t * aux_sym_9940 (y + logEmbedding K (Additive.ofMul ε)) v) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu, map_mul]
    ring
  unfold aux_sym_8395
  rw [aux_sym_4200, aux_sym_8200, h_step_56076, hU]
  ring

theorem of_place_complex_lem (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * aux_sym_2475 A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    auxDef_3914 A (y + logEmbedding K (Additive.ofMul ε)) *
        aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 (y + logEmbedding K (Additive.ofMul ε)) v) =
      auxDef_3914 A y * aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 y v) := by
  have hmem : ∀ (u : (𝓞 K)ˣ) (a : K), a ∈ (S : Set K) → (u : K) * a ∈ (S : Set K) := by
    intro u a ha
    have h := Submodule.smul_mem (S : Submodule (𝓞 K) K) (u : 𝓞 K) ha
    rw [Algebra.smul_def] at h
    exact h
  have hinv : ∀ b : K, ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, inv_mul_cancel]
    simp
  have hinv' : ∀ b : K, (ε : K) * (((ε⁻¹ : (𝓞 K)ˣ) : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, mul_inv_cancel]
    simp
  let e : (S : Set K) ≃ (S : Set K) :=
    { toFun := fun a => ⟨(ε : K) * a, hmem ε a a.2⟩
      invFun := fun a => ⟨((ε⁻¹ : (𝓞 K)ˣ) : K) * a, hmem ε⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (hinv a)
      right_inv := fun a => Subtype.ext (hinv' a) }
  rw [sum_eq_of_place_complex_lem, sum_eq_of_place_complex_lem,
    ← e.tsum_eq (fun a => w a * aux_sym_8395 A (a : K) (fun v ↦ t * aux_sym_9940 y v)),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = auxDef_3914 A y * (w ((ε : K) * a) * aux_sym_8395 A ((ε : K) * a) _)
  rw [mul_left_comm (auxDef_3914 A y), of_place_finset_lem, ← mul_assoc (w _) (aux_sym_2475 _ _),
    hunit ε a a.2]
  ring

end aux_sym_9369

end AuxNs288
