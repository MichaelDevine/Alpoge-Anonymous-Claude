import Proofs.NumberField.NumberFieldMvpolyPoly129
import Proofs.NumberField.NumberFieldPlaceMvpolyEq37
import Proofs.NumberField.NumberFieldValuationMvpoly17
import Proofs.WittVector.WittNumberFieldMvpolyLe12

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open MvPolynomial

theorem aux_lem_20208 : mvpolyRingHomDef_8 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvpolyDef_215, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end aux_sym_5167.aux_sym_10058.AuxNs781

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open NumberField aux_sym_5167.aux_sym_349

variable {F : Type} [Field F] [NumberField F]

private theorem aux_lt_lem_598 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem aux_le_lem_6087 {u v : ℝ} (aux_sym_6589 : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) aux_sym_6589 (zero_le_one.trans (le_max_left _ _)))

private theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  unfold aux_sym_2211
  rw [← Real.log_mul (aux_lt_lem_598 _).ne' (aux_lt_lem_598 _).ne']
  refine Real.log_le_log (aux_lt_lem_598 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (aux_le_lem_6087 (house_nonneg _))

private theorem finrank_norm_le_lem_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem aux_le_lem_10065 (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393 aux_sym_17 aux_sym_2211
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_norm_le_lem_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem aux_sym_8249 : AuxNs2119 := fun _ _ _ x y => ⟨aux_le_lem_1580 x y, aux_le_lem_10065 x⟩

end aux_sym_5167.aux_sym_10058.AuxNs781

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs4888

theorem coeff_eq_lem_109 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : aux_sym_3628 p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (aux_sym_2528 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aux_sym_3790 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aux_sym_3790, WittVector.coeff_mk]
  rw [aux_sym_2528, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (aux_lem_23598 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_ne_zero_of_witt_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end AuxNs4888

theorem aux_lem_10785 : AuxNs4888 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, AuxNs4888.coeff_eq_lem_109]
  exact pow_ne_zero _ (pow_ne_zero _ (AuxNs4888.coeff_ne_zero_of_witt_lem ha))

end aux_sym_5167.aux_sym_10058.AuxNs781

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

theorem aux_lem_21113 : numberFieldMvpolyPolyDef_9 := by
  intro F _ _ q j G B hq hG hsq aux_sym_3145 hB h_step_36023
  have h_step_15321 : mvpolyAevalDef_6 j G = aux_sym_4519 (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, aux_sym_5060, -⟩ := aux_lem_23338 (𝓞 F) (j : 𝓞 F) G
  have h_step_12763 : Squarefree (map (algebraMap (𝓞 F) F) (mvpolyAevalDef_6 j G)) := by
    rw [h_step_15321, aux_sym_5060, map_natCast]
    exact aux_lem_21898 aux_lem_23338 F _ _ hsq
  exact aux_lem_12696 aux_lem_8237 aux_lem_29395 aux_lem_9778 F q (mvpolyAevalDef_6 j G) B hq
      (hhom q hG) h_step_12763 aux_sym_3145 hB h_step_36023

end aux_sym_5167.aux_sym_10058.AuxNs781

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open MvPolynomial aux_sym_5167.AuxNs477

namespace AuxNs3971

theorem eval_eq_of_mvpoly_ring_hom_lem_16 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end AuxNs3971

open AuxNs3971 in
theorem aux_lem_31804 : AuxNs3971 := by
  intro F _ _ p _ σ q G h_step_54303 u w hq hG hrel hg hΔ
  have aux_sym_398 : auxDef_426 (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_eq_of_mvpoly_ring_hom_lem_16 σ G
  have aux_sym_5060 : u.map σ * mvpolyPolyAevalDef_5 (map σ G) + w.map σ * Polynomial.derivative
      (mvpolyPolyAevalDef_5 (map σ G)) =
      Polynomial.C (σ h_step_54303) := by
    rw [AuxNs4395.eq_of_mvpoly_ring_hom_lem_37, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := aux_lem_3259 p q (map σ G) hq (hG.map σ) (aux_sym_398 ▸ hg) (σ h_step_54303) (u.map σ)
      (w.map σ) hΔ aux_sym_5060
  exact ⟨θ, hinj, by rw [hfac, aux_sym_398]; rfl⟩

end aux_sym_5167.aux_sym_10058.AuxNs781

end
