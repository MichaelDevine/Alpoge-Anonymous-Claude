import Proofs.NumberField.NumberFieldMvpolyPoly119

section

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
namespace AuxNs4810
open Polynomial

theorem finset_prod_lt_lem_4 {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (b : Fin d) (c : F) :
    degree (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) < d := by
  have h₁ : (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree ≤ d - 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp [Finset.card_erase_of_mem]
  have h₂ : d - 1 < d := Nat.sub_lt b.pos one_pos
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h₁.trans_lt h₂)

theorem sum_lem_117 {F : Type} [Field F] {d : ℕ} (z : Fin d → F) (R : F[X]) :
    (∏ a, (X - C (z a))) ∣
      (∑ b, C (R.eval (z b)) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) - R * derivative
          (∏ a, (X - C (z a))) := by
  classical
  rw [derivative_prod_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ => ?_
  obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := z b) (p := R)
  refine ⟨-k, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  linear_combination (-(∏ a ∈ Finset.univ.erase b, (X - C (z a)))) * hk

end aux_sym_4781.aux_sym_2335.AuxNs609.AuxNs4810

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
open Polynomial

theorem aux_sym_943 : AuxNs609.AuxNs4810 := by
  intro d P v hP
  obtain ⟨a, b, hab⟩ := hP
  let V : ℚ[X] := ∑ i : Fin d, C (v i) * X ^ (i : ℕ)
  refine ⟨-(V * b), ?_⟩
  intro F _ _ z hz
  let aux_sym_10141 : F[X] := ∑ i : Fin d, C ((v i : F)) * X ^ (i : ℕ)
  have hV : V.map (algebraMap ℚ F) = aux_sym_10141 := by
    simp [V, aux_sym_10141, Polynomial.map_sum]
  have hab' : a.map (algebraMap ℚ F) * P.map (algebraMap ℚ F) + b.map (algebraMap ℚ F) * derivative
      (P.map (algebraMap ℚ F)) = 1 := by
    rw [derivative_map]
    simpa using congrArg (Polynomial.map (algebraMap ℚ F)) hab
  set Q : F[X] := ∏ a, (X - C (z a)) with hQ
  let S : F[X] := ∑ c, C ((-(V * b)).map (algebraMap ℚ F) |>.eval (z c)) * ∏ a ∈ Finset.univ.erase
      c, (X - C (z a))
  have hβ : (fun c => aeval (z c) (-(V * b))) = fun c
      => ((-(V * b)).map (algebraMap ℚ F)).eval (z c) := by
    funext c; rw [eval_map_algebraMap]
  have hdvd : Q ∣ S + aux_sym_10141 := by
    have h₁ := AuxNs4810.sum_lem_117 z ((-(V * b)).map (algebraMap ℚ F))
    have h₂ : S + aux_sym_10141 = (S - ((-(V * b)).map (algebraMap ℚ F)) * derivative Q) + aux_sym_10141 * a.map
        (algebraMap ℚ F) * Q := by
      rw [← hz]
      have : (-(V * b)).map (algebraMap ℚ F) = -(aux_sym_10141 * b.map (algebraMap ℚ F)) := by
        simp [Polynomial.map_neg, Polynomial.map_mul, hV]
      rw [this]
      linear_combination (-aux_sym_10141) * hab'
    rw [h₂]
    exact dvd_add h₁ (dvd_mul_left _ _)
  have aux_sym_8921 : degree (S + aux_sym_10141) < degree Q := by
    have h_step_17269 : degree Q = d := by simp [hQ, degree_prod]
    rw [h_step_17269, ← mem_degreeLT]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_) ?_
    · exact mem_degreeLT.mpr (AuxNs4810.finset_prod_lt_lem_4 z c _)
    · exact mem_degreeLT.mpr (degree_sum_fin_lt _)
  have hS : -S = aux_sym_10141 := by
    have := eq_zero_of_dvd_of_degree_lt hdvd aux_sym_8921
    linear_combination -this
  funext i
  rw [hβ]
  change (-S).coeff i = (v i : F)
  rw [hS]
  simp [aux_sym_10141, Fin.val_inj]

end aux_sym_4781.aux_sym_2335.AuxNs609
