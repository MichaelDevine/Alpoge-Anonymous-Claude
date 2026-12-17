import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349

namespace AuxNs1152
variable {F : Type} [Field F]

theorem coeff_sum_mem_of_mvpoly_lem_9 (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((auxDef_426 G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [auxDef_426, eval_eq']
  simp [Fin.prod_univ_two]

theorem eq_of_mvpoly_lem_46 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem aux_le_lem_8643 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := eq_of_mvpoly_lem_46 hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := eq_of_mvpoly_lem_46 hG hm
      have h2 := eq_of_mvpoly_lem_46 hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem exp_le_lem_292 {c : 𝓞 F} {B : ℝ} (h : aux_sym_2211 c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [aux_sym_2211, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

theorem exp_le_of_mvpoly_coeff_lem {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, aux_sym_2211 (G.coeff i) ≤ B) :
    house ((auxDef_426 G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have h_step_42628 : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_9341 : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step_12338 : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← AuxNs1152.eq_of_mvpoly_lem_46 hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (exp_le_lem_292 (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) h_step_42628 _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) h_step_9341 _)
  rw [coeff_sum_mem_of_mvpoly_lem_9]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ h_step_12338) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast aux_le_lem_8643 hG

theorem log_le_lem_59 (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end AuxNs1152

open AuxNs1152 in
theorem aux_lem_8328 : AuxNs1152 := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have h_step_34892 : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((auxDef_426 G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le h_step_34892 (exp_le_of_mvpoly_coeff_lem x y hG hB)
  have aux_sym_5417 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at aux_sym_5417
  have h_step_44009 : (q : ℝ) * Real.log M ≤ q * max (aux_sym_2211 x) (aux_sym_2211 y) :=
    mul_le_mul_of_nonneg_left (log_le_lem_59 x y) (Nat.cast_nonneg q)
  have aux_sym_6589 : aux_sym_2211 (auxDef_426 G x y) = Real.log (max 1 (house ((auxDef_426 G x y : 𝓞 F) : F))) := rfl
  linarith
end aux_sym_5167.AuxNs477
