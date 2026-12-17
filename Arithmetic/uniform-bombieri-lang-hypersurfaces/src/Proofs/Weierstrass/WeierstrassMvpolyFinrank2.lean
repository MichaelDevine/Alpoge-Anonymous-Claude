module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

open aux_sym_4157 Real Module MvPolynomial

namespace AuxNs6357

noncomputable def auxDef_6200 (p : ℕ) [NeZero p] : MvPolynomial (Option (ZMod p)) ℤ :=
  ∑ t : ZMod p, C 6 * X (some t) ^ 2 - C (p : ℤ) * X none

variable {p : ℕ} [NeZero p]

theorem zmod_aeval_eq_of_complex_lem (v : Option (ZMod p) → ℂ) :
    aeval v (auxDef_6200 p) = ∑ t : ZMod p, 6 * v (some t) ^ 2 - p * v none := by
  simp [auxDef_6200]

theorem zmod_coeff_eq_of_option_lem (m : Option (ZMod p) →₀ ℕ) :
    (auxDef_6200 p).coeff m = (∑ t : ZMod p, if Finsupp.single (some t) 2 = m then 6 else 0) -
      if Finsupp.single none 1 = m then (p : ℤ) else 0 := by
  classical
  rw [auxDef_6200, coeff_sub, coeff_sum, coeff_C_mul, coeff_X]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

theorem mvpoly_le_lem_87 : (auxDef_6200 p).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    norm_num

theorem coeff_sum_eq_lem_34 :
    ∑ m ∈ (auxDef_6200 p).support, |((auxDef_6200 p).coeff m : ℝ)| = 7 * p := by
  classical
  set T : Finset (Option (ZMod p) →₀ ℕ) :=
    insert (Finsupp.single none 1) (Finset.univ.image fun t : ZMod p => Finsupp.single (some t) 2)
  have hsq : ∀ t s : ZMod p, Finsupp.single (some t) 2 = Finsupp.single (some s) 2 ↔ t = s := by
    intro t s
    constructor
    · intro h
      exact Option.some_injective _ (Finsupp.single_left_injective two_ne_zero h)
    · rintro rfl
      rfl
  have aux_sym_8036 : ∀ t : ZMod p, Finsupp.single (some t) 2 ≠ Finsupp.single (none : Option (ZMod p)) 1 := by
    intro t h
    have := congrArg (fun f : Option (ZMod p) →₀ ℕ => f none) h
    simp at this
  have hsub : (auxDef_6200 p).support ⊆ T := by
    intro m hm
    by_contra hT
    apply (mem_support_iff.1 hm)
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hT
    rw [zmod_coeff_eq_of_option_lem, ite_eq_right (Ne.symm hT.1), Finset.sum_eq_zero fun t _ => ite_eq_right (hT.2 t)]
    simp
  rw [Finset.sum_subset hsub fun m _ hm => by rw [notMem_support_iff.1 hm]; simp]
  rw [Finset.sum_insert (by simpa using fun t => aux_sym_8036 t),
    Finset.sum_image fun t _ s _ h => (hsq t s).1 h]
  have h1 : (auxDef_6200 p).coeff (Finsupp.single none 1) = -p := by
    rw [zmod_coeff_eq_of_option_lem, ite_eq_left rfl, Finset.sum_eq_zero fun t _ => ite_eq_right (aux_sym_8036 t)]
    simp
  have h2 : ∀ s : ZMod p, (auxDef_6200 p).coeff (Finsupp.single (some s) 2) = 6 := by
    intro s
    rw [zmod_coeff_eq_of_option_lem, ite_eq_right (aux_sym_8036 s).symm]
    simp [hsq]
  simp only [h1, h2]
  simp
  ring

end AuxNs6357

open AuxNs6357 in
theorem aux_lem_16037 : AuxNs6357 := by
  intro hL p _ L _ j Λ ν h γ hp h_step_23599 h_step_43967 hγ h_step_29846
  obtain ⟨-, -, hlv⟩ := hL p L j Λ (matrixZmodDef_41 ν) _ hp h_step_23599 h_step_43967 rfl
  set v : Option (ZMod p) → ℂ := fun i =>
    i.elim (Λ.g₂ / 2) fun t => Λ.weierstrassP (aux_sym_8280 Λ h (t • ν)) with aux_sym_6589
  have aux_sym_1515 : ∀ i, v i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      v i = Λ.weierstrassP (aux_sym_8280 Λ h a) ∨ v i = Λ.derivWeierstrassP (aux_sym_8280 Λ h a) := by
    rintro (_ | t)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, t • ν, Or.inl rfl⟩
  have heval : ((γ : aux_sym_335) : ℂ) = aeval v (auxDef_6200 p) := by
    rw [hγ, zmod_aeval_eq_of_complex_lem, Finset.sum_sub_distrib]
    simp [aux_sym_6589, Finset.card_univ, ZMod.card]
  have key := hlv _ (auxDef_6200 p) v γ aux_sym_1515 heval h_step_29846
  rw [coeff_sum_eq_lem_34] at key
  refine le_trans ?_ key
  have aux_sym_8921 : ((auxDef_6200 p).totalDegree : ℝ) ≤ 2 := by exact_mod_cast mvpoly_le_lem_87
  have h_step_43670 : 0 ≤ ht j := by
    unfold ht
    positivity
  have hl : 0 ≤ aux_sym_226 (finrank ℚ L) (ht j) p := by
    unfold aux_sym_226
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  nlinarith

end AuxNs3019.AuxNs6114.AuxNs2389
