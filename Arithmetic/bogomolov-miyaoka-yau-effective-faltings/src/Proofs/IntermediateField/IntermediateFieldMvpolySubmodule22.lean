import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_30339 : auxDef_14100 := by
  intro hO hS L Ω K _ _ _ _ _ t x ht hx B hB P h_step_40482 hfP
  have := hx.closed
  obtain ⟨⟨o, -⟩, -⟩ := hO 1
  let e := Pi.basisFun K (Fin 1)
  let G : Finset (Fin 1 → K) := Finset.univ.biUnion fun i => (1 : Finset K).image (· • e i)
  have hch : AuxNs423 L Ω o G e (fun _ => aux_decl_224 K (1 : Finset K)) :=
    finset_i_union_lem_3 (L := L) (Ω := Ω) o e (fun _ => 1) (fun _ => finset_lem_62)
  have hs1 : aux_sym_7859 L Ω (aux_decl_224 K (1 : Finset K)) 0 := fun V _ => by rw [finset_eq_lem_72, aux_eq_lem_6879]
  have h1 : ∀ E, B (aux_decl_224 K (1 : Finset K)) E = 0 := fun E => by
    rw [hB.symm, aux_sym_9993.right hB hs1.aux_sym_378 E, map_zero]
  set N := aux_decl_224 K (1 : Finset K) + P with hN
  have hfN : B (aux_sym_347 K t) N = B (aux_sym_347 K t) P := by
    rw [hN, map_add, hB.symm (aux_sym_347 K t), h1, zero_add]
  have hNN : B N N = B P P := by
    rw [hN, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h1, hB.symm P, h1]; ring
  have hmono : ∀ m : ℕ, mono (fun _ : Fin 1 => N) (Finsupp.single 0 m) = (m : ℚ) • N := fun m => by
    simp [mono]
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB (Fin 1 → K) (Fin 1) o G e _ hch ⟨0⟩ P
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| / B (aux_sym_347 K t) P + 2 * |C| / B P P + 1)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 ≤ |C| / B (aux_sym_347 K t) P := div_nonneg (abs_nonneg _) hfP.le
    have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_step_40482.le
    linarith
  have h_step_52638 : |C| < m * B (aux_sym_347 K t) P := by
    have : |C| / B (aux_sym_347 K t) P < m := by
      have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_step_40482.le
      linarith
    rwa [div_lt_iff₀ hfP] at this
  have h_step_9677 : 2 * |C| < m * B P P := by
    have : 2 * |C| / B P P < m := by
      have : 0 ≤ |C| / B (aux_sym_347 K t) P := div_nonneg (abs_nonneg _) hfP.le
      linarith
    rwa [div_lt_iff₀ h_step_40482] at this
  have aux_sym_8976 : auxDef_11444 o m {Finsupp.single (0 : Fin 1) m} := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    refine ⟨by simp, fun β hβ _ => ?_⟩
    rw [Finset.mem_singleton]
    refine Finsupp.ext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simpa [Fin.sum_univ_one] using hβ
  have hmo : ∀ α ∈ ({Finsupp.single (0 : Fin 1) m} : Finset (Fin 1 →₀ ℕ)),
      mono (fun i => aux_decl_224 K (1 : Finset K) + P) α = (m : ℚ) • N := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    exact hmono m
  obtain ⟨φ, hφ, hsym⟩ := hC m _ aux_sym_8976 (fun α hα => by
      rw [hmo α hα, map_smul, Rat.smul_def, hfN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C]) (by
      rw [Finset.sum_congr rfl fun α hα => by rw [hmo α hα], Finset.sum_singleton, Finset.card_singleton]
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def, hNN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C])
  have hG : (G : Set (Fin 1 → K)) = {e 0} := by
    ext w
    simp [G]
  have h_step_10179 : (aux_sym_378 e '' (G : Set (Fin 1 → K))) ^ m = {X 0 ^ m} := by
    rw [hG, Set.image_singleton, Set.singleton_pow]
    simp [aux_sym_378, e]
  have aux_sym_2720 := aux_sym_143 (hsym ⊤ aux_lem_4204)
  rw [h_step_10179, Submodule.mem_span_singleton] at aux_sym_2720
  obtain ⟨a, ha⟩ := aux_sym_2720
  have ha0 : a ≠ 0 := by rintro rfl; exact hφ (by rw [← ha, zero_smul])
  have aux_sym_8282 : φ.coeff (Finsupp.single 0 m) = a := by
    rw [← ha, coeff_smul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  have hE : aux_sym_7037 L Ω ((m : ℚ) • P) := by
    refine aux_iff_lem_1130.mpr ⟨a, ha0, fun V hV => ?_⟩
    have h2 := aux_sym_206 (lcoeff K (Finsupp.single (0 : Fin 1) m)) (hsym V hV)
    rw [h_step_10179, Set.image_singleton] at h2
    have h3 : lcoeff K (Finsupp.single (0 : Fin 1) m) (X 0 ^ m) = 1 := by
      rw [lcoeff_apply, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    rw [h3] at h2
    have h4 := aux_le_lem_72 (S := {1}) (γ' := 1) (fun s hs => by rw [Set.mem_singleton_iff.mp hs, map_one]) h2
    rwa [lcoeff_apply, aux_sym_8282, mul_one] at h4
  have hm0 : (m : ℚ) ≠ 0 := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.ne'
  have := aux_lem_22417 (q := 1 / (m : ℚ)) (by positivity) hE
  rwa [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul] at this

end aux_sym_5167.AuxNs6225.AuxNs4727
