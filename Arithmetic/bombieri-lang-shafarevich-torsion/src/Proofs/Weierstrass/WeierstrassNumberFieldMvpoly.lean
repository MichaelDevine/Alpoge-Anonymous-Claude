import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4
import Proofs.General.AuxLemmas248
import Proofs.General.AuxLemmas317
import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldEq
import Proofs.General.AuxLemmas200
import Proofs.General.AuxLemmas194
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldLe2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs2443

open aux_sym_8266 aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs7

noncomputable section

theorem aux_lem_19418 : aux_sym_1422.G.weierstrassNumberFieldFinrankDef_79 := by
  intro K _ _ W _ N l h_step_3829 hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, h_step_30753, K1, _, _, h_step_47526, l1, r, aux_sym_2961, hg, aux_sym_1538⟩ := aux_lem_31350 K W N l h_step_3829 hst hN
  have h_step_53483 : aux_decl_372 l1 = aux_decl_372 l := by
    rw [← aux_lem_6117 K1 ℂ h_step_47526 l1, aux_sym_2961, aux_lem_6117 _ ℂ ι l]
  have hnn : 0 ≤ aux_decl_372 l := aux_le_lem_7636 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have h_step_44819 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast aux_sym_1538
  have h_step_42370 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_step_33088 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_step_42370
  have h_step_41957 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have aux_sym_10106 := log_lt_lem_8
  have hH : 26 ≤ 3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_step_41957]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logDef_26 (Module.finrank ℚ K) (aux_decl_372 l) N : ℝ) := Nat.le_ceil _
  have aux_sym_8602 : aux_sym_284 l1 Λ.N = 3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [aux_sym_284, h_step_53483, h_step_30753]
  generalize hℓ : logDef_26 (Module.finrank ℚ K) (aux_decl_372 l) N = ℓ at hceil ⊢
  have h_step_21204 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have aux_sym_464 : 46000 ≤ ℓ := by exact_mod_cast h_step_21204
  have h_step_47979 : 1000 * (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N ≤ ℓ := by
    rw [aux_sym_8602]; nlinarith
  have h_step_43670 : Height.logHeight (aux_sym_7047 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ aux_sym_284 l1 Λ.N := by
    have := aux_lem_20269 (ι l) Λ K1 h_step_47526 l1 r aux_sym_2961 hg
    rw [aux_sym_8602]; rw [h_step_30753, h_step_53483] at this
    rw [h_step_41957]; linarith
  obtain ⟨F, hF0, h_step_33338, h_step_34492⟩ := aux_lem_24580 (ι l) Λ ℓ K1 h_step_47526 l1 r aux_sym_2961 hg h_step_43670 h_step_47979 aux_sym_464
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_step_11022 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_step_25708 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < aux_sym_4818 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_step_33338 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have h_step_39849 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l h_step_3829 ι Λ.L1 Λ.aux_sym_10249
  have aux_sym_5944 := aux_lem_6744 (ι l) Λ (aux_sym_4818 ℓ) (aux_sym_5232 ℓ) (aux_lt_lem_386 ℓ (by omega)) _ h_step_11022 h_step_25708 h_step_34492 h_step_39849
  rw [h_step_30753] at aux_sym_5944
  exact aux_sym_5944.trans (aux_le_lem_111 ℓ (by omega))

theorem finrank_le_of_weierstrass_number_field_lem_6 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : aux_sym_1422.G.weierstrassRingHomComplexDef_6 W) (hst : weierstrassAlgHomDef_3 W N) :
    (N : ℝ) ≤ auxDef_1228 * ((Module.finrank ℚ K : ℝ) * (1 + aux_decl_372 W.j)) ^ auxDef_8749 := by
  obtain ⟨l, h_step_3829⟩ := AuxNs3487.exists_of_weierstrass_lem_5 W
  have := AuxNs3487.aux_le_lem_8251 _ _ _ _ Module.finrank_pos (AuxNs3487.aux_le_lem_7207 _)
    (aux_lem_25986 K W l h_step_3829) (aux_lem_19418 K W N l h_step_3829 hno hst)
  unfold auxDef_1228 auxDef_8749
  exact this

theorem aux_lem_16680 : aux_sym_1422.G.weierstrassNumberFieldFinrankDef_55 := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ auxDef_1228 := by unfold auxDef_1228; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ auxDef_8749 := by unfold auxDef_8749; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_step_34334 : (1024 : ℝ) ≤ (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast aux_le_lem_10062 hA B hd
  have hdk := aux_sym_8266.F.IntermediateFieldNumberFieldNs21.aux_le_lem_8868 hA B (Module.finrank ℚ K)
  have h_step_15621 := finrank_le_of_weierstrass_number_field_lem_6 K W N hno hS
  have h_step_44196 := aux_sym_8266.aux_sym_8946.aux_lem_27553 A B hA hU K W N hS
  generalize auxDef_1228 = c at hc h_step_15621 ⊢
  generalize auxDef_8749 = κ at hκ h_step_15621 ⊢
  generalize aux_sym_5336 = e at h_step_44196 ⊢
  set k : ℝ := (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have aux_sym_5406 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [aux_sym_5406]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_step_44196 with h1 | h2
  · have h_step_48525 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have aux_sym_5944 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have aux_sym_9222 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans aux_sym_9222
    have aux_sym_1266 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans aux_sym_5944
    have hZ2 := Real.self_le_rpow_of_one_le aux_sym_1266 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have aux_sym_514 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have aux_sym_8602 : 0 ≤ aux_decl_372 W.j := aux_sym_8266.F.IntermediateFieldNumberFieldNs21.aux_le_lem_7207 _
    exact aux_sym_8266.F.IntermediateFieldNumberFieldNs21.le_of_log_lem_23 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk aux_sym_8602 h2 h_step_15621

theorem aux_lem_24549 : aux_sym_1422.G.weierstrassAlgHomDef_4 := by
  intro K _ _ W _ l' h_step_3829
  obtain ⟨aux_sym_8690, h_step_31245⟩ := h_step_3829
  have e1 : (aux_sym_8266.aux_sym_7379 l').c₄ = (↑aux_sym_8690.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← h_step_31245, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (aux_sym_8266.aux_sym_7379 l').Δ = (↑aux_sym_8690.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← h_step_31245, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑aux_sym_8690.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end aux_sym_1422.G.AuxNs2443

namespace aux_sym_1422.G

theorem aux_lem_16105 : weierstrassAlgHomDef_4 := AuxNs2443.aux_lem_24549

theorem aux_lem_13040 : weierstrassNumberFieldFinrankDef_79 := AuxNs2443.aux_lem_19418

theorem aux_lem_26160 : weierstrassNumberFieldFinrankDef_55 := AuxNs2443.aux_lem_16680

end aux_sym_1422.G
