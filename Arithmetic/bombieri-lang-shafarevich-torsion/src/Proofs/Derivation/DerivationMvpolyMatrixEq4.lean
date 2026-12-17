import Mathlib
import Proofs.MvPolynomial.MvpolySubmoduleComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs831

open MvPowerSeries aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs4676 aux_sym_8266.aux_sym_6392.AuxNs1321

noncomputable section

theorem complex_sum_eq_of_lin_indep_lem {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : AuxNs420 l) {m : ℕ}

theorem mvpoly_coeff_of_complex_lem_2 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (AuxNs3026 Λ u w (aux_sym_1878 i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) (w i) := by
  rw [mvpoly_coeff_eq_of_complex_lem, map_sub, eq_of_complex_lem_927, show (MvPolynomial.C c : aux_sym_7951) = algebraMap ℂ aux_sym_7951 c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, aux_sym_5721, MvPolynomial.aeval_X, eq_of_complex_lem_159]
  simp only [AuxNs420.complexDef_3, smul_eq_mul, map_ofNat]
  ring

theorem mvpoly_eq_zero_of_complex_lem (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (AuxNs3026 Λ u w (aux_sym_1878 i - MvPolynomial.C (Λ.aux_decl_281 i (w i)))) = 0 := by
  rw [mvpoly_aeval_eq_of_complex_lem_11, map_sub, aux_sym_1878, MvPolynomial.aeval_X, eq_of_complex_lem_947, MvPolynomial.aeval_C]
  simp

theorem mvpoly_complex_mem_of_lin_indep_lem (hinj : weierstrassComplexDef_14) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ auxDef_222 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.aux_sym_7739 i).lattice) :
    ∀ r ∈ aux_sym_6263 m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • AuxNs3026 Λ u w (aux_sym_1878 i - MvPolynomial.C (Λ.aux_decl_281 i (w i))) ∈ aux_sym_6263 m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := complex_sum_eq_of_lin_indep_lem u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) (w i), mem_of_complex_coeff_lem _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • AuxNs3026 Λ u w (aux_sym_1878 i - MvPolynomial.C (Λ.aux_decl_281 i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, mvpoly_eq_zero_of_complex_lem, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, mvpoly_coeff_of_complex_lem_2]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := ne_zero_of_complex_lem_66 hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem complex_mem_of_lin_indep_finset_lem (hinj : weierstrassComplexDef_14) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ auxDef_222 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.aux_sym_7739 i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ aux_sym_1797 J (2 * n), f - AuxNs3026 Λ u w q ∈ aux_sym_6263 m ^ n :=
  complex_mem_of_submodule_ring_hom_lem (AuxNs3026 Λ u w) (eq_of_complex_lem_259 Λ u w) (aux_sym_1797 J) (mem_of_finset_lem_24 J) (mono_of_finset_lem_2 J) (mem_of_finset_lem_68 J) J
    (fun i => aux_sym_1878 i - MvPolynomial.C (Λ.aux_decl_281 i (w i)))
    (fun i hi => Submodule.sub_mem _ (mem_of_finset_lem_110 J i hi) (mvpoly_mem_of_complex_finset_lem J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (mvpoly_eq_zero_of_complex_lem Λ u w i))
    (mvpoly_complex_mem_of_lin_indep_lem Λ hinj J u hu hli w hw)

theorem card_mem_of_lin_indep_complex_lem (hinj : weierstrassComplexDef_14) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ auxDef_222 J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (h_step_16749 : ∀ γ ∈ Γ, γ ∈ auxDef_222 J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ complexFinsetDef_12 Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.aux_sym_7739 i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ aux_sym_1797 J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - AuxNs3026 Λ u (p1 + γ) q ∈ aux_sym_6263 m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ aux_sym_1797 J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      AuxNs3026 Λ u (p1 + γ') g ∈ aux_sym_6263 m ∧ constantCoeff (AuxNs3026 Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := ne_of_complex_finset_lem Λ hinj J p1 γ γ' (h_step_16749 γ hc.1) (h_step_16749 γ' hc.2.1)
        (fun i hi => of_complex_lem_48 _ _ (h2 γ hc.1 i hi))
        (fun i hi => of_complex_lem_48 _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ aux_sym_1797 J 3, MvPolynomial.aeval (Λ.aux_sym_18 (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.aux_sym_18 (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨aux_sym_1878 i, mono_of_finset_lem_2 J (by norm_num) (mem_of_finset_lem_110 J i hi), ?_⟩
          rw [aux_sym_1878, MvPolynomial.aeval_X, MvPolynomial.aeval_X, eq_of_complex_lem_947, eq_of_complex_lem_947]
          exact h
        · refine ⟨aux_sym_5721 i, mem_of_finset_lem_51 J i hi, ?_⟩
          rw [aux_sym_5721, MvPolynomial.aeval_X, MvPolynomial.aeval_X, eq_of_complex_lem_159, eq_of_complex_lem_159]
          exact h
      obtain ⟨V, hV, aux_sym_8036⟩ := key
      set a := MvPolynomial.aeval (Λ.aux_sym_18 (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.aux_sym_18 (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := mem_of_finset_lem_68 J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (mvpoly_mem_of_complex_finset_lem J 0 _)
          (Submodule.sub_mem _ hV (mvpoly_mem_of_complex_finset_lem J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, mvpoly_aeval_eq_of_complex_lem_11, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [mvpoly_aeval_eq_of_complex_lem_11, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr aux_sym_8036)
    · exact ⟨1, mono_of_finset_lem_2 J (Nat.zero_le 3) (mem_of_finset_lem_24 J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G h_step_40784 hG using hsep
  set e : (Fin 4 → ℂ) → aux_sym_7951 := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have h_step_28032 : ∀ γ, e γ ∈ aux_sym_1797 J (3 * n * Γ.card) := by
    intro γ
    have := card_prod_mem_of_finset_lem_8 J (3 * n) (Γ.erase γ) _ (fun γ' _ => eq_of_finset_lem_418 J 3 _ (h_step_40784 γ γ') n)
    exact mono_of_finset_lem_2 J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have h_step_19558 : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → AuxNs3026 Λ u (p1 + γ') (e γ) ∈ aux_sym_6263 m ^ n := by
    intro γ hγ γ' hγ' aux_sym_8036
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨aux_sym_8036.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' aux_sym_8036).1 n
  have h_step_52856 : ∀ γ ∈ Γ, IsUnit (AuxNs3026 Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ aux_sym_1797 J (2 * n), γ ∈ Γ →
      t γ - AuxNs3026 Λ u (p1 + γ) q * AuxNs3026 Λ u (p1 + γ) (e γ) ∈ aux_sym_6263 m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := h_step_52856 γ hγ
      obtain ⟨q, hq, hqm⟩ := complex_mem_of_lin_indep_finset_lem Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - AuxNs3026 Λ u (p1 + γ) q * AuxNs3026 Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - AuxNs3026 Λ u (p1 + γ) q) * AuxNs3026 Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q h_step_30683 hQ using hloc
  refine ⟨∑ h_step_18614 ∈ Γ, Q h_step_18614 * e h_step_18614, Submodule.sum_mem _ fun h_step_18614 _ =>
    mem_of_finset_lem_68 J _ _ _ _ (h_step_30683 h_step_18614) (h_step_28032 h_step_18614), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun h_step_18614 h_step_29846 => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (h_step_19558 h_step_18614 (Finset.mem_of_mem_erase h_step_29846) γ hγ
    (Finset.ne_of_mem_erase h_step_29846))

end

end aux_sym_8266.aux_sym_6392.AuxNs831
