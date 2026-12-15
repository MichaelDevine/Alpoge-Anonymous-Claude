module
public import Proofs.ArtinGalois.RationalValuesIndepArtinGaloisIndep

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace WittSubspaceNs1152

section Cases
variable {f : BinaryPolynomial}

theorem poly_deriv_ne_zero_of_mvpoly_lem (hd : 1 ≤ f.natDegree) : ι (derivative f) ≠ 0 := by
  rw [ι, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)]
  intro h
  have := derivative_eq_zero.1 h
  omega

theorem artin_galois_eq_lem_3898 {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) z) :
    ∃ c ∈ artinGaloisDef_1182 f, c ≠ 0 ∧ ∃ g : BinaryPolynomial, algebraMap BinaryPolynomial E g = c * z := by
  obtain ⟨p, hp, hpz⟩ := hz
  set q : E[X] := p.map (algebraMap (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) E) with h_step_hyp_38540
  have hq : q.Monic := hp.map _
  have hden : ∀ i ∈ Finset.range (q.natDegree + 1),
      ArtinGaloisIndepNs (artinGaloisDef_1182 f) IsArtinGaloisLePred142 (q.coeff i) := by
    intro i _
    rw [h_step_hyp_38540, coeff_map]
    exact artin_galois_prop_lem_632 f (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (p.coeff i).2)
  obtain ⟨c, hc, hc0, h_le_hyp_2628⟩ := ArtinGaloisIndepNs.matrix_linear_eq_of_submodule_lem_4 (artin_galois_le_lem_2138 f) _ _ hden
  have hlift : q.scaleRoots c ∈ lifts (algebraMap BinaryPolynomial E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n q.natDegree with h | h | h
    · obtain ⟨e, he⟩ : ∃ e, q.natDegree - n = e + 1 := ⟨q.natDegree - n - 1, by omega⟩
      have e2 : q.coeff n * c ^ (q.natDegree - n) = c ^ e * (c * q.coeff n) := by
        rw [he]
        ring
      rw [e2]
      exact RingHom.mem_range.1 (IsArtinGaloisLePred142.mul_mem
        (IsArtinGaloisLePred142.pow_mem (artin_galois_le_lem_2138 f hc) e)
        (h_le_hyp_2628 n (Finset.mem_range.2 (by omega))))
    · rw [h, hq.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q, hQ, -, h_eq_hyp_5318⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff c).2 hq)
  have hqz : eval₂ (RingHom.id E) z q = 0 := by
    rw [h_step_hyp_38540, eval₂_map, RingHom.id_comp]
    exact hpz
  have hint : IsIntegral BinaryPolynomial (c * z) := by
    refine ⟨Q, h_eq_hyp_5318, ?_⟩
    rw [← eval_map, hQ]
    simpa using scaleRoots_eval₂_eq_zero (RingHom.id E) (s := c) hqz
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨c, hc, hc0, g, hg⟩

theorem artin_galois_mem_lem_1224 (O : ValuationSubring E) (hk : ∀ c ∈ ℚ⟮ι f⟯, c ∈ O)
    (hx : ι (C X) ∉ O) {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) z) :
    z ∈ O := by
  have hinv : (ι (C X))⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hx
  have h_mem_hyp_3486 : ∀ w ∈ Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}, w ∈ O := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.1 hw]
      exact hinv
    | algebraMap c => exact hk _ c.2
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  let ρ : Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹} →+* O :=
    (algebraMap _ E).codRestrict O.toSubring (fun w => h_mem_hyp_3486 w w.2)
  obtain ⟨p, hp, hpz⟩ := hz
  have hint : IsIntegral O z := by
    refine ⟨p.map ρ, hp.map ρ, ?_⟩
    rw [eval₂_map]
    exact hpz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw]
  exact w.2

theorem artin_galois_exists_of_lin_indep_nat_deg_lem (n : ℕ) (hn : n = f.natDegree) (φ : Fin n → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) φ) (hx : ∃ i, φ i = ι (C X))
    (hint : ∀ i, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (φ i) ∧
      IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) (φ i / ι (C X))) :
    ∃ φ', LogHeightFinrankSurjStruct f φ' := by
  subst hn
  have key : ∀ i, ∃ c : E, c ∈ artinGaloisDef_1182 f ∧ c ≠ 0 ∧ ∃ g : BinaryPolynomial, algebraMap BinaryPolynomial E g = c * φ i ∧
      (φ i = ι (C X) → g = C X) := by
    intro i
    by_cases h : φ i = ι (C X)
    · exact ⟨1, (artinGaloisDef_1182 f).one_mem, one_ne_zero, C X, by rw [one_mul, h]; rfl, fun _ => rfl⟩
    · obtain ⟨c, hc, hc0, g, hg⟩ := artin_galois_eq_lem_3898 (hint i).1
      exact ⟨c, hc, hc0, g, hg, fun h' => absurd h' h⟩
  choose c hc hc0 g hg hgx using key
  refine ⟨g, ?_, ?_, ?_⟩
  · let w : Fin f.natDegree → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, artin_galois_mem_lem_248 f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    convert hli.units_smul w using 1
    funext i
    rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    exact hg i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, hgx i hi⟩
  · intro i O hO
    have e : ι (g i) / ι (C X) = c i * (φ i / ι (C X)) := by
      rw [← mul_div_assoc]
      exact congrArg (· / ι (C X)) (hg i)
    rw [e]
    exact mul_mem (hO.1 _ (artin_galois_mem_lem_248 f (hc i)))
      (artin_galois_mem_lem_1224 O hO.1 hO.2 (hint i).2)

theorem coeff_mem_of_nat_deg_lem_2 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (i : ℕ) :
    (minpolyDiv (artinGaloisDef_1404 f) (ι X)).coeff i ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
  have hy : ι X ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have matrix_linear_eq_lem_10524 : ∀ j, algebraMap (artinGaloisDef_1404 f) E ((minpoly (artinGaloisDef_1404 f) (ι X)).coeff (j + 1)) ∈
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    rw [matrix_linear_eq_of_lin_indep_nat_deg_lem hf hd, mvpolyPolyMvpolyDef_52, coeff_sub, coeff_C_succ, sub_zero, coeff_map]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (poly_abs_mem_lem_2 f _)
  by_contra H
  have : ∀ j, (minpolyDiv (artinGaloisDef_1404 f) (ι X)).coeff (i + j) ∉
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    induction j with
    | zero => exact H
    | succ j IH =>
      intro H'
      apply IH
      rw [coeff_minpolyDiv]
      exact add_mem (matrix_linear_eq_lem_10524 _) (mul_mem H' hy)
  apply this ((minpolyDiv (artinGaloisDef_1404 f) (ι X)).natDegree + 1)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact zero_mem _

theorem deriv_eq_of_nat_deg_lem_6 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : E)
    (hα : ∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (artinGaloisDef_1404 f) E (α * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    ∃ c ∈ artinGaloisDef_1182 f, c ≠ 0 ∧ ∃ A : BinaryPolynomial, algebraMap BinaryPolynomial E A = c * (α * ι (derivative f)) := by
  have : FiniteDimensional (artinGaloisDef_1404 f) E := (IsNatDegNatDegLePred hf hd).finite
  have hfy := poly_deriv_ne_zero_of_mvpoly_lem hd
  have hF : aeval (ι X) (derivative (minpoly (artinGaloisDef_1404 f) (ι X))) = ι (derivative f) := by
    rw [matrix_linear_eq_of_lin_indep_nat_deg_lem hf hd, mvpolyPolyMvpolyDef_52, derivative_sub, derivative_C, sub_zero, derivative_map,
      aeval_def,
      eval₂_map]
    exact nat_deg_le_lem_160 _
  have matrix_linear_eq_lem_5150 : α * ι (derivative f) = ∑ i : Fin (IsNatDegNatDegLePred hf hd).dim,
      (Algebra.trace (artinGaloisDef_1404 f) E (α * ι X ^ (i : ℕ)) : E) *
        (minpolyDiv (artinGaloisDef_1404 f) (ι X)).coeff (i : ℕ) := by
    conv_lhs => rw [← (IsNatDegNatDegLePred hf hd).basis.traceDual.sum_repr α]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply, PowerBasis.coe_basis, artin_galois_eq_of_nat_deg_lem_16, hF, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    field_simp
  have hmem : α * ι (derivative f) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    rw [matrix_linear_eq_lem_5150]
    refine Subalgebra.sum_mem _ fun i _ => mul_mem ?_ (coeff_mem_of_nat_deg_lem_2 hf hd i)
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (hα _ ((artin_galois_prop_of_nat_deg_lem_20 hf hd).pow _))
  obtain ⟨c, hc, hc0, abs_eq_lem_1044⟩ := artin_galois_prop_lem_632 f hmem
  obtain ⟨A, hA⟩ := RingHom.mem_range.1 abs_eq_lem_1044
  exact ⟨c, hc, hc0, A, hA⟩

theorem matrix_linear_prop_lem_1578 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : Fin 2 → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) α)
    (h : ∀ i, (∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (artinGaloisDef_1404 f) E (α i * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) ∧
      ∀ O : ValuationSubring E, (∀ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c ∈ O) → ι (C X) ∉ O →
        O.valuation (ι (C X) * α i) < 1) :
    ∃ A : Fin 2 → BinaryPolynomial, LinearIndependent (ℚ⟮ι f⟯) (fun i => ι (A i)) ∧
      ∀ i, IsDerivValLtPred f (A i) := by
  choose c hc hc0 A hA using fun i => deriv_eq_of_nat_deg_lem_6 hf hd (α i) (h i).1
  have hfy := poly_deriv_ne_zero_of_mvpoly_lem hd
  refine ⟨A, ?_, fun i O hO => ?_⟩
  · let w : Fin 2 → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, artin_galois_mem_lem_248 f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    have det_exists_lem_30 : LinearMap.ker (LinearMap.mulRight (ℚ⟮ι f⟯) (ι (derivative f))) = ⊥ :=
      LinearMap.ker_eq_bot.2 (mul_left_injective₀ hfy)
    convert (hli.units_smul w).map' _ det_exists_lem_30 using 1
    funext i
    rw [Function.comp_apply, LinearMap.mulRight_apply, Pi.smul_apply', Units.smul_def,
      Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
    change algebraMap BinaryPolynomial E (A i) = _
    rw [hA, mul_assoc]
  · have e : ι (C X) * ι (A i) / ι (derivative f) = c i * (ι (C X) * α i) := by
      change ι (C X) * algebraMap BinaryPolynomial E (A i) / ι (derivative f) = _
      rw [hA]
      field_simp
    rw [e, map_mul]
    calc O.valuation (c i) * O.valuation (ι (C X) * α i)
        ≤ 1 * O.valuation (ι (C X) * α i) :=
          mul_le_mul_left (O.valuation_le_one ⟨_, hO.1 _ (artin_galois_mem_lem_248 f (hc i))⟩) _
      _ < 1 := by
          rw [one_mul]
          exact (h i).2 O (fun c => hO.1 _ c.2) hO.2

end Cases

end WittSubspaceNs1152

open WittSubspaceNs1152 in
theorem witt_subspace_eq_lem_192 : WittSubspaceNs1152 := by
  intro R f hf hd hc
  have hfin : FiniteDimensional (artinGaloisDef_1404 f) E := (IsNatDegNatDegLePred hf hd).finite
  have polynomial_rings_eq_lem_148 : ∀ z : E, IsAlgebraic (ℚ⟮ι f⟯) z → ∃ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c = z :=
    fun z hz => ⟨⟨z, hc z hz⟩, rfl⟩
  rcases R (ℚ⟮ι f⟯) E (ι (C X)) (schemes_curves_prop_lem_6 hd) hfin polynomial_rings_eq_lem_148 with ⟨φ, hli, hx, hint⟩ | ⟨α, hli, h⟩
  · exact Or.inl (artin_galois_exists_of_lin_indep_nat_deg_lem _ (finrank_matrix_eq_lem hf hd) φ hli hx hint)
  · exact Or.inr (matrix_linear_prop_lem_1578 hf hd α hli h)

end Arithmetic2.Deduction.RationalValues
