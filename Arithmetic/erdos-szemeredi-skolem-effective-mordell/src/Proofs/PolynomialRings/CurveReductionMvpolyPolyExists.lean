module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {k : Type} [Field k] [IsAlgClosed k]

theorem mvpoly_poly_exists_lem_208 {σ ι : Type} [Finite σ] (p : ι → MvPolynomial σ k)
    (hp : ∀ x : σ → k, ∃ i, MvPolynomial.eval x (p i) ≠ 0) :
    ∃ T : Finset k, ∀ (V : Subring k), (∀ a ∈ T, a ∈ V) → ∀ q : ι → MvPolynomial σ V,
      (∀ i, MvPolynomial.map V.subtype (q i) = p i) → ∀ (coreArithmeticDef_352 : Type) [Field coreArithmeticDef_352] (r : V →+* coreArithmeticDef_352) (x : σ → coreArithmeticDef_352),
        ∃ i, MvPolynomial.eval₂ r x (q i) ≠ 0 := by
  classical
  have h1 : (1 : MvPolynomial σ k) ∈ Ideal.span (Set.range p) := by
    have core_arithmetic_eq_lem_15176 : (1 : MvPolynomial σ k) ∈
        MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k (Ideal.span (Set.range p))) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      obtain ⟨i, hi⟩ := hp x
      have hz := hx (p i) (Ideal.subset_span ⟨i, rfl⟩)
      exact absurd hz hi
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at core_arithmetic_eq_lem_15176
    obtain ⟨m, hm⟩ := core_arithmetic_eq_lem_15176
    simpa using hm
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support.biUnion fun i => (c i).coeffs, fun V hT q hq coreArithmeticDef_352 _ r x => ?_⟩
  have hlift : ∀ i, ∃ h : MvPolynomial σ V, MvPolynomial.map V.subtype h = c i := by
    intro i
    by_cases hi : i ∈ c.support
    · have hsub : ((c i).coeffs : Set k) ⊆ Set.range V.subtype := by
        intro a ha
        exact ⟨⟨a, hT a (Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)⟩, rfl⟩
      exact MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hi]⟩
  choose h hh using hlift
  have hsum : ∑ i ∈ c.support, h i * q i = 1 := by
    apply MvPolynomial.map_injective _ V.subtype_injective
    simp only [map_sum, map_mul, hh, hq, map_one]
    simpa [Finsupp.sum] using hc
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have := congrArg (MvPolynomial.eval₂Hom r x) hsum
  simp [map_sum, coeff_ne_zero_of_val_lem] at this

private def sumDef_302 {R : Type} [CommRing R] (m N : ℕ) (c : Fin m × Fin (N + 1) → R) : R[X][Y] :=
  X ^ m + ∑ j : Fin m, C (∑ i : Fin (N + 1), C (c (j, i)) * X ^ (i : ℕ)) * X ^ (j : ℕ)

private theorem polynomial_rings_eq_lem_3356 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m N : ℕ)
    (c : Fin m × Fin (N + 1) → R) : (sumDef_302 m N c).map (mapRingHom f) = sumDef_302 m N (f ∘ c) := by
  simp [sumDef_302, Polynomial.map_sum]

private theorem nat_deg_eq_lem_108 {R : Type} [CommRing R] [Nontrivial R] (m N : ℕ)
    (c : Fin m × Fin (N + 1) → R) : (sumDef_302 m N c).natDegree = m := by
  rw [sumDef_302, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

private theorem coeff_nat_deg_eq_lem_30 {R : Type} [CommRing R] {f : R[X][Y]} (hf : f.Monic) {N : ℕ}
    (hN : ∀ j, (f.coeff j).natDegree ≤ N) :
    f = sumDef_302 f.natDegree N (fun t => (f.coeff t.1).coeff t.2) := by
  conv_lhs => rw [hf.as_sum]
  rw [sumDef_302, ← Fin.sum_univ_eq_sum_range (fun j => C (f.coeff j) * X ^ j)]
  refine congrArg (X ^ f.natDegree + ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (fun a => C a * X ^ (j : ℕ)) ?_
  exact (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (hN j))).trans
    (Fin.sum_univ_eq_sum_range (fun i => C ((f.coeff j).coeff i) * X ^ i) (N + 1)).symm

private theorem coeff_eq_lem_322 {R : Type} [CommRing R] (p : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases hm : m = i <;> by_cases hn : n = j <;> simp [hm, hn, coeff_monomial]

private theorem coeff_nat_deg_le_lem_86 {R : Type} [CommRing R] [IsDomain R] {f g H : R[X][Y]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f * g = H) {N : ℕ} (hH : ∀ j, (H.coeff j).natDegree ≤ N) (j : ℕ) :
    (f.coeff j).natDegree ≤ N := by
  have coeff_ne_zero_of_val_lem : ∀ p : R[X][Y], p ≠ 0 → Bivariate.swap p ≠ 0 := fun p hp h0 =>
    hp (by simpa [Bivariate.swap_swap_apply] using congrArg Bivariate.swap h0)
  have hHs : (Bivariate.swap H).natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    ext j
    rw [coeff_eq_lem_322, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hH j) hi)
  rw [← hfg, map_mul, natDegree_mul (coeff_ne_zero_of_val_lem f hf) (coeff_ne_zero_of_val_lem g hg)] at hHs
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [← coeff_eq_lem_322, coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap f).natDegree < i by omega)]
  simp

private def mvpolyPolyDef_122 {R : Type} [CommRing R] (n1 polynomial_rings_not_lem_24 N : ℕ) (G : R[X][Y]) :
    (MvPolynomial ((Fin n1 × Fin (N + 1)) ⊕ (Fin polynomial_rings_not_lem_24 × Fin (N + 1))) R)[X][Y] :=
  sumDef_302 n1 N (fun t => MvPolynomial.X (Sum.inl t)) * sumDef_302 polynomial_rings_not_lem_24 N (fun t => MvPolynomial.X (Sum.inr t)) -
    G.map (mapRingHom MvPolynomial.C)

private theorem mvpoly_poly_eq_lem_1006 {R S : Type} [CommRing R] [CommRing S] (n1 polynomial_rings_not_lem_24 N : ℕ) (G : R[X][Y])
    (φ : MvPolynomial ((Fin n1 × Fin (N + 1)) ⊕ (Fin polynomial_rings_not_lem_24 × Fin (N + 1))) R →+* S) :
    (mvpolyPolyDef_122 n1 polynomial_rings_not_lem_24 N G).map (mapRingHom φ) =
      sumDef_302 n1 N (fun t => φ (MvPolynomial.X (Sum.inl t))) *
        sumDef_302 polynomial_rings_not_lem_24 N (fun t => φ (MvPolynomial.X (Sum.inr t))) - G.map (mapRingHom (φ.comp MvPolynomial.C)) := by
  simp only [mvpolyPolyDef_122, Polynomial.map_sub, Polynomial.map_mul, polynomial_rings_eq_lem_3356, Polynomial.map_map,
    mapRingHom_comp]
  rfl

private theorem coeff_eq_lem_732 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (P : A[X][Y]) (j i : ℕ) :
    ((P.map (mapRingHom φ)).coeff j).coeff i = φ ((P.coeff j).coeff i) := by
  simp [coeff_map]

private theorem polynomial_rings_ne_of_irred_lem (n1 polynomial_rings_not_lem_24 N : ℕ) (h1 : 0 < n1) {G : k[X][Y]} (hG : Irreducible G) :
    ∃ T : Finset k, ∀ V : Subring k, (∀ a ∈ T, a ∈ V) → ∀ G' : V[X][Y], G'.map (mapRingHom V.subtype) = G →
      ∀ (coreArithmeticDef_352 : Type) [Field coreArithmeticDef_352] (r : V →+* coreArithmeticDef_352) (c1 : Fin n1 × Fin (N + 1) → coreArithmeticDef_352) (c2 : Fin polynomial_rings_not_lem_24 × Fin (N + 1) → coreArithmeticDef_352),
        0 < polynomial_rings_not_lem_24 → sumDef_302 n1 N c1 * sumDef_302 polynomial_rings_not_lem_24 N c2 ≠ G'.map (mapRingHom r) := by
  classical
  by_cases h2 : 0 < polynomial_rings_not_lem_24
  swap
  · exact ⟨∅, fun _ _ _ _ _ _ _ _ _ h => absurd h h2⟩
  have hp : ∀ x, ∃ matrix_eq_lem_2552 : ℕ × ℕ, MvPolynomial.eval x (((mvpolyPolyDef_122 n1 polynomial_rings_not_lem_24 N G).coeff matrix_eq_lem_2552.1).coeff matrix_eq_lem_2552.2) ≠ 0 := by
    intro x
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have hm := mvpoly_poly_eq_lem_1006 n1 polynomial_rings_not_lem_24 N G (MvPolynomial.eval x)
    have h0 : (mvpolyPolyDef_122 n1 polynomial_rings_not_lem_24 N G).map (mapRingHom (MvPolynomial.eval x)) = 0 := by
      ext j i
      rw [coeff_eq_lem_732]
      simpa using core_arithmetic_eq_lem_7230 (j, i)
    have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id k := by
      ext a
      simp
    rw [h0, hc, mapRingHom_id, Polynomial.map_id, eq_comm, sub_eq_zero] at hm
    rcases hG.isUnit_or_isUnit hm.symm with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu
      rw [nat_deg_eq_lem_108] at this
      omega
    · have := natDegree_eq_zero_of_isUnit hu
      rw [nat_deg_eq_lem_108] at this
      omega
  obtain ⟨T, hT⟩ := mvpoly_poly_exists_lem_208 _ hp
  refine ⟨T, fun V hV G' hG' coreArithmeticDef_352 _ r c1 c2 _ heq => ?_⟩
  have hq : ∀ matrix_eq_lem_2552 : ℕ × ℕ, MvPolynomial.map V.subtype (((mvpolyPolyDef_122 n1 polynomial_rings_not_lem_24 N G').coeff matrix_eq_lem_2552.1).coeff matrix_eq_lem_2552.2) =
      ((mvpolyPolyDef_122 n1 polynomial_rings_not_lem_24 N G).coeff matrix_eq_lem_2552.1).coeff matrix_eq_lem_2552.2 := by
    intro matrix_eq_lem_2552
    have hm := mvpoly_poly_eq_lem_1006 n1 polynomial_rings_not_lem_24 N G' (MvPolynomial.map V.subtype)
    have hC : G'.map (mapRingHom ((MvPolynomial.map (σ := Fin n1 × Fin (N + 1) ⊕ Fin polynomial_rings_not_lem_24 × Fin (N + 1))
        V.subtype).comp MvPolynomial.C)) = G.map (mapRingHom MvPolynomial.C) := by
      rw [MvPolynomial.map_comp_C, ← hG', Polynomial.map_map, mapRingHom_comp]
    simp only [MvPolynomial.map_X] at hm
    rw [hC] at hm
    have := congrArg (fun P => (P.coeff matrix_eq_lem_2552.1).coeff matrix_eq_lem_2552.2) hm
    rw [coeff_eq_lem_732] at this
    exact this
  obtain ⟨matrix_eq_lem_2552, hji⟩ := hT V hV _ hq coreArithmeticDef_352 r (Sum.elim c1 c2)
  apply hji
  have witt_subspace_eq_zero_lem_174 := mvpoly_poly_eq_lem_1006 n1 polynomial_rings_not_lem_24 N G' (MvPolynomial.eval₂Hom r (Sum.elim c1 c2))
  simp only [MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval₂Hom_comp_C] at witt_subspace_eq_zero_lem_174
  rw [heq, sub_self] at witt_subspace_eq_zero_lem_174
  have := congrArg (fun P => (P.coeff matrix_eq_lem_2552.1).coeff matrix_eq_lem_2552.2) witt_subspace_eq_zero_lem_174
  simpa [coeff_eq_lem_732] using this

theorem irred_eq_lem_14 {G : k[X][Y]} (hm : G.Monic) (hG : Irreducible G) :
    ∃ T : Finset k, ∀ (V : Subring k), (∀ a ∈ T, a ∈ V) → ∀ G' : V[X][Y],
      G'.map (mapRingHom V.subtype) = G → ∀ (coreArithmeticDef_352 : Type) [Field coreArithmeticDef_352] (r : V →+* coreArithmeticDef_352),
        Irreducible (G'.map (mapRingHom r)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, G.natDegree = n := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, (G.coeff j).natDegree ≤ N := by
    refine ⟨G.support.sup fun j => (G.coeff j).natDegree, fun j => ?_⟩
    by_cases hj : j ∈ G.support
    · exact Finset.le_sup (f := fun j => (G.coeff j).natDegree) hj
    · rw [notMem_support_iff.mp hj, natDegree_zero]
      exact Nat.zero_le _
  have key : ∀ n1 : ℕ, ∃ T : Finset k, 0 < n1 → ∀ V : Subring k, (∀ a ∈ T, a ∈ V) → ∀ G' : V[X][Y],
      G'.map (mapRingHom V.subtype) = G → ∀ (coreArithmeticDef_352 : Type) [Field coreArithmeticDef_352] (r : V →+* coreArithmeticDef_352)
        (c1 : Fin n1 × Fin (N + 1) → coreArithmeticDef_352) (c2 : Fin (n - n1) × Fin (N + 1) → coreArithmeticDef_352),
        0 < n - n1 → sumDef_302 n1 N c1 * sumDef_302 (n - n1) N c2 ≠ G'.map (mapRingHom r) := by
    intro n1
    by_cases h1 : 0 < n1
    · obtain ⟨T, hT⟩ := polynomial_rings_ne_of_irred_lem n1 (n - n1) N h1 hG
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose T hT using key
  refine ⟨(Finset.range n).biUnion T, fun V hV G' hG' coreArithmeticDef_352 _ r => ?_⟩
  have hinj : Function.Injective (mapRingHom V.subtype) := Polynomial.map_injective _ V.subtype_injective
  have h_step_hyp_36782 : G'.Monic := by
    have h := hm.leadingCoeff
    rw [← hG', leadingCoeff_map_of_injective hinj] at h
    exact hinj (h.trans (map_one _).symm)
  have IsPolyCoeffNatDegLePred6 : G'.natDegree = n := by
    rw [← hn, ← hG', natDegree_map_eq_of_injective hinj]
  have hcoeff : ∀ j, ((G'.map (mapRingHom r)).coeff j).natDegree ≤ N := by
    intro j
    rw [coeff_map, coe_mapRingHom]
    refine natDegree_map_le.trans ?_
    have := hN j
    rw [← hG', coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective V.subtype_injective] at this
    exact this
  have h_le_hyp_6318 : (G'.map (mapRingHom r)).Monic := h_step_hyp_36782.map _
  have h_tot_deg_hyp_2 : (G'.map (mapRingHom r)).natDegree = n := by rw [h_step_hyp_36782.natDegree_map, IsPolyCoeffNatDegLePred6]
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    intro h0
    have h1 : G = 1 := (Polynomial.Monic.natDegree_eq_zero hm).mp (hn.trans h0)
    exact not_irreducible_one (h1 ▸ hG)
  rw [h_le_hyp_6318.irreducible_iff_natDegree]
  refine ⟨fun h1 => core_arithmetic_le_lem_1142 (by rw [← h_tot_deg_hyp_2, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hfd : f.natDegree + g.natDegree = n := by rw [← h_tot_deg_hyp_2, ← hfg, hf.natDegree_mul hg]
  have hfN := coeff_nat_deg_le_lem_86 hf.ne_zero hg.ne_zero hfg hcoeff
  have h_le_hyp_7400 := coeff_nat_deg_le_lem_86 hg.ne_zero hf.ne_zero ((mul_comm g f).trans hfg) hcoeff
  have h_nat_deg_le_hyp_24 : g.natDegree = n - f.natDegree := by omega
  have hT' := hT f.natDegree (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem.1) V
    (fun a ha => hV a (Finset.mem_biUnion.mpr ⟨f.natDegree, Finset.mem_range.mpr (by omega), ha⟩)) G' hG' coreArithmeticDef_352 r
    (fun t => (f.coeff t.1).coeff t.2)
  rw [← h_nat_deg_le_hyp_24] at hT'
  exact hT' (fun t => (g.coeff t.1).coeff t.2) (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem.2)
    (by rw [← coeff_nat_deg_eq_lem_30 hf hfN, ← coeff_nat_deg_eq_lem_30 hg h_le_hyp_7400, hfg])

end Arithmetic2.CurveReduction
