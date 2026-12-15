module
public import Proofs.CombinatoricsGraph.CurveReductionSetsNcardSumLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

def IsSubadditiveTensorNorm.CombinatoricsGraphValuesNs (ν : IsSubadditiveTensorNorm R) (ρ : R →+* S) (Z : Set S) : Prop := ∀ z ∈ Z, ∃ r, ν.size r ≤ 1 ∧ ρ r = z

private theorem nat_deg_le_of_coeff_lem_8 (ν : IsSubadditiveTensorNorm R) (ρ : R →+* S) {q : S[X]} {c : ℕ}
    (h : ∀ k, ∃ r, ν.size r ≤ c ∧ ρ r = q.coeff k) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.witt_subspace_eq_of_mvpoly_poly_lem.size q₀ ≤ q.natDegree + c := by
  choose r hr hρ using h
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), monomial k (r k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    simp only [map_monomial, hρ]
    exact (q.as_sum_range' _ (Nat.lt_succ_self _)).symm
  · refine ν.core_arithmetic_le_of_coeff_nat_deg_lem_2 ?_ fun k => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · exact hr k
      · rw [ν.size_zero]
        exact Nat.zero_le _

namespace IsSubadditiveTensorNorm.CombinatoricsGraphValuesNs

variable {ν : IsSubadditiveTensorNorm R} {ρ : R →+* S} {Z W : Set S}

theorem mono (h : ν.CombinatoricsGraphValuesNs ρ Z) (hW : W ⊆ Z) : ν.CombinatoricsGraphValuesNs ρ W :=
  fun z hz => h z (hW hz)

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

theorem lin_indep_matrix_det_exists_lem (h : ν.CombinatoricsGraphValuesNs ρ Z) {z : S} (hz : z ∈ Z) : ∃ r, ρ r = z ∧ ν.size r ≤ G^[i + 5] b := by
  obtain ⟨r, hr, e⟩ := h z hz
  exact ⟨r, e, hr.trans (hG.matrix_linear_le_lem_14 (i := i + 4))⟩

theorem witt_poly_coeff_eq_lem_2 {q : S[X]} (h : ν.CombinatoricsGraphValuesNs ρ (mvpolyPolyDef_422 q)) (hq : (coreArithmeticDef_2662 S).witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.witt_subspace_eq_of_mvpoly_poly_lem.size q₀ ≤ G^[i + 5] b := by
  obtain ⟨q₀, e, hs⟩ := nat_deg_le_of_coeff_lem_8 ν ρ fun k => h _ (Set.mem_range_self k)
  rw [nat_deg_le_lem_46] at hq
  exact ⟨q₀, e, hs.trans (hG.up (hG.combinatorics_graph_le_lem_26 hq) (by omega))⟩

theorem core_arithmetic_mem_lem_204 {q : S[X][Y]} (h : ν.CombinatoricsGraphValuesNs ρ (coeffDef_48 q)) (hq : (coreArithmeticDef_2662 S).CombinatoricsGraphNs350.size q ≤ G^[i] b) :
    ∃ q₀ : R[X][Y], q₀.map (mapRingHom ρ) = q ∧ ν.CombinatoricsGraphNs350.size q₀ ≤ G^[i + 5] b := by
  have hc : ∀ j, ∃ p : R[X], ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i + 2] b ∧ mapRingHom ρ p = q.coeff j := by
    intro j
    obtain ⟨p, e, hp⟩ := nat_deg_le_of_coeff_lem_8 ν ρ (q := q.coeff j) fun k => h _ ⟨(k, j), rfl⟩
    refine ⟨p, hp.trans ?_, by rw [coe_mapRingHom, e]⟩
    have h₁ := (coreArithmeticDef_2662 S).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hq j
    rw [nat_deg_le_lem_46] at h₁
    exact hG.combinatorics_graph_le_lem_26 h₁
  obtain ⟨q₀, e, hs⟩ := nat_deg_le_of_coeff_lem_8 ν.witt_subspace_eq_of_mvpoly_poly_lem (mapRingHom ρ) hc
  refine ⟨q₀, e, hs.trans ?_⟩
  have h₂ : q.natDegree ≤ G^[i] b := (coreArithmeticDef_2662 S).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hq
  exact hG.up (hG.log_le_lem_14 (hG.up h₂ (by omega)) le_rfl) (by omega)

end IsSubadditiveTensorNorm.CombinatoricsGraphValuesNs

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502}
include hG

theorem CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem {t : CoreArithmeticNs1012 s S} (ht : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 S) (G^[i] b))
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) : ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : IsSubadditiveTensorNorm R) (ρ : R →+* S), ν.CombinatoricsGraphValuesNs ρ Z →
        ∃ t₀ : CoreArithmeticNs1012 s R, t₀.schemesCurvesDef_528 ρ = t ∧ t₀.CoreArithmeticNs3446 ν (G^[i + 5] b) := by
  refine ⟨Set.range t.core ∪ Set.range t.branch ∪
      Set.range (fun p : Σ k : CoreArithmeticNs88 s.σ.g, Fin (coreArithmeticDef_1262 s.σ.g k.1) × CoreArithmeticStruct2 (k.1 * s.σ.coreArithmeticDef_362 ^ 2) =>
        t.left p.1 p.2.1 p.2.2) ∪ {t.U, t.prop_fld_1488, t.q, t.abs_eq_lem_636} ∪
      ⋃ η, coeffDef_48 (t.mvpolyPolyMvpolyDef_354 η) ∪ mvpolyPolyDef_422 (t.denom η) ∪ mvpolyPolyDef_422 (t.prop_fld_1540 η), ?_, ?_⟩
  · have hA := hG.ncard_le_lem_76 (hs.model.card_le_lem_1236 hG) t.core
    have hB := hG.ncard_le_lem_76 (hG.up (hs.branch.card_le_lem_1176 hG) (by omega : i + 3 ≤ i + 16)) t.branch
    have hg := hs.model.genus
    have hp := hs.model.core_arithmetic_le_lem_2126 hG
    have hL : Nat.card (Σ k : CoreArithmeticNs88 s.σ.g, Fin (coreArithmeticDef_1262 s.σ.g k.1) × CoreArithmeticStruct2 (k.1 * s.σ.coreArithmeticDef_362 ^ 2)) ≤
        G^[i + 16] b := by
      refine hG.up (hG.card_le_lem_1206 (hG.up (card_le_lem_554 hG hg) (by omega : i + 6 ≤ i + 10)) fun k => ?_)
        (by omega)
      have hk := exp_le_lem_82 hG hg k
      have hd : k.1 * s.σ.coreArithmeticDef_362 ^ 2 ≤ G^[i + 6] b :=
        hG.tensor_liouville_le_lem_8 (hG.up hk (by omega))
          (hG.artin_galois_le_of_nat_deg_lem (hG.up hp (by omega)) (show 2 ≤ G^[i + 4] b from hG.combinatorics_graph_le_lem_30 (by norm_num)))
      exact hG.card_le_lem_482 (hG.card_le_lem_784 (hG.up (core_arithmetic_le_lem_6530 hG (i := i + 5) (hG.up hg (by omega)) hk)
        (by omega))) (hG.up (hG.card_le_lem_222 hd) (by omega))
    have hC := hG.ncard_le_lem_76 hL fun p => t.left p.1 p.2.1 p.2.2
    have hD : ({t.U, t.prop_fld_1488, t.q, t.abs_eq_lem_636} : Set S).encard ≤ (G^[i + 4] b : ℕ) :=
      hG.ncard_le_lem _ (hG.ncard_le_lem _ (hG.ncard_le_lem _ (hG.card_ncard_le_lem_6 (i := i) _)))
    have hE : (⋃ η, coeffDef_48 (t.mvpolyPolyMvpolyDef_354 η) ∪ mvpolyPolyDef_422 (t.denom η) ∪ mvpolyPolyDef_422 (t.prop_fld_1540 η)).encard ≤
        (G^[i + 8] b : ℕ) := by
      refine hG.ncard_le_of_card_lem_10 (hG.up (hs.card_le_lem_1110 hG) (by omega)) fun η => ?_
      refine hG.ncard_le_lem_2 (hG.ncard_le_lem_2 ((coreArithmeticDef_2662 S).ncard_le_lem_10 hG (ht.mvpolyPolyMvpolyDef_354 η))
        (hG.ncard_le_lem_58 ((coreArithmeticDef_2662 S).ncard_le_lem_112 hG (ht.denom η)) (by omega))) ?_
      exact hG.ncard_le_lem_58 ((coreArithmeticDef_2662 S).ncard_le_lem_112 hG (ht.prop_fld_1540 η)) (by omega)
    have h₁ := hG.ncard_le_lem_2 hA hB
    have h₂ := hG.ncard_le_lem_2 h₁ (hG.ncard_le_lem_58 hC (by omega))
    have h₃ := hG.ncard_le_lem_2 h₂ (hG.ncard_le_lem_58 hD (by omega))
    exact hG.ncard_le_lem_58 (hG.ncard_le_lem_2 h₃ (hG.ncard_le_lem_58 hE (by omega))) (by omega)
  intro R _ ν ρ hρ
  choose core h_norm_lt_hyp_26 h_step_hyp_44280 using fun l => hρ (t.core l) (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  choose branch h_step_hyp_3848 h_step_hyp_25082 using fun l => hρ (t.branch l) (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
  choose left hleft h_step_hyp_41198 using fun k a c => hρ (t.left k a c) (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))
  obtain ⟨U, hU, combinatoricsGraphDef_120⟩ := hρ t.U (Or.inl (Or.inr (Or.inl rfl)))
  obtain ⟨prop_fld_1488, hUinv, h_step_hyp_25168⟩ := hρ t.prop_fld_1488 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨q, hq, eq⟩ := hρ t.q (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨abs_eq_lem_636, h_lt_hyp_1826, h_step_hyp_3312⟩ := hρ t.abs_eq_lem_636 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  choose cof h_step_hyp_6706 h_eq_hyp_4600 using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩)).core_arithmetic_mem_lem_204 hG (ht.mvpolyPolyMvpolyDef_354 η)
  choose den h_step_hyp_50050 hden using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩)).witt_poly_coeff_eq_lem_2 hG (ht.denom η)
  choose coeff_nat_deg_sum_iff_lem h_step_hyp_14428 hwit using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩)).witt_poly_coeff_eq_lem_2 hG (ht.prop_fld_1540 η)
  have h₁ : 1 ≤ G^[i + 5] b := hG.matrix_linear_le_lem_14 (i := i + 4)
  refine ⟨⟨core, branch, left, U, prop_fld_1488, q, abs_eq_lem_636, cof, den, coeff_nat_deg_sum_iff_lem, t.prop_fld_352⟩, ?_, ?_⟩
  · simp only [CoreArithmeticNs1012.schemesCurvesDef_528, h_step_hyp_44280, h_step_hyp_25082, h_step_hyp_41198, combinatoricsGraphDef_120, h_step_hyp_25168, eq, h_step_hyp_3312, h_step_hyp_6706, h_step_hyp_50050, h_step_hyp_14428]
  · exact ⟨fun l => (h_norm_lt_hyp_26 l).trans h₁, fun l => (h_step_hyp_3848 l).trans h₁, fun k a c => (hleft k a c).trans h₁,
      hU.trans h₁, hUinv.trans h₁, hq.trans h₁, h_lt_hyp_1826.trans h₁, h_eq_hyp_4600, hden, hwit,
      fun η => hG.up (ht.prop_fld_352 η) (by omega)⟩

end Arithmetic2.CurveReduction
