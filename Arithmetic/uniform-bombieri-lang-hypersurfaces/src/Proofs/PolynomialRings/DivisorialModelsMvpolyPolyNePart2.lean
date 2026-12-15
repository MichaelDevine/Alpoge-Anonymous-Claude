module
public import Proofs.PolynomialRings.DivisorialModelsRing
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs626

theorem mvpoly_poly_ne_lem_8 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (core_arithmetic_eq_lem_15176 i)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1104 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Empty → K) (z : Fin n → K) (y : K)
    (p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ)) :
    mvpolyPolyDef_778 z y (p.map (rename (Equiv.emptySum Empty (Fin n))).toRingHom) = mvpolyPolyDef_1352 c z y p := by
  have h : (aeval z).toRingHom.comp (rename (Equiv.emptySum Empty (Fin n))).toRingHom = abelianHeightsDef_36 c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [abelianHeightsDef_36]
    · rintro (k | i)
      · exact k.elim
      · simp [abelianHeightsDef_36]
  rw [mvpolyPolyDef_778, Polynomial.eval₂_map, h]
  rfl

end PolynomialRingsNs626

theorem polynomial_rings_eq_lem_5026 : PolynomialRingsNs626 := by
  intro hS dual G G' hL h_eq_hyp_746 hmonic g K _ _ n z h_mem_hyp_2074
  classical
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_mem_hyp_2074
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  let c : Empty → K := fun k => k.elim
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) z := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hb
  obtain ⟨D, h_step_hyp_23160, h_sum_hyp_218⟩ := dual K (gen c) n z hbasis
  have hmem : ∀ x : K, x ∈ gen w := fun x => hgen ▸ IntermediateField.mem_top
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro x _
    have h1 : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin (gen c) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w))
    exact h1 (hmem x)
  let X : PolynomialRingsNs44 :=
    { K := K
      κ := gen c
      val_fld_5326 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := n
      T := z
      basis := hbasis
      D := D
      vertical := h_step_hyp_23160
      dual := h_sum_hyp_218 }
  have h_eq_hyp_6796 : Field.Sized2 (3 * g + 1) X z c w := by
    refine ⟨hz, rfl, ?_, ?_, fun k => k.elim, fun l => PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (by omega) (hw l),
      fun i => PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (by omega) (PolynomialRingsNs626.mvpoly_poly_ne_lem_8 z i)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w)) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact hgen
    · change Fintype.card (Fin n) + Fintype.card Empty + Fintype.card (Fin s) + n ≤ 3 * g + 1
      simp only [Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, val_fld_2606, h_step_hyp_44912, h_step_hyp_59764, witt_subspace_prop_of_mvpoly_poly_lem_138, diff_deriv_eq_lem_12, -, hrep⟩ := hmonic (3 * g + 1) X _ _ _ z c w h_eq_hyp_6796
  have hbound : G (3 * g + 1) ≤ G' g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact hL.le (i := 2) (show G (3 * g + 1) ≤ G (G g) from hG.1 ((h2.trans h1).trans (hG.2 g))) (by norm_num)
  have htop : (gen fun o : Option (Fin n) => o.elim ϑ z) = ⊤ := by
    set L := gen fun o : Option (Fin n) => o.elim ϑ z
    have h_mem_hyp_3538 : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have h_le_hyp_12176 : ϑ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hcz : ∀ k, Sum.elim c z k ∈ L := by
      rintro (k | i)
      · exact k.elim
      · exact h_mem_hyp_3538 i
    have h_poly_hyp_10 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ), mvpolyPolyDef_1352 c z ϑ p ∈ L := by
      intro p
      rw [mvpolyPolyDef_1352, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun k _ => mul_mem (PolynomialRingsNs626.eval₂_mem L _ hcz _) (pow_mem h_le_hyp_12176 _)
    rw [eq_top_iff]
    intro x _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem x)
    rintro _ ⟨l, rfl⟩
    obtain ⟨q, p, -, -, polynomial_rings_eq_lem_1442, h_step_hyp_14030⟩ := hrep (3 * g + 1) le_rfl (w l)
      (PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (by omega) (hw l))
    have hwl : w l = mvpolyPolyDef_1352 c z ϑ p / abelianHeightsDef_36 c z q := eq_div_of_mul_eq polynomial_rings_eq_lem_1442 (by rw [mul_comm]; exact h_step_hyp_14030)
    rw [hwl]
    exact div_mem (h_poly_hyp_10 p) (PolynomialRingsNs626.eval₂_mem L _ hcz q)
  refine ⟨ϑ, W.map (rename (R := ℤ) (Equiv.emptySum Empty (Fin n))).toRingHom,
    ⟨h_step_hyp_59764.map _, ?_, ?_, htop⟩, ⟨?_, fun k => ?_⟩,
    PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 hbound val_fld_2606⟩
  · rw [PolynomialRingsNs626.polynomial_rings_eq_of_mvpoly_poly_lem_1104 c]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  · rw [Polynomial.derivative_map, PolynomialRingsNs626.polynomial_rings_eq_of_mvpoly_poly_lem_1104 c]
    exact diff_deriv_eq_lem_12
  · exact (Polynomial.natDegree_map_le).trans (h_step_hyp_44912.1.trans hbound)
  · rw [Polynomial.coeff_map]
    exact PolynomialRingsNs264.AbelianHeightsNs390.witt_subspace_prop_of_mvpoly_poly_lem_190 hbound
      ((combinatorics_graph_eq_lem_6106 _ (Fin n) (G (3 * g + 1)) 0 (W.coeff k) 0).2.2.2.2.2.2.2.2.2.1 (h_step_hyp_44912.2 k) _)

end Arithmetic2.DivisorialModels
