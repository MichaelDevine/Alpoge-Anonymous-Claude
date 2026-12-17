module
public import Proofs.Derivation.DerivationMvpolyPoly35
import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.NumberField.NumberFieldMvpolyLog6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs1966

theorem aux_lem_13324 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    aux_sym_9536 1 y (y i) := by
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
    (v : σ → K) (aux_sym_6589 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (aux_sym_6589 i)

theorem eq_of_mvpoly_poly_lem_52 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Empty → K) (z : Fin n → K) (y : K)
    (p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ)) :
    auxDef_7241 z y (p.map (rename (Equiv.emptySum Empty (Fin n))).toRingHom) = mvpolyPolyEvalDef_14 c z y p := by
  have h : (aeval z).toRingHom.comp (rename (Equiv.emptySum Empty (Fin n))).toRingHom = aux_sym_636 c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aux_sym_636]
    · rintro (k | i)
      · exact k.elim
      · simp [aux_sym_636]
  rw [auxDef_7241, Polynomial.eval₂_map, h]
  rfl

end AuxNs1966

theorem aux_lem_22546 : AuxNs1966 := by
  intro hS dual G G' hL h_step_4500 hmonic g K _ _ n z h_step_26873
  classical
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_step_26873
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  let c : Empty → K := fun k => k.elim
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) z := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hb
  obtain ⟨D, h_step_20501, h_step_35907⟩ := dual K (gen c) n z hbasis
  have hmem : ∀ x : K, x ∈ gen w := fun x => hgen ▸ IntermediateField.mem_top
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro x _
    have h1 : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin (gen c) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w))
    exact h1 (hmem x)
  let X : AuxStruct16 :=
    { K := K
      κ := gen c
      fld_2344 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := n
      T := z
      basis := hbasis
      D := D
      vertical := h_step_20501
      dual := h_step_35907 }
  have h_step_39017 : Field.AuxNs302 (3 * g + 1) X z c w := by
    refine ⟨hz, rfl, ?_, ?_, fun k => k.elim, fun l => AuxNs890.aux_sym_7242.aux_sym_10705 (by omega) (hw l),
      fun i => AuxNs890.aux_sym_7242.aux_sym_10705 (by omega) (AuxNs1966.aux_lem_13324 z i)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w)) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact hgen
    · change Fintype.card (Fin n) + Fintype.card Empty + Fintype.card (Fin s) + n ≤ 3 * g + 1
      simp only [Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, aux_sym_4395, h_step_39649, h_step_52881, aux_sym_5102, aux_sym_2511, -, hrep⟩ := hmonic (3 * g + 1) X _ _ _ z c w h_step_39017
  have hbound : G (3 * g + 1) ≤ G' g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact hL.le (i := 2) (show G (3 * g + 1) ≤ G (G g) from hG.1 ((h2.trans h1).trans (hG.2 g))) (by norm_num)
  have htop : (gen fun o : Option (Fin n) => o.elim ϑ z) = ⊤ := by
    set L := gen fun o : Option (Fin n) => o.elim ϑ z
    have h_step_45742 : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have h_step_43734 : ϑ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hcz : ∀ k, Sum.elim c z k ∈ L := by
      rintro (k | i)
      · exact k.elim
      · exact h_step_45742 i
    have h_step_6557 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ), mvpolyPolyEvalDef_14 c z ϑ p ∈ L := by
      intro p
      rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun k _ => mul_mem (AuxNs1966.eval₂_mem L _ hcz _) (pow_mem h_step_43734 _)
    rw [eq_top_iff]
    intro x _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem x)
    rintro _ ⟨l, rfl⟩
    obtain ⟨q, p, -, -, aux_sym_2439, h_step_12378⟩ := hrep (3 * g + 1) le_rfl (w l)
      (AuxNs890.aux_sym_7242.aux_sym_10705 (by omega) (hw l))
    have hwl : w l = mvpolyPolyEvalDef_14 c z ϑ p / aux_sym_636 c z q := eq_div_of_mul_eq aux_sym_2439 (by rw [mul_comm]; exact h_step_12378)
    rw [hwl]
    exact div_mem (h_step_6557 p) (AuxNs1966.eval₂_mem L _ hcz q)
  refine ⟨ϑ, W.map (rename (R := ℤ) (Equiv.emptySum Empty (Fin n))).toRingHom,
    ⟨h_step_52881.map _, ?_, ?_, htop⟩, ⟨?_, fun k => ?_⟩,
    AuxNs890.aux_sym_7242.aux_sym_10705 hbound aux_sym_4395⟩
  · rw [AuxNs1966.eq_of_mvpoly_poly_lem_52 c]
    exact aux_sym_5102
  · rw [Polynomial.derivative_map, AuxNs1966.eq_of_mvpoly_poly_lem_52 c]
    exact aux_sym_2511
  · exact (Polynomial.natDegree_map_le).trans (h_step_39649.1.trans hbound)
  · rw [Polynomial.coeff_map]
    exact AuxNs890.aux_sym_7242.aux_sym_6714 hbound
      ((aux_lem_31905 _ (Fin n) (G (3 * g + 1)) 0 (W.coeff k) 0).2.2.2.2.2.2.2.2.2.1 (h_step_39649.2 k) _)

end aux_sym_5167.aux_sym_6159
