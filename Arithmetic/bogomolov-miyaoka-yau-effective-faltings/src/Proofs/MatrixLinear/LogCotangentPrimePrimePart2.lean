module
public import Proofs.WittSubspace.LogCotangentIntegralAt
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial PolynomialRingsNs1216

namespace MatrixLinearNs2324
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

def primePrimeDef (G : ω.PolynomialRingsNs1508) (o o' : Fin (r + 1)) : Set (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Set.range (fun i => rename Sum.inl (ρ i)) ∪ Set.range (fun i => rename Sum.inr (ρ i)) ∪
    {X (Sum.inl o) - 1, X (Sum.inr o') - 1} ∪ {q | ∃ j h_step_hyp_44458, ω.Λ h_step_hyp_44458 = ∅ ∧ q = G.law j h_step_hyp_44458}

theorem sum_eq_of_mvpoly_poly_lem_72 (G : ω.PolynomialRingsNs1508) {o o' : Fin (r + 1)} {L : Type} [Field L] [Algebra k L]
    {x y : Fin (r + 1) → L} (hx : ω.IsAbelianHeightsEqZeroPred8 o x) (hy : ω.IsAbelianHeightsEqZeroPred8 o' y) {q} (hq : q ∈ primePrimeDef G o o') :
    aeval (Sum.elim x y) q = 0 ∨ ∃ j h_step_hyp_44458, ω.Λ h_step_hyp_44458 = ∅ ∧ q = G.law j h_step_hyp_44458 := by
  rcases hq with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | hq
  · left
    rw [aeval_rename, Sum.elim_comp_inl]
    exact hx.2.2 i
  · left
    rw [aeval_rename, Sum.elim_comp_inr]
    exact hy.2.2 i
  · left
    rcases hq with rfl | rfl
    · simp [hx.2.1]
    · simp [hy.2.1]
  · exact Or.inr hq

theorem ideal_eq_lem_162 (hρ : Homogeneous2 ρ) (G : ω.PolynomialRingsNs1508) {o o' : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (ho' : ω.Λ o' = ∅) : Ideal.span (primePrimeDef G o o') = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ k M) ∘ X
  have witt_subspace_eq_zero_lem_174 : ∀ q ∈ primePrimeDef G o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have h_step_hyp_260 : ∀ (b : Fin (r + 1)) (s : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1)), ω.Λ b = ∅ →
      (∀ i, rename s (ρ i) ∈ primePrimeDef G o o') → X (s b) - 1 ∈ primePrimeDef G o o' → ω.IsAbelianHeightsEqZeroPred8 b (e ∘ s) := by
    intro b s hb h_le_hyp_10892 hs
    refine ⟨hb, ?_, fun i => ?_⟩
    · have h := witt_subspace_eq_zero_lem_174 _ hs
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    · rw [← aeval_rename]
      exact witt_subspace_eq_zero_lem_174 _ (h_le_hyp_10892 i)
  have hx := h_step_hyp_260 o Sum.inl ho (fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))) (Or.inl (Or.inr (Or.inl rfl)))
  have hy := h_step_hyp_260 o' Sum.inr ho' (fun i => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    (Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨P, hP⟩ := CoreArithmeticNs62.polynomial_rings_prop_lem_754 hρ hx.2.2 ⟨o, ho, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := CoreArithmeticNs62.polynomial_rings_prop_lem_754 hρ hy.2.2 ⟨o', ho', by rw [hy.2.1]; exact one_ne_zero⟩
  obtain ⟨j, l, hjl⟩ := G.complete _ P Q _ _ hP hQ
  obtain ⟨h_step_hyp_44458, h_le_hyp_5374, hz⟩ := (G.sound _ P Q _ _ hP hQ j l hjl).polynomial_rings_eq_lem_40
  apply hz
  rw [Sum.elim_comp_inl_inr]
  exact witt_subspace_eq_zero_lem_174 _ (Or.inr ⟨j, h_step_hyp_44458, h_le_hyp_5374, rfl⟩)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {σ L : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (p : MvPolynomial σ k)
    (hp : ∀ t ∈ p.coeffs, algebraMap k L t ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) : aeval x p ∈ O := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hp _ (coeff_mem_coeffs m (mem_support_iff.mp hm)))
    (prod_mem fun i _ => pow_mem (hx i) _)

theorem matrix_linear_prop_lem_1668 {L : Type} [Field L] [Algebra k L] {O : ValuationSubring L} {P : ω.CoreArithmeticNs62 L} {x y}
    (hx : P.ConvexMeasureNs74 x) (hy : P.ConvexMeasureNs74 y) (h : IntegralAt ω.Λ O x) : IntegralAt ω.Λ O y := by
  obtain ⟨u, hu, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  obtain ⟨o, ho, hxo, hO⟩ := h
  refine ⟨o, ho, by simp [hu, hxo], fun l => ?_⟩
  simpa [mul_div_mul_left _ _ hu] using hO l

theorem matrix_linear_exists_lem_816 (hρ : Homogeneous2 ρ) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {P : ω.CoreArithmeticNs62 L} {x} (hP : P.ConvexMeasureNs74 x) (hx : IntegralAt ω.Λ O x) :
    ∃ o x', ω.IsAbelianHeightsEqZeroPred8 o x' ∧ P.ConvexMeasureNs74 x' ∧ ∀ l, x' l ∈ O := by
  obtain ⟨o, ho, hxo, hO⟩ := hx
  have h := hP.smul (inv_ne_zero hxo)
  refine ⟨o, _, ⟨ho, ?_, CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ h⟩, h, fun l => ?_⟩
  · simp [hxo]
  · simpa [div_eq_inv_mul] using hO l

theorem matrix_linear_prop_of_mvpoly_poly_lem_18 (G : ω.PolynomialRingsNs1508) {o o' : Fin (r + 1)} {n : ℕ}
    {f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hg : ∀ i, g i ∈ primePrimeDef G o o')
    (hfg : ∑ i, f i * g i = 1) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hf : ∀ i, ∀ t ∈ (f i).coeffs, algebraMap k L t ∈ O)
    (h_step_hyp_28838 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O) {P Q : G.CoreArithmeticNs62 L} {x y}
    (hx : ω.IsAbelianHeightsEqZeroPred8 o x) (hy : ω.IsAbelianHeightsEqZeroPred8 o' y) (hPx : P.ConvexMeasureNs74 x) (h_step_hyp_38968 : Q.ConvexMeasureNs74 y) (h_eq_hyp_5250 : ∀ l, x l ∈ O)
    (h_mem_hyp_2612 : ∀ l, y l ∈ O) : ∃ z, (P - Q).ConvexMeasureNs74 z ∧ IntegralAt ω.Λ O z := by
  have h_mem_hyp_2528 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [h_eq_hyp_5250, h_mem_hyp_2612]
  obtain ⟨j, h_step_hyp_44458, h_le_hyp_5374, hv1⟩ : ∃ j h_step_hyp_44458, ω.Λ h_step_hyp_44458 = ∅ ∧ 1 ≤ O.valuation (aeval (Sum.elim x y) (G.law j h_step_hyp_44458)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval (Sum.elim x y) (f i) * aeval (Sum.elim x y) (g i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases sum_eq_of_mvpoly_poly_lem_72 G hx hy (hg i) with h0 | ⟨j, h_step_hyp_44458, h_le_hyp_5374, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O _ (hf i) h_mem_hyp_2528))).trans_lt
          (hno j h_step_hyp_44458 h_le_hyp_5374)
    have h1 := congrArg (aeval (Sum.elim x y)) hfg
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  have hle : O.valuation (aeval (Sum.elim x y) (G.law j h_step_hyp_44458)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O _ (h_step_hyp_28838 j h_step_hyp_44458) h_mem_hyp_2528)
  have h1 := le_antisymm hle hv1
  have hz : aeval (Sum.elim x y) (G.law j h_step_hyp_44458) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (aeval (Sum.elim x y) (G.law j h_step_hyp_44458))⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨_, G.sound L P Q x y hPx h_step_hyp_38968 j h_step_hyp_44458 hz, h_step_hyp_44458, h_le_hyp_5374, hz, fun l => ?_⟩
  rw [div_eq_mul_inv]
  exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 O _ (h_step_hyp_28838 j l) h_mem_hyp_2528) hinv

end MatrixLinearNs2324

open MatrixLinearNs2324 in
theorem mvpoly_poly_sum_exists_lem_4 : MatrixLinearNs2324 := by
  intro k _ r ι ρ hρ ω G
  classical
  have hc : ∀ o o' : Fin (r + 1), ∃ (n : ℕ) (f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ω.Λ o = ∅ → ω.Λ o' = ∅ → (∀ i, g i ∈ primePrimeDef G o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : ω.Λ o = ∅ ∧ ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ∈ Ideal.span (primePrimeDef G o o') := by
        rw [ideal_eq_lem_162 hρ G h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  obtain ⟨h_eq_hyp_7248, h_step_hyp_55278, hz₀⟩ := (0 : G.CoreArithmeticNs62 k).2.2
  set z₀ := (0 : G.CoreArithmeticNs62 k).1.rep
  refine ⟨(Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs) ∪
    (Finset.univ.biUnion fun p : Fin G.n × Fin (r + 1) => (G.law p.1 p.2).coeffs) ∪
    Finset.univ.image (fun l => z₀ l / z₀ h_eq_hyp_7248), fun L _ _ O hT => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap k L t ∈ O := fun o o' i t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩⟩)))
  have h_step_hyp_28838 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O := fun j l t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _, ht⟩)))
  have hsub : ∀ P Q : G.CoreArithmeticNs62 L, (∃ x, P.ConvexMeasureNs74 x ∧ IntegralAt ω.Λ O x) → (∃ x, Q.ConvexMeasureNs74 x ∧ IntegralAt ω.Λ O x) →
      ∃ z, (P - Q).ConvexMeasureNs74 z ∧ IntegralAt ω.Λ O z := by
    rintro P Q ⟨x, hPx, hx⟩ ⟨y, h_step_hyp_38968, hy⟩
    obtain ⟨o, x', hx', h_ideal_hyp_48, h_eq_hyp_5250⟩ := matrix_linear_exists_lem_816 hρ hPx hx
    obtain ⟨o', y', hy', h_step_hyp_41602, h_mem_hyp_2612⟩ := matrix_linear_exists_lem_816 hρ h_step_hyp_38968 hy
    obtain ⟨hg, hfg'⟩ := hfg o o' hx'.1 hy'.1
    exact matrix_linear_prop_of_mvpoly_poly_lem_18 G hg hfg' O (hf o o') h_step_hyp_28838 hx' hy' h_ideal_hyp_48 h_step_hyp_41602 h_eq_hyp_5250 h_mem_hyp_2612
  have witt_subspace_eq_zero_lem_174 : ∃ x, (0 : G.CoreArithmeticNs62 L).ConvexMeasureNs74 x ∧ IntegralAt ω.Λ O x := by
    have h := G.polynomial_rings_eq_lem_3870 hρ (Algebra.ofId k L) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (0 : G.CoreArithmeticNs62 k))
    rw [map_zero] at h
    refine ⟨_, h, h_eq_hyp_7248, h_step_hyp_55278, (map_ne_zero _).2 hz₀, fun l => ?_⟩
    rw [← map_div₀]
    exact hT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  refine ⟨AddSubgroup.ofSub {P | ∃ x, P.ConvexMeasureNs74 x ∧ IntegralAt ω.Λ O x} ⟨0, witt_subspace_eq_zero_lem_174⟩ fun P hP Q hQ => ?_,
    fun P x hP => ⟨fun ⟨y, hy, hI⟩ => matrix_linear_prop_lem_1668 hy hP hI, fun hI => ⟨x, hP, hI⟩⟩⟩
  obtain ⟨z, hz, hI⟩ := hsub P Q hP hQ
  exact ⟨z, by rwa [← sub_eq_add_neg], hI⟩

end Corollaries.LogCotangent
