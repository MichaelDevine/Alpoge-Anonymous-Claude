module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148
public import Proofs.MatrixLinear.LogCotangentPrimePrimePart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace CombinatoricsGraphNs148
variable (S : MatrixLinearNs708)

def primePrimeDef (o o' : Fin (S.r + 1)) : Set (MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) :=
  Set.range (fun i => rename (Sum.inl ∘ Sum.inl) (S.ρ i)) ∪ Set.range (fun i => rename (Sum.inl ∘ Sum.inr) (S.ρ i)) ∪
    {X (Sum.inr false) * X (Sum.inl (Sum.inl o)) - 1, X (Sum.inr true) * X (Sum.inl (Sum.inr o')) - 1} ∪
    {q | ∃ j h_step_hyp_44458, S.ω.Λ h_step_hyp_44458 = ∅ ∧ q = rename Sum.inl (S.G.law j h_step_hyp_44458)}

theorem ideal_eq_lem_162 {o o' : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅) (ho' : S.ω.Λ o' = ∅) :
    Ideal.span (primePrimeDef S o o') = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ S.k M) ∘ X
  have witt_subspace_eq_zero_lem_174 : ∀ q ∈ primePrimeDef S o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ S.k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have hunit : ∀ (b : Bool) (s : Fin (S.r + 1) ⊕ Fin (S.r + 1)),
      X (Sum.inr b) * X (Sum.inl s) - 1 ∈ primePrimeDef S o o' → e (Sum.inl s) ≠ 0 := by
    intro b s hs h0
    have h := witt_subspace_eq_zero_lem_174 _ hs
    rw [map_sub, map_mul, aeval_X, aeval_X, map_one, h0, mul_zero, zero_sub, neg_eq_zero] at h
    exact one_ne_zero h
  have hx : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inl) (S.ρ i) = 0 := fun i => by
    have h := witt_subspace_eq_zero_lem_174 _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  have hy : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inr) (S.ρ i) = 0 := fun i => by
    have h := witt_subspace_eq_zero_lem_174 _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  obtain ⟨P, hP⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous hx
    ⟨o, ho, hunit false _ (Or.inl (Or.inr (Or.inl rfl)))⟩
  obtain ⟨Q, hQ⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous hy
    ⟨o', ho', hunit true _ (Or.inl (Or.inr (Or.inr rfl)))⟩
  obtain ⟨j, l, hjl⟩ := S.G.complete _ P Q _ _ hP hQ
  obtain ⟨h_step_hyp_44458, h_le_hyp_5374, hz⟩ := (S.G.sound _ P Q _ _ hP hQ j l hjl).polynomial_rings_eq_lem_40
  apply hz
  have h := witt_subspace_eq_zero_lem_174 _ (Or.inr ⟨j, h_step_hyp_44458, h_le_hyp_5374, rfl⟩)
  rw [aeval_rename] at h
  rw [Sum.elim_comp_inl_inr]
  exact h

theorem matrix_linear_exists_lem_92 : ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) →
    ∀ (p q : S.G.CoreArithmeticNs62 S.E) x y, p.ConvexMeasureNs74 x → q.ConvexMeasureNs74 y → S.CoreArithmeticNs148 O x → S.CoreArithmeticNs148 O y →
      ∃ j, S.CoreArithmeticNs148 O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  classical
  have hc : ∀ o o' : Fin (S.r + 1), ∃ (n : ℕ)
      (f g : Fin n → MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k),
      S.ω.Λ o = ∅ → S.ω.Λ o' = ∅ → (∀ i, g i ∈ primePrimeDef S o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : S.ω.Λ o = ∅ ∧ S.ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) ∈ Ideal.span (primePrimeDef S o o') := by
        rw [ideal_eq_lem_162 S h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  refine ⟨(Finset.univ.biUnion fun p : Fin (S.r + 1) × Fin (S.r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs.image (algebraMap S.k S.E)) ∪
    (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) => (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)),
    fun O hT p q x y hp hq hx hy => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap S.k S.E t ∈ O := fun o o' i t ht =>
    hT _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩⟩))
  have h_step_hyp_28838 : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := fun j l t ht =>
    hT _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _,
      Finset.mem_image_of_mem _ ht⟩))
  obtain ⟨h_eq_hyp_5250, o, ho, hxo⟩ := hx
  obtain ⟨h_mem_hyp_2612, o', ho', hyo⟩ := hy
  obtain ⟨hg, hfg'⟩ := hfg o o' ho ho'
  have h_ne_zero_hyp_1476 : x o ≠ 0 := fun h => by simp [h] at hxo
  have h_ne_zero_hyp_262 : y o' ≠ 0 := fun h => by simp [h] at hyo
  set w : (Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool → S.E :=
    Sum.elim (Sum.elim x y) fun b => if b then (y o')⁻¹ else (x o)⁻¹ with hw
  have h_mem_hyp_3816 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [h_eq_hyp_5250, h_mem_hyp_2612]
  have h_ideal_mem_hyp_32 : ∀ s, w s ∈ O := by
    rintro (s | (_ | _))
    · exact h_mem_hyp_3816 s
    · rw [← O.valuation_le_one_iff]
      simp [hw, hxo]
    · rw [← O.valuation_le_one_iff]
      simp [hw, hyo]
  have hrel : ∀ q ∈ primePrimeDef S o o', aeval w q = 0 ∨
      ∃ j h_step_hyp_44458, S.ω.Λ h_step_hyp_44458 = ∅ ∧ aeval w q = aeval (Sum.elim x y) (S.G.law j h_step_hyp_44458) := by
    rintro q (((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | ⟨j, h_step_hyp_44458, h_le_hyp_5374, rfl⟩)
    · left
      rw [aeval_rename]
      exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous hp i
    · left
      rw [aeval_rename]
      exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous hq i
    · left
      rcases hq with rfl | rfl
      · simp [hw, h_ne_zero_hyp_1476]
      · simp [hw, h_ne_zero_hyp_262]
    · exact Or.inr ⟨j, h_step_hyp_44458, h_le_hyp_5374, by rw [aeval_rename]; rfl⟩
  obtain ⟨j, h_step_hyp_44458, h_le_hyp_5374, hv1⟩ : ∃ j h_step_hyp_44458, S.ω.Λ h_step_hyp_44458 = ∅ ∧
      1 ≤ O.valuation (aeval (Sum.elim x y) (S.G.law j h_step_hyp_44458)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval w (f o o' i) * aeval w (g o o' i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases hrel _ (hg i) with h0 | ⟨j, h_step_hyp_44458, h_le_hyp_5374, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
          (MatrixLinearNs2324.artin_galois_mem_of_mvpoly_poly_lem_90 O _ (hf o o' i) h_ideal_mem_hyp_32))).trans_lt (hno j h_step_hyp_44458 h_le_hyp_5374)
    have h1 := congrArg (aeval w) hfg'
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨j, fun l => MatrixLinearNs2324.artin_galois_mem_of_mvpoly_poly_lem_90 O _ (h_step_hyp_28838 j l) h_mem_hyp_3816, h_step_hyp_44458, h_le_hyp_5374,
    le_antisymm ((O.valuation_le_one_iff _).2 (MatrixLinearNs2324.artin_galois_mem_of_mvpoly_poly_lem_90 O _ (h_step_hyp_28838 j h_step_hyp_44458) h_mem_hyp_3816)) hv1⟩

end CombinatoricsGraphNs148

theorem matrix_linear_eq_lem_9562 : CombinatoricsGraphNs148 := by
  intro S
  classical
  obtain ⟨T, hT⟩ := CombinatoricsGraphNs148.matrix_linear_exists_lem_92 S
  obtain ⟨h_eq_hyp_7248, h_step_hyp_55278, hz₀⟩ := (0 : S.G.CoreArithmeticNs62 S.k).2.2
  set z₀ := (0 : S.G.CoreArithmeticNs62 S.k).1.rep
  refine ⟨T ∪ (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) =>
      (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)) ∪
    Finset.univ.image (fun l => algebraMap S.k S.E (z₀ l / z₀ h_eq_hyp_7248)), fun O hO => ⟨fun j l α => ?_, ?_,
      hT O fun t ht => hO t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))⟩⟩
  · by_cases h : α ∈ (S.G.law j l).support
    · exact hO _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l),
        Finset.mem_univ _, Finset.mem_image_of_mem _ (coeff_mem_coeffs _ (mem_support_iff.1 h))⟩)))
    · rw [notMem_support_iff.1 h, map_zero]
      exact O.zero_mem
  · have h := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (Algebra.ofId S.k S.E) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (0 : S.G.CoreArithmeticNs62 S.k))
    rw [map_zero] at h
    have hu : (algebraMap S.k S.E (z₀ h_eq_hyp_7248))⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero _).2 hz₀)
    have core_arithmetic_eq_lem_15176 : ∀ l, (algebraMap S.k S.E (z₀ h_eq_hyp_7248))⁻¹ * algebraMap S.k S.E (z₀ l) =
        algebraMap S.k S.E (z₀ l / z₀ h_eq_hyp_7248) := fun l => by
      rw [map_div₀, div_eq_inv_mul]
    refine ⟨_, h.smul hu, fun l => ?_, h_eq_hyp_7248, h_step_hyp_55278, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact hO _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, (core_arithmetic_eq_lem_15176 l).symm⟩))
    · have h1 : (algebraMap S.k S.E (z₀ h_eq_hyp_7248))⁻¹ * algebraMap S.k S.E (z₀ h_eq_hyp_7248) = 1 :=
        inv_mul_cancel₀ ((map_ne_zero _).2 hz₀)
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact (congrArg O.valuation h1).trans (map_one _)

end Corollaries.LogCotangent
