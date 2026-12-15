import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticEqPart15
noncomputable section
namespace Arithmetic2.EffectiveForm
open scoped Classical

namespace CombinatoricsGraphNs210
variable {P : Type} [PolynomialRingsNs10 P] {V : P → Type}

theorem combinatorics_graph_eq_lem_388 (ha : ArtinGaloisStruct668) {I : P → Type} {F : ∀ π, ConvexMeasureNs42 (V π) → I π → ℝ} (hI : FewOptimal I)
    (hF : CombinatoricsGraphNs4 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : CombinatoricsGraphNs4 V fun π τ => ⨆ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := core_arithmetic_lt_lem_560 hF
  have hc : CombinatoricsGraphNs (fun q : (Σ p : (Σ π, I π), I p.1) => V q.1.1)
      fun q τ => if q.1.2 = q.2 then a q.1 τ else b ⟨q.1.1, q.2⟩ τ := by
    refine CombinatoricsGraphNs.cases ha (fun q => q.1.2 = q.2) ?_ ?_
    · exact (CombinatoricsGraphNs.pull ha h₁ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // q.1.2 = q.2} => q.1.1)
        (combinatorics_graph_eq_lem_2602 fun _ => le_rfl)).congr fun q τ => if_pos q.2
    · exact (CombinatoricsGraphNs.pull ha h₂ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // ¬q.1.2 = q.2} =>
        (⟨q.1.1.1, q.1.2⟩ : Σ π, I π)) (combinatorics_graph_eq_lem_2602 fun _ => le_rfl)).congr fun q τ => if_neg q.2
  have hN := CombinatoricsGraphNs.sum_prod_mem_of_mvpoly_poly_lem ha (P := Σ π, I π) (I := fun p => I p.1)
    (F := fun p τ j => if p.2 = j then a p τ else b ⟨p.1, j⟩ τ) (hI.comp (ArtinGaloisNs2378.matrixDetDef .id')) hc
    fun _ => Finset.univ
  have hN' := CombinatoricsGraphNs.abs_eq_lem_14 ha (F := fun π τ i => ∏ j ∈ Finset.univ, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) hI hN
  have hD := CombinatoricsGraphNs.sum_prod_mem_of_mvpoly_poly_lem ha (F := fun π τ j => b ⟨π, j⟩ τ) hI h₂ fun _ => Finset.univ
  refine core_arithmetic_prop_lem_2862 hN' hD (fun π τ => (Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ).ne') fun π τ => ?_
  have hB : 0 < ∏ j, b ⟨π, j⟩ τ := Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ
  have key : ∀ i, (∏ j, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) = F π τ i * ∏ j, b ⟨π, j⟩ τ := fun i => by
    have matrixLinearDef_166 : F π τ i = a ⟨π, i⟩ τ / b ⟨π, i⟩ τ := e ⟨π, i⟩ τ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => b ⟨π, j⟩ τ) (Finset.mem_univ i), matrixLinearDef_166, if_pos rfl,
      Finset.prod_congr (f := fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) (g := fun j => b ⟨π, j⟩ τ) rfl
        fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm,
      ← mul_assoc, div_mul_cancel₀ _ (hb ⟨π, i⟩ τ).ne']
  simp only [key]
  rw [← Real.iSup_mul_of_nonneg hB.le, mul_div_cancel_right₀ _ hB.ne']

theorem combinatorics_graph_eq_lem_1234 (ha : ArtinGaloisStruct668) {I : P → Type} {F : ∀ π, ConvexMeasureNs42 (V π) → I π → ℝ} (hI : FewOptimal I)
    (hF : CombinatoricsGraphNs4 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : CombinatoricsGraphNs4 V fun π τ => ⨅ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  have hP := prod_mem_lem_20 ha hI hF fun _ => Finset.univ
  have hG : CombinatoricsGraphNs4 (fun p : Σ π, I π => V p.1) fun p τ => ∏ j ∈ Finset.univ.erase p.2, F p.1 τ j :=
    prod_mem_lem_20 ha (P := Σ π, I π) (I := fun p => I p.1) (F := fun p τ j => F p.1 τ j) (hI.comp (ArtinGaloisNs2378.matrixDetDef .id'))
      (core_arithmetic_eq_lem_18442 ha hF (ρ := fun q : (Σ p : (Σ π, I π), I p.1) => (⟨q.1.1, q.2⟩ : Σ π, I π))
        (combinatorics_graph_eq_lem_2602 fun _ => le_rfl)) fun p => Finset.univ.erase p.2
  have hS := combinatorics_graph_eq_lem_388 ha (F := fun π τ i => ∏ j ∈ Finset.univ.erase i, F π τ j) hI hG
  exact core_arithmetic_eq_lem_12454 (core_arithmetic_eq_lem_12186 ha hP (core_arithmetic_eq_lem_20820 ha hS)) fun π τ =>
    artin_galois_eq_lem_90 (F π τ) fun i => core_arithmetic_le_lem_5108 hF ⟨π, i⟩ τ

theorem combinatorics_graph_prop_lem_74 (ha : ArtinGaloisStruct668) {f : ∀ π, ConvexMeasureNs42 (V π) → ℝ} (p : P → Prop)
    (h₁ : CombinatoricsGraphNs4 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : CombinatoricsGraphNs4 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : CombinatoricsGraphNs4 V f := by
  obtain ⟨a₁, b₁, n₁, d₁, hb₁, e₁⟩ := core_arithmetic_lt_lem_560 h₁
  obtain ⟨a₂, b₂, n₂, d₂, hb₂, e₂⟩ := core_arithmetic_lt_lem_560 h₂
  refine core_arithmetic_prop_lem_2862 (a := fun π τ => if h : p π then a₁ ⟨π, h⟩ τ else a₂ ⟨π, h⟩ τ)
    (b := fun π τ => if h : p π then b₁ ⟨π, h⟩ τ else b₂ ⟨π, h⟩ τ)
    (CombinatoricsGraphNs.cases ha p (n₁.congr fun π τ => dif_pos π.2) (n₂.congr fun π τ => dif_neg π.2))
    (CombinatoricsGraphNs.cases ha p (d₁.congr fun π τ => dif_pos π.2) (d₂.congr fun π τ => dif_neg π.2)) (fun π τ => ?_)
    fun π τ => ?_
  · by_cases h : p π
    · rw [dif_pos h]
      exact (hb₁ ⟨π, h⟩ τ).ne'
    · rw [dif_neg h]
      exact (hb₂ ⟨π, h⟩ τ).ne'
  · by_cases h : p π
    · rw [dif_pos h, dif_pos h]
      exact e₁ ⟨π, h⟩ τ
    · rw [dif_neg h, dif_neg h]
      exact e₂ ⟨π, h⟩ τ

end CombinatoricsGraphNs210

open CombinatoricsGraphNs210 in
theorem combinatorics_graph_eq_lem_4854 : IsArtinGaloisEqPred914 := by
  intro ha
  refine
    { pull := fun h t => core_arithmetic_eq_lem_18442 ha h t
      atom := fun hf => core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha hf) (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha ha.one) (fun π τ => by simp) fun π τ => by simp
      zero := core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha ha.zero) (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha ha.one) (fun π τ => by simp) fun π τ => by simp
      one := core_arithmetic_prop_lem_2862 (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha ha.one) (CombinatoricsGraphNs.mvpoly_poly_exists_of_ideal_prime_lem ha ha.one) (fun π τ => by simp) fun π τ => by simp
      mul := fun hf hg => core_arithmetic_eq_lem_12186 ha hf hg
      inv := fun hf => core_arithmetic_eq_lem_20820 ha hf
      pow := ?_
      max := fun hf hg => core_arithmetic_eq_lem_7570 ha hf hg
      elim := ?_
      many := ?_ }
  · intro P _ V f n hf hn
    refine core_arithmetic_eq_lem_12454 (prod_mem_lem_20 ha (I := fun π => Fin (n π)) (F := fun π τ _ => f π τ) (FewOptimal.fin hn)
      (core_arithmetic_eq_lem_18442 ha hf (ArtinGaloisNs2378.matrixDetDef .id')) fun _ => Finset.univ) fun π τ => ?_
    show _ = ∏ _i : Fin (n π), f π τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro P _ V I J f j hI matrix_eq_zero_lem_168
    refine combinatorics_graph_prop_lem_74 ha (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine core_arithmetic_eq_lem_12454 (hI _ Subtype.val (ArtinGaloisNs2378.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine core_arithmetic_eq_lem_12454 (matrix_eq_zero_lem_168 _ Subtype.val (ArtinGaloisNs2378.val .id') fun π => Classical.choose (sum_eq_lem_36 _ π.2))
        fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (sum_eq_lem_36 _ π.2))
  · intro P _ V I f hI hf
    have hF := hf (Σ π, I π) Sigma.fst (ArtinGaloisNs2378.matrixDetDef .id') Sigma.snd
    exact ⟨combinatorics_graph_eq_lem_388 ha hI hF, combinatorics_graph_eq_lem_1234 ha hI hF, fun s => prod_mem_lem_20 ha hI hF s⟩

end Arithmetic2.EffectiveForm
