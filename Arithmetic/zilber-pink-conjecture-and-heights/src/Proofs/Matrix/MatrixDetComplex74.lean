import Proofs.Matrix.MatrixComplexEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.LT.AuxNs4376
open Matrix Complex aux_sym_9078

variable {g₁ r₁ g r : ℕ}

def auxDef_13620 (g₁ r₁ g r : ℕ) : aux_sym_6975 (g₁ + r₁) ⊕ aux_sym_6975 (g + r) ≃ aux_sym_6975 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((aux_sym_6586 g₁ r₁ g r).sumCongr (aux_sym_6586 g₁ r₁ g r))

theorem aux_eq_lem_13091 {R : Type} [Zero R] (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) :
    aux_sym_5776 A B = reindex (auxDef_13620 g₁ r₁ g r) (auxDef_13620 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

theorem aux_sym_6658 {R : Type} [Zero R] (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) (u v) :
    aux_sym_5776 A B (auxDef_13620 g₁ r₁ g r u) (auxDef_13620 g₁ r₁ g r v) = fromBlocks A 0 0 B u v := by
  simp [aux_eq_lem_13091, reindex_apply]

theorem aux_sym_526 (a : Fin (g₁ + r₁)) : auxDef_13620 g₁ r₁ g r (.inl (.inl a)) = .inl (aux_sym_6586 g₁ r₁ g r (.inl a)) := by
  simp [auxDef_13620, Equiv.sumSumSumComm]
theorem aux_sym_8757 (a : Fin (g₁ + r₁)) : auxDef_13620 g₁ r₁ g r (.inl (.inr a)) = .inr (aux_sym_6586 g₁ r₁ g r (.inl a)) := by
  simp [auxDef_13620, Equiv.sumSumSumComm]
theorem aux_sym_2559 (b : Fin (g + r)) : auxDef_13620 g₁ r₁ g r (.inr (.inl b)) = .inl (aux_sym_6586 g₁ r₁ g r (.inr b)) := by
  simp [auxDef_13620, Equiv.sumSumSumComm]
theorem aux_sym_2345 (b : Fin (g + r)) : auxDef_13620 g₁ r₁ g r (.inr (.inr b)) = .inr (aux_sym_6586 g₁ r₁ g r (.inr b)) := by
  simp [auxDef_13620, Equiv.sumSumSumComm]

theorem aux_eq_lem_10236 {R : Type} [Semiring R] (A A' : AuxNs196 (g₁ + r₁) R) (B B' : AuxNs196 (g + r) R) :
    aux_sym_5776 A B * aux_sym_5776 A' B' = aux_sym_5776 (A * A') (B * B') := by
  rw [aux_eq_lem_13091, aux_eq_lem_13091, aux_eq_lem_13091, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem aux_eq_lem_10284 {R : Type} [Zero R] (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) :
    (aux_sym_5776 A B)ᵀ = aux_sym_5776 Aᵀ Bᵀ := by
  rw [aux_eq_lem_13091, aux_eq_lem_13091, transpose_reindex, fromBlocks_transpose]
  simp

theorem aux_eq_lem_6203 {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) : (aux_sym_5776 A B).map f = aux_sym_5776 (A.map f) (B.map f) := by
  ext x y
  obtain ⟨u, rfl⟩ := (auxDef_13620 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (auxDef_13620 g₁ r₁ g r).surjective y
  simp only [map_apply, aux_sym_6658]
  rcases u with u | u <;> rcases v with v | v <;> simp [hf]

theorem aux_eq_lem_16540 : (J (Fin ((g₁ + g) + (r₁ + r))) ℤ) = aux_sym_5776 (J (Fin (g₁ + r₁)) ℤ) (J (Fin (g + r)) ℤ) := by
  ext x y
  obtain ⟨u, rfl⟩ := (auxDef_13620 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (auxDef_13620 g₁ r₁ g r).surjective y
  rw [aux_sym_6658]
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [aux_sym_526, aux_sym_8757, aux_sym_2559, aux_sym_2345, Matrix.J, one_apply, (aux_sym_6586 g₁ r₁ g r).injective.eq_iff]

theorem aux_mem_lem_846 (γ₁ : aux_sym_5458 (g₁ + r₁)) (γ : aux_sym_5458 (g + r)) :
    aux_sym_5776 γ₁.1 γ.1 ∈ symplecticGroup (Fin ((g₁ + g) + (r₁ + r))) ℤ := by
  rw [SymplecticGroup.mem_iff, aux_eq_lem_16540 (g₁ := g₁) (r₁ := r₁) (g := g) (r := r), aux_eq_lem_10284, aux_eq_lem_10236,
    aux_eq_lem_10236, SymplecticGroup.mem_iff.1 γ₁.2, SymplecticGroup.mem_iff.1 γ.2]

theorem aux_eq_lem_10556 {g r : ℕ} (γ : AuxNs196 (g + r) ℤ) (hγ : ∀ j, γ *ᵥ low ℤ g j = low ℤ g j) (j : Fin r) (y) :
    γ y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then 1 else 0 := by
  have := congrFun (hγ j) y
  simpa [mulVec, dotProduct, low, Pi.single_apply] using this

theorem aux_eq_lem_6903 (γ₁ : aux_sym_5458 (g₁ + r₁)) (γ : aux_sym_5458 (g + r)) (h₁ : AuxNs3229 γ₁) (h : AuxNs3229 γ) (j : Fin (r₁ + r)) :
    aux_sym_5776 γ₁.1 γ.1 *ᵥ low ℤ (g₁ + g) j = low ℤ (g₁ + g) j := by
  ext x
  obtain ⟨u, rfl⟩ := (auxDef_13620 g₁ r₁ g r).surjective x
  have hc : ∀ k, (aux_sym_5776 γ₁.1 γ.1 *ᵥ Pi.single k 1) (auxDef_13620 g₁ r₁ g r u) = aux_sym_5776 γ₁.1 γ.1 (auxDef_13620 g₁ r₁ g r u) k := by
    intro k; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [low]
  induction j using Fin.addCases with
  | left j₁ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.castAdd r j₁)) : aux_sym_6975 ((g₁ + g) + (r₁ + r))) =
        auxDef_13620 g₁ r₁ g r (.inl (.inl (Fin.natAdd g₁ j₁))) := by rw [aux_sym_526, aux_eq_lem_12046]
    rw [hk, hc, aux_sym_6658]; simp only [Pi.single_apply, (auxDef_13620 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simpa using aux_eq_lem_10556 γ₁.1 h₁ j₁ y
    · simp
  | right j₂ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j₂)) : aux_sym_6975 ((g₁ + g) + (r₁ + r))) =
        auxDef_13620 g₁ r₁ g r (.inr (.inl (Fin.natAdd g j₂))) := by rw [aux_sym_2559, aux_eq_lem_8353]
    rw [hk, hc, aux_sym_6658]; simp only [Pi.single_apply, (auxDef_13620 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simp
    · simpa using aux_eq_lem_10556 γ.1 h j₂ y

theorem eq_of_complex_lem_53 (M : AuxNs196 (g₁ + r₁) ℂ) (N : AuxNs196 (g + r) ℂ) :
    (aux_sym_5776 M N).toBlocks₁₁ = aux_sym_2836 M.toBlocks₁₁ N.toBlocks₁₁ ∧ (aux_sym_5776 M N).toBlocks₁₂ = aux_sym_2836 M.toBlocks₁₂ N.toBlocks₁₂ ∧
    (aux_sym_5776 M N).toBlocks₂₁ = aux_sym_2836 M.toBlocks₂₁ N.toBlocks₂₁ ∧ (aux_sym_5776 M N).toBlocks₂₂ = aux_sym_2836 M.toBlocks₂₂ N.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨a, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective x
    obtain ⟨b, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective y
    rw [aux_eq_lem_1319]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [← aux_sym_526, ← aux_sym_8757, ← aux_sym_2559, ← aux_sym_2345, aux_sym_6658] <;> simp

theorem aux_eq_lem_5032 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) :
    aux_sym_2836 s T = reindex (aux_sym_6586 g₁ r₁ g r) (aux_sym_6586 g₁ r₁ g r) (fromBlocks s 0 0 T) := rfl

theorem aux_eq_lem_8910 (A A' : aux_sym_3628 (g₁ + r₁)) (B B' : aux_sym_3628 (g + r)) : aux_sym_2836 A B * aux_sym_2836 A' B' = aux_sym_2836 (A * A') (B * B') := by
  rw [aux_eq_lem_5032, aux_eq_lem_5032, aux_eq_lem_5032, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem aux_eq_lem_9270 (A A' : aux_sym_3628 (g₁ + r₁)) (B B' : aux_sym_3628 (g + r)) : aux_sym_2836 A B + aux_sym_2836 A' B' = aux_sym_2836 (A + A') (B + B') := by
  ext x y
  obtain ⟨a, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective x
  obtain ⟨b, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective y
  simp only [Matrix.add_apply, aux_eq_lem_1319]
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem aux_eq_lem_6255 : aux_sym_2836 (1 : aux_sym_3628 (g₁ + r₁)) (1 : aux_sym_3628 (g + r)) = 1 := by
  rw [aux_eq_lem_5032, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem eq_of_det_lem_51 (A : aux_sym_3628 (g₁ + r₁)) (B : aux_sym_3628 (g + r)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (aux_sym_2836 A B)⁻¹ = aux_sym_2836 A⁻¹ B⁻¹ := by
  apply inv_eq_left_inv
  rw [aux_eq_lem_8910, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
    aux_eq_lem_6255]

theorem aux_eq_lem_545 (γ₁ : AuxNs196 (g₁ + r₁) ℤ) (γ : AuxNs196 (g + r) ℤ) (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) :
    den (aux_sym_5776 γ₁ γ) (aux_sym_2836 s T) = aux_sym_2836 (den γ₁ s) (den γ T) := by
  simp only [den, aux_eq_lem_6203 _ Int.cast_zero, (eq_of_complex_lem_53 _ _).2.2.1, (eq_of_complex_lem_53 _ _).2.2.2, aux_eq_lem_8910, aux_eq_lem_9270]

theorem eq_of_det_lem_31 (γ₁ : AuxNs196 (g₁ + r₁) ℤ) (γ : AuxNs196 (g + r) ℤ) (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r))
    (hs : (den γ₁ s).det ≠ 0) (hT : (den γ T).det ≠ 0) :
    aux_sym_47 (aux_sym_5776 γ₁ γ) (aux_sym_2836 s T) = aux_sym_2836 (aux_sym_47 γ₁ s) (aux_sym_47 γ T) := by
  have hd := aux_eq_lem_545 γ₁ γ s T
  unfold aux_sym_47
  rw [hd, eq_of_det_lem_51 _ _ hs hT]
  simp only [aux_eq_lem_6203 _ Int.cast_zero, (eq_of_complex_lem_53 _ _).1, (eq_of_complex_lem_53 _ _).2.1, aux_eq_lem_8910, aux_eq_lem_9270]

theorem det_ne_zero_lem_43 (hL2 : aux_sym_9078.AuxNs459) (h2 : auxDef_12460) (h3 : auxDef_13014) {g r : ℕ} (γ : aux_sym_5458 (g + r)) (hγ : AuxNs3229 γ)
    (T : aux_sym_3628 (g + r)) (hT : T ∈ aux_sym_10858 g r) : (den γ.1 T).det ≠ 0 := by
  rw [(h3 g r).2.2.1 γ hγ T]
  obtain ⟨_, γ₀, b, c, h0, _⟩ := (h2 g r).2.2.1 γ hγ
  rw [← h0]
  exact (((hL2 g).2.1 γ₀).2 (aux_sym_358 T) hT.2).1

theorem aux_eq_lem_14975 (hL2 : aux_sym_9078.AuxNs459) (h2 : auxDef_12460) (h3 : auxDef_13014) (γ₁ : aux_sym_5458 (g₁ + r₁)) (γ : aux_sym_5458 (g + r)) (h₁ : AuxNs3229 γ₁) (h : AuxNs3229 γ) :
    ∃ δ : aux_sym_5458 ((g₁ + g) + (r₁ + r)), AuxNs3229 δ ∧ δ.1 = aux_sym_5776 γ₁.1 γ.1 ∧
      ∀ s ∈ aux_sym_10858 g₁ r₁, ∀ T ∈ aux_sym_10858 g r, aux_sym_47 δ.1 (aux_sym_2836 s T) = aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 γ.1 T) := by
  refine ⟨⟨aux_sym_5776 γ₁.1 γ.1, aux_mem_lem_846 γ₁ γ⟩, fun j => aux_eq_lem_6903 γ₁ γ h₁ h j, rfl, ?_⟩
  intro s hs T hT
  exact eq_of_det_lem_31 _ _ _ _ (det_ne_zero_lem_43 hL2 h2 h3 γ₁ h₁ s hs) (det_ne_zero_lem_43 hL2 h2 h3 γ h T hT)

end aux_sym_2832.LT.AuxNs4376
