import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimuraBounds.Y
variable [MvpolyPolyStruct20] {S : CoreArithmeticNs2664} {i n l b : ℕ} {α β : Type} [Fintype α] [Fintype β]
instance [AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card α + Fintype.card β)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card (α ⊕ β))) i :=
  .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (Fintype.card α + Fintype.card β)) fun _ h => Fintype.card_sum.trans_le h
instance [AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card α * Fintype.card β)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card (α × β))) i :=
  .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (Fintype.card α * Fintype.card β)) fun _ h => (Fintype.card_prod _ _).trans_le h
instance [DecidableEq α] [AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card β ^ Fintype.card α)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card (α → β))) i :=
  .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (Fintype.card β ^ Fintype.card α)) fun _ h => Fintype.card_fun.trans_le h
omit [Fintype α] [Fintype β] in
theorem core_arithmetic_eq_of_matrix_lem_368 {M : Matrix α β ℤ} (h : ∀ i j, (M i j).natAbs ≤ b) : ArtinGaloisNs1958 (CoreArithmeticNs3798 b) (CoreArithmeticNs3798 M) 0 := ⟨fun _ e i j => (h i j).trans e⟩
theorem core_arithmetic_mem_lem_330 {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : MatrixLinearNs1452.Std H) : ArtinGaloisNs1958 (CoreArithmeticNs3798 n) (CoreArithmeticNs3798 H.wt) 0 := ⟨fun _ e i j => ((MatrixLinearNs1452.val_iff_lem_104 σ i).2 j).le.trans e⟩
theorem core_arithmetic_mem_lem_236 {j : ℕ} {α : Type 1} [Sized2 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i)
    [h : ∀ a, AbelianHeightsNs314 (S.core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 a)) (CoreArithmeticNs3798 (c a)) j] : WittSubspaceNs304 S (Nat.add j i) CoreArithmeticNs3798 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (matrix_linear_le_lem_576 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (inj_eq_lem_186 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem IsMvpolyPolyLtPred4 {k : ℕ} {β : Type 1} {F : β → CoreArithmeticNs2664} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : WittSubspaceNs304 S k F P :=
  .convexMeasureDef_16 o fun R s => (h _ (core_arithmetic_exists_lem_710 R) (S.mono s (matrix_linear_le_lem_576 2 R))).imp fun c h => ⟨(F c).mono h.1 ((core_arithmetic_le_lem_2526 j R).trans (mono_eq_lem_126 Le.le le_rfl)), h.2⟩
omit [MvpolyPolyStruct20] in
theorem sum_le_lem_80 {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : MatrixLinearNs1452.Std H) (k k') : (∑ a, H.wt a k * H.wt a k').natAbs ≤ n * (n * n) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * n) fun a _ => (Int.natAbs_mul _ _).trans_le
    (Nat.mul_le_mul ((MatrixLinearNs1452.val_iff_lem_104 σ a).2 k).le ((MatrixLinearNs1452.val_iff_lem_104 σ a).2 k').le)).trans_eq (by simp))
end PureShimuraBounds.CoreArithmeticNs3352
