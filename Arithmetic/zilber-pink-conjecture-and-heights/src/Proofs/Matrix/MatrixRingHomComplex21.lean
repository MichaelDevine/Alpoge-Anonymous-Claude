import Proofs.Matrix.MatrixRingHomComplex15
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.G
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 (auxDef_12410 L aux_sym_8373 aux_sym_10006 aux_sym_5246 aux_sym_1455 aux_sym_8878 AuxNs2517 aux_sym_7414 aux_sym_7755 aux_decl_24 aux_sym_9701 aux_sym_7331 aux_sym_1357 aux_iff_lem_1224 aux_iff_lem_1830 aux_sym_3970 iff_of_ring_hom_complex_lem_5 aux_sym_10453 aux_sym_5701 aux_sym_6889 aux_sym_2387 aux_lem_30516)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)} {u : ℕ → AuxNs196 (g + r) ℤ}
variable {g₁ r₁ : ℕ}

def aux_decl_782 (r : ℕ) (n : Fin g → ℤ) : Fin (g + r) → ℤ := Fin.addCases n fun _ => 0
theorem complex_sum_eq_lem_21 (T : aux_sym_3628 (g + r)) (y : aux_sym_6975 (g + r) → ℚ) : aux_sym_376 T y = ∑' n, AuxNs6879.term T (fun i => (y i : ℂ)) (aux_decl_782 r n) := by
  refine tsum_congr fun n => ?_
  have : (fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      aux_sym_7755 (aux_decl_782 r n) - (fun i => (y i : ℂ)) ∘ .inr := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [aux_decl_782, AuxNs6879.aux_eq_lem_4516, sub_eq_add_neg]
  simp only [this, AuxNs6879.term]
  congr 1
  generalize aux_sym_7755 (aux_decl_782 r n) - _ = w
  simp [dotProduct, sub_eq_add_neg, neg_div]
theorem norm_of_complex_lem_16 (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℂ) : Summable fun n => ‖AuxNs6879.term T y (aux_decl_782 r n)‖ := by
  have : ∀ z n, AuxNs6879.complexDef_597 T z (aux_decl_782 r n) = AuxNs6879.complexDef_597 (aux_sym_358 T) (z ∘ Fin.castAdd r) n := fun z n => by
    simp [AuxNs6879.complexDef_597, dotProduct, mulVec, Fin.sum_univ_add, aux_decl_782, aux_sym_358, AuxNs6879.aux_eq_lem_4516]
  simp only [AuxNs6879.aux_lem_17448 hT.1, norm_mul, this]; exact (AuxNs6879.norm_of_complex_lem_10 hT.2 _).mul_left _
def aux_sym_8258 (g₁ r₁ g r : ℕ) : aux_sym_6975 (g₁ + r₁) ⊕ aux_sym_6975 (g + r) ≃ aux_sym_6975 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((aux_sym_6586 g₁ r₁ g r).sumCongr (aux_sym_6586 g₁ r₁ g r))
theorem aux_eq_lem_4751 {R : Type} [Zero R] (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) (p q) :
    aux_sym_5776 A B (aux_sym_8258 g₁ r₁ g r p) (aux_sym_8258 g₁ r₁ g r q) = fromBlocks A 0 0 B p q := by
  change fromBlocks A 0 0 B ((aux_sym_8258 g₁ r₁ g r).symm _) ((aux_sym_8258 g₁ r₁ g r).symm _) = _
  simp
theorem aux_eq_lem_1665 (i) : aux_sym_8258 g₁ r₁ g r (.inl (.inl i)) = .inl (aux_sym_6586 g₁ r₁ g r (.inl i)) := rfl
theorem aux_eq_lem_13222 (i) : aux_sym_8258 g₁ r₁ g r (.inl (.inr i)) = .inr (aux_sym_6586 g₁ r₁ g r (.inl i)) := rfl
theorem aux_eq_lem_11480 (i) : aux_sym_8258 g₁ r₁ g r (.inr (.inl i)) = .inl (aux_sym_6586 g₁ r₁ g r (.inr i)) := rfl
theorem aux_eq_lem_5994 (i) : aux_sym_8258 g₁ r₁ g r (.inr (.inr i)) = .inr (aux_sym_6586 g₁ r₁ g r (.inr i)) := rfl
theorem aux_lem_21696 {s : aux_sym_3628 (g₁ + r₁)} (hs : s ∈ aux_sym_10858 g₁ r₁) (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 ((g₁ + g) + (r₁ + r)) → ℚ) :
    aux_sym_376 (aux_sym_2836 s T) y = aux_sym_376 s (fun i => y (aux_sym_8258 g₁ r₁ g r (.inl i))) * aux_sym_376 T fun i => y (aux_sym_8258 g₁ r₁ g r (.inr i)) := by
  rw [complex_sum_eq_lem_21, complex_sum_eq_lem_21, complex_sum_eq_lem_21, tsum_mul_tsum_of_summable_norm (norm_of_complex_lem_16 hs _) (norm_of_complex_lem_16 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have e1 : ∀ i, aux_decl_782 (r₁ + r) (Fin.appendEquiv g₁ g n) (aux_sym_6586 g₁ r₁ g r (.inl i)) = aux_decl_782 r₁ n.1 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [aux_decl_782, aux_sym_6586]
  have e2 : ∀ i, aux_decl_782 (r₁ + r) (Fin.appendEquiv g₁ g n) (aux_sym_6586 g₁ r₁ g r (.inr i)) = aux_decl_782 r n.2 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [aux_decl_782, aux_sym_6586]
  simp only [AuxNs6879.term, ← AuxNs6879.aux_lem_32162, dotProduct, mulVec, ← (aux_sym_6586 g₁ r₁ g r).sum_comp, Fintype.sum_sum_type, aux_sym_2836,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.sub_apply, AuxNs6879.aux_eq_lem_4516,
    Function.comp, e1, e2, aux_eq_lem_1665, aux_eq_lem_13222, aux_eq_lem_11480, aux_eq_lem_5994]
  congr 1; ring
theorem aux_lem_26405 {N : ℕ} {A A' : AuxNs196 (g₁ + r₁) ℤ} {B B' : AuxNs196 (g + r) ℤ} (h : AuxNs1940 N A A') (h' : AuxNs1940 N B B') :
    AuxNs1940 N (aux_sym_5776 A B) (aux_sym_5776 A' B') := fun p q => by
  obtain ⟨p | p, rfl⟩ := (aux_sym_8258 g₁ r₁ g r).surjective p <;> obtain ⟨q | q, rfl⟩ := (aux_sym_8258 g₁ r₁ g r).surjective q <;>
    rw [Matrix.sub_apply, aux_eq_lem_4751, aux_eq_lem_4751]
  exacts [h p q, by simp, by simp, h' p q]
theorem aux_eq_lem_8814 (A : AuxNs196 (g₁ + r₁) ℤ) (B : AuxNs196 (g + r) ℤ) :
    aux_sym_5776 A B = (fromBlocks A 0 0 B).submatrix (aux_sym_8258 g₁ r₁ g r).symm (aux_sym_8258 g₁ r₁ g r).symm := rfl
theorem aux_eq_lem_1489 (A A' : AuxNs196 (g₁ + r₁) ℤ) (B B' : AuxNs196 (g + r) ℤ) : aux_sym_5776 A B * aux_sym_5776 A' B' = aux_sym_5776 (A * A') (B * B') := by
  rw [aux_eq_lem_8814, aux_eq_lem_8814, aux_eq_lem_8814, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem aux_eq_lem_5880 (A : AuxNs196 (g₁ + r₁) ℤ) (B : AuxNs196 (g + r) ℤ) : (aux_sym_5776 A B)ᵀ = aux_sym_5776 Aᵀ Bᵀ := by simp [aux_sym_5776, fromBlocks_transpose]
theorem aux_eq_lem_2187 (k : ℤ) : k • J (Fin ((g₁ + g) + (r₁ + r))) ℤ = aux_sym_5776 (k • J (Fin (g₁ + r₁)) ℤ) (k • J (Fin (g + r)) ℤ) := by
  ext p q
  obtain ⟨p, rfl⟩ := (aux_sym_8258 g₁ r₁ g r).surjective p
  obtain ⟨q, rfl⟩ := (aux_sym_8258 g₁ r₁ g r).surjective q
  rw [aux_eq_lem_4751]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [J, aux_eq_lem_1665, aux_eq_lem_13222, aux_eq_lem_11480, aux_eq_lem_5994, one_apply, -zsmul_eq_mul]
theorem aux_lem_21052 (l1 : AuxNs382) (aux_sym_629 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) (m : RingHomComplexStruct2 σ T T' u) {s s' : aux_sym_3628 (g₁ + r₁)} {u₁ : ℕ → AuxNs196 (g₁ + r₁) ℤ}
    (m₁ : RingHomComplexStruct2 σ s s' u₁) : RingHomComplexStruct2 σ (aux_sym_2836 s T) (aux_sym_2836 s' T') fun N => aux_sym_5776 (u₁ N) (u N) := by
  have a := ((aux_sym_629 g₁ r₁ g r).1 s T).1.2 ⟨m₁.src, m.src⟩
  have b := ((aux_sym_629 g₁ r₁ g r).1 s' T').1.2 ⟨m₁.tgt, m.tgt⟩
  obtain ⟨κ, hκ, V⟩ := m.val
  obtain ⟨κ₁, hκ₁, V₁⟩ := m₁.val
  refine aux_lem_22707 l1 aux_sym_8407 a b (aux_lem_23477 aux_sym_8407 a b (fun N N' p q => aux_lem_26405 (m₁.aux_sym_6375 N N' p q) (m.aux_sym_6375 N N' p q)) (fun N j => ?_)
    (fun N hN => ?_) ⟨κ₁ * κ, mul_ne_zero hκ₁ hκ, fun N N' p q y => ?_⟩)
  · have e1 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = aux_sym_8258 g₁ r₁ g r (.inl (.inr (Fin.natAdd g₁ j))) :=
      fun j => by simp [aux_eq_lem_13222, aux_sym_6586]
    have e2 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = aux_sym_8258 g₁ r₁ g r (.inr (.inr (Fin.natAdd g j))) :=
      fun j => by simp [aux_eq_lem_5994, aux_sym_6586]
    ext x
    obtain ⟨x, rfl⟩ := (aux_sym_8258 g₁ r₁ g r).surjective x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [e1, aux_eq_lem_4751]; rcases x with x | x <;> simp [m₁.row, Pi.single_apply]
    · rw [e2, aux_eq_lem_4751]; rcases x with x | x <;> simp [m.row, Pi.single_apply]
  · obtain ⟨k, h1, h2⟩ := m.mul N hN
    obtain ⟨k₁, h3, h4⟩ := m₁.mul N hN
    refine ⟨k, h1, ?_⟩
    rw [aux_eq_lem_2187 k, ← one_smul ℤ (J (Fin ((g₁ + g) + (r₁ + r))) ℤ), aux_eq_lem_2187, one_smul, one_smul, aux_eq_lem_5880, aux_eq_lem_1489, aux_eq_lem_1489]
    exact aux_lem_26405 (aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 h4).trans (by
      rw [AuxNs6879.aux_eq_lem_2107, AuxNs6879.aux_eq_lem_2107, AuxNs6879.zmod_eq_lem_229 hN (h3.symm.trans h1)]))) h2
  · rw [aux_lem_21696 m₁.src m.src, aux_lem_21696 m₁.tgt m.tgt, map_mul, V₁ N N' p q fun i => y (aux_sym_8258 g₁ r₁ g r (.inl i)),
      V N N' p q fun i => y (aux_sym_8258 g₁ r₁ g r (.inr i)), mul_mul_mul_comm]
    congr 3 <;> ext i <;>
      simp only [mulVec, dotProduct, ← (aux_sym_8258 g₁ r₁ g r).sum_comp, aux_eq_lem_4751, Fintype.sum_sum_type (α₁ := aux_sym_6975 (g₁ + r₁)),
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
theorem aux_lem_29338 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_629 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) : matrixRingHomComplexDef_8 := by
  refine fun g r => ⟨fun σ T T' u m => ⟨?_, fun σ' T'' u' m' => aux_lem_22707 l1 aux_sym_8407 m.src m'.tgt ?_,
    fun _ _ _ _ _ m₁ => aux_lem_21052 l1 aux_sym_629 aux_sym_8407 m m₁, fun _ D => eq_of_matrix_lem_202 l1 aux_sym_9946 aux_sym_8407 m D⟩,
    fun γ a b _ hT => ring_hom_complex_lem_3 l1 aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_8407 γ a b hT⟩
  · obtain ⟨W, a, b⟩ := (aux_sym_4537 aux_sym_8407 m).aux_decl_130 (aux_sym_3970 l1 m.pure.tgt)
    refine ⟨_, aux_lem_9935 l1 aux_sym_8407 m.tgt m.src a, fun N hN => aux_iff_lem_1754.1 (aux_iff_lem_1224.2 ?_)⟩
    rw [aux_eq_lem_14106, aux_eq_lem_13265, map_mul, (b N hN).1, aux_sym_7098, submatrix_one_equiv, map_one]
  · simp only [aux_eq_lem_14106]
    exact ⟨(aux_sym_4537 aux_sym_8407 m).am.trans (aux_sym_4537 aux_sym_8407 m').am, fun N j => (((aux_sym_4537 aux_sym_8407 m').row N).mul _ j).trans ((aux_sym_4537 aux_sym_8407 m).row N j)⟩

end aux_sym_2832.G
