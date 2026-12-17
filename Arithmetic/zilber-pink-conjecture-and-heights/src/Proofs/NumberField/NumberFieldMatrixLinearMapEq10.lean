import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation42
import Proofs.Matrix.MatrixSubmoduleLinearMap59
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R] {n : Type} {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g}
theorem eq_of_matrix_lem_60 (f : Fin g₀ → Fin g) (A : Matrix (aux_sym_6975 g) n R) : (aux_decl_62 R f)ᵀ * A = A.submatrix (Sum.map f f) id := by
  ext a b; simp [aux_decl_62, mul_apply, one_apply]
theorem eq_of_matrix_lem_68 (f : Fin g₀ → Fin g) (A : Matrix n (aux_sym_6975 g) R) : A * aux_decl_62 R f = A.submatrix id (Sum.map f f) := by
  ext a b; simp [aux_decl_62, mul_apply, one_apply]
theorem aux_eq_lem_5963 (hf : Function.Injective f) : (aux_decl_62 R f)ᵀ * aux_decl_62 R f = 1 := by
  rw [eq_of_matrix_lem_60]; exact submatrix_one _ (hf.sumMap hf)
theorem aux_eq_lem_15806 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) : aux_decl_62 R f * aux_decl_62 R h = aux_decl_62 R (f ∘ h) := by
  rw [eq_of_matrix_lem_68]; ext a (b | b) <;> rfl
theorem aux_eq_lem_12655 : aux_decl_62 R (id : Fin g → Fin g) = 1 := by ext a (b | b) <;> rfl
theorem aux_eq_zero_lem_962 (d : ∀ a b, f a ≠ h b) : (aux_decl_62 R f)ᵀ * aux_decl_62 R h = 0 := by
  rw [eq_of_matrix_lem_60]; ext (a | a) (b | b) <;> simp [aux_decl_62, one_apply, d]
theorem aux_eq_lem_4331 (f : Fin g₀ → Fin g) : J (Fin g) R * aux_decl_62 R f = aux_decl_62 R f * J (Fin g₀) R := by
  have : aux_decl_62 R f = fromBlocks ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) 0 0 ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) := by
    ext (a | a) (b | b) <;> simp [aux_decl_62, one_apply]
  simp [this, J, fromBlocks_multiply]
theorem aux_eq_lem_11360 (f : Fin g₀ → Fin g) : (aux_decl_62 R f)ᵀ * J (Fin g) R = J (Fin g₀) R * (aux_decl_62 R f)ᵀ := by
  have := congrArg transpose (aux_eq_lem_4331 (R := R) f)
  simpa [J_transpose] using this
theorem aux_eq_lem_15092 (d : aux_sym_6975 g → R) (f : Fin g₀ → Fin g) : diagonal d * aux_decl_62 R f = aux_decl_62 R f * diagonal (d ∘ Sum.map f f) := by
  ext a b
  by_cases e : a = Sum.map f f b <;> simp [aux_decl_62, one_apply, e]
theorem eq_of_ring_hom_lem_86 {S : Type} [CommRing S] (φ : R →+* S) (f : Fin g₀ → Fin g) : (aux_decl_62 R f).map φ = aux_decl_62 S f := by
  ext a b; simp [aux_decl_62, one_apply, apply_ite φ]
theorem le_of_matrix_lem_200 (hf : Function.Injective f) {N : ℕ} {B : Matrix (aux_sym_6975 g₀) n ℤ} (hB : ∀ i j, |B i j| ≤ N) (x j) :
    |(aux_decl_62 ℤ f * B) x j| ≤ N := by
  by_cases e : ∃ a, x = Sum.map f f a
  · obtain ⟨a, rfl⟩ := e
    have : (aux_decl_62 ℤ f * B).submatrix (Sum.map f f) id = B := by rw [← eq_of_matrix_lem_60, ← Matrix.mul_assoc, aux_eq_lem_5963 hf, Matrix.one_mul]
    exact (congrArg abs (congrFun (congrFun this a) j)).le.trans (hB a j)
  · push Not at e
    simp [aux_decl_62, mul_apply, one_apply, e]
theorem aux_lem_19769 (hf : Function.Injective f) {N : ℕ} {B : AuxNs196 g₀ ℤ} (hB : ∀ i j, |B i j| ≤ N) (x y) : |up f B x y| ≤ N := by
  have := le_of_matrix_lem_200 hf (B := (aux_decl_62 ℤ f * B)ᵀ) (fun i j => le_of_matrix_lem_200 hf hB j i) y x
  have e : aux_decl_62 ℤ f * (aux_decl_62 ℤ f * B)ᵀ = (up f B)ᵀ := by simp [up, Matrix.mul_assoc]
  rwa [e] at this
def matrixLinearMapRingHomDef_17 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : AuxNs196 g₀ R →ₗ[R] AuxNs196 g R where
  toFun := up f
  map_add' A B := by simp only [up, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [up, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem aux_sym_8521 (A B : AuxNs196 g₀ R) : up f (A + B) = up f A + up f B := (matrixLinearMapRingHomDef_17 R f).map_add A B
theorem aux_sym_6309 (A B : AuxNs196 g₀ R) : up f (A - B) = up f A - up f B := (matrixLinearMapRingHomDef_17 R f).map_sub A B
theorem aux_sym_7291 (c : R) (A : AuxNs196 g₀ R) : up f (c • A) = c • up f A := (matrixLinearMapRingHomDef_17 R f).map_smul c A
theorem aux_lem_32589 : up f (0 : AuxNs196 g₀ R) = 0 := (matrixLinearMapRingHomDef_17 R f).map_zero
theorem aux_sym_4102 (hf : Function.Injective f) (A B : AuxNs196 g₀ R) : up f A * up f B = up f (A * B) := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (aux_decl_62 R f)ᵀ, aux_eq_lem_5963 hf, Matrix.one_mul]
theorem aux_eq_zero_lem_547 (d : ∀ a b, f a ≠ h b) (A : AuxNs196 g₀ R) (B : AuxNs196 g₁ R) : up f A * up h B = 0 := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (aux_decl_62 R f)ᵀ, aux_eq_zero_lem_962 d, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
theorem aux_lem_2742 (A : AuxNs196 g₀ R) : (up f A)ᵀ = up f Aᵀ := by simp [up, Matrix.mul_assoc]
theorem aux_lem_7278 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) (A : AuxNs196 g₁ R) : up f (up h A) = up (f ∘ h) A := by
  simp only [up, ← aux_eq_lem_15806, transpose_mul, Matrix.mul_assoc]
theorem aux_eq_lem_13177 (A : AuxNs196 g R) : up id A = A := by simp [up, aux_eq_lem_12655]
theorem aux_eq_lem_14785 {X : AuxNs196 g R} {Y : AuxNs196 g₀ R} (e : X * aux_decl_62 R f = aux_decl_62 R f * Y) (A : AuxNs196 g₀ R) : X * up f A = up f (Y * A) := by
  simp only [up, ← Matrix.mul_assoc, e]
theorem aux_eq_lem_9529 {X : AuxNs196 g R} {Y : AuxNs196 g₀ R} (e : (aux_decl_62 R f)ᵀ * X = Y * (aux_decl_62 R f)ᵀ) (A : AuxNs196 g₀ R) :
    up f A * X = up f (A * Y) := by simp only [up, Matrix.mul_assoc, e]
theorem aux_eq_lem_6579 {S : Type} [CommRing S] (φ : R →+* S) (A : AuxNs196 g₀ R) : (up f A).map φ = up f (A.map φ) := by
  rw [up, Matrix.map_mul, Matrix.map_mul, transpose_map, eq_of_ring_hom_lem_86]; rfl
theorem aux_lem_30899 (hf : Function.Injective f) (A : AuxNs196 g₀ R) : (aux_decl_62 R f)ᵀ * up f A * aux_decl_62 R f = A := by
  simp only [up, Matrix.mul_assoc, aux_eq_lem_5963 hf, Matrix.mul_one]
  rw [← Matrix.mul_assoc, aux_eq_lem_5963 hf, Matrix.one_mul]
theorem aux_lem_5275 (hf : Function.Injective f) {A B : AuxNs196 g₀ R} (e : up f A = up f B) : A = B := by
  rw [← aux_lem_30899 hf A, e, aux_lem_30899 hf]
theorem aux_lem_11723 {A : AuxNs196 g₀ R} (h : aux_sym_2941 A) : aux_sym_2941 (up f A) := by
  rw [aux_sym_2941, aux_lem_2742, aux_eq_lem_9529 (aux_eq_lem_11360 f), aux_eq_lem_14785 (aux_eq_lem_4331 f), ← aux_sym_8521, h, aux_lem_32589]
theorem aux_lem_7476 (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (X : Matrix (aux_sym_6975 g₀ ⊕ aux_sym_6975 g₁) (aux_sym_6975 g₀ ⊕ aux_sym_6975 g₁) R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) X =
      fromCols (aux_decl_62 R (e ∘ .inl)) (aux_decl_62 R (e ∘ .inr)) * X * (fromCols (aux_decl_62 R (e ∘ .inl)) (aux_decl_62 R (e ∘ .inr)))ᵀ := by
  have : fromCols (aux_decl_62 R (e ∘ .inl)) (aux_decl_62 R (e ∘ .inr)) =
      (1 : AuxNs196 g R).submatrix id ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) := by
    ext a ((b | b) | (b | b)) <;> rfl
  rw [this]
  generalize (Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e) = E
  ext x y
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  simp [-Fintype.sum_sum_type, mul_apply, one_apply]
theorem aux_eq_lem_15872 (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (A : AuxNs196 g₀ R) (B : AuxNs196 g₁ R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e))
      (fromBlocks A 0 0 B) = up (e ∘ .inl) A + up (e ∘ .inr) B := by
  simp [aux_lem_7476, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, up, -reindex_apply]
theorem aux_eq_lem_5795 (a b : ℕ) : up (Fin.castAdd b) (1 : AuxNs196 a R) + up (Fin.natAdd a) (1 : AuxNs196 b R) = 1 :=
  (aux_eq_lem_15872 finSumFinEquiv 1 1).symm.trans (by rw [fromBlocks_one]; exact submatrix_one_equiv _)
theorem aux_eq_lem_4751 (A B : AuxNs196 (g + r) R) : aux_sym_5776 A B = up (aux_sym_7288.aux_sym_9982 false) A + up (aux_sym_7288.aux_sym_9982 true) B := aux_eq_lem_15872 _ A B
theorem aux_eq_lem_8826 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.castAdd r = Fin.castAdd r ∘ f := funext fun i => by simp [ih]
theorem aux_eq_lem_7386 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.natAdd g₀ = Fin.natAdd g := funext fun i => by simp [ih]
theorem aux_eq_lem_4836 : ih r (id : Fin g → Fin g) = id := funext fun i => by induction i using Fin.addCases <;> simp [ih]
theorem aux_injective_lem_212 (hf : Function.Injective f) : Function.Injective (ih r f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ih, Fin.ext_iff] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact e
theorem aux_injective_lem_331 (b : Bool) : Function.Injective (aux_sym_7288.aux_sym_9982 (g := g) (r := r) b) := fun x y e => by
  cases b <;> simpa [aux_sym_7288.aux_sym_9982] using e
theorem aux_ne_lem_72 (x y : Fin (g + r)) : aux_sym_7288.aux_sym_9982 false x ≠ aux_sym_7288.aux_sym_9982 true y := by simp [aux_sym_7288.aux_sym_9982]

def aux_sym_1905 {r₁ : ℕ} (h : Fin (g₁ + r₁) → Fin (g + r)) : Prop :=
  Function.Injective h ∧ ∀ (R : Type) [CommRing R] x, aux_sym_4684 g r R (h x) = aux_sym_4684 g₁ r₁ R x
theorem aux_lem_23407 (hf : Function.Injective f) : aux_sym_1905 (ih r f) :=
  ⟨aux_injective_lem_212 hf, fun R _ x => by induction x using Fin.addCases <;> simp [ih, aux_sym_4684]⟩
theorem aux_lem_3359 (b : Bool) : aux_sym_1905 (g := g + g) (r := r + r) (aux_sym_7288.aux_sym_9982 (g := g) (r := r) b) :=
  ⟨aux_injective_lem_331 b, fun R _ x => by cases b <;> induction x using Fin.addCases <;> simp [aux_sym_7288.aux_sym_9982, aux_sym_6586, aux_sym_4684]⟩
section
variable {r₁ : ℕ} {h : Fin (g₁ + r₁) → Fin (g + r)} (H : aux_sym_1905 h) (A : AuxNs196 (g₁ + r₁) R)
include H
theorem aux_eq_lem_15603 : aux_sym_154 g r R * aux_decl_62 R h = aux_decl_62 R h * aux_sym_154 g₁ r₁ R := by
  rw [aux_sym_154, aux_eq_lem_15092, aux_sym_154]; congr 2; ext (a | a) <;> simp [H.2]
theorem aux_eq_lem_3519 : pp g r R * aux_decl_62 R h = aux_decl_62 R h * pp g₁ r₁ R := by
  rw [pp, aux_eq_lem_15092, pp]; congr 2; ext (a | a) <;> simp [H.2]
theorem aux_eq_lem_16184 : aux_sym_154 g r R * up h A = up h (aux_sym_154 g₁ r₁ R * A) := aux_eq_lem_14785 (aux_eq_lem_15603 H) A
theorem aux_eq_lem_16141 : pp g r R * up h A = up h (pp g₁ r₁ R * A) := aux_eq_lem_14785 (aux_eq_lem_3519 H) A
theorem aux_eq_lem_9443 : up h A * aux_sym_154 g r R = up h (A * aux_sym_154 g₁ r₁ R) := aux_eq_lem_9529 (by
  simpa [aux_sym_7288.G.aux_eq_lem_10071] using congrArg transpose (aux_eq_lem_15603 (R := R) H)) A
theorem aux_eq_lem_8587 : up h A * pp g r R = up h (A * pp g₁ r₁ R) := aux_eq_lem_9529 (by
  simpa [aux_sym_7288.G.aux_eq_lem_1008] using congrArg transpose (aux_eq_lem_3519 (R := R) H)) A
end
theorem aux_eq_lem_1676 : aux_sym_154 g r R + pp g r R = up (Fin.natAdd g) 1 := by
  rw [aux_sym_154, pp, diagonal_add, ← Matrix.mul_one (diagonal _), ← aux_eq_lem_5795 g r, mul_add, aux_eq_lem_14785 (aux_eq_lem_15092 _ _),
    aux_eq_lem_14785 (aux_eq_lem_15092 _ _), mul_one, mul_one]
  convert zero_add _
  · rw [← aux_lem_32589 (f := Fin.castAdd r), ← diagonal_zero]; congr 2; ext (a | a) <;> simp [aux_sym_4684]
  · rw [← diagonal_one]; congr 1; ext (a | a) <;> simp [aux_sym_4684]
theorem aux_eq_lem_78 (f : Fin g₀ → Fin g) : up (ih r f) (1 : AuxNs196 (g₀ + r) R) = up (Fin.castAdd r ∘ f) 1 + (aux_sym_154 g r R + pp g r R) := by
  rw [← aux_eq_lem_5795 g₀ r, aux_sym_8521, aux_lem_7278, aux_lem_7278, aux_eq_lem_8826, aux_eq_lem_7386, aux_eq_lem_1676]
theorem aux_eq_lem_7471 (hf : Function.Injective f) : up (ih r f) (aux_sym_154 g₀ r R) = aux_sym_154 g r R := by
  have a : up (ih r f) (aux_sym_154 g₀ r R + pp g₀ r R) = aux_sym_154 g r R + pp g r R := by rw [aux_eq_lem_1676, aux_eq_lem_1676, aux_lem_7278, aux_eq_lem_7386]
  have := congrArg (· * aux_sym_154 g r R) a
  simpa only [aux_eq_lem_9443 (aux_lem_23407 hf), add_mul, aux_sym_7288.G.aux_eq_lem_6358, aux_sym_7288.G.aux_eq_zero_lem_802, add_zero] using this
theorem aux_lem_10552 (hf : Function.Injective f) {c : R} {A : AuxNs196 (g₀ + r) R} (h : aux_sym_7290 c A) : aux_sym_7290 c (up (ih r f) A) :=
  ⟨aux_lem_11723 h.1, by rw [aux_eq_lem_9443 (aux_lem_23407 hf), h.2, aux_sym_7291, aux_eq_lem_7471 hf]⟩
end

section
variable {R : Type} [Field R] (c c' : R) (a a' : AuxNs196 g R) (v v' : aux_sym_2832.aux_sym_8656 g r R) (S S' : AuxNs4330 r R)
theorem aux_eq_lem_14500 (f : Fin g₀ → Fin g) (c : R) (a : AuxNs196 g₀ R) (v : aux_sym_2832.aux_sym_8656 g₀ r R) (S : AuxNs4330 r R) :
    up (ih r f) (aux_sym_241 c a v S) = aux_sym_241 c (up f a) (aux_decl_62 R f * v) S := by
  have w : ∀ (G : ℕ) (X : Matrix (aux_sym_6975 G ⊕ aux_sym_6975 r) (aux_sym_6975 G ⊕ aux_sym_6975 r) R), reindex (aux_sym_7858 G r) (aux_sym_7858 G r) X =
      fromCols (aux_decl_62 R (Fin.castAdd r)) (aux_decl_62 R (Fin.natAdd G)) * X *
        (fromCols (aux_decl_62 R (Fin.castAdd r)) (aux_decl_62 R (Fin.natAdd G)))ᵀ := fun G X => aux_lem_7476 finSumFinEquiv X
  have e : aux_decl_62 R (ih r f) * fromCols (aux_decl_62 R (Fin.castAdd r)) (aux_decl_62 R (Fin.natAdd g₀)) =
      fromCols (aux_decl_62 R (Fin.castAdd r)) (aux_decl_62 R (Fin.natAdd g)) * fromBlocks (aux_decl_62 R f) 0 0 (1 : AuxNs196 r R) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, aux_eq_lem_15806, aux_eq_lem_15806, aux_eq_lem_15806, aux_eq_lem_8826, aux_eq_lem_7386]
    simp
  rw [aux_sym_241, aux_sym_241, aux_sym_7739, aux_sym_7739, w, w, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_decl_62 R _)ᵀ,
    ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [fromBlocks_transpose, fromBlocks_multiply, mul_fromCols, fromRows_mul, Matrix.mul_assoc, aux_eq_lem_11360, up]
theorem aux_eq_lem_305 (v' : Matrix (Fin r) (aux_sym_6975 g) R) (c d : AuxNs4330 r R) (x y) :
    aux_sym_7739 a v v' S c d (aux_sym_7858 g r x) (aux_sym_7858 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem aux_eq_lem_12282 {K : Type} [Field K] (l : R →+ K) : (aux_sym_241 c a v S).map l = aux_sym_241 (l c) (a.map l) (v.map l) (S.map l) := by
  ext x y
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective x
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective y
  simp only [aux_sym_241, map_apply, aux_eq_lem_305]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite l, J, mul_apply]
theorem aux_lem_5110 : aux_sym_241 (1 : R) 0 (0 : aux_sym_2832.aux_sym_8656 g r R) 0 = pp g r R - aux_sym_154 g r R := by
  ext x y
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective x
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective y
  simp only [aux_sym_241, aux_eq_lem_305, pp, aux_sym_154, Matrix.sub_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, aux_sym_7858, aux_sym_4684, neg_ite]
def matrixLinearMapDef_5 (R : Type) [Field R] : aux_sym_2832.aux_sym_8656 g r R →ₗ[R] aux_sym_2832.aux_sym_8656 g r R →ₗ[R] AuxNs4330 r R := LinearMap.mk₂ R aux_sym_6869
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem aux_eq_lem_16168 : aux_sym_6869 v v' = matrixLinearMapDef_5 R v v' := rfl
theorem aux_eq_lem_1383 : matrixLinearMapDef_5 R v v' = -matrixLinearMapDef_5 R v' v := (neg_sub _ _).symm
theorem aux_eq_zero_lem_964 : matrixLinearMapDef_5 R v v = 0 := sub_self _
variable (m1 : auxDef_11792)
include m1
theorem aux_lem_4175 : aux_sym_241 c a v S = aux_sym_241 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem aux_sym_7463 : aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem aux_lem_32800 : aux_sym_241 c a v S - aux_sym_241 c' a' v' S' = aux_sym_241 (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem aux_eq_zero_lem_727 : aux_sym_241 (0 : R) 0 (0 : aux_sym_2832.aux_sym_8656 g r R) 0 = 0 := by
  simpa only [sub_self] using (aux_lem_32800 (0 : R) 0 0 0 (0 : aux_sym_2832.aux_sym_8656 g r R) 0 0 0 m1).symm
theorem aux_sym_7385 : c' • aux_sym_241 c a v S = aux_sym_241 (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, aux_eq_zero_lem_727 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem aux_lem_1277 (h : aux_sym_2941 a) (h' : S.IsSymm) : aux_sym_7290 (-c) (aux_sym_241 c a v S) :=
  (((m1 g r).2.1 R _ c).2 ⟨a, v, S, h, h', rfl⟩).imp_right aux_sym_7288.G.aux_sym_3911.1
end
end aux_sym_2832.aux_sym_6662
