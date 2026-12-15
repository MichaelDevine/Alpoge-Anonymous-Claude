import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.C
open scoped TensorProduct
noncomputable section

structure MatrixLinearRingNs4 {T : Type} [CommRing T] (H : Set T) where
  f : T →+ T
  mul : ∀ a b, f (a * b) = a * f b + b * f a
  kill : ∀ c ∈ H, f c = 0

section ring
variable {T I : Type} [CommRing T] {H : Set T}

def absDef_16 (D : I → MatrixLinearRingNs4 H) (l : List I) (g : T) : T := l.foldr (fun i x => (D i).f x) g
@[simp] theorem matrix_linear_eq_lem_8144 (D : I → MatrixLinearRingNs4 H) (g : T) : absDef_16 D [] g = g := rfl
@[simp] theorem matrix_linear_eq_lem_4778 (D : I → MatrixLinearRingNs4 H) (i : I) (l : List I) (g : T) : absDef_16 D (i :: l) g = (D i).f (absDef_16 D l g) := rfl
theorem matrix_linear_eq_lem_8676 (D : I → MatrixLinearRingNs4 H) (l l' : List I) (g : T) : absDef_16 D (l ++ l') g = absDef_16 D l (absDef_16 D l' g) := List.foldr_append
theorem matrix_linear_eq_lem_10494 {J : Type} {H' : Set T} (D : I → MatrixLinearRingNs4 H) (D' : J → MatrixLinearRingNs4 H') (φ : I → J) (h : ∀ i, (D' (φ i)).f = (D i).f)
    (l : List I) (g : T) : absDef_16 D' (l.map φ) g = absDef_16 D l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, h]
theorem MatrixLinearRingNs4.mvpoly_poly_eq_lem (δ : MatrixLinearRingNs4 H) : δ.f 1 = 0 := by
  have := δ.mul 1 1
  simpa using this
theorem MatrixLinearRingNs4.sum_mem_lem_8 (δ : MatrixLinearRingNs4 H) {c : T} (hc : δ.f c = 0) (a : T) : δ.f (c * a) = c * δ.f a := by
  rw [δ.mul, hc, mul_zero, add_zero]
def MatrixLinearRingNs4.to (δ : MatrixLinearRingNs4 H) {H' : Set T} (h : ∀ c ∈ H', δ.f c = 0) : MatrixLinearRingNs4 H' := ⟨δ.f, δ.mul, h⟩
def MatrixLinearRingNs4.matrix_linear_le_of_matrix_lem_2 (δ ε : MatrixLinearRingNs4 H) : MatrixLinearRingNs4 H where
  f := δ.f.comp ε.f - ε.f.comp δ.f
  mul a b := by simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, δ.mul, ε.mul, map_add]; ring
  kill c hc := by simp [δ.kill c hc, ε.kill c hc]

def matrix_linear_eq_lem_192 (D : I → MatrixLinearRingNs4 H) (N : Ideal T) : Ideal T where
  carrier := {P | P ∈ N ∧ ∀ i, (D i).f P ∈ N}
  add_mem' h h' := ⟨N.add_mem h.1 h'.1, fun i => by rw [map_add]; exact N.add_mem (h.2 i) (h'.2 i)⟩
  zero_mem' := ⟨N.zero_mem, fun i => by simp⟩
  smul_mem' c P h := ⟨N.smul_mem c h.1, fun i => by
    rw [smul_eq_mul, (D i).mul]; exact N.add_mem (N.mul_mem_left _ (h.2 i)) (N.mul_mem_right _ h.1)⟩
def mvpoly_poly_ideal_eq_zero_lem_10 (D : I → MatrixLinearRingNs4 H) (m : Ideal T) : ℕ → Ideal T
  | 0 => m
  | j + 1 => matrix_linear_eq_lem_192 D (mvpoly_poly_ideal_eq_zero_lem_10 D m j)
def WittSubspaceNs42 (T : Type) [CommRing T] : Prop := ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)
def MatrixLinearNs2846 (T : Type) [CommRing T] (t : ℕ) : Prop := ∃ d : Ideal T → ℕ, (∀ p, p.IsPrime → d p ≤ t) ∧
  ∀ p q, p.IsPrime → q.IsPrime → p < q → d q < d p
end ring

section field
variable {E : Type} [Field E]
def MatrixLinearNs100 (H : Set E) (j : ℕ) {ι : Type} [Fintype ι] (a r : ι → E) : Prop :=
  ∀ l : List (MatrixLinearRingNs4 H), l.length ≤ j → ∑ i, r i * absDef_16 id l (a i) = 0
def ConvexMeasureCalculusNs (H : Set E) (A : ℕ → Set E) (β : ℕ) : Prop :=
  ∀ (n q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) → MatrixLinearNs100 H (β * n) a r → ∀ j, MatrixLinearNs100 H j a r
def IsMatrixLinearExistsPred514 (H : Set E) (A : ℕ → Set E) (G : Set E) (β : ℕ) : Prop := ∃ c, ∀ n j, j + c ≤ β * n → ∀ g ∈ G,
  ∃ (q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) ∧ MatrixLinearNs100 H j (Fin.cons g a : Fin (q + 1) → E) (Fin.cons 1 r)
abbrev PolynomialRingsNs1660 (κ E : Type) [Field κ] [Field E] [Algebra κ E] : Set E := Set.range (algebraMap κ E)
def PolynomialRingsPointsNs (K : Set E) (A : ℕ → Set E) (β : ℕ) : Set E := {g | ∀ H, K ⊆ H → ConvexMeasureCalculusNs H A β → ∀ δ : MatrixLinearRingNs4 H, δ.f g = 0}
structure PolynomialRingsNs712 (κ : Type) [Field κ] [Algebra κ E] (A : ℕ → Set E) : Prop where
  one : ∀ n, 1 ∈ A n
  mul : ∀ n m a b, a ∈ A n → b ∈ A m → a * b ∈ A (n + m)
  gen : ∀ g : E, ∃ n, ∃ b ∈ Submodule.span κ (A n), b ≠ 0 ∧ g * b ∈ Submodule.span κ (A n)
end field

section tensor
variable {κ E : Type} (L : Type) [Field κ] [Field E] [Field L] [Algebra κ E] [Algebra κ L] {H : Set E}
def MatrixLinearRingNs4.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : PolynomialRingsNs1660 κ E ⊆ H) (δ : MatrixLinearRingNs4 H) : E →ₗ[κ] E where
  toFun := δ.f
  map_add' := map_add δ.f
  map_smul' c a := by simp only [Algebra.smul_def, RingHom.id_apply]; exact δ.sum_mem_lem_8 (δ.kill _ (h ⟨c, rfl⟩)) a
def artin_galois_eq_lem_6632 (h : PolynomialRingsNs1660 κ E ⊆ H) (δ : MatrixLinearRingNs4 H) : MatrixLinearRingNs4 (∅ : Set (E ⊗[κ] L)) where
  f := ((δ.matrix_linear_prop_of_mvpoly_poly_lem_16 h).rTensor L).toAddMonoidHom
  mul a b := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' h1 h2 => simp only [add_mul, map_add, h1, h2]; ring
    | tmul r g =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' h1 h2 => simp only [mul_add, map_add, h1, h2]; ring
      | tmul r' g' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul]
        show δ.f (r * r') ⊗ₜ[κ] (g * g') = (r * δ.f r') ⊗ₜ[κ] (g * g') + (r' * δ.f r) ⊗ₜ[κ] (g' * g)
        rw [δ.mul, TensorProduct.add_tmul, mul_comm g' g]
  kill _ h := h.elim
@[simp] theorem matrix_linear_eq_lem_10096 (h : PolynomialRingsNs1660 κ E ⊆ H) (δ : MatrixLinearRingNs4 H) (r : E) (g : L) : (artin_galois_eq_lem_6632 L h δ).f (r ⊗ₜ[κ] g) = δ.f r ⊗ₜ[κ] g := rfl
variable {L}
def ev (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) : F ⊗[κ] L →ₐ[F] E :=
  Algebra.TensorProduct.lift (Algebra.ofId F E) w fun _ _ => Commute.all _ _
@[simp] theorem matrix_linear_eq_lem_9716 (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) (r : F)
    (g : L) : ev F w (r ⊗ₜ[κ] g) = algebraMap F E r * w g := rfl
def idealSubmoduleDef (h : PolynomialRingsNs1660 κ E ⊆ H) (w : L →ₐ[κ] E) (j : ℕ) : Ideal (E ⊗[κ] L) := mvpoly_poly_ideal_eq_zero_lem_10 (artin_galois_eq_lem_6632 L h) (RingHom.ker (ev E w)) j
def V (κ E : Type) [Field κ] [Field E] [Algebra κ E] [Algebra κ L] (A : Set L) : Submodule E (E ⊗[κ] L) :=
  Submodule.span E ((fun a => (1 : E) ⊗ₜ[κ] a) '' A)
def IsIdealAbsExistsPred (w : L →ₐ[κ] E) (A : ℕ → Set L) (s : ℕ) : Ideal (E ⊗[κ] L) :=
  Ideal.span {P | ∃ n, P ∈ V κ E (A n) ∧ P ∈ idealSubmoduleDef subset_rfl w (s * n)}
def up (F E : Type) [Field F] [Field E] [Algebra κ F] [Algebra κ E] [Algebra F E] [IsScalarTower κ F E] :
    F ⊗[κ] L →ₐ[F] E ⊗[κ] L := Algebra.TensorProduct.map (Algebra.ofId F E) (AlgHom.id κ L)
@[simp] theorem matrix_linear_eq_lem_334 (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (r : F) (g : L) :
    up F E (r ⊗ₜ[κ] g) = algebraMap F E r ⊗ₜ[κ] g := rfl
end tensor

end
end ArtinGaloisNs3042.C
