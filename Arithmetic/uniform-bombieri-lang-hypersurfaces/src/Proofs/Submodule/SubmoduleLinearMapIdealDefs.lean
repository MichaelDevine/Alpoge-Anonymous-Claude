import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583.C
open scoped TensorProduct
noncomputable section

structure aux_sym_10287 {T : Type} [CommRing T] (H : Set T) where
  f : T →+ T
  mul : ∀ a b, f (a * b) = a * f b + b * f a
  kill : ∀ c ∈ H, f c = 0

section ring
variable {T I : Type} [CommRing T] {H : Set T}

def aux_sym_197 (D : I → aux_sym_10287 H) (l : List I) (g : T) : T := l.foldr (fun i x => (D i).f x) g
@[simp] theorem aux_eq_lem_9577 (D : I → aux_sym_10287 H) (g : T) : aux_sym_197 D [] g = g := rfl
@[simp] theorem eq_of_list_lem_55 (D : I → aux_sym_10287 H) (i : I) (l : List I) (g : T) : aux_sym_197 D (i :: l) g = (D i).f (aux_sym_197 D l g) := rfl
theorem eq_of_list_lem_97 (D : I → aux_sym_10287 H) (l l' : List I) (g : T) : aux_sym_197 D (l ++ l') g = aux_sym_197 D l (aux_sym_197 D l' g) := List.foldr_append
theorem aux_eq_lem_12347 {J : Type} {H' : Set T} (D : I → aux_sym_10287 H) (D' : J → aux_sym_10287 H') (φ : I → J) (h : ∀ i, (D' (φ i)).f = (D i).f)
    (l : List I) (g : T) : aux_sym_197 D' (l.map φ) g = aux_sym_197 D l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, h]
theorem aux_sym_10287.aux_sym_62 (δ : aux_sym_10287 H) : δ.f 1 = 0 := by
  have := δ.mul 1 1
  simpa using this
theorem aux_sym_10287.aux_lem_188 (δ : aux_sym_10287 H) {c : T} (hc : δ.f c = 0) (a : T) : δ.f (c * a) = c * δ.f a := by
  rw [δ.mul, hc, mul_zero, add_zero]
def aux_sym_10287.to (δ : aux_sym_10287 H) {H' : Set T} (h : ∀ c ∈ H', δ.f c = 0) : aux_sym_10287 H' := ⟨δ.f, δ.mul, h⟩
def aux_sym_10287.aux_sym_1028 (δ ε : aux_sym_10287 H) : aux_sym_10287 H where
  f := δ.f.comp ε.f - ε.f.comp δ.f
  mul a b := by simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, δ.mul, ε.mul, map_add]; ring
  kill c hc := by simp [δ.kill c hc, ε.kill c hc]

def aux_sym_302 (D : I → aux_sym_10287 H) (N : Ideal T) : Ideal T where
  carrier := {P | P ∈ N ∧ ∀ i, (D i).f P ∈ N}
  add_mem' h h' := ⟨N.add_mem h.1 h'.1, fun i => by rw [map_add]; exact N.add_mem (h.2 i) (h'.2 i)⟩
  zero_mem' := ⟨N.zero_mem, fun i => by simp⟩
  smul_mem' c P h := ⟨N.smul_mem c h.1, fun i => by
    rw [smul_eq_mul, (D i).mul]; exact N.add_mem (N.mul_mem_left _ (h.2 i)) (N.mul_mem_right _ h.1)⟩
def aux_sym_3864 (D : I → aux_sym_10287 H) (m : Ideal T) : ℕ → Ideal T
  | 0 => m
  | j + 1 => aux_sym_302 D (aux_sym_3864 D m j)
def AuxNs243 (T : Type) [CommRing T] : Prop := ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)
def AuxNs6677 (T : Type) [CommRing T] (t : ℕ) : Prop := ∃ d : Ideal T → ℕ, (∀ p, p.IsPrime → d p ≤ t) ∧
  ∀ p q, p.IsPrime → q.IsPrime → p < q → d q < d p
end ring

section field
variable {E : Type} [Field E]
def AuxNs297 (H : Set E) (j : ℕ) {ι : Type} [Fintype ι] (a r : ι → E) : Prop :=
  ∀ l : List (aux_sym_10287 H), l.length ≤ j → ∑ i, r i * aux_sym_197 id l (a i) = 0
def AuxNs1071 (H : Set E) (A : ℕ → Set E) (β : ℕ) : Prop :=
  ∀ (n q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) → AuxNs297 H (β * n) a r → ∀ j, AuxNs297 H j a r
def auxDef_11586 (H : Set E) (A : ℕ → Set E) (G : Set E) (β : ℕ) : Prop := ∃ c, ∀ n j, j + c ≤ β * n → ∀ g ∈ G,
  ∃ (q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) ∧ AuxNs297 H j (Fin.cons g a : Fin (q + 1) → E) (Fin.cons 1 r)
abbrev aux_sym_7723 (κ E : Type) [Field κ] [Field E] [Algebra κ E] : Set E := Set.range (algebraMap κ E)
def aux_sym_584 (K : Set E) (A : ℕ → Set E) (β : ℕ) : Set E := {g | ∀ H, K ⊆ H → AuxNs1071 H A β → ∀ δ : aux_sym_10287 H, δ.f g = 0}
structure AuxStruct114 (κ : Type) [Field κ] [Algebra κ E] (A : ℕ → Set E) : Prop where
  one : ∀ n, 1 ∈ A n
  mul : ∀ n m a b, a ∈ A n → b ∈ A m → a * b ∈ A (n + m)
  gen : ∀ g : E, ∃ n, ∃ b ∈ Submodule.span κ (A n), b ≠ 0 ∧ g * b ∈ Submodule.span κ (A n)
end field

section tensor
variable {κ E : Type} (L : Type) [Field κ] [Field E] [Field L] [Algebra κ E] [Algebra κ L] {H : Set E}
def aux_sym_10287.aux_sym_378 (h : aux_sym_7723 κ E ⊆ H) (δ : aux_sym_10287 H) : E →ₗ[κ] E where
  toFun := δ.f
  map_add' := map_add δ.f
  map_smul' c a := by simp only [Algebra.smul_def, RingHom.id_apply]; exact δ.aux_lem_188 (δ.kill _ (h ⟨c, rfl⟩)) a
def aux_sym_7063 (h : aux_sym_7723 κ E ⊆ H) (δ : aux_sym_10287 H) : aux_sym_10287 (∅ : Set (E ⊗[κ] L)) where
  f := ((δ.aux_sym_378 h).rTensor L).toAddMonoidHom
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
@[simp] theorem aux_eq_lem_11910 (h : aux_sym_7723 κ E ⊆ H) (δ : aux_sym_10287 H) (r : E) (g : L) : (aux_sym_7063 L h δ).f (r ⊗ₜ[κ] g) = δ.f r ⊗ₜ[κ] g := rfl
variable {L}
def ev (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) : F ⊗[κ] L →ₐ[F] E :=
  Algebra.TensorProduct.lift (Algebra.ofId F E) w fun _ _ => Commute.all _ _
@[simp] theorem alg_hom_eq_lem_275 (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) (r : F)
    (g : L) : ev F w (r ⊗ₜ[κ] g) = algebraMap F E r * w g := rfl
def aux_sym_7230 (h : aux_sym_7723 κ E ⊆ H) (w : L →ₐ[κ] E) (j : ℕ) : Ideal (E ⊗[κ] L) := aux_sym_3864 (aux_sym_7063 L h) (RingHom.ker (ev E w)) j
def V (κ E : Type) [Field κ] [Field E] [Algebra κ E] [Algebra κ L] (A : Set L) : Submodule E (E ⊗[κ] L) :=
  Submodule.span E ((fun a => (1 : E) ⊗ₜ[κ] a) '' A)
def aux_sym_151 (w : L →ₐ[κ] E) (A : ℕ → Set L) (s : ℕ) : Ideal (E ⊗[κ] L) :=
  Ideal.span {P | ∃ n, P ∈ V κ E (A n) ∧ P ∈ aux_sym_7230 subset_rfl w (s * n)}
def up (F E : Type) [Field F] [Field E] [Algebra κ F] [Algebra κ E] [Algebra F E] [IsScalarTower κ F E] :
    F ⊗[κ] L →ₐ[F] E ⊗[κ] L := Algebra.TensorProduct.map (Algebra.ofId F E) (AlgHom.id κ L)
@[simp] theorem alg_hom_eq_lem_11 (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (r : F) (g : L) :
    up F E (r ⊗ₜ[κ] g) = algebraMap F E r ⊗ₜ[κ] g := rfl
end tensor

end
end aux_sym_10583.C
