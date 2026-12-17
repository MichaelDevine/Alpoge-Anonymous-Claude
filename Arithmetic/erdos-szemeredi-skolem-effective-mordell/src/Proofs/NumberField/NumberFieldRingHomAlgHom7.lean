import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup
import Proofs.NumberField.NumberFieldValuationPadicLt
import Proofs.NumberField.NumberFieldValuationPadicLe

namespace AuxNs1944.AuxNs3187

open Filter AuxNs5077 Algebra.TensorProduct
open scoped TensorProduct

def AuxNs6464 (Φ : ∀ (p : ℕ) [Fact p.Prime], (aux_sym_4014 →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (aux_sym_4014 →+* PadicAlgCl p) → Prop}

theorem AuxNs6464.mono (h : AuxNs6464 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : AuxNs6464 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem AuxNs6464.aux_decl_400 (h : AuxNs6464 Φ) (k : AuxNs6464 Ψ) : AuxNs6464 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem AuxNs6464.aux_decl_157 (k : ∀ p [Fact p.Prime] e, Ψ p e) : AuxNs6464 Ψ := .of_forall fun _ p _ _ e => k p e

theorem AuxNs6464.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (aux_sym_4014 →+* PadicAlgCl p) → Prop}
    (h : ∀ j, AuxNs6464 (Φ j)) : AuxNs6464 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : AuxStruct297} [NumberField M]

theorem alg_hom_norm_le_lem_8 (z : M) : AuxNs6464 fun _ _ e => ‖e (algebraMap M aux_sym_4014 z)‖ ≤ 1 :=
  (AuxNs5389.ring_hom_prime_le_of_number_field_lem z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M aux_sym_4014))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure AuxNs5183 {p : ℕ} [Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] aux_sym_4014) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : aux_sym_4014 →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] aux_sym_4014}

omit [NumberField M] in
theorem AuxNs5183.symm (h : AuxNs5183 x e r w w') : AuxNs5183 x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem AuxNs5183.trans (h : AuxNs5183 x e r w w') (k : AuxNs5183 x e r w' w'') : AuxNs5183 x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using aux_sym_266 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem AuxNs5183.aux_sym_169 (h : AuxNs5183 x e r w w') (hr : 0 ≤ r) : AuxNs5183 x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem aux_le_lem_10386 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact aux_sym_266 (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem aux_sym_10973 (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : AuxNs6464 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] aux_sym_4014, AuxNs5183 x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .aux_decl_157 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (alg_hom_norm_le_lem_8 c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.aux_decl_400 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨aux_sym_266 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact aux_sym_266 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.aux_decl_400 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      aux_le_lem_10386 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem alg_hom_norm_le_lem_7 (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : AuxNs6464 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] aux_sym_4014, AuxNs5183 x e r u u' → AuxNs5183 x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .aux_decl_157 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((aux_sym_10973 x hx a).aux_decl_400 (aux_sym_10973 x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      aux_le_lem_10386 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.aux_decl_400 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨aux_sym_266 a1 aux_sym_8407, ?_, ?_⟩
    · convert aux_sym_266 a2 aux_sym_6691 using 2
      ring
    · convert aux_sym_266 a3 aux_sym_5404 using 2
      ring

end AuxNs1944.AuxNs3187
