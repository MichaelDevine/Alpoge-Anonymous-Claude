import Proofs.MvPolynomial.MvpolyMatrixDet128

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace aux_sym_7646.C.aux_sym_10357

theorem aux_decl_19 {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ z : Fin n → R, IsTranscendenceBasis k z := by
  obtain ⟨ι, z, b⟩ := exists_isTranscendenceBasis' k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  exact ⟨z ∘ e.symm, b.comp_equiv e.symm⟩

variable {N d : ℕ} {K L J : Type} [Field K] [Field L]

theorem aux_decl_44 (φ : K →+* L) (G : J → aux_sym_123 N L) (h : ∀ j α, (G j).coeff α ∈ Set.range φ) (hG : ∀ j, (G j).IsHomogeneous d) :
    ∃ G₀ : J → aux_sym_123 N K, aux_sym_10091 φ G₀ = G ∧ ∀ j, (G₀ j).IsHomogeneous d := by
  have : ∀ j, G j ∈ Set.range (map φ) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact h j α
  choose G₀ e using this
  exact ⟨G₀, _root_.funext e, fun j => IsHomogeneous.of_map φ.injective (e j ▸ hG j)⟩

theorem aux_sym_297 [Fintype J] (fb : linearMapIdealAlgHomDef) (gb : mvpolyRingHomEvalDef_6) (φ : K →+* L) (G : J → aux_sym_123 N K) (h : (aux_decl_279 (gen (aux_sym_10091 φ G))).IsPrime) :
    (aux_decl_279 (gen G)).IsPrime := by
  let _ := φ.toAlgebra
  rw [((gb N K J G).2.2.2 L φ).1] at h
  have h1 : ((aux_decl_279 (gen G)).map (map (algebraMap K L))).IsPrime := (fb N K L _).2.1 ▸ h
  rw [← (fb N K L (aux_decl_279 (gen G))).1]
  exact Ideal.comap_isPrime _ _

theorem aux_sym_1749 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B') (G : J → aux_sym_123 N A) :
    aux_sym_10091 g (aux_sym_10091 f G) = aux_sym_10091 (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem aux_sym_425 [CharZero K] [Fintype J] (aux_sym_4045 : algHomDef_259) {n a b : ℕ} (φ : K →+* L) (G : J → aux_sym_123 N K)
    (hG : ∀ j, (G j).IsHomogeneous d) (h : auxDef_2101 n d a b (aux_sym_10091 φ G)) : auxDef_2101 n d a b G := by
  obtain ⟨u, u0, hu⟩ := aux_sym_4045 N n d a b K K J G hG
  have h1 := hu L φ ((map_ne_zero φ).2 u0) h
  rwa [show aux_sym_10091 (algebraMap K K) G = G from _root_.funext fun j => map_id (G j)] at h1

theorem lift [Algebra K ℂ] : ∃ φ : AlgebraicClosure K →+* ℂ, φ.comp (algebraMap K _) = algebraMap K ℂ :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ), (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩

end aux_sym_7646.C.aux_sym_10357
