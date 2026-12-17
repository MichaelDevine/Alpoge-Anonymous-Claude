import Proofs.General.AuxDefs4

set_option autoImplicit false

open MvPolynomial aux_sym_4033

namespace aux_sym_7646
namespace MvpolyRingHomNs4
variable {σ : AuxNs38} {A A' K : Type} [CommRing A] [CommRing A'] [Field K] (j : A →+* A') (φ : A' →+* K) (P : AuxNs4935 σ A)

theorem aux_sym_260 (β : Fin σ.q) (x : Fin σ.N' → K) : eval₂ φ x ((P.aux_sym_10091 j).h β) = eval₂ (φ.comp j) x (P.h β) := eval₂_map _ _ _ _

theorem aux_sym_283 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.aux_sym_10091 j).aux_sym_283 φ β x i = P.aux_sym_283 (φ.comp j) β x i :=
  _root_.funext fun _ => congrArg₂ (· / ·) (eval₂_map _ _ _ _) (eval₂_map _ _ _ _)

theorem aux_sym_198 (β : Fin σ.q) (x : Fin σ.N' → K) (w) : (P.aux_sym_10091 j).aux_sym_198 φ β x w = P.aux_sym_198 (φ.comp j) β x w := by
  simp only [AuxNs4935.aux_sym_198, AuxNs4935.aux_sym_10091, pderiv_map, ← map_mul, ← map_sub, eval₂_map]

theorem on (o : AuxStruct3) {N : ℕ} {J : Type} [Fintype J] (G : J → aux_sym_123 N A) (x : Fin N → K) :
    (aux_sym_7508 (gen (aux_sym_10091 j G)) φ x ↔ aux_sym_7508 (gen G) (φ.comp j) x) ∧
      (aux_sym_7508 (gen G) (φ.comp j) x → aux_decl_207 (gen (aux_sym_10091 j G)) φ x = aux_decl_207 (gen G) (φ.comp j) x) := by
  rw [((o.gen N A J G).2.2.2 A' j).1]
  exact ((o.sat N A (gen G)).2.2.2.2.2.2 A' j).2.1 K φ x

end MvpolyRingHomNs4
open MvpolyRingHomNs4

theorem aux_lem_32726 : AuxStruct3 → derivationMatrixRingHomDef := by
  intro o k k' A A' J J' _ _ _ _ _ _ _ _ _ _ σ p u u' θ ϑ ν j δ δ' G G' P res hres hδ hs
  have e : ∀ φ, (res φ : A →+* ℂ) = (φ : A' →+* ℂ).comp j := fun φ => RingHom.ext (hres φ)
  have e1 : ∀ (φ : A' →ₐ[k'] ℂ) (H : J' → aux_sym_123 σ.N' A), aux_sym_10091 (φ : A' →+* ℂ) (aux_sym_10091 j H) = aux_sym_10091 (res φ : A →+* ℂ) H := fun φ H =>
    _root_.funext fun i => by rw [e]; exact map_map _ _ _
  have e2 : ∀ φ : A' →ₐ[k'] ℂ, (P.aux_sym_10091 j).aux_sym_10091 (φ : A' →+* ℂ) = P.aux_sym_10091 (res φ : A →+* ℂ) := fun φ => by
    rw [e]
    simp only [AuxNs4935.aux_sym_10091, map_map]
  have aux_sym_7858 : ∀ a, (fun i => aux_decl_520 (δ' a) (aux_sym_10091 j G' i)) = aux_sym_10091 j fun i => aux_decl_520 (δ a) (G' i) := fun a => _root_.funext fun i =>
    MvPolynomial.ext _ _ fun α => by
      rw [((o.subst _ A' _).2.2.2.2.2.2.2.2.2 k' (δ' a)).1, aux_sym_10091, aux_sym_10091, coeff_map, coeff_map, hδ,
        ((o.subst _ A _).2.2.2.2.2.2.2.2.2 k (δ a)).1]
  have aux_sym_755 : ∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), complex_aux_5 ϑ δ' (aux_sym_10091 j G') (P.aux_sym_10091 j) φ v = complex_aux_5 ϑ δ G' P (res φ) v := fun φ i v => by
    simp only [complex_aux_5, aux_decl_308, e1, e2, aux_sym_7858]
  refine ⟨⟨hs.iter, ((o.gen _ A J G).2.2.2 A' j).2.2.2 _ _ _ _ hs.base, ((o.gen _ A J' G').2.2.2 A' j).2.2.2 _ _ _ _ hs.top,
    ⟨fun β => ⟨(hs.patch.hom β).1.map j, (hs.patch.hom β).2.1.map j, fun i => ⟨congrArg (map j) ((hs.patch.hom β).2.2 i).1,
      fun l => (((hs.patch.hom β).2.2 i).2 l).map j⟩⟩, fun K _ φ x hx => ?_⟩, fun φ => ?_⟩, aux_sym_755,
    fun κ _ M a b ⟨B, h⟩ => ⟨B, fun φ i I => ?_⟩⟩
  · have hx' := (on j φ o G' x).1.1 hx
    simp only [aux_sym_260, aux_sym_283, aux_sym_198, fun x => (on j φ o G x).1, (on j φ o G' x).2 hx']
    exact hs.patch.aux_sym_8060 K _ x hx'
  · obtain ⟨x, β, w, h1, h2, h3⟩ := hs.ne (res φ)
    rw [e] at h1 h2 h3
    exact ⟨x, β, w, (on j _ o G' x).1.2 h1, by rw [(on j _ o G' x).2 h1]; exact h2, by rw [aux_sym_198]; exact h3⟩
  · have := h (res φ) i I
    simp only [hres] at this
    rw [aux_sym_755, aux_sym_755, e1, e2]
    exact this

end aux_sym_7646
