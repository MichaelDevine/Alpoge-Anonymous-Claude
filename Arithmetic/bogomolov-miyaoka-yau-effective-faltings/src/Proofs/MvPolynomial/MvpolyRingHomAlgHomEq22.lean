module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.AuxNs3151

variable {k k' : Type} [Field k] [Field k'] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_eq_of_mvpoly_ring_hom_lem_3 (f : k →+* k') {L : Type} [CommRing L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) {n : Type} (x : n → L) (p : MvPolynomial n k) :
    aeval x (map f p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext hf

def AuxNs3590.aux_sym_125 (f : k →+* k') (ω : AuxNs3590 ρ) : AuxNs3590 fun i => map f (ρ i) where
  M := ω.M
  g := ω.g
  c a b l := map f (ω.c a b l)
  Λ := ω.Λ
  homogeneous a b l := (ω.homogeneous a b l).map f
  unit L _ _ x hx hint b hb l hl := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    exact ω.unit L x (fun i => by rw [← aeval_eq_of_mvpoly_ring_hom_lem_3 f hf]; exact hx i) hint b hb l hl
  aux_sym_931 L _ _ x hx hint a b hb := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have h := ω.aux_sym_931 L x (fun i => by rw [← aeval_eq_of_mvpoly_ring_hom_lem_3 f hf]; exact hx i) hint a b hb
    simpa only [auxDef_5937, aeval_eq_of_mvpoly_ring_hom_lem_3 f hf] using h
  glue L _ _ x y hxy hint a b b' hb hb' := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have ht : AuxNs332 ρ x y := ⟨hxy.1, fun i => by
      have h := hxy.2 i
      simp only [pderiv_map, aeval_eq_of_mvpoly_ring_hom_lem_3 f hf] at h
      exact h⟩
    have h := ω.glue L x y ht hint a b b' hb hb'
    simpa only [auxDef_5937, aeval_eq_of_mvpoly_ring_hom_lem_3 f hf] using h

theorem AuxNs3590.eq_of_ring_hom_alg_hom_lem_37 (f : k →+* k') (ω : AuxNs3590 ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L)
    (D : L → L) : (ω.aux_sym_125 f).aux_sym_42 a o x D = ω.aux_sym_42 a o x D := by
  simp only [AuxNs3590.aux_sym_42, AuxNs3590.aux_sym_125, aeval_eq_of_mvpoly_ring_hom_lem_3 f hf]

theorem AuxNs3590.iff_of_ring_hom_alg_hom_lem (f : k →+* k') (ω : AuxNs3590 ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (o : Fin (r + 1)) (x : Fin (r + 1) → L) :
    (ω.aux_sym_125 f).auxDef_5983 o x ↔ ω.auxDef_5983 o x := by
  simp only [AuxNs3590.auxDef_5983, AuxNs3590.aux_sym_125, aeval_eq_of_mvpoly_ring_hom_lem_3 f hf]

end AuxNs3019.AuxNs3294
