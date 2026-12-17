import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixDetEq25
import Proofs.MvPolynomial.MvpolyPolySubmodule24
import Proofs.MvPolynomial.MvpolyPolyMatrixMem
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_7646.E
open AuxNs6235

theorem aux_lem_23140 : AuxStruct3 → AuxStruct338 → ringHomDef_79 := fun o _ N n d a b e e' A L J _ _ _ ι Z G i aux_sym_5944 _ => by
  refine ⟨fun ⟨P, P', q, h⟩ k _ _ φ => ?_, fun γ nN ⟨c1, c2⟩ => ?_⟩
  · let _ := ι.toAlgebra
    obtain ⟨ψ, hψ⟩ := MvpolyPolyNs18.ext (B := integralClosure A L) (fun x y u => i (congrArg Subtype.val u)) φ
    exact aux_sym_2770 q (fun m => ⟨(h m).1, fun j => ⟨int aux_sym_5944 ((h m).2 j).1, int aux_sym_5944 ((h m).2 j).2⟩⟩) ψ hψ
  have aux_sym_9569 : ∀ {k : Type} [Field k] (φ : A →+* k) {x : Fin N → k} {l : Fin N} (m : ℕ), x l ≠ 0 →
      eval₂ φ x (X l ^ m : aux_sym_123 N A) ≠ 0 := fun φ x l m h => by
    rw [eval₂_pow, eval₂_X]
    exact pow_ne_zero m h
  have aux_sym_10448 : ringHomEvalDef_3 (N - (n + 1)) G := fun k _ φ x on => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
    obtain ⟨h, h1, m, -, h2⟩ := (c2 l).1
    choose h₀ e₀ using fun u => lift aux_sym_5944 (h1 u).1.2
    have z := on.2 _ (aux_decl_44 i aux_sym_5944 h2 (H₀ := G) (f₀ := X l ^ m - ∑ u, h₀ u * aux_sym_14 G u.1 u.2) (fun _ => rfl)
      (by simp only [map_sub, map_pow, map_X, map_sum, map_mul, e₀, aux_sym_4720]))
    rw [eval₂_sub, sub_eq_zero, eval₂_sum] at z
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (z ▸ aux_sym_9569 φ m hl)
    exact ⟨u.1, u.2, h₀ u, fun j => aux_decl_44 i aux_sym_5944 ((h1 u).2 j) (fun _ => rfl) (by rw [map_mul, e₀]; rfl), hu⟩
  choose γ₀ e₀ using fun l S => lift aux_sym_5944 (c1 l S).2.2
  refine ⟨aux_sym_10448, γ₀, e₀, (o.fld_2043 N n a b e' A J G γ₀ aux_sym_10448 nN fun l S => IsHomogeneous.of_map i
    ((e₀ l S).symm ▸ (c1 l S).1)).2 fun k _ φ x on => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
  refine ⟨by_contra fun z => ?_, fun s κ μ l₁ l₂ S S' => ?_⟩
  · obtain ⟨m, -, h⟩ := (c2 l).2.1
    refine aux_sym_9569 φ m hl (aux_sym_7754 (H := Sum.elim G fun u : Fin N × _ => γ₀ u.1 u.2) ?_ _ (aux_decl_44 i aux_sym_5944 h ?_ (by rw [map_pow, map_X])))
    · rintro (j | u)
      · exact on.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      · exact by_contra fun w => z ⟨u.1, u.2, w⟩
    · rintro (j | u)
      exacts [rfl, e₀ _ _]
  · obtain ⟨m, -, h⟩ := (c2 l).2.2 s κ μ l₁ l₂ S S'
    have z := on.2 _ (aux_decl_44 i aux_sym_5944 h (H₀ := G) (f₀ := X l ^ m * rel e' γ₀ (G ∘ s) κ μ l₁ l₂ S S') (fun _ => rfl) (by
      rw [map_mul, map_pow, map_X, aux_sym_7657.aux_lem_289 o.cramer]
      simp only [e₀]
      rfl))
    rw [eval₂_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (aux_sym_9569 φ m hl)

end aux_sym_7646.E
