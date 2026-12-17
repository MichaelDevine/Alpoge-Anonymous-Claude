module
public import Proofs.MvPolynomial.MvpolyFinsetCard20

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem eq_of_finset_lem_309 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {j : Fin (dim S r + 1)}
    (h : aux_sym_9638 (S := S) Λ j = ∅) : ((aux_decl_164 S r).symm j).2 = none ∧ Λ ((aux_decl_164 S r).symm j).1 = ∅ := by
  constructor
  · by_contra aux_sym_8036
    have : j ∈ aux_sym_9638 (S := S) Λ j := by simp [aux_sym_9638, aux_sym_8036]
    simp [h] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have : aux_decl_164 S r (l, ((aux_decl_164 S r).symm j).2) ∈ aux_sym_9638 (S := S) Λ j := by simp [aux_sym_9638, hl]
    simp [h] at this

variable {L : Type} [Field L] [Algebra k L]

theorem aux_lem_22597 (ω : AuxNs3590 ρ) (a : Fin ω.g) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (aux_decl_164 S r (o, none)) = 1) (D : L → L) :
    (cardCoeffDef_2 S ω).aux_sym_42 (cardDef_146 S ω.g (.inl a)) (aux_decl_164 S r (o, none)) x D =
      ω.aux_sym_42 a o (fun l => x (aux_decl_164 S r (l, none))) D := by
  simp only [AuxNs3590.aux_sym_42, cardCoeffDef_2, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (aux_decl_164 S r)]
  simp only [Equiv.symm_apply_apply, mvpolyDef_250, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single none]
  · simp [Y, hx, aeval_rename, Function.comp_def]
  · intro κ _ hκ
    simp [hκ]
  · simp

theorem of_derivation_lem_263 (ω : AuxNs3590 ρ) (s : S) (j : Fin 2) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (aux_decl_164 S r (o, none)) = 1) (D : Derivation k L L) :
    (cardCoeffDef_2 S ω).aux_sym_42 (cardDef_146 S ω.g (.inr (s, j))) (aux_decl_164 S r (o, none)) x D =
      x (aux_decl_164 S r (o, den s j)) * D (x (aux_decl_164 S r (o, aux_sym_373 s j))) := by
  simp only [AuxNs3590.aux_sym_42, cardCoeffDef_2, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (aux_decl_164 S r)]
  simp only [Equiv.symm_apply_apply]
  have aux_sym_8036 : ((o, none) : Fin (r + 1) × AuxNs3155 S) ≠ (o, aux_sym_373 s j) := by simp [aux_sym_373]
  rw [Fintype.sum_eq_add (o, none) (o, aux_sym_373 s j) aux_sym_8036]
  · have h1 : (aux_sym_373 s j : AuxNs3155 S) ≠ none := by simp [aux_sym_373]
    simp [mvpolyDef_37, Y, hx, h1]
  · rintro p ⟨h1, h2⟩
    simp [mvpolyDef_37, h1, h2]

variable {x : Fin (dim S r + 1) → L} (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

theorem aux_eq_lem_3084 {o : Fin (r + 1)} (ho : x (aux_decl_164 S r (o, none)) = 1) (l : Fin (r + 1)) (κ : AuxNs3155 S) :
    x (aux_decl_164 S r (l, κ)) = x (aux_decl_164 S r (l, none)) * x (aux_decl_164 S r (o, κ)) := by
  have h := hx (.inl ((l, κ), (o, none)))
  simp only [eqns, Y, map_sub, map_mul, aeval_X, ho] at h
  linear_combination h

theorem aux_eq_lem_1127 (l : Fin (r + 1)) (s : S) :
    x (aux_decl_164 S r (l, some (s, 0))) * x (aux_decl_164 S r (l, some (s, 1))) = x (aux_decl_164 S r (l, none)) ^ 2 ∧
    x (aux_decl_164 S r (l, some (s, 2))) + x (aux_decl_164 S r (l, some (s, 0))) = x (aux_decl_164 S r (l, none)) ∧
    x (aux_decl_164 S r (l, some (s, 2))) * x (aux_decl_164 S r (l, some (s, 3))) = x (aux_decl_164 S r (l, none)) ^ 2 := by
  have h0 := hx (.inr (.inr (l, s, 0)))
  have h1 := hx (.inr (.inr (l, s, 1)))
  have h2 := hx (.inr (.inr (l, s, 2)))
  simp [eqns, aux_sym_282, Y] at h0 h1 h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

end AuxNs3019.AuxNs3294.AuxNs961
