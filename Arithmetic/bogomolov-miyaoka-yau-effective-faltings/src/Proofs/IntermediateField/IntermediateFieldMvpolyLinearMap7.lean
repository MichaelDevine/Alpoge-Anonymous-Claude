import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K F J : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [Fintype J] {t : Ω} {x : K} {y : F} {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ} [IsAlgClosed K]
  {S₀ : Finset F} {S : J → Finset F}

omit [Algebra Ω F] in
theorem prod_lem_91 (h : ∀ j, aux_sym_6166 (S j)) (α : J →₀ ℕ) : aux_sym_7859 L Ω (aux_sym_5807 K S₀ S α) (aux_decl_224 K S₀ + aux_decl_224 K (∏ j, S j ^ α j)) :=
  fun V hV => by rw [aux_sym_5807, aux_lem_32305, aux_lem_32305, aux_lem_3653 h α V hV]

omit [Algebra Ω F] in
theorem aux_mem_lem_1324 (h₀ : aux_sym_6166 S₀) (h : ∀ j, aux_sym_6166 (S j)) (α : J →₀ ℕ) {V : ValuationSubring K} (hV : Over L Ω V) {s : F}
    (hs : s ∈ aux_decl_144 S₀ S α) : s ∈ aux_sym_215 F (aux_sym_5807 K S₀ S α) V := by
  have n := aux_sym_6166.aux_decl_100 Finset.univ fun j _ => (h j).pow (α j)
  have := alg_hom_le_of_finset_lem (h₀.mul n) V hs
  rwa [eq_of_finset_lem_273 h₀ n, ← aux_lem_32305, ← prod_lem_91 h α V hV] at this

theorem finsupp_eq_of_finset_lem_5 (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    aux_decl_144 S₀ S (α + Finsupp.single j 1) = aux_decl_144 S₀ S α * S j := by
  simp only [aux_decl_144, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

omit [IsAlgClosed K] in
theorem aux_sym_9642 (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    aux_sym_5807 K S₀ S (α + Finsupp.single j 1) = aux_sym_5807 K S₀ S α + aux_decl_224 K (S j) := by
  rw [aux_sym_5807, aux_sym_5807, aux_eq_lem_11809, aux_lem_31755, add_assoc]

theorem of_nnreal_lem_424 [AuxNs699 Ω F] (h_step_22483 : AuxNs3908) {E : AuxNs190 K → AuxNs84 Ω F} {l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0}
    (hL : Loc y B E l) (h : ∀ j, aux_sym_4585 Ω S₀ (S j)) (j : J) (α : J →₀ ℕ) : AuxNs11 L t y B (aux_sym_5807 K S₀ S α) := by
  have n := aux_sym_6166.aux_decl_100 Finset.univ fun j _ => (h j).2.1.pow (α j)
  have s := prod_lem_91 (L := L) (Ω := Ω) (K := K) (S₀ := S₀) (fun j => (h j).2.1) α
  have d := ((of_finset_lem_265 (h j).1).add (of_finset_lem_265 n)).congr s
  refine ⟨d, ?_⟩
  rw [hL.deg _ d, (hL.add _ _ _ (of_finset_lem_265 (h j).1) (of_finset_lem_265 n) s).1, (hL.cl _ (h j).1).1, (hL.cl _ n).1, AuxNs84.aux_lem_25787]
  have h1 := ((h_step_22483 Ω F).1 _ n).2.1
  have h2 := (h j).2.2.2
  exact_mod_cast by omega

omit [Fintype J] in
theorem of_finsupp_lem_7 {p : (J →₀ ℕ) → Prop} (h0 : p 0) (h : ∀ α j, p α → p (α + Finsupp.single j 1)) (α : J →₀ ℕ) :
    p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih' => rw [Finsupp.single_add, ← add_assoc]; exact h _ j ih'

end

theorem aux_lem_21639 : AuxNs4116 := by
  intro _ h_step_22483 h_step_23787 h_step_38781 h_step_16022 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_step_23787 L Ω K t x ht hx B hB F y hy
  have aux_sym_3125 : ∀ j, aux_sym_6166 (S j) := fun j => (hW j).2.1
  choose a Z h_step_26491 hmem using fun j => h_step_38781 L Ω K t x ht hx B hB F y hy E l hL (S j) (aux_sym_3125 j) (hW j).2.2.2.1 J S aux_sym_3125
  choose C hC using fun j => h_step_16022 L Ω K t x ht hx B hB F y hy E l hL S₀ (S j) (a j) (Z j) (hW j) (h_step_26491 j)
  obtain ⟨C', hC'⟩ := (Set.finite_range fun j => C j + aux_decl_262 Ω y B (aux_decl_224 K S₀) (aux_decl_224 K (S j)) -
    aux_decl_262 Ω y B (aux_decl_224 K (S j)) (aux_decl_224 K (S j)) / 2).bddAbove
  refine ⟨C', fun j => ?_⟩
  obtain ⟨c, hc⟩ := (h_step_26491 j).2.1
  refine ⟨c, a j, hc, fun α β hβ ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e := aux_sym_9642 (K := K) S₀ S α j
  rw [← hβ] at e
  obtain ⟨h1, h2⟩ := hC j _ _ _ (aux_sym_6166.aux_decl_100 Finset.univ fun j _ => (aux_sym_3125 j).pow (β j)) (of_nnreal_lem_424 h_step_22483 hL hW j α)
    (fun V _ => by rw [e]) (prod_lem_91 aux_sym_3125 β) ν ν' U U' hI hr hI' hm hH
  refine ⟨h1, ?_⟩
  have h3 := hmem j β
  have h4 := hC' ⟨j, rfl⟩
  have e' : aux_sym_5807 K S₀ S α = aux_decl_224 K S₀ + mono (fun j => aux_decl_224 K (S j)) β - aux_decl_224 K (S j) := eq_sub_of_add_eq e.symm
  rw [e', aux_sym_5807]
  generalize mono (fun j => aux_decl_224 K (S j)) β = R at h3 ⊢
  simp only [aux_decl_262, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm (aux_decl_224 K (S j)) R,
    hB.symm (aux_decl_224 K (S j)) (aux_decl_224 K S₀)] at h3 h4 ⊢
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
