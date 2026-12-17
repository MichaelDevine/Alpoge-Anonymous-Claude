import Proofs.MvPolynomial.MvpolyAeval3

namespace AuxNs4536

namespace AuxNs5287

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294

variable {K : aux_decl_563} {A : AuxNs6036 K} {r n : ℕ} {c : A.AuxNs6103 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : AuxNs3590 ρ} {G : ω.AuxNs4382}
  {f : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ G.AuxStruct13 aux_sym_335}

theorem aux_iff_lem_682 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x) (y : Fin (r + 1) → aux_sym_335) :
    (∃ P, c.AuxNs5668 P y) ↔ AuxNs434 ρ y := by
  constructor
  · rintro ⟨P, hP⟩
    have h := (hf P y).2 hP
    exact ⟨AuxNs3590.AuxStruct13.AuxNs346.aux_sym_356 h, AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 hρ h⟩
  · rintro ⟨hy, h_step_42386⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hy
    obtain ⟨Q, hQ⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_42386 ⟨o, hΛ o, ho⟩
    refine ⟨(f.symm Q).toMul, (hf _ y).1 ?_⟩
    have e : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
    rw [e]
    exact hQ

theorem aux_lem_29750 (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x)
    (P : A.AuxStruct13 (algebraMap K aux_sym_335)) : ∃ y, c.AuxNs5668 P y :=
  ⟨_, (hf P _).1 (AuxNs3590.AuxStruct13.aux_lem_21389 (f (.ofMul P)))⟩

theorem of_mvpoly_aeval_lem_18 (aux_sym_7210 : AuxNs4989) (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x) {Y : Set A.X.left} (hY : IsClosed Y)
    (h_step_23325 : IsIrreducible Y) (S : Set (MvPolynomial (Fin (r + 1)) K))
    (h_step_2905 : ∀ P y, c.AuxNs5668 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0)) :
    mvpolyAevalDef_12 ρ S aux_sym_335 := by
  obtain ⟨aux_sym_6647, h_step_39047⟩ := aux_sym_7210 K A r c
  have aux_sym_2202 : ∀ y : Fin (r + 1) → aux_sym_335, mvpolyAevalDef_109 ρ S y → ∃ P, c.AuxNs5668 P y ∧ Set.range P.left ⊆ Y := by
    intro y hy
    obtain ⟨P, hP⟩ := (aux_iff_lem_682 hρ hΛ hf y).2 hy.1
    exact ⟨P, hP, (h_step_2905 P y hP).2 hy.2⟩
  refine ⟨?_, fun p q a b hp hq hpq => ?_⟩
  · by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := h_step_23325.nonempty
    have := h_step_39047 Y ∅ hY isClosed_empty fun P hP => by
      obtain ⟨y, hy⟩ := aux_lem_29750 hf P
      exact absurd ⟨(aux_iff_lem_682 hρ hΛ hf y).1 ⟨P, hy⟩, (h_step_2905 P y hy).1 hP⟩ (hno y)
    exact this hx
  · obtain ⟨aux_sym_4942, h_step_14199, hp'⟩ := aux_sym_6647 p a hp
    obtain ⟨aux_sym_6222, h_step_51894, hq'⟩ := aux_sym_6647 q b hq
    have hsub : Y ⊆ aux_sym_4942 ∪ aux_sym_6222 := h_step_39047 Y _ hY (h_step_14199.union h_step_51894) fun P hP => by
      obtain ⟨y, hy⟩ := aux_lem_29750 hf P
      have h0 := hpq y ⟨(aux_iff_lem_682 hρ hΛ hf y).1 ⟨P, hy⟩, (h_step_2905 P y hy).1 hP⟩
      rw [map_mul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact ((hp' P y hy).2 h).trans Set.subset_union_left
      · exact ((hq' P y hy).2 h).trans Set.subset_union_right
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 h_step_23325.isPreirreducible aux_sym_4942 aux_sym_6222 h_step_14199 h_step_51894 hsub with h | h
    · refine .inl fun y hy => ?_
      obtain ⟨P, hP, h_step_43370⟩ := aux_sym_2202 y hy
      exact (hp' P y hP).1 (h_step_43370.trans h)
    · refine .inr fun y hy => ?_
      obtain ⟨P, hP, h_step_43370⟩ := aux_sym_2202 y hy
      exact (hq' P y hP).1 (h_step_43370.trans h)

theorem aux_lem_540 (A : AuxNs6036 K) : IsIrreducible (Set.univ : Set A.X.left) := by
  haveI := A.integral
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  exact IrreducibleSpace.isIrreducible_univ _

theorem aux_lem_18445 (aux_sym_7210 : AuxNs4989) (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x) : mvpolyAevalDef_12 ρ ∅ aux_sym_335 :=
  of_mvpoly_aeval_lem_18 aux_sym_7210 hρ hΛ hf isClosed_univ (aux_lem_540 A) ∅ fun _ _ _ => by simp

end AuxNs5287

end AuxNs4536
