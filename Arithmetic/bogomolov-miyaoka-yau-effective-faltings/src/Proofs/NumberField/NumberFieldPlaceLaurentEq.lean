import Proofs.General.AuxLemmas912

noncomputable section

open NumberField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968 AuxNs3968.AuxNs204

private theorem eq_of_ring_hom_lem_371 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : AuxStruct209 R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [AuxStruct209.map]
  congr 1

private def aux_decl_438 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem aux_lem_13767 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : aux_decl_438 w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ aux_decl_438 w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

theorem aux_lem_18052 : auxDef_1679 := by
  intro cells aux_sym_2005 F _ _ g A hg hA
  obtain ⟨C, Φ, h_step_31245, -, h_step_9951, h_step_41877, hΦ, hAC, -⟩ := cells.aux_sym_5947 F g A hg hA
  set T : Set F := insert ((small g : F)⁻¹) ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (aux_sym_8337 g : Set (ℕ × ℤ)))
    with hT
  set S : Subring F := Subring.closure T with hS
  have h_step_23613 : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have h_step_27325 : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [h_step_23613])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.aux_sym_10313.generate F S g C hg h_step_27325 h_step_31245).2 h_step_9951
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, h_step_47506, h_step_315, -, -⟩ := (cells.aux_sym_10313.aux_sym_9134 F g C h_step_31245).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.aux_sym_10793 S g C₀ hg h_step_27325 h_step_47506
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (h_step_41877 _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [eq_of_ring_hom_lem_371, h_step_315] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (aux_sym_8337 g : Set (ℕ × ℤ))) \ {0} with aux_sym_5944
  have h_step_44731 : Z.Finite :=
    ((Set.toFinite _).union ((aux_sym_8337 g).finite_toSet.image _)).subset Set.sdiff_subset
  refine (h_step_44731.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have aux_sym_3753 : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (aux_sym_8337 g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h_step_35414 : w (small g : F) = 1 := aux_sym_3753 _ h_step_23613 (Or.inl rfl)
  have h_step_44001 : w ((δ l : S) : F) = 1 := aux_sym_3753 _ hl (Or.inr (Or.inl rfl))
  have h_step_45050 : S ≤ aux_decl_438 w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, h_step_35414, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (aux_sym_3753 _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set ι := Subring.inclusion h_step_45050 with hι
  have hsub : (aux_decl_438 w).subtype.comp ι = S.subtype := by
    ext x
    rfl
  have hD := (cells.aux_sym_10313.aux_sym_9134 S g C₀ h_step_47506).2.2.2.2.2.1 (aux_decl_438 w) ι
  refine aux_sym_2005 F g A w (aux_decl_438 w) (C₀.map ι) 1 Φ hg (fun a => Iff.rfl) h_step_35414 hD.1 ?_ hΦ ?_
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp ι)
      rw [eq_of_ring_hom_lem_371] at h
      refine h.mp ⟨l, ?_⟩
      exact (aux_lem_13767 w (ι (δ l)) h_step_44001).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [← eq_of_ring_hom_lem_371, hsub, h_step_315, hAC]

end aux_sym_5167.aux_sym_7962.AuxNs1513
