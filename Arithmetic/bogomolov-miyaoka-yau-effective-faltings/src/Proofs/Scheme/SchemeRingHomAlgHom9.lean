import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace SchemeRingHomNs3
open CategoryTheory AlgebraicGeometry

def aux_sym_296 (aux_sym_9614 : auxDef_11446) (Φ : AuxStruct314) (P : Φ.AuxStruct203) {K : Type} [Field K]
    (φ : P.A →+* K) :
    Spec (.of K) ⟶ Φ.T :=
  ((aux_sym_9614 Φ.T P.V K).2 P.fld_774 φ).exists.choose

theorem aux_lem_24316 (aux_sym_9614 : auxDef_11446) (Φ : AuxStruct314) (P : Φ.AuxStruct203) {K : Type} [Field K]
    (φ : P.A →+* K) (a : P.A) : schemeDef_249 (aux_sym_296 aux_sym_9614 Φ P φ) (V := P.V) a (φ a) :=
  ((aux_sym_9614 Φ.T P.V K).2 P.fld_774 φ).exists.choose_spec a

theorem aux_injective_lem_153 (aux_sym_9614 : auxDef_11446) (Φ : AuxStruct314) (P : Φ.AuxStruct203) (K : Type) [Field K] :
    Function.Injective (aux_sym_296 aux_sym_9614 Φ P (K := K)) := by
  intro φ ψ h
  have h1 := aux_lem_24316 aux_sym_9614 Φ P φ
  have h2 := aux_lem_24316 aux_sym_9614 Φ P ψ
  rw [h] at h1
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((aux_sym_9614 Φ.T P.V K).1 (aux_sym_296 aux_sym_9614 Φ P ψ)).1 hV
  ext a
  exact (((hχ a).1 _).1 (h1 a)).symm.trans (((hχ a).1 _).1 (h2 a))

theorem aux_mem_lem_107 (aux_sym_9614 : auxDef_11446) (Φ : AuxStruct314) (P : Φ.AuxStruct203) {K : Type} [Field K]
    (φ : P.A →+* K) (g : P.A) (hg : φ g ≠ 0) :
    aux_sym_234 (aux_sym_296 aux_sym_9614 Φ P φ) ∈ Φ.T.basicOpen (U := P.V) g := by
  have h1 := aux_lem_24316 aux_sym_9614 Φ P φ
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((aux_sym_9614 Φ.T P.V K).1 (aux_sym_296 aux_sym_9614 Φ P φ)).1 hV
  rw [← (hχ g).2, ((hχ g).1 _).1 (h1 g)]
  exact hg

end SchemeRingHomNs3

theorem aux_lem_696 : auxDef_1880 := by
  intro G aux_sym_9614 h_step_44322 h_step_36822 Φ P g hMod h_step_50624 K L _ _ _ _ h_step_19766
  have fib : ∀ φ ∈ {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, AuxNs48 t ρ},
      ∃ F : Φ.aux_sym_2892 K, F.t = SchemeRingHomNs3.aux_sym_296 aux_sym_9614 Φ P φ ∧
        Nonempty (F.C.field ≃ₐ[K] L) := by
    rintro φ ⟨hg, ρ, hρ⟩
    obtain ⟨F, hF⟩ := h_step_44322 Φ K _ (h_step_50624 _ (SchemeRingHomNs3.aux_mem_lem_107 aux_sym_9614 Φ P φ g hg))
    refine ⟨F, hF, h_step_36822 Φ K F P L φ ρ ?_ hρ h_step_19766⟩
    intro a
    rw [hF]
    exact SchemeRingHomNs3.aux_lem_24316 aux_sym_9614 Φ P φ a
  rcases Set.eq_empty_or_nonempty
      {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, AuxNs48 t ρ} with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨F₀, -, ⟨e₀⟩⟩ := fib φ₀ h₀
  refine (Set.Finite.preimage (SchemeRingHomNs3.aux_injective_lem_153 aux_sym_9614 Φ P K).injOn
    (hMod K F₀.C)).subset ?_
  intro φ hφ
  obtain ⟨F, hF, ⟨e⟩⟩ := fib φ hφ
  obtain ⟨i, hi⟩ := (G.aux_sym_3188 K F.C F₀.C).2 ⟨e.trans e₀.symm⟩
  refine ⟨CategoryTheory.CategoryStruct.comp i.inv F.i, ?_⟩
  show CategoryTheory.IsPullback _ _ _ (SchemeRingHomNs3.aux_sym_296 aux_sym_9614 Φ P φ)
  rw [← hF]
  exact F.isPullback.of_iso i (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
    (CategoryTheory.Iso.refl _) (by simp) (by simp [hi]) (by simp) (by simp)

end aux_sym_5167.AuxNs2369.AuxNs409
