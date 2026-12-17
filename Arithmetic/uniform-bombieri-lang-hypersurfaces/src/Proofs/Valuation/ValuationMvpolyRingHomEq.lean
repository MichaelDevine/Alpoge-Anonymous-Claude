import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.Cone

variable {L M : Type} [Field L] [Field M]

private lemma aeval_of_mvpoly_lem_11 {σ : Type} (ρ : L →+* M) (x : σ → L) (P : MvPolynomial σ ℤ) :
    ρ (aeval x P) = aeval (ρ ∘ x) P := by
  exact comp_aeval_apply x ρ.toIntAlgHom P

private lemma aux_iff_lem_45 (O : ValuationSubring M) (a b : M) :
    O.valuation a ≤ O.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a / b ∈ O) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hvb : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb]
    simp [hb]

private lemma comap_iff_of_ring_hom_lem_11 (ρ : L →+* M) (O : ValuationSubring M) (a b : L) :
    (O.comap ρ).valuation a ≤ (O.comap ρ).valuation b ↔ O.valuation (ρ a) ≤ O.valuation (ρ b) := by
  rw [aux_iff_lem_45, aux_iff_lem_45, ValuationSubring.mem_comap, map_div₀]
  simp only [map_eq_zero, ne_eq]

private lemma comap_iff_of_ring_hom_lem_29 (ρ : L →+* M) (O : ValuationSubring M) (a : L) :
    (O.comap ρ).valuation a = 1 ↔ O.valuation (ρ a) = 1 := by
  rw [← map_one (O.comap ρ).valuation, ← map_one O.valuation, ← map_one ρ, le_antisymm_iff, le_antisymm_iff,
    comap_iff_of_ring_hom_lem_11, comap_iff_of_ring_hom_lem_11]

namespace System

variable (Q : System)

private lemma iff_of_ring_hom_lem_13 (ρ : L →+* M) (x : Fin Q.N → L) : Q.aux_decl_954 (ρ ∘ x) ↔ Q.aux_decl_954 x := by
  simp only [aux_decl_954, ← aeval_of_mvpoly_lem_11, map_eq_zero_iff ρ ρ.injective, ne_eq]

private lemma mem_of_ring_hom_lem_27 (ρ : L →+* M) (x : Fin Q.N → L) {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.aux_sym_4531 x) :
    (z.1, ρ ∘ z.2) ∈ Q.aux_sym_4531 (ρ ∘ x) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have h : Sum.elim (ρ ∘ x) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) = ρ ∘ Sum.elim x (Sum.elim z.2 b) := by
    funext j
    rcases j with j | j | j <;> rfl
  rw [h, ← aeval_of_mvpoly_lem_11, hb i, map_zero]

private lemma eq_of_ring_hom_lem_113 (ρ : L →+* M) (x : Fin Q.N → L) (hx : Q.AuxNs55 x) :
    Q.aux_sym_4531 (ρ ∘ x) = (fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2)) '' Q.aux_sym_4531 x := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := hx M ρ z hz
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact Q.mem_of_ring_hom_lem_27 ρ x hz'

end System

theorem aux_lem_627 : ringHomComapDef_2 := by
  intro Q L M _ _ ρ x
  refine ⟨Q.iff_of_ring_hom_lem_13 ρ x, fun z hz => Q.mem_of_ring_hom_lem_27 ρ x hz, fun hx => ?_⟩
  have himage := Q.eq_of_ring_hom_lem_113 ρ x hx
  have hinj : Function.Injective fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2) := by
    rintro ⟨S, z⟩ ⟨S', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (funext fun p => ρ.injective (congrFun h p))
  refine ⟨?_, ?_, fun O => ⟨fun a => ?_, ?_⟩⟩
  · intro L' _ ρ' z hz
    obtain ⟨z', hz', rfl⟩ := hx L' (ρ'.comp ρ) z hz
    exact ⟨(z'.1, ρ ∘ z'.2), Q.mem_of_ring_hom_lem_27 ρ x hz', rfl⟩
  · rw [himage, hinj.injOn.encard_image]
  · simp only [System.AuxNs1162, himage, Set.forall_mem_image, Function.comp_apply, ← map_zpow₀,
      comap_iff_of_ring_hom_lem_11]
  · simp only [System.aux_sym_8606, himage, Set.exists_mem_image, Function.comp_apply, ← aeval_of_mvpoly_lem_11,
      comap_iff_of_ring_hom_lem_29, ValuationSubring.mem_comap]

end aux_sym_5167.aux_sym_7962.Cone
