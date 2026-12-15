import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

open MvPolynomial

namespace Arithmetic2.MilnorWood.Cone

variable {L M : Type} [Field L] [Field M]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ : Type} (ρ : L →+* M) (x : σ → L) (P : MvPolynomial σ ℤ) :
    ρ (aeval x P) = aeval (ρ ∘ x) P := by
  exact comp_aeval_apply x ρ.toIntAlgHom P

private lemma val_norm_iff_lem (O : ValuationSubring M) (a b : M) :
    O.valuation a ≤ O.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a / b ∈ O) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hvb : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb]
    simp [hb]

private lemma val_iff_lem_186 (ρ : L →+* M) (O : ValuationSubring M) (a b : L) :
    (O.comap ρ).valuation a ≤ (O.comap ρ).valuation b ↔ O.valuation (ρ a) ≤ O.valuation (ρ b) := by
  rw [val_norm_iff_lem, val_norm_iff_lem, ValuationSubring.mem_comap, map_div₀]
  simp only [map_eq_zero, ne_eq]

private lemma val_iff_lem_446 (ρ : L →+* M) (O : ValuationSubring M) (a : L) :
    (O.comap ρ).valuation a = 1 ↔ O.valuation (ρ a) = 1 := by
  rw [← map_one (O.comap ρ).valuation, ← map_one O.valuation, ← map_one ρ, le_antisymm_iff, le_antisymm_iff,
    val_iff_lem_186, val_iff_lem_186]

namespace System

variable (Q : System)

private lemma polynomial_rings_iff_lem_168 (ρ : L →+* M) (x : Fin Q.N → L) : Q.IsWittSubspacePropPred52 (ρ ∘ x) ↔ Q.IsWittSubspacePropPred52 x := by
  simp only [IsWittSubspacePropPred52, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, map_eq_zero_iff ρ ρ.injective, ne_eq]

private lemma polynomial_rings_mem_lem_420 (ρ : L →+* M) (x : Fin Q.N → L) {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.forms x) :
    (z.1, ρ ∘ z.2) ∈ Q.forms (ρ ∘ x) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have h : Sum.elim (ρ ∘ x) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) = ρ ∘ Sum.elim x (Sum.elim z.2 b) := by
    funext j
    rcases j with j | j | j <;> rfl
  rw [h, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, hb i, map_zero]

private lemma polynomial_rings_eq_lem_1554 (ρ : L →+* M) (x : Fin Q.N → L) (hx : Q.CombinatoricsGraphNs2 x) :
    Q.forms (ρ ∘ x) = (fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2)) '' Q.forms x := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := hx M ρ z hz
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact Q.polynomial_rings_mem_lem_420 ρ x hz'

end System

theorem polynomial_rings_eq_lem_106 : IsNcardIffPred := by
  intro Q L M _ _ ρ x
  refine ⟨Q.polynomial_rings_iff_lem_168 ρ x, fun z hz => Q.polynomial_rings_mem_lem_420 ρ x hz, fun hx => ?_⟩
  have himage := Q.polynomial_rings_eq_lem_1554 ρ x hx
  have hinj : Function.Injective fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2) := by
    rintro ⟨S, z⟩ ⟨S', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (funext fun p => ρ.injective (congrFun h p))
  refine ⟨?_, ?_, fun O => ⟨fun a => ?_, ?_⟩⟩
  · intro L' _ ρ' z hz
    obtain ⟨z', hz', rfl⟩ := hx L' (ρ'.comp ρ) z hz
    exact ⟨(z'.1, ρ ∘ z'.2), Q.polynomial_rings_mem_lem_420 ρ x hz', rfl⟩
  · rw [himage, hinj.injOn.encard_image]
  · simp only [System.Below, himage, Set.forall_mem_image, Function.comp_apply, ← map_zpow₀,
      val_iff_lem_186]
  · simp only [System.CoreArithmeticNs3170, himage, Set.exists_mem_image, Function.comp_apply, ← polynomial_rings_eq_of_mvpoly_poly_lem_142,
      val_iff_lem_446, ValuationSubring.mem_comap]

end Arithmetic2.MilnorWood.Cone
