import Proofs.ArtinGalois.InterCoreArithmeticNs150
import Proofs.ArtinGalois.ParshinArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ] {t : Ω}

omit [Fintype ι] in
theorem CoreArithmeticNs150.mono {Φ Φ' : Finset F} {s : ι → F} (h : CoreArithmeticNs150 Φ s) (hΦ : Φ ⊆ Φ') : CoreArithmeticNs150 Φ' s :=
  ⟨h.1, fun i j => hΦ (h.2 i j)⟩

theorem artin_galois_exists_lem_578 {s : ι → F} (hs : s ≠ 0) : ∃ Φ, CoreArithmeticNs150 Φ s :=
  ⟨Finset.univ.image fun p : ι × ι => s p.1 / s p.2, hs,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

theorem artin_galois_exists_lem_32 {s : ι → F} {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) : ∃ Φ, CoreArithmeticNs150 Φ s ∧ CoreArithmeticNs150 Φ s' := by
  obtain ⟨Φ, h⟩ := artin_galois_exists_lem_578 hs
  obtain ⟨Φ', h'⟩ := artin_galois_exists_lem_578 hs'
  exact ⟨Φ ∪ Φ', h.mono Finset.subset_union_left, h'.mono Finset.subset_union_right⟩

theorem CoreArithmeticNs3170.mono {Φ Φ' : Finset F} {s : ι → F} {σ : F} (h : CoreArithmeticNs3170 L t Φ' s σ) (hΦ : Φ ⊆ Φ') : CoreArithmeticNs3170 L t Φ s σ :=
  ⟨h.1, h.2.1, fun b => let ⟨S, M, r, h₁, h₂, h₃⟩ := h.2.2 b; ⟨S, M, r, h₁, h₂.mono hΦ, h₃⟩⟩

variable {K : Type} [Field K] [Algebra Ω K] {x : K} {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ}

theorem tensor_liouville_eq_lem_860 {s : ι → K} (hs : s ≠ 0) : ∃ T : WittSubspaceNs1120 K, T.1 = Finset.univ.image s ∧ IsSubmoduleIffPred s = Finsupp.single T 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact ⟨⟨_, h⟩, rfl, dif_pos h⟩

omit [Fintype ι] in
theorem artin_galois_ne_zero_lem_140 {F' : Type} [Field F'] (j : F →+* F') {s : ι → F} (hs : s ≠ 0) : j ∘ s ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  exact Function.ne_iff.2 ⟨i, (map_ne_zero j).2 hi⟩

theorem IsForm.abelian_heights_le_lem_14 (h : IsForm L t x B) (C : Sub Ω x) {s : ι → C.F} {s' : κ → C.F} {Φ : Finset C.F} {σ : C.F}
    (hs : CoreArithmeticNs150 Φ s) (hs' : CoreArithmeticNs150 Φ s') (hσ : CoreArithmeticNs3170 L t Φ s σ) : finrank Ω⟮C.y⟯ C.F *
      B (IsSubmoduleIffPred (algebraMap C.F K ∘ s')) (IsSubmoduleIffPred (algebraMap C.F K ∘ s)) = Inter.abelian_heights_le_lem_14 L t s' s σ := by
  obtain ⟨T, hT, e⟩ := tensor_liouville_eq_lem_860 (artin_galois_ne_zero_lem_140 (algebraMap C.F K) hs.1)
  obtain ⟨T', hT', e'⟩ := tensor_liouville_eq_lem_860 (artin_galois_ne_zero_lem_140 (algebraMap C.F K) hs'.1)
  rw [e, e']
  exact h T' T C ι κ s s' Φ σ hT.symm hT'.symm hs hs' hσ

end Arithmetic2.Parshin.Inter
