module

public import Proofs.Galois.GaloisNumberFieldMatrix14
public import Proofs.Galois.GaloisNumberFieldNnrealEq4
public import Proofs.Galois.GaloisNumberFieldDistLe18

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_31689 (h : Ext L) {A B : Set h.W.M.F} (hAB : AuxNs2807 h A B) (g : aux_sym_4202 aux_sym_247)
    (J₀ : Finset aux_sym_247) :
    ∃ (k : aux_sym_4202 aux_sym_247) (I J : Finset aux_sym_247), Disjoint J J₀ ∧ Disjoint I J ∧
      (∀ y ∈ A, k • y = g • y ∧ AuxNs6681 I (k • y)) ∧ ∀ z ∈ B, AuxNs6681 J (k • z) := by
  obtain ⟨g₀, I, I', h_step_336, hA, hB⟩ := hAB
  obtain ⟨S, hS⟩ := (g * g₀⁻¹).2
  obtain ⟨e, I'', h_step_53395, he⟩ := finset_exists_lem_3 I' (I ∪ S ∪ J₀)
  have heR := (AuxNs4454.renaming he).1
  simp only [Finset.disjoint_union_right] at h_step_53395
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h_step_53395
  refine ⟨g * g₀⁻¹ * e * g₀, I ∪ S, I'', h4, Finset.disjoint_union_left.2 ⟨h2.symm, h3.symm⟩, ?_, ?_⟩
  · intro y hy
    have hfix : e • g₀ • y = g₀ • y :=
      hA y hy e (I' ∪ I'') heR (Finset.disjoint_union_right.2 ⟨h_step_336, h2.symm⟩)
    have hk : (g * g₀⁻¹ * e * g₀) • y = (g * g₀⁻¹) • g₀ • y := by
      simp only [mul_smul, hfix]
    refine ⟨by rw [hk, mul_smul, inv_smul_smul], ?_⟩
    rw [hk]
    exact ((hA y hy).mono Finset.subset_union_left).renaming (hS.mono Finset.subset_union_right)
  · intro z hz
    have hz' : AuxNs6681 I'' (e • g₀ • z) := by
      have := AuxNs6681.aux_sym_8974 (I := ∅) (by simpa using hB z hz) he (Finset.disjoint_empty_left _)
      simpa using this
    have hk : (g * g₀⁻¹ * e * g₀) • z = e • g₀ • z := by
      have hfix : (g * g₀⁻¹) • e • g₀ • z = e • g₀ • z := hz' (g * g₀⁻¹) S hS h3
      rw [← hfix]
      simp only [mul_smul]
    rw [hk]
    exact hz'

theorem finset_eq_lem_78 {h : AuxStruct6 L} {p : aux_sym_360 L} (s : AuxNs343 h p) (J₀ : Finset aux_sym_247)
    (hs : ∀ z ∈ s.aux_sym_9445, AuxNs6681 J₀ z) {I₀ J : Finset aux_sym_247} (hIJ : Disjoint I₀ J) :
    ∃ σ : aux_sym_4202 aux_sym_247, (h.aux_sym_2198 p).aux_decl_812 σ s.aux_sym_283 = s.aux_sym_283 ∧
      (∀ x : h.W.M.F, AuxNs6681 I₀ x → σ • (auxDef_8594 h.toExt).φ x = (auxDef_8594 h.toExt).φ x) ∧
      ∃ aux_sym_2506 : Finset aux_sym_247, AuxNs3832 aux_sym_2506 ∧ Disjoint aux_sym_2506 J₀ ∧
        ∀ x : h.W.M.F, AuxNs6681 J x → AuxNs6681 aux_sym_2506 (σ • (auxDef_8594 h.toExt).φ x) := by
  exact AuxNs3796.finset_eq_lem_78 s J₀ hs hIJ

theorem aux_lem_29105 (h : Ext L) {z : h.W.M.F} (hz : z.aux_sym_181 = 0) {J : Finset aux_sym_247} (aux_sym_5952 : AuxNs6681 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, auxDef_1821 z' ∧ auxDef_9217 z' ∧ AuxNs6681 J z' ∧ dist z z' ≤ ε := by
  exact GaloisNumberFieldNs102.aux_lem_29105 h hz aux_sym_5952 hε

end aux_sym_10207.AuxNs1824
