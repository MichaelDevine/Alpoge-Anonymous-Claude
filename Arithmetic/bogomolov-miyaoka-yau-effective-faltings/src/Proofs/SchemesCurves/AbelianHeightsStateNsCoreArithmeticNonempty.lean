import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs698
open CategoryTheory AlgebraicGeometry

def core_arithmetic_nonempty_lem (val_fld_5846 : IsSchemeIffPred4) (Φ : SchemesCurvesNs914) (P : Φ.ArtinGaloisNs1844) {K : Type} [Field K]
    (φ : P.A →+* K) :
    Spec (.of K) ⟶ Φ.T :=
  ((val_fld_5846 Φ.T P.V K).2 P.val_fld_1762 φ).exists.choose

theorem schemes_curves_eq_lem_2976 (val_fld_5846 : IsSchemeIffPred4) (Φ : SchemesCurvesNs914) (P : Φ.ArtinGaloisNs1844) {K : Type} [Field K]
    (φ : P.A →+* K) (a : P.A) : IsSchemeExistsPred16 (core_arithmetic_nonempty_lem val_fld_5846 Φ P φ) (V := P.V) a (φ a) :=
  ((val_fld_5846 Φ.T P.V K).2 P.val_fld_1762 φ).exists.choose_spec a

theorem inj_prop_lem_96 (val_fld_5846 : IsSchemeIffPred4) (Φ : SchemesCurvesNs914) (P : Φ.ArtinGaloisNs1844) (K : Type) [Field K] :
    Function.Injective (core_arithmetic_nonempty_lem val_fld_5846 Φ P (K := K)) := by
  intro φ ψ h
  have h1 := schemes_curves_eq_lem_2976 val_fld_5846 Φ P φ
  have h2 := schemes_curves_eq_lem_2976 val_fld_5846 Φ P ψ
  rw [h] at h1
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((val_fld_5846 Φ.T P.V K).1 (core_arithmetic_nonempty_lem val_fld_5846 Φ P ψ)).1 hV
  ext a
  exact (((hχ a).1 _).1 (h1 a)).symm.trans (((hχ a).1 _).1 (h2 a))

theorem matrix_linear_mem_lem_104 (val_fld_5846 : IsSchemeIffPred4) (Φ : SchemesCurvesNs914) (P : Φ.ArtinGaloisNs1844) {K : Type} [Field K]
    (φ : P.A →+* K) (g : P.A) (hg : φ g ≠ 0) :
    sum_eq_lem_44 (core_arithmetic_nonempty_lem val_fld_5846 Φ P φ) ∈ Φ.T.basicOpen (U := P.V) g := by
  have h1 := schemes_curves_eq_lem_2976 val_fld_5846 Φ P φ
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((val_fld_5846 Φ.T P.V K).1 (core_arithmetic_nonempty_lem val_fld_5846 Φ P φ)).1 hV
  rw [← (hχ g).2, ((hχ g).1 _).1 (h1 g)]
  exact hg

end SchemesCurvesNs698

theorem abs_exists_lem_2 : IsCoreArithmeticEqPred386 := by
  intro G val_fld_5846 h_mem_hyp_3406 h_mem_hyp_2840 Φ P g hMod h_step_hyp_57186 K L _ _ _ _ h_le_hyp_5486
  have fib : ∀ φ ∈ {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, CoreArithmeticNs18 t ρ},
      ∃ F : Φ.CoreArithmeticNs1128 K, F.t = SchemesCurvesNs698.core_arithmetic_nonempty_lem val_fld_5846 Φ P φ ∧
        Nonempty (F.C.field ≃ₐ[K] L) := by
    rintro φ ⟨hg, ρ, hρ⟩
    obtain ⟨F, hF⟩ := h_mem_hyp_3406 Φ K _ (h_step_hyp_57186 _ (SchemesCurvesNs698.matrix_linear_mem_lem_104 val_fld_5846 Φ P φ g hg))
    refine ⟨F, hF, h_mem_hyp_2840 Φ K F P L φ ρ ?_ hρ h_le_hyp_5486⟩
    intro a
    rw [hF]
    exact SchemesCurvesNs698.schemes_curves_eq_lem_2976 val_fld_5846 Φ P φ a
  rcases Set.eq_empty_or_nonempty
      {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, CoreArithmeticNs18 t ρ} with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨F₀, -, ⟨e₀⟩⟩ := fib φ₀ h₀
  refine (Set.Finite.preimage (SchemesCurvesNs698.inj_prop_lem_96 val_fld_5846 Φ P K).injOn
    (hMod K F₀.C)).subset ?_
  intro φ hφ
  obtain ⟨F, hF, ⟨e⟩⟩ := fib φ hφ
  obtain ⟨i, hi⟩ := (G.val_fld_1814 K F.C F₀.C).2 ⟨e.trans e₀.symm⟩
  refine ⟨CategoryTheory.CategoryStruct.comp i.inv F.i, ?_⟩
  show CategoryTheory.IsPullback _ _ _ (SchemesCurvesNs698.core_arithmetic_nonempty_lem val_fld_5846 Φ P φ)
  rw [← hF]
  exact F.isPullback.of_iso i (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
    (CategoryTheory.Iso.refl _) (by simp) (by simp [hi]) (by simp) (by simp)

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
