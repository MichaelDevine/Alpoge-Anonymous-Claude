import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs398

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace SchemesCurvesNs818

variable {K : Ground} {A : AbelianVariety K}

theorem matrix_linear_ne_zero_lem_18 {m : ℕ} (c : A.WittSubspaceNs1084 m) : m ≠ 0 := by
  rintro rfl
  let x : Spec (.of Algebraic2) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (1 : A.CoreArithmeticNs62 (algebraMap K Algebraic2)).left.base x ∈ (⊤ : A.X.left.Opens) := trivial
  rw [← c.cover] at h
  obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact j.elim0

theorem polynomial_rings_prop_of_mvpoly_poly_lem_454 (val_fld_2044 : SchemesCurvesNs398) (presentation : WittSubspaceNs72) {r : ℕ} (c : A.WittSubspaceNs1084 (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508)
      (f : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ G.CoreArithmeticNs62 Algebraic2), Homogeneous2 ρ ∧ ω.IsMvpolyPolySumExistsPred ∧
      ω.Closed2 ∧ (∀ b, ω.Λ b = ∅) ∧ ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x := by
  obtain ⟨n, ρ, T, e, hρ, artin_galois_eq_lem_7100, he⟩ := val_fld_2044 K A r c
  obtain ⟨ω, G, span, closed, hΛ, hG⟩ := presentation K r (Fin n) ρ hρ T artin_galois_eq_lem_7100
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hG Algebraic2
  exact ⟨n, ρ, ω, G, e.trans e', hρ, span, closed, hΛ, fun P x => (matrix_linear_eq_zero_lem_1192 _ x).trans (he P x)⟩

variable {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : PolynomialRingsNs1216 ρ} {G : ω.PolynomialRingsNs1508}

theorem ideal_iff_lem_104 {c : A.WittSubspaceNs1084 (r + 1)} {f : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ G.CoreArithmeticNs62 Algebraic2}
    (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x) {X : Set A.X.left} {n' : ℕ}
    {σ : Fin n' → MvPolynomial (Fin (r + 1)) K}
    (hσ : ∀ P y, c.SchemesCurvesNs798 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0))
    (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) : (f (.ofMul P)).ArtinGaloisNs2186 σ ↔ Set.range P.left ⊆ X :=
  (hσ P _ ((hf P _).1 ⟨(f (.ofMul P)).1.rep_nonzero, (f (.ofMul P)).1.mk_rep⟩)).symm

theorem schemes_curves_eq_zero_lem_146 (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro h
  obtain ⟨o, ho⟩ := Finite.exists_max fun j => v.valuation F (z j)
  obtain ⟨j, hj⟩ := h o (hΛ o)
  exact absurd (ho j) (not_le.2 hj)

def matrixLinearDef_40 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N) : Subgroup M :=
  Subgroup.toAddSubgroup.symm (H.comap f.toAddMonoidHom)

theorem schemes_curves_iff_of_ideal_scheme_lem_32 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N)
    (b : M) : b ∈ matrixLinearDef_40 f H ↔ f (.ofMul b) ∈ H :=
  Iff.rfl

end SchemesCurvesNs818

open SchemesCurvesNs818 in
theorem schemes_curves_eq_lem_1616 : SchemesCurvesNs818 := by
  intro val_fld_2044 cut presentation artin_galois_prop_lem_1718 K _ A m c X hX
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (matrix_linear_ne_zero_lem_18 c)
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  obtain ⟨A₀, B₀, h⟩ := artin_galois_prop_lem_1718 K r (Fin n) (Fin n') ρ hρ ω G span closed σ h_le_hyp_13238
  refine ⟨B₀, fun F _ h_le_hyp_5402 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) ((ideal_iff_lem_104 hf hσ P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨matrixLinearDef_40 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [schemes_curves_iff_of_ideal_scheme_lem_32, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← ideal_iff_lem_104 hf hσ, ofMul_mul, map_add]
      exact hb _ ((schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb')
  · exact .inr (by simpa [schemes_curves_eq_zero_lem_146 hΛ] using hz')

end AbelianSetting
