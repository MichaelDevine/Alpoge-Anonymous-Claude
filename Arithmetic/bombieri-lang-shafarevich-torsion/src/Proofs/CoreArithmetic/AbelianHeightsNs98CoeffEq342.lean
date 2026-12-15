module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.AbelianHeightsNs98
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408

theorem coeff_eq_lem_342 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F]
    {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} {g : ℕ} (hL : ArtinGaloisNs1014) (hB : PolynomialRingsModelNs) (hψ : SchemesCurvesNs520 a ψ)
    (m : AbelianHeightsNs168 L K g) (σ : ArtinGaloisStruct462 →+* ℂ) :
    m.IsCoeffNormSumEqPred (σ.comp a) = IsCoeffEqPred6 σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis coeff_ne_zero_of_val_lem σ).symm

theorem coeff_eq_lem_936 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F]
    {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} {g : ℕ} (hL : ArtinGaloisNs1014) (hB : PolynomialRingsModelNs) (hψ : SchemesCurvesNs520 a ψ)
    (m : AbelianHeightsNs168 L K g) (hm : m.Regular2) : LinearRecurrenceNs (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr coeff_ne_zero_of_val_lem, fun σ => ?_⟩
  rw [← coeff_eq_lem_342 hL hB hψ m σ]
  exact hm _

theorem prime_val_lt_lem_2 (k : CoreArithmeticStruct526) (K : Ground) [NumberField K] (A : AbelianVariety K)
    (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim) (hm : m.Regular2) (hg : A.dim ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F) (ψ : A.SchemesCurvesStruct8 →+* F),
      SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ ∧ CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
      LinearRecurrenceNs (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ IsArtinGaloisPropPred2 A (algebraMap K ArtinGaloisStruct462) ψ A.dim := by
  have K₀ := k.toConvexMeasureNs1966
  obtain ⟨R, C, IsConvexMeasureExistsPred82⟩ := k.core_arithmetic_eq_lem_25788
  have hg' : 0 < A.dim := Nat.pos_of_ne_zero hg
  obtain ⟨_, τ, n, u, W, T, hn, hτ, -, hu, -⟩ := IsConvexMeasureExistsPred82 0 K A
  obtain ⟨M₀, h_step_hyp_26270, hω⟩ := K₀.contDef_28
  have hM : 0 < 2 * n * M₀ A.dim := by have := h_step_hyp_26270 A.dim; positivity
  have core_arithmetic_le_lem_5014 : Even (2 * n * M₀ A.dim) := (even_two.mul_right n).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.core_arithmetic_eq_lem_17148 _ _ hM τ core_arithmetic_le_lem_5014 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ core_arithmetic_le_lem_5014 hτ E x hx hg' (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := k.between _ _ hM τ core_arithmetic_le_lem_5014 hτ E x hx K A _ n u hu ((dvd_mul_left n 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.core_arithmetic_eq_lem_7468 E F a j _ φ₀ x₀ sp
  have r := coeff_eq_lem_936 K₀.core_arithmetic_eq_lem_14966 K₀.core_arithmetic_eq_lem_548 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  exact ⟨F, _, _, ψ, b.closure, K₀.core_arithmetic_eq_lem_7342.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, r,
    k.core_arithmetic_eq_lem_14186 _ _ hM τ core_arithmetic_le_lem_5014 hτ E x hx K F A _ u ψ j hg' b⟩

end Arithmetic2.AbelianHeights.RelativeForm.AbelianHeightsNs98
