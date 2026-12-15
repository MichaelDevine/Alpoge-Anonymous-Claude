module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.MatrixLinear.DualMatrixLinearSurj

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal

private def abelianHeightsDef_98 : PointBounds ArtinGaloisStruct462 where
  P _ _ _ := .of PUnit
  map _ := 0
  pt _ := 0
  injective a b _ := AlgHom.ext fun c => (a.commutes c).trans (b.commutes c).symm
  map_pt _ _ := rfl
  add a _ h := ⟨a, rfl, h⟩
  neg := ⟨AlgHom.id _ _, rfl⟩

public theorem abs_eq_lem_936 : IsCoreArithmeticEqPred604 := by
  intro K₀ hB hS hP hI ⟨R, C, IsConvexMeasureExistsPred82⟩ K _ A m hm
  obtain h₀ | hg := Nat.eq_zero_or_pos A.dim
  · obtain ⟨ψ, hψ, polynomial_rings_iff_lem_290⟩ := MatrixLinearNs2650.matrix_linear_prop_of_surj_lem_2 (algebraMap K ArtinGaloisStruct462) ((K₀.small K A).1 h₀).2 h₀
      (m.coeff : A.SchemesCurvesStruct8) (fun j => m.coord j) (by simpa using m.coeff_ne_zero)
    have r := MatrixLinearNs2650.coeff_eq_lem_936 K₀.core_arithmetic_eq_lem_14966 K₀.core_arithmetic_eq_lem_548 hψ m hm
    exact ⟨ArtinGaloisStruct462, _, _, ψ, abelianHeightsDef_98, hψ, polynomial_rings_iff_lem_290, ⟨r.1, r.2.1, fun _ _ _ a b c _ _ =>
      .inl (by rw [abelianHeightsDef_98.injective c a rfl])⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨_, τ, k, u, W, T, k₀, hτ, -, hu, -⟩ := IsConvexMeasureExistsPred82 0 K A
  obtain ⟨M₀, h_step_hyp_26270, hω⟩ := K₀.contDef_28
  have hM : 0 < 2 * k * M₀ A.dim := by have := h_step_hyp_26270 A.dim; positivity
  have core_arithmetic_le_lem_5014 : Even (2 * k * M₀ A.dim) := (even_two.mul_right k).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.core_arithmetic_eq_lem_17148 _ _ hM τ core_arithmetic_le_lem_5014 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ core_arithmetic_le_lem_5014 hτ E x hx hg (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := hB _ _ hM τ core_arithmetic_le_lem_5014 hτ E x hx K A _ k u hu ((dvd_mul_left k 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.core_arithmetic_eq_lem_7468 E F a j _ φ₀ x₀ sp
  have r := MatrixLinearNs2650.coeff_eq_lem_936 K₀.core_arithmetic_eq_lem_14966 K₀.core_arithmetic_eq_lem_548 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  have sum := hS _ _ hM τ core_arithmetic_le_lem_5014 hτ E x hx K F A _ u ψ j hg b
  obtain ⟨G, hG⟩ := hP K F A _ ψ _ b.closure sum
  obtain ⟨⟨Φ, _, _, i₁, i₂, -, -, -, φ', x', p, -, -, -, -, h_exists_hyp_290⟩, -⟩ := sum
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨t, -⟩ := (K₀.core_arithmetic_eq_lem_21558 K (algebraMap K ArtinGaloisStruct462)).1 w
  exact ⟨F, _, _, ψ, G, b.closure, K₀.core_arithmetic_eq_lem_7342.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, hI F G t _ _ _ Φ i₁ i₂ φ' x' r p h_exists_hyp_290, hG⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
