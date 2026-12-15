import Proofs.ArtinGalois.ArtinGaloisNs1930ArtinGaloisEq

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem artin_galois_eq_lem_7198 (M : ArtinGaloisNs80 K δ Λ) (ι : K →+* AlgebraicNumbers) (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω) (y : Ω)
    (hM : M.ArtinGaloisNs1996 ι ConvexMeasureNs1758 y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y
        (.C M.R) * ConvexMeasureNs1758.d u +
        (p.2 : Ω) * ConvexMeasureNs1758.d (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.R)) * u)
        (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y A / value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y
            (.C M.Δ) ^ (k + 1)) =
      value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (artinGaloisDef_312 M l A k) /
        value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [artinGaloisDef_312]
  | cons p l ih =>
    rw [List.foldl_cons, artin_galois_prop_lem_2932 M ι ConvexMeasureNs1758 y hM, ih]
    simp only [artinGaloisDef_312, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem artin_galois_eq_lem_3612 (M : ArtinGaloisNs80 K δ Λ) (ι : K →+* AlgebraicNumbers) (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω) (y : Ω)
    (hM : M.ArtinGaloisNs1996 ι ConvexMeasureNs1758 y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    ConvexMeasureNs1758.matrix_linear_eq_zero_of_det_lem (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.R)) N m
        (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y A / value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y
            (.C M.Δ)) =
      value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (artinGaloisDef_1128 M N m A) /
        value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := artin_galois_eq_lem_7198 M ι ConvexMeasureNs1758 y hM ((List.range N).flatMap fun e => (List.range m).map fun i =>
      (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end ExplicitBounds.ArtinGaloisNs1930
