module
public import Proofs.PolynomialRings.LogCotangentSumEq1816
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyIdeal

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TrivSqZeroExt PolynomialRingsNs1744 PolynomialRingsNs738

namespace PolynomialRingsNs1094
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}


theorem sum_eq_lem_904 (hρ : Homogeneous2 ρ) (h_exists_hyp_124 : T.IsMvpolyPolyPropPred142 o e c)
    {x y : Fin (r + 1) → L} (hxy : Arithmetic2.AmpleCotangent.Tangent2 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (hc : T.IsChart b) (hc' : T.IsChart b') (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, h_step_hyp_30016⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have IsConvexMeasureExistsPred82 : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_74, (h_step_hyp_30016 i).1, (h_step_hyp_30016 i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have h_ne_zero_hyp_1822 : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have h_le_hyp_10892 : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hd, IsConvexMeasureExistsPred82, mul_zero]
  obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 (x := s b • Z) (hc) (by simpa using hs b hb) (h_le_hyp_10892 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.ArtinGaloisNs1958 P b' (s b' • Z) := by
    have h := T.smul (hc') hP hw
    have h_step_hyp_55148 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [h_step_hyp_55148] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hd, (h_step_hyp_30016 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.schemes_curves_exists_lem_120 (x := (x b)⁻¹ • x) (hc) (by simp [hb]) hu
  have hQx : T.ConvexMeasureNs74 Q x := by simpa [smul_smul, hb] using convex_measure_eq_lem_6258 T (polynomial_rings_exists_lem_134 T hQ) hb
  have hQ' := PolynomialRingsNs1918.polynomial_rings_prop_lem_590 T hQx (hc') hb'
  have e1 := h_exists_hyp_124 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_hyp_1822 b hb]; exact hP) (T.abelian_heights_iff_lem_144 _ hQ)
  have e2 := h_exists_hyp_124 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_hyp_1822 b' hb']; exact hP') (T.abelian_heights_iff_lem_144 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (matrix_linear_eq_lem_7070 T e1 e2) a)


end PolynomialRingsNs1094
end Corollaries.LogCotangent
