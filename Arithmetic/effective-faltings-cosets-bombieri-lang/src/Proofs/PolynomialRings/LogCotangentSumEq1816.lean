module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart5
public import Proofs.MatrixLinear.PolynomialRingsNs1744MatrixLinear838

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TrivSqZeroExt PolynomialRingsNs1744

namespace PolynomialRingsNs738
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}

theorem sum_eq_lem_1816 (h_exists_hyp_124 : T.IsMvpolyPolyPropPred142 o e c) {P : T.ArtinGaloisNs1088 L} {b : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hP : T.ArtinGaloisNs1958 P b x) (D : Derivation k L L) :
    T.ArtinGaloisNs1958 (T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) :=
  h_exists_hyp_124 L b x (fun l => D (x l)) _ _ (T.abelian_heights_iff_lem_144 _ hP) (T.abelian_heights_iff_lem_144 _ hP)

theorem combinatorics_graph_eq_lem_2070 (h0 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e) (ht : T.PolynomialRingsStruct366 o e) (h_exists_hyp_124 : T.IsMvpolyPolyPropPred142 o e c)
    {P Q : T.ArtinGaloisNs1088 L} {b₁ b₂ b₃ : Fin (r + 1)} {x y z : Fin (r + 1) → L} (hx : T.ArtinGaloisNs1958 P b₁ x) (hy : T.ArtinGaloisNs1958 Q b₂ y)
    (hz : T.ArtinGaloisNs1958 (P - Q) b₃ z) (a : Fin (r + 1)) (D : Derivation k L L) :
    ∑ l, aeval z (c a b₃ l) * D (z l) =
      ∑ l, aeval x (c a b₁ l) * D (x l) - ∑ l, aeval y (c a b₂ l) * D (y l) := by
  have h1 := matrix_linear_eq_lem_14024 T h0 ht (sum_eq_lem_1816 T h_exists_hyp_124 hx D) (sum_eq_lem_1816 T h_exists_hyp_124 hy D)
  have h2 := sum_eq_lem_1816 T h_exists_hyp_124 hz D
  have h3 : T.map (matrixLinearDef_1566 D) (P - Q) - T.map (inlAlgHom k L L) (P - Q) =
      T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P - (T.map (matrixLinearDef_1566 D) Q - T.map (inlAlgHom k L L) Q) := by
    rw [map_sub, map_sub]
    abel
  rw [h3] at h2
  simpa using congrArg TrivSqZeroExt.snd (congrFun (matrix_linear_eq_lem_7070 T h2 h1) a)

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (h0 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e) (h_exists_hyp_124 : T.IsMvpolyPolyPropPred142 o e c) {P : T.ArtinGaloisNs1088 L}
    {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hP : T.ArtinGaloisNs1958 P b x) (D : Derivation k L L)
    (hD : ∀ a, ∑ l, aeval x (c a b l) * D (x l) = 0) (l : Fin (r + 1)) : D (x l) = 0 := by
  have h1 := sum_eq_lem_1816 T h_exists_hyp_124 hP D
  have h2 : T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P = 0 :=
    polynomial_rings_eq_lem_5064 T h1 (matrix_linear_eq_lem_2198 T h0 (DualNumber L)) (by funext a; simp [hD, algebraMap_eq_inl'])
  rw [sub_eq_zero] at h2
  have h4 := T.abelian_heights_iff_lem_144 (inlAlgHom k L L) hP
  rw [← h2] at h4
  have h3 := matrix_linear_eq_lem_7070 T (T.abelian_heights_iff_lem_144 (matrixLinearDef_1566 D) hP) h4
  simpa [matrix_linear_eq_lem_2950] using congrArg TrivSqZeroExt.snd (congrFun h3 l)

theorem core_arithmetic_exists_of_log_surj_lem (hρ : Homogeneous2 ρ) (hT : ∀ j, T.IsChart j) (h_exists_hyp_124 : T.IsMvpolyPolyPropPred142 o e c)
    {x y : Fin (r + 1) → L} (hxy : Arithmetic2.AmpleCotangent.Tangent2 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (a : Fin (r + 1)) :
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
  obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 (x := s b • Z) (hT b) (by simpa using hs b hb) (h_le_hyp_10892 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.ArtinGaloisNs1958 P b' (s b' • Z) := by
    have h := T.smul (hT b') hP hw
    have h_step_hyp_55148 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [h_step_hyp_55148] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hd, (h_step_hyp_30016 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.schemes_curves_exists_lem_120 (x := (x b)⁻¹ • x) (hT b) (by simp [hb]) hu
  have hQx : T.ConvexMeasureNs74 Q x := by simpa [smul_smul, hb] using convex_measure_eq_lem_6258 T (polynomial_rings_exists_lem_134 T hQ) hb
  have hQ' := PolynomialRingsNs1918.polynomial_rings_prop_lem_590 T hQx (hT b') hb'
  have e1 := h_exists_hyp_124 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_hyp_1822 b hb]; exact hP) (T.abelian_heights_iff_lem_144 _ hQ)
  have e2 := h_exists_hyp_124 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_hyp_1822 b' hb']; exact hP') (T.abelian_heights_iff_lem_144 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (matrix_linear_eq_lem_7070 T e1 e2) a)

theorem sum_eq_of_mvpoly_poly_lem_22 {M : ℕ} {IsCoreArithmeticLtPred24 : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (IsCoreArithmeticLtPred24 l).IsHomogeneous M) (h_integral_hyp_2 : ∑ l, IsCoreArithmeticLtPred24 l * X l = 0) {x y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hb : x b ≠ 0) :
    ∑ l, aeval ((x b)⁻¹ • x) (IsCoreArithmeticLtPred24 l) * ((y l * x b - x l * y b) / x b ^ 2) = logValue M IsCoreArithmeticLtPred24 ∅ b x y := by
  have h1 : ∑ l, aeval x (IsCoreArithmeticLtPred24 l) * x l = 0 := by simpa using congrArg (aeval x) h_integral_hyp_2
  have h2 : ∀ l, aeval ((x b)⁻¹ • x) (IsCoreArithmeticLtPred24 l) * ((y l * x b - x l * y b) / x b ^ 2) =
      aeval x (IsCoreArithmeticLtPred24 l) * y l / x b ^ (M + 1) - y b / x b ^ (M + 2) * (aeval x (IsCoreArithmeticLtPred24 l) * x l) := fun l => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (hc l), inv_pow]
    field_simp
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, ← Finset.sum_div, logValue]
  simp

end PolynomialRingsNs738
end Corollaries.LogCotangent
