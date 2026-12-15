module
public import Proofs.CoreArithmetic.MatrixLinearNs2836ModelArtinGaloisNs38

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24 Matrix

variable {k : Type} [Field k] {𝒮 : MatrixLinearNs708 k} {T : Type} [CommRing T] [Algebra k T] (M : ArtinGaloisNs80 𝒮 T)

theorem matrix_det_eq_lem_332 (l : ArtinGaloisNs38 𝒮) (ω : M.schemesCurvesDef_320.forms) :
    artinGaloisDef_450 M l ω = (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.schemesCurvesDef_750.form (l.2 i) (j.elim 0 fun b => M.schemesCurvesDef_320.schemesCurvesDef_20 (M.schemesCurvesDef_750.func (l.1 b)))) none
      fun i => M.schemesCurvesDef_750.form (l.2 i) ω).det := by
  unfold artinGaloisDef_450
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply]

theorem combinatorics_graph_eq_lem_3994 (l : ArtinGaloisNs38 𝒮) (ω ω' : M.schemesCurvesDef_320.forms) : artinGaloisDef_450 M l (ω + ω') = artinGaloisDef_450 M l ω + artinGaloisDef_450 M l ω' := by
  have h : (fun i => M.schemesCurvesDef_750.form (l.2 i) (ω + ω')) =
      (fun i => M.schemesCurvesDef_750.form (l.2 i) ω) + fun i => M.schemesCurvesDef_750.form (l.2 i) ω' :=
    funext fun i => map_add _ _ _
  rw [matrix_det_eq_lem_332, matrix_det_eq_lem_332, matrix_det_eq_lem_332 M l ω', h, det_updateCol_add]

theorem combinatorics_graph_eq_lem_3922 (l : ArtinGaloisNs38 𝒮) (t : T) (ω : M.schemesCurvesDef_320.forms) : artinGaloisDef_450 M l (t • ω) = t * artinGaloisDef_450 M l ω := by
  have h : (fun i => M.schemesCurvesDef_750.form (l.2 i) (t • ω)) = t • fun i => M.schemesCurvesDef_750.form (l.2 i) ω :=
    funext fun i => map_smul _ _ _
  rw [matrix_det_eq_lem_332, matrix_det_eq_lem_332, h, det_updateCol_smul]

def combinatoricsGraphDef_372 (l : ArtinGaloisNs38 𝒮) : M.schemesCurvesDef_320.forms →ₗ[T] T where
  toFun := artinGaloisDef_450 M l
  map_add' := combinatorics_graph_eq_lem_3994 M l
  map_smul' := combinatorics_graph_eq_lem_3922 M l

@[simp] theorem combinatorics_graph_eq_zero_lem_296 (l : ArtinGaloisNs38 𝒮) (ω : M.schemesCurvesDef_320.forms) : combinatoricsGraphDef_372 M l ω = artinGaloisDef_450 M l ω := rfl

theorem combinatorics_graph_eq_zero_lem_592 (l : ArtinGaloisNs38 𝒮) (z : M.schemesCurvesDef_320.submoduleDef_2 𝒮.order) :
    artinGaloisDef_450 M l (M.schemesCurvesDef_320.schemesCurvesDef_20 z) = 0 := by
  have h := M.matrix_linear_prop_lem_2332 (fun j => Option.elim (finSuccEquiv 𝒮.rank j) z fun b => M.schemesCurvesDef_750.func (l.1 b))
    fun i => l.2 (finSuccEquiv 𝒮.rank i)
  rw [artinGaloisDef_450, ← det_submatrix_equiv_self (finSuccEquiv 𝒮.rank)]
  convert h using 2
  ext i j
  simp only [submatrix_apply, of_apply]
  cases finSuccEquiv 𝒮.rank j <;> rfl

theorem combinatorics_graph_eq_lem_2046 {T' : Type} [CommRing T'] [Algebra k T'] {M' : ArtinGaloisNs80 𝒮 T'}
    {φ : M.schemesCurvesDef_320.SchemesCurvesNs576 M'.schemesCurvesDef_320} {u v : T'} (hc : M.schemesCurvesDef_750.PolynomialRingsValuesNs M'.schemesCurvesDef_750 φ u v) (l : ArtinGaloisNs38 𝒮)
    (ω : M.schemesCurvesDef_320.forms) : φ.mvpolyPolySuppDef_80 (artinGaloisDef_450 M l ω) = u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * artinGaloisDef_450 M' l (φ.push ω) := by
  have hdiff : ∀ γ j, φ.mvpolyPolySuppDef_80 (M.schemesCurvesDef_750.form γ (M.schemesCurvesDef_320.schemesCurvesDef_20 (M.schemesCurvesDef_750.func j))) =
      v * u * M'.schemesCurvesDef_750.form γ (M'.schemesCurvesDef_320.schemesCurvesDef_20 (M'.schemesCurvesDef_750.func j)) := by
    intro γ j
    have hz : (⟨φ.onFun (M.schemesCurvesDef_750.func j), φ.schemes_curves_mem_lem_288 (M.schemesCurvesDef_750.func j).2⟩ :
        M'.schemesCurvesDef_320.submoduleDef_2 𝒮.order) = u • M'.schemesCurvesDef_750.func j := Subtype.ext (hc.1 j)
    rw [hc.2, φ.schemes_curves_eq_lem_1508, hz, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hM : φ.mvpolyPolySuppDef_80.mapMatrix (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.schemesCurvesDef_750.form (l.2 i) (j.elim ω fun b => M.schemesCurvesDef_320.schemesCurvesDef_20 (M.schemesCurvesDef_750.func (l.1 b)))) =
      Matrix.of fun i j => (Option.elim j v fun _ => v * u) *
        (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
          M'.schemesCurvesDef_750.form (l.2 i) (j.elim (φ.push ω) fun b => M'.schemesCurvesDef_320.schemesCurvesDef_20 (M'.schemesCurvesDef_750.func (l.1 b)))) i j := by
    ext i (_ | b)
    · simp [hc.2]
    · simp [hdiff]
  rw [artinGaloisDef_450, RingHom.map_det, hM, det_mul_row, Fintype.prod_option]
  simp only [Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin, artinGaloisDef_450]
  ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
