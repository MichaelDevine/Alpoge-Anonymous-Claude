module

public import Proofs.Measure.MeasurePolyZmod4
import Proofs.Polynomial.PolyMatrixAlgHom8
import Proofs.Polynomial.PolyRingHomEq3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def polyFinsetCoeffDef_14 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1),
    C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem eq_of_poly_lem_287 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) :
    polyFinsetCoeffDef_14 γ D q = AuxNs4329.aux_sym_60 γ D q := by
  simp only [polyFinsetCoeffDef_14, AuxNs4329.aux_sym_60, AuxNs4329.sum_eq_lem_292, algebraMap_eq]
theorem of_poly_finset_lem (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (polyFinsetCoeffDef_14 γ (aux_sym_6382 f g) f) (polyFinsetCoeffDef_14 γ (aux_sym_6382 f g) g) ∧
      auxDef_1133 a N b l (polyFinsetCoeffDef_14 γ (aux_sym_6382 f g) f) (polyFinsetCoeffDef_14 γ (aux_sym_6382 f g) g) =
        auxDef_1133 a N (fun v => γ • b v) l f g ∧
      ∀ s, polyCoeffEvalDef_11 (polyFinsetCoeffDef_14 γ (aux_sym_6382 f g) f) (polyFinsetCoeffDef_14 γ (aux_sym_6382 f g) g) s =
        polyCoeffEvalDef_11 f g (γ • s) := by
  simp only [eq_of_poly_lem_287]
  exact ⟨AuxNs4329.aux_lem_15197 γ h,
    by simp only [auxDef_1133, AuxNs4329.eq_of_poly_lem_199 γ h, AuxNs4329.eq_of_poly_lem_106 γ _ _ _ h],
    AuxNs4329.eq_of_poly_lem_163 γ h⟩
theorem of_poly_finset_lem_6 (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      auxDef_1133 a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f)
          (C (γ 0 0) * g + C (γ 0 1) * f) =
        auxDef_1133 a N b l f g ∧
      ∀ s, polyCoeffEvalDef_11 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s =
        γ • polyCoeffEvalDef_11 f g s := by
  exact ⟨AuxNs4329.of_poly_lem_70 γ h,
    by simp only [auxDef_1133, AuxNs4329.eq_of_poly_lem_191 γ h, AuxNs4329.eq_of_poly_lem_25 γ _ _ _ h],
    AuxNs4329.eq_of_poly_lem_15 γ h⟩
omit [DecidableEq k] in
theorem eq_of_poly_ring_hom_lem_29 {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : auxDef_1133 a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) =
      auxDef_1133 a N b l f g ∧
      ∀ s, polyCoeffEvalDef_11 (f.map φ) (g.map φ) (s.map φ) = (polyCoeffEvalDef_11 f g s).map φ := by
  exact ⟨by simp only [auxDef_1133, AuxNs4329.eq_of_poly_lem_147, AuxNs4329.eq_of_poly_lem_80],
    AuxNs4329.eq_of_poly_lem_172 φ f g⟩
end aux_sym_4249.aux_sym_1256
