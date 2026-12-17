module

public import Proofs.Measure.MeasurePolyZmod4

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4329

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem eq_of_poly_lem_147 (f g : k[X]) : aux_sym_6382 (f.map φ) (g.map φ) = aux_sym_6382 f g := by
  simp [aux_sym_6382]
theorem eq_of_poly_lem_44 (l : OnePoint k) (f g : k[X]) :
    aux_sym_5435 (l.map φ) (f.map φ) (g.map φ) = (aux_sym_5435 l f g).map φ := by
  induction l using OnePoint.rec <;> simp [aux_sym_5435]
theorem eq_of_poly_lem_43 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    aux_sym_7900 (b.map φ) D (q.map φ) = aux_sym_7900 b D q := by
  induction b using OnePoint.rec <;> simp [aux_sym_7900, ← eq_rootMultiplicity_map φ.injective]
theorem eq_of_poly_lem_80 (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    aux_sym_2126 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = aux_sym_2126 a b l f g := by
  unfold aux_sym_2126
  rw [eq_of_poly_lem_44, eq_of_poly_lem_147, eq_of_poly_lem_43]
  split_ifs <;> simp_all
theorem aux_lem_28551 (x y : k) : aux_sym_177 (φ x) (φ y) = (aux_sym_177 x y).map φ := by
  by_cases x = 0 <;> simp_all [aux_sym_177]
theorem eq_of_poly_lem_172 (f g : k[X]) (s : OnePoint k) :
    polyCoeffEvalDef_11 (f.map φ) (g.map φ) (s.map φ) = (polyCoeffEvalDef_11 f g s).map φ := by
  induction s using OnePoint.rec <;> simp [polyCoeffEvalDef_11, eq_of_poly_lem_147, ← aux_lem_28551]
end aux_sym_4249.aux_sym_1256.AuxNs4329
