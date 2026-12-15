import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.CombinatoricsGraph.NMvpolyPolyTot

set_option autoImplicit false
namespace PureShimuraBounds.N
variable {F : ℕ → ℕ} {α : Type} [MatrixLinearNs1858 α] {c : α} {j R a : ℕ} {x : ℝ}
theorem abs_le_lem_420 (g : PolynomialRingsNs712 F) (b : ℕ) : ack 6 b ≤ F b :=
  (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (g.le b)
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (g : PolynomialRingsNs712 F) : Sc F := ⟨g.mono, fun b => (matrix_linear_mem_of_mvpoly_poly_lem_134 b).trans (abs_le_lem_420 g b)⟩
theorem core_arithmetic_eq_lem_5898 (g : PolynomialRingsNs712 F) : ArtinGaloisNs2390 F := ⟨abs_le_lem_420 g⟩
set_option synthInstance.checkSynthOrder false in
instance [h : MatrixLinearNs2678 F 99 R c] : MatrixLinearNs1586 (IsCombinatoricsGraphLePred60 F) R c := ⟨h.le⟩
instance [Sc F] : Sc (IsCombinatoricsGraphLePred60 F) := inferInstanceAs (Sc (mvpoly_poly_tot_deg_ne_zero_lem F (98 + 1)))
theorem combinatorics_graph_le_lem_2134 [Sc F] (R : ℕ) : F R ≤ IsCombinatoricsGraphLePred60 F R := matrix_linear_le_lem_576 98 _
instance [Sc F] [s : ArtinGaloisNs2390 F] : ArtinGaloisNs2390 (IsCombinatoricsGraphLePred60 F) := ⟨fun b => (s.le b).trans (combinatorics_graph_le_lem_2134 b)⟩
theorem core_arithmetic_eq_lem_8354 (g : PolynomialRingsNs712 F) : PolynomialRingsNs712 (IsCombinatoricsGraphLePred60 F) := have := matrix_linear_eq_of_mvpoly_poly_lem_4 g; ⟨g.mono.iterate 99, fun R => (g.le R).trans (combinatorics_graph_le_lem_2134 R)⟩
theorem mono_eq_lem_72 (g : PolynomialRingsNs712 F) : PolynomialRingsNs712 (artinGaloisDef F) := by
  have s := matrix_linear_eq_of_mvpoly_poly_lem_4 g
  have m : ∀ {a b}, a ≤ b → ∀ R, F^[a] R ≤ F^[b] R := fun h => Function.monotone_iterate_of_id_le (matrix_linear_le_lem_576 (F := F) 1) h
  exact ⟨fun a b h => (mono_eq_lem_126 _ h).trans (m (g.mono h) b), fun R => (g.le R).trans (m (Nat.one_le_two_pow.trans (s.le R)) R)⟩
theorem core_arithmetic_le_lem_4370 (a : ℕ) [h : MatrixLinearNs1586 (IsCombinatoricsGraphLePred60 F) R a] : a ≤ IsCombinatoricsGraphLePred60 F R := Nat.cast_le.1 h.le
def Le (F : ℕ → ℕ) (j R a : ℕ) : Prop := a ≤ F^[j] R
def CoreArithmeticNs580 (F : ℕ → ℕ) (j R : ℕ) (x : ℝ) : Prop := |x| ≤ (F^[j] R : ℕ)
theorem Le.convexMeasureDef_16 [h : MatrixLinearNs2678 F j R a] : Le F j R a := Nat.cast_le.1 h.le
theorem CoreArithmeticNs580.convexMeasureDef_16 [h : MatrixLinearNs2678 F j R x] : CoreArithmeticNs580 F j R x := h.le
theorem Le.val_iff_lem_8 (h : Le F j R a) : MatrixLinearNs1586 (mvpoly_poly_tot_deg_ne_zero_lem F j) R a := witt_subspace_le_of_fin_place_lem_78 h
theorem CoreArithmeticNs580.val_iff_lem_8 (h : CoreArithmeticNs580 F j R x) : MatrixLinearNs1586 (mvpoly_poly_tot_deg_ne_zero_lem F j) R x := ⟨h⟩
theorem core_arithmetic_eq_lem_4838 (R : ℕ) : ContainsSpecialLinear (R + 65536) := le_add_self

end PureShimuraBounds.N
