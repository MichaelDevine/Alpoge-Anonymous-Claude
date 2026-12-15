import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.TensorLiouville.CoreArithmeticNs2858SurjStruct4

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs2858
open PureShimura PureShimura.BinaryPolynomial PureShimura.BinaryPolynomial.W Matrix PureShimura.L PureShimuraBounds.K
open PureShimura.Lie (matrix_linear_le_of_matrix_lem_2)

section
variable {s : Sc} {i j n : ℕ} {α ι : Type} [MatrixLinearNs44 ℂ α] [Fintype ι] [CoreArithmeticNs1070 s n 0] {x : α → IsPolynomialRingsEqPred490 n ℂ}
theorem matrix_linear_eq_lem_5460 {S S' : IsMvpolyPolyValNePred.W → α → Prop} (h : CoreArithmeticNs2824 IsMvpolyPolyValNePred s S i) (h' : CoreArithmeticNs2824 IsMvpolyPolyValNePred s S' i) : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun w a => S w a ∧ S' w a) i :=
  (CoreArithmeticNs2824.core_arithmetic_eq_lem_264 (h := h) (h' := h')).up
variable [h : CoreArithmeticNs226 ℂ s x i]
instance h_step_hyp_38094 {r : α → Fin n → Matrix ι ι ℂ} [CoreArithmeticNs226 ℂ s r j] : CoreArithmeticNs226 ℂ s (fun a => Fintype.linearCombination ℂ (r a) (x a)) (max i j + 2) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) i := ⟨h.c⟩
  (inferInstance : CoreArithmeticNs226 ℂ s (fun a => ∑ k, x a k • r a k) _).up
instance h_step_hyp_31658 {L : MatrixMatrixSumStruct n} [c : LinearRecurrenceNs138 ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1] : CoreArithmeticNs226 ℂ s (fun a => ad L ℂ (x a)) (i + 3) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) i := ⟨h.c⟩
  have := CoreArithmeticNs226.const (α := α) (h := c)
  (h_step_hyp_38094 (r := fun _ k => (L.c k).map (Int.cast : ℤ → ℂ))).up
instance h_step_hyp_34066 {A : α → CoreArithmeticNs1920 n ℂ} [CoreArithmeticNs226 ℂ s A j] : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun _ a => x a ∈ tensorKronecker (A a)) (max i j + 4) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) i := ⟨h.c⟩
  (inferInstance : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun _ a => A a *ᵥ x a = 0) _).up
end

set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
theorem matrix_linear_prop_of_card_abs_lem_4 (s : Sc) [ArtinGaloisNs1484 IsMvpolyPolyValNePred s] {n c₀ : ℕ} {L : MatrixMatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : n ≤ s.R)
    (h2 : ∀ i j k, |L.c i j k| ≤ s.R) (h3 : Fintype.card ι ≤ s.R) (h4 : c₀ ≤ s.R) : IsArtinGaloisEqPred1122 (s.convex_measure_le_lem_54 99) (ArtinGaloisNs2456 c₀ L ι) := by
  have : CoreArithmeticNs1070 s n 0 := ⟨h1⟩
  have : CoreArithmeticNs1070 s (Fintype.card ι) 0 := ⟨h3⟩
  have z : ∀ m : ℤ, |m| ≤ s.R → CoreArithmeticNs1070 s m.natAbs 0 := fun m h => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs m).trans_le h)⟩
  have : LinearRecurrenceNs138 ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1 :=
    ⟨fun y => (LinearRecurrenceNs138.int (K := ℂ) (E := ℂ) (h := z _ (h2 y.1 y.2.1 y.2.2.1))).al y.2.2.2⟩
  have := fun m : Finset.Icc (-c₀ : ℤ) c₀ => z m.1 ((abs_le.2 (Finset.mem_Icc.1 m.2)).trans (Int.ofNat_le.2 h4))
  clear z
  suffices CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => ArtinGaloisNs2456 c₀ L ι O.1 a) 99 from this.h
  simp only [ArtinGaloisNs2456]
  iterate 8 refine CoreArithmeticNs2824.ex (h := ?_)
  simp only [ConvexMeasureGenNs, MatrixLinearNs2734, Lie.Sub, matrix_linear_le_of_matrix_lem_2, ConvexMeasureCellNs6, CoreArithmeticNs466, ArtinGaloisNs846, IsMatrixMemPred10, IsMatrixExistsPred178, MatrixLinearNs1586, CoreArithmeticNs4008, CoreArithmeticNs428, Submodule.mem_sup, matrix_linear_eq_lem_12614]
  repeat' refine matrix_linear_eq_lem_5460 ?_ ?_
  all_goals exact CoreArithmeticNs2824.up inferInstance (by decide)

theorem polynomial_rings_prop_lem_664 (matrixMatrixDef_114 : IsPolynomialRingsEqPred970) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsCardExistsPred114 (IsCombinatoricsGraphLePred60 F) := fun _ _ _ _ _ _ _ b => have := matrixMatrixDef_114.coreArithmeticDef_1832 g b; matrix_linear_prop_of_card_abs_lem_4 (coreArithmeticDef_1832 g b)
theorem matrix_linear_eq_lem_7782 (matrixMatrixDef_114 : IsPolynomialRingsEqPred970) : IsCardExistsPred114 (A 99) := fun _ _ _ _ _ _ _ b => have := matrixMatrixDef_114.coreArithmeticDef_2880 b; matrix_linear_prop_of_card_abs_lem_4 (coreArithmeticDef_2880 b)
theorem matrix_linear_eq_lem_2364 (artin_galois_iff_lem_86 : SubmoduleMatrixAbsStruct) (v2 : MatrixLinearNs1474) (matrixMatrixDef_114 : IsPolynomialRingsEqPred970) : TensorLiouvilleNs18 (A 100) :=
  (tensor_liouville_eq_lem_174 artin_galois_iff_lem_86 v2 (abelianHeightsDef_64 99) (matrix_linear_eq_lem_7782 matrixMatrixDef_114)).mono fun R => (Function.iterate_add_apply _ 1 99 R).ge
theorem matrix_card_ne_zero_lem_4 (artin_galois_iff_lem_86 : SubmoduleMatrixAbsStruct) (v2 : MatrixLinearNs1474) (matrixMatrixDef_114 : IsPolynomialRingsEqPred970) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : TensorLiouvilleNs18 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) :=
  matrix_linear_prop_of_matrix_det_lem_96 artin_galois_iff_lem_86 v2 ⟨g.mono.iterate 99, fun R => (g.le R).trans (Function.id_le_iterate_of_id_le (fun x =>
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 9 x).trans (g.le x)) 98 _)⟩ (polynomial_rings_prop_lem_664 matrixMatrixDef_114 g)

end PureShimuraBounds.CoreArithmeticNs2858
