import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.PolynomialRings.PolynomialRingsNs554PolynomialRingsEq
import Proofs.ArtinGalois.CCoreArithmeticEq
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs506.C
open Set UniformBounds IntermediateField Classical
theorem artin_galois_eq_lem_3022 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) : UniformPoints2.C.IsValAbsExistsPred := by
  intro k K _ _ _ _ fg σ _ _
  refine ⟨fun O u i T d un hT => ?_, fun N x a a0 => ?_⟩
  · obtain ⟨⟨h, -, h1, h2⟩, measurableDef_2⟩ := polynomial_rings_eq_zero_of_inj_lem_4 k K fg σ O u i d
    obtain ⟨θ, χ, top, measurableDef_2⟩ := measurableDef_2 un
    obtain ⟨D, f, -⟩ := (matrixLinearDef_1116 k K fg σ u d.1).1
    obtain ⟨⟨-, o⟩, uo, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O u i d
    obtain ⟨η, m, submoduleDef_184⟩ := artin_galois_mem_lem_590 O top
    obtain ⟨A, s, hA⟩ := schemes_curves_eq_lem_248 d o f measurableDef_2 top (insert η (insert h⁻¹ (T ∪ Finset.univ.image u))) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      exact ⟨m, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), hT, fun j _ => uo j⟩)
    replace submoduleDef_184 : ∀ S : Set K, ↑A ⊆ S → adjoin k S = ⊤ := fun S l => submoduleDef_184 S (l (s (by simp))) fun j => l (s (by simp))
    refine ⟨A, fun t m => s (by simp [m]), d, un, ⟨fun j => s (by simp), D, f, fun j a m => polynomial_rings_eq_lem_2624 k K fg σ u D f A
      ⟨fun y => isAlgebraic_algebraMap (⟨y, (submoduleDef_184 _ subset_rfl).ge trivial⟩ : adjoin k (A : Set K))⟩ _ fun U p => ?_⟩, fun a m => (hA a m).1, fun U l d' => (h2 U d').resolve_right fun v => ?_⟩
    · obtain ⟨l, w, e, q, -⟩ := id p
      have o' := (val_abs_ne_zero_lem_4 k K fg σ U w e q).1.2
      exact (artin_galois_eq_lem_4852 k K fg σ A U (D j) p).1 (Algebra.adjoin k (A : Set K)) (fun b y => Algebra.subset_adjoin y) (submoduleDef_184 _ Algebra.subset_adjoin)
        (fun b y => ⟨core_arithmetic_prop_lem_12 o' l b y, matrix_det_prod_mem_lem (D j) Algebra.subset_adjoin (fun c z => (hA c z).2 j) b y⟩) a trivial (m U o' l)
    · have := (U.valuation_le_one_iff _).2 (l h⁻¹ (s (by simp)))
      rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.2 (O.valuation.ne_zero_iff.1 (h1.trans_ne one_ne_zero)))] at this
      exact v.not_ge this
  · refine (finite_iUnion fun z : Fin N × σ × (σ → Fin N) => abelianHeightsDef_16 (u := Function.update (fun j => x (z.2.2 j) / x z.1) z.2.1 a) (i := z.2.1) fg fun O d =>
      (polynomial_rings_eq_zero_of_inj_lem_4 k K fg σ O _ _ d).1.imp fun _ q => q.2).subset ?_
    rintro O ⟨v, c, -, -, u, i, d, q⟩
    have : Nonempty (Fin N) := ⟨c⟩
    choose! J matrix_eq_zero_lem_168 using q
    refine mem_iUnion.2 ⟨(c, i, J), ?_⟩
    have := PolynomialRingsNs554.matrix_eq_lem_724 d a0 v
    rwa [polynomial_rings_eq_lem_6198 (w := fun j => x (J j) / x c) matrix_eq_zero_lem_168] at this
end UniformPoints2.ArtinGaloisNs506.C
