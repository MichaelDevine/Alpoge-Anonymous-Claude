import Proofs.MatrixLinear.MatrixLinearNs1040MvpolyPolyExists
import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearIff
import Proofs.PolynomialRings.MatrixLinearNs1040PolynomialRingsMvpoly
import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearNe
import Proofs.MatrixLinear.MatrixLinearNs1040PolynomialRings164

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k : Type} [Field k] [Algebra k ℂ] {N : ℕ}

omit [Algebra k ℂ] in
theorem sum_mem_lem_1042 {K : Type} [Field K] [Algebra k K] {ι : Type} (t : Finset ι) (c : ι → K)
    (w : ι → SchemesCurvesStruct252 k K) (y : K) :
    primeDef_18 (∑ i ∈ t, c i • w i) y = ∑ i ∈ t, c i * primeDef_18 (w i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [primeDef_18]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [primeDef_18, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1090 (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [MvPolynomial.eval_map, aeval_def]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

namespace Arithmetic2.Hyperbolic.Log2

open MatrixLinearNs1040

theorem polynomial_rings_eq_lem_5608 : IsCoreArithmeticEqPred2772 := by
  intro val_fld_4704 _ h_eq_hyp_5880 h_mem_hyp_3848 k K _ _ _ _ Y₀ Y n s d g hK hg diff_on_diff_exists_lem_8
  have : CharZero k := (algebraMap k ℂ).charZero
  choose polynomial_rings_eq_of_mvpoly_poly_lem_560 b₀ hb₀ hloc using fun b => SchemesCurvesNs142.local diff_on_diff_exists_lem_8 b
  have hS : MatrixLinearNs708 Y₀ Y g d n b₀ := ⟨hK, hg, polynomial_rings_eq_of_mvpoly_poly_lem_560, hb₀, hloc⟩
  obtain ⟨D⟩ := matrix_linear_nonempty_lem_18 hS h_eq_hyp_5880 h_mem_hyp_3848
  obtain ⟨C₀, G, hG, h_ne_zero_hyp_1812, hC₀⟩ := mvpoly_poly_exists_lem_40 Y hK polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_mem_hyp_2430 : ∀ y ∈ C₀.matrix_linear_nonempty_lem_12, y ≠ 0 ∧ ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
      F.IsHomogeneous e → aeval Y.x F = 0 → aeval y F = 0 := fun y hy => (hC₀ y).1 hy
  have h_exists_hyp_244 : ∀ i l, ∃ A : Fin D.S → MvPolynomial (Fin (Y.M + 1)) ℂ, ∀ y ∈ C₀.matrix_linear_nonempty_lem_12,
      MvPolynomial.eval y (∑ j, map (algebraMap k ℂ) (D.σ i j) *
        pderiv j (map (algebraMap k ℂ) (D.B l))) =
      MvPolynomial.eval y (∑ l', A l' * map (algebraMap k ℂ) (D.B l')) := by
    intro i l
    obtain ⟨A, hA, hAx⟩ := D.polynomial_rings_prop_lem_2038 i l
    refine ⟨fun l' => map (algebraMap k ℂ) (A l'), fun y hy => ?_⟩
    have hH : (∑ j, D.σ i j * pderiv j (D.B l) - ∑ l', A l' * D.B l').IsHomogeneous
        (D.e + D.eB - 1) := by
      have h1 := D.abs_le_lem_1178
      have h2 := D.prop_fld_208
      refine IsHomogeneous.sub ?_ ?_
      · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have := (D.prop_fld_148 i j).mul ((D.prop_fld_2096 l).pderiv (i := j))
        convert this using 1
        omega
      · refine IsHomogeneous.sum _ _ _ fun l' _ => ?_
        have := (hA l').mul (D.prop_fld_2096 l')
        convert this using 1
        omega
    have := (h_mem_hyp_2430 y hy).2 _ _ hH (by rw [map_sub, hAx, sub_self])
    rw [map_sub, sub_eq_zero] at this
    have e1 : (∑ j, map (algebraMap k ℂ) (D.σ i j) * pderiv j (map (algebraMap k ℂ) (D.B l))) =
        map (algebraMap k ℂ) (∑ j, D.σ i j * pderiv j (D.B l)) := by
      simp only [map_sum, map_mul, pderiv_map]
    have e2 : (∑ l', map (algebraMap k ℂ) (A l') * map (algebraMap k ℂ) (D.B l')) =
        map (algebraMap k ℂ) (∑ l', A l' * D.B l') := by
      simp only [map_sum, map_mul]
    rw [e1, e2, polynomial_rings_eq_of_mvpoly_poly_lem_1090, polynomial_rings_eq_of_mvpoly_poly_lem_1090]
    exact this
  let C : Pair (Y.M + 1) n :=
    { toCone := C₀, R := D.R, P := D.P, s := D.S, e := D.e, k := D.kf
      field := fun i l => map (algebraMap k ℂ) (D.σ i l)
      value := fun i a => map (algebraMap k ℂ) (D.θ i a)
      euler := fun a => map (algebraMap k ℂ) (D.u a)
      idealAbsDef_24 := fun l => map (algebraMap k ℂ) (D.B l)
      degrees := ⟨fun i l => (D.prop_fld_148 i l).map _, fun i a => (D.prop_fld_2088 i a).map _,
        fun a => (D.prop_fld_74 a).map _⟩
      polynomial_rings_prop_lem_2038 := h_exists_hyp_244
      fibre := polynomial_rings_prop_of_mvpoly_poly_lem_690 val_fld_4704 hS D C₀ G hG h_ne_zero_hyp_1812 hC₀ }
  refine ⟨C, fun a => (D.ω a).comp (LinearMap.inl K _ _), fun a => D.ω a (0, 1),
    ⟨hC₀, D.σ, D.θ, D.u, fun i l => rfl, fun i a => rfl, fun a => ⟨rfl, (D.abelian_heights_ne_zero_lem_56 a).symm⟩, ?_⟩,
    matrix_linear_eq_lem_1170 hS D, ?_⟩
  · intro E
    obtain ⟨c, hc⟩ := sum_eq_lem_1392 hS D E
    refine ⟨c, fun l => ?_, fun a => ?_⟩
    · have := congrArg (fun w : SchemesCurvesStruct252 k K => primeDef_18 w (Y.x l)) hc
      simp only [sum_mem_lem_1042] at this
      simp only [D.prop_fld_384]
      rw [this]
      simp [primeDef_18]
    · rw [show ((D.ω a).comp (LinearMap.inl K _ _)) E = D.ω a (E, 0) from rfl, ← hc, map_sum]
      simp only [D.prop_fld_322, map_smul, smul_eq_mul]
      rfl
  · rintro y ⟨hy, hB⟩
    exact ArtinGaloisNs216 hS D y (h_mem_hyp_2430 y hy).2 (h_mem_hyp_2430 y hy).1 hB

end Arithmetic2.Hyperbolic.Log2
