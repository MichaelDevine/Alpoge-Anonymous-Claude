import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace SchemesCurvesNs500

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem log_card_sum_le_lem {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : TorusFourierNs6 D' z)
    (E : Derivation L K K) (w : K) : E w = ∑ l, D' l w * E (z l) := by
  have := congrArg E.liftKaehlerDifferential (h.2 w)
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using this

theorem polynomial_rings_eq_lem_3164 {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : TorusFourierNs6 D' z)
    (D : Fin n → Derivation L K K) (v : Fin n → K) : mvpolyPolyMvpolyDef D v = mvpolyPolyMvpolyDef D z * mvpolyPolyMvpolyDef D' v := by
  unfold mvpolyPolyMvpolyDef
  rw [← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [log_card_sum_le_lem h (D a) (v i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem schemes_curves_prop_of_sum_lem_10 {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    mvpolyPolyMvpolyDef D (Fin.cons r y) =
      ∑ k : Fin (p + 1), (-1) ^ (k : ℕ) * D k r * mvpolyPolyMvpolyDef (D ∘ k.succAbove) y := by
  unfold mvpolyPolyMvpolyDef
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

theorem sum_prop_lem_108 {p t : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K)
    (y : Fin t → Fin p → K) (r : K) :
    sumDef_586 D c y r = ∑ k : Fin (p + 1),
      (-1) ^ (k : ℕ) * D k r * ∑ a, c a * mvpolyPolyMvpolyDef (D ∘ k.succAbove) (y a) := by
  unfold sumDef_586
  simp_rw [schemes_curves_prop_of_sum_lem_10, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end SchemesCurvesNs500

theorem SchemesCurvesNs500 : IsCoreArithmeticEqPred1604 := by
  intro h_step_hyp_61088 L K _ _ _ _ p t D c y r
  refine ⟨fun t' c' y' hf => ?_, fun D' z hD => ⟨?_, ?_, ?_⟩⟩
  · rw [Arithmetic2.PolynomialRingsNs1682.SchemesCurvesNs500.sum_prop_lem_108, Arithmetic2.PolynomialRingsNs1682.SchemesCurvesNs500.sum_prop_lem_108]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((h_step_hyp_61088 L K p).2 t t' c y c' y').1 hf (D ∘ k.succAbove)]
  · have hz : ∀ l, sumDef_586 D' c y (z l) =
        (-1) ^ (l : ℕ) * ∑ a, c a * mvpolyPolyMvpolyDef (D' ∘ l.succAbove) (y a) := by
      intro l
      rw [Arithmetic2.PolynomialRingsNs1682.SchemesCurvesNs500.sum_prop_lem_108, Finset.sum_eq_single l]
      · simp [hD.1 l l]
      · intro k _ hk
        simp [hD.1 k l, hk]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [Arithmetic2.PolynomialRingsNs1682.SchemesCurvesNs500.sum_prop_lem_108]
    simp_rw [hz]
    exact Finset.sum_congr rfl fun l _ => by ring
  · unfold sumDef_586
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Arithmetic2.PolynomialRingsNs1682.SchemesCurvesNs500.polynomial_rings_eq_lem_3164 hD D (Fin.cons r (y a))]
    ring
  · unfold combinatorics_graph_lt_lem_2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Arithmetic2.PolynomialRingsNs1682.SchemesCurvesNs500.polynomial_rings_eq_lem_3164 hD D (Fin.cons (c a) (y a))]

end Arithmetic2.PolynomialRingsNs1682
