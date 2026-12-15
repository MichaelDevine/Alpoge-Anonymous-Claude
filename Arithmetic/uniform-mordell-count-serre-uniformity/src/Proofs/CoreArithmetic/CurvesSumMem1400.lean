module

public import Proofs.CoreArithmetic.CurvesProd22

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CoreArithmeticNs696

open Polynomial ArtinGaloisDualNs CoreArithmeticNs2262 MatrixLinearDerivNs CoreArithmeticNs2480 CoreArithmeticNs2260 Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

theorem sum_mem_lem_1400 {α : Type} (s : Finset α) (G : α → Fin (𝓑.m + 1) → P.L[X]) :
    polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => ∑ p ∈ s, G p l) = ∑ p ∈ s, polynomial_rings_mem_lem_2 𝓑 Y.y (G p) := by
  simp only [polynomial_rings_mem_lem_2, map_sum, sum_mul]
  exact sum_comm

theorem matrix_linear_ne_zero_lem_230 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.polynomial_rings_exists_lem_18 p ≠ 0 := by
  rw [matrix_linear_ne_zero_lem_534]; exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 Y (X_sub_C_ne_zero _)

def mvpolyPolyCoeffDef_14 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : P.L := P.x p 𝓑.t

def mvpolyPolyIdealDef (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (p : 𝓑.WittSubspaceNs16 ⊕ ι) : P.L := r p * P.x p (𝓑.dual l)

theorem supp_prop_lem_6 (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) :
    aeval (Y.y 𝓑.t) (prodDef_22 r.support (mvpolyPolyCoeffDef_14 (P := P))) * (r.sum fun p c => c • Y.kernel p) =
      polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => sumDef_24 r.support (mvpolyPolyCoeffDef_14 (P := P)) (mvpolyPolyIdealDef r l)) := by
  simp only [sumDef_24, sum_mem_lem_1400, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e1 : (fun l => C (mvpolyPolyIdealDef r l p) * prodDef_76 r.support (mvpolyPolyCoeffDef_14 (P := P)) p) =
      fun l => prodDef_76 r.support (mvpolyPolyCoeffDef_14 (P := P)) p * (C (r p) * C (P.x p (𝓑.dual l))) := by
    funext l; rw [mvpolyPolyIdealDef, map_mul]; ring
  rw [e1, matrix_linear_eq_lem_2698, artin_galois_eq_lem_10614, ← card_mem_lem_12 _ _ hp, map_mul, polynomial_rings_eq_lem_6998, mvpolyPolyCoeffDef_14, ← matrix_linear_ne_zero_lem_534]
  change _ = _ * (_ * coreArithmeticDef_996 Y p)
  rw [Algebra.smul_def]
  field_simp [matrix_linear_ne_zero_lem_230 Y p]

theorem supp_eq_lem_62 (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (j : Fin (𝓑.d l - 1)) :
    (r.sum fun p c => c • suppCoeffDef P p) ⟨l, j⟩ = matrixMatrixDef_18 r.support (mvpolyPolyCoeffDef_14 (P := P)) (mvpolyPolyIdealDef r l) j := by
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixMatrixDef_18, mvpolyPolyIdealDef, mvpolyPolyCoeffDef_14, suppCoeffDef, CombinatoricsGraphNs10.s,
    map_mul, map_pow]
  exact sum_congr rfl fun p _ => by ring

theorem supp_iff_lem_30 (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) : (r.sum fun p c => c • suppCoeffDef P p) = 0 ↔
    ∀ l j, j + 1 < 𝓑.d l → matrixMatrixDef_18 r.support (mvpolyPolyCoeffDef_14 (P := P)) (mvpolyPolyIdealDef r l) j = 0 := by
  constructor
  · intro h l j hj
    have := congrFun h ⟨l, ⟨j, by omega⟩⟩
    rwa [supp_eq_lem_62] at this
  · intro h
    funext ⟨l, j⟩
    rw [supp_eq_lem_62]
    exact h l j (by have := j.2; omega)

theorem supp_iff_lem_82 (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) : prodDef_22 r.support (mvpolyPolyCoeffDef_14 (P := P)) ≠ 0 :=
  (core_arithmetic_mem_lem_450 _ _).ne_zero

theorem core_arithmetic_iff_lem_202 (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) :
    (r.sum fun p c => c • Y.kernel p) ∈ coreArithmeticDef_860 Y ↔ (r.sum fun p c => c • suppCoeffDef P p) = 0 := by
  rw [supp_iff_lem_30]
  set MatrixLinearNs1132 := prodDef_22 r.support (mvpolyPolyCoeffDef_14 (P := P))
  have IsPolyCoeffNatDegLePred6 : MatrixLinearNs1132.natDegree = r.support.card := card_nat_deg_eq_lem_6 _ _
  constructor
  · rintro ⟨Q, hQ, c, hc, h_lt_hyp_898⟩ l j hj
    refine core_arithmetic_eq_zero_of_card_lem_2 _ _ _ _ ?_ j hj
    have e : polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => MatrixLinearNs1132 * c l) =
        polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => Q * sumDef_24 r.support (mvpolyPolyCoeffDef_14 (P := P)) (mvpolyPolyIdealDef r l)) := by
      rw [matrix_linear_eq_lem_2698, matrix_linear_eq_lem_2698, ← supp_prop_lem_6, ← h_lt_hyp_898]; ring
    have hl := congrFun (inj_eq_of_lin_indep_lem Y e) l
    have hf := (hc l).polynomial_rings_eq_lem_82 MatrixLinearNs1132
    rw [hl] at hf
    exact MatrixLinearNs364.core_arithmetic_prop_of_nat_deg_lem hQ (hf.mono le_rfl (by omega))
  · intro h
    refine ⟨MatrixLinearNs1132, supp_iff_lem_82 r, _, fun l => ?_, supp_prop_lem_6 Y r⟩
    rw [IsPolyCoeffNatDegLePred6]
    exact card_prop_lem_74 _ _ _ _ (h l)

theorem core_arithmetic_exists_lem_134 (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) {h : Y.E} (hB : h ∈ MvpolyPolyStruct298 Y)
    (hinf : (r.sum fun p c => c • Y.kernel p) + h ∈ coreArithmeticDef_860 Y) : ∃ c, algebraMap P.L Y.E c = h := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨Q, hQ, c, hc, h_lt_hyp_898⟩ := hinf
  set MatrixLinearNs1132 := prodDef_22 r.support (mvpolyPolyCoeffDef_14 (P := P))
  set F := fun l => sumDef_24 r.support (mvpolyPolyCoeffDef_14 (P := P)) (mvpolyPolyIdealDef r l)
  have IsPolyCoeffNatDegLePred6 : MatrixLinearNs1132.natDegree = r.support.card := card_nat_deg_eq_lem_6 _ _
  have e : polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => MatrixLinearNs1132 * c l) = polynomial_rings_mem_lem_2 𝓑 Y.y (fun l => Q * (F l + MatrixLinearNs1132 * b l)) := by
    have e2 : (fun l => Q * (F l + MatrixLinearNs1132 * b l)) = (fun l => Q * F l) + fun l => Q * (MatrixLinearNs1132 * b l) := by
      funext l; simp [mul_add]
    rw [e2, combinatorics_graph_eq_lem_6112, matrix_linear_eq_lem_2698, matrix_linear_eq_lem_2698, matrix_linear_eq_lem_2698, matrix_linear_eq_lem_2698, ← supp_prop_lem_6,
      ← h_lt_hyp_898, show prodDef_22 r.support (mvpolyPolyCoeffDef_14 (P := P)) = MatrixLinearNs1132 from rfl]
    ring
  have h_eq_hyp_5914 : ∀ l, MatrixLinearNs364 (F l + MatrixLinearNs1132 * b l) (𝓑.d l) r.support.card := by
    intro l
    have hl := congrFun (inj_eq_of_lin_indep_lem Y e) l
    have hf := (hc l).polynomial_rings_eq_lem_82 MatrixLinearNs1132
    rw [hl] at hf
    exact MatrixLinearNs364.core_arithmetic_prop_of_nat_deg_lem hQ (hf.mono le_rfl (by omega))
  have hb : ∀ l, b l ≠ 0 → 𝓑.d l = 0 ∧ (b l).natDegree = 0 := by
    intro l hbl
    have hPb : (MatrixLinearNs1132 * b l).natDegree = r.support.card + (b l).natDegree := by
      rw [natDegree_mul (supp_iff_lem_82 r) hbl, IsPolyCoeffNatDegLePred6]
    have hsum : (F l + MatrixLinearNs1132 * b l).natDegree = r.support.card + (b l).natDegree ∧ F l + MatrixLinearNs1132 * b l ≠ 0 := by
      rcases card_sum_mem_lem_12 r.support (mvpolyPolyCoeffDef_14 (P := P)) (mvpolyPolyIdealDef r l) with h0 | h0
      · change F l = 0 at h0
        rw [h0, zero_add]
        exact ⟨hPb, mul_ne_zero (supp_iff_lem_82 r) hbl⟩
      · have hlt : (F l).natDegree < (MatrixLinearNs1132 * b l).natDegree := by rw [hPb]; change (F l).natDegree + 1 ≤ _ at h0; omega
        refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt,    hPb], fun h1 => ?_⟩
        have := natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h1, natDegree_zero, hPb] at this
        have hpos : 0 < (F l).natDegree + 1 := by omega
        omega
    rcases h_eq_hyp_5914 l with h1 | h1
    · exact absurd h1 hsum.2
    · rw [hsum.1] at h1; omega
  have polynomial_rings_eq_lem_496 : ∀ l, l ≠ 0 → b l = 0 := fun l hl => by
    by_contra h'
    exact (𝓑.d_pos l hl).ne' (hb l h').1
  refine ⟨(b 0).coeff 0, (artin_galois_eq_zero_lem_342 𝓑 Y.y _).symm.trans ?_⟩
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    rcases eq_or_ne (b 0) 0 with h0 | h0
    · rw [h0]; simp
    · exact (eq_C_of_natDegree_eq_zero (hb 0 h0).2).symm
  · rw [if_neg hl, polynomial_rings_eq_lem_496 l hl]

end CoreArithmeticNs696
end Corollaries.Curves
