module
public import Proofs.LinearRecurrence.CurveReductionLevelLinearRecurrenceLe
public import Proofs.CoreArithmetic.CurveReductionCoeffMem72
import all Proofs.CoreArithmetic.CurveReductionCoeffMem72

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem nat_deg_ne_zero_lem_22 {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra k K] (φ : R →+* k) {x y : K} {n : ℕ} {E : R[X][Y]} (hE : CoreArithmeticNs3424 n E)
    (hxy : ArtinGaloisNs1122 x y (E.map (mapRingHom φ))) (Q : R[X][Y])
    (hQ : aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0) :
    (resultant E Q n Q.natDegree).map φ ≠ 0 := by
  have := hxy.matrix_linear_eq_lem_48
  have hnorm := hxy.nat_deg_eq_lem_178 (Q.map (mapRingHom φ)) natDegree_map_le
  rw [(hE.map _).coeff_nat_deg_eq_lem, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hQ hnorm

theorem IsSubadditiveTensorNorm.core_arithmetic_exists_lem_730 {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {E Q : R[X][Y]} (hE : CoreArithmeticNs3424 n E) {π : R[X]} (hπ : CoreArithmeticNs3424 m π) {c ρ ρ' : R}
    (hρ : ρ * ρ' = 1) (hn' : n ≤ G^[i] b) (hm' : m ≤ G^[i] b) (h_exp_le_hyp_114 : ν.CombinatoricsGraphNs350.size E ≤ G^[i] b)
    (hQ : ν.CombinatoricsGraphNs350.size Q ≤ G^[i] b) (hπ' : ν.witt_subspace_eq_of_mvpoly_poly_lem.size π ≤ G^[i] b) (hc : ν.size c ≤ G^[i] b)
    (h_le_hyp_12318 : ν.size ρ ≤ G^[i] b) (h_le_hyp_13762 : ν.size ρ' ≤ G^[i] b) :
    ∃ (U : R[X][Y]) (D : R[X]), ν.CombinatoricsGraphNs350.size U ≤ G^[i + 50] b ∧ ν.witt_subspace_eq_of_mvpoly_poly_lem.size D ≤ G^[i + 50] b ∧
      E ∣ U * Q - C (D.comp (C ρ' * (π - C c))) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (φ : R →+* k) (x y : K),
        ArtinGaloisNs1122 x y (E.map (mapRingHom φ)) → aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0 → D.map φ ≠ 0 := by
  have h_step_hyp_19510 : Q.natDegree ≤ G^[i] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hQ
  obtain ⟨u, v, -, -, huv, -, core_arithmetic_eq_lem_15176⟩ :=
    ν.witt_subspace_eq_of_mvpoly_poly_lem.deg_le_of_nat_deg_lem hG h_exp_le_hyp_114 hQ hn' h_step_hyp_19510 hE.2 le_rfl (Or.inl hn.ne')
  set r := resultant E Q n Q.natDegree
  have hr : ν.witt_subspace_eq_of_mvpoly_poly_lem.size r ≤ G^[i + 5] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.linear_recurrence_le_lem_6 hG h_exp_le_hyp_114 hQ hn' h_step_hyp_19510
  set h_eq_hyp_9476 : R[X][X] := π.map C - C (C ρ * X + C c)
  have h_nat_deg_le_hyp_98 : h_eq_hyp_9476.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  have matrixLinearDef_1242 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (C ρ * X + C c) ≤ G^[i + 3] b :=
    ν.witt_subspace_eq_of_mvpoly_poly_lem.log_le_lem_14 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ν.core_arithmetic_le_lem_4586 hG h_le_hyp_12318) (by omega)) (ν.core_arithmetic_le_lem_4300 hG))
      (hG.up (ν.core_arithmetic_le_lem_4586 hG hc) (by omega))
  have h_le_hyp_10072 : ν.CombinatoricsGraphNs350.size h_eq_hyp_9476 ≤ G^[i + 5] b :=
    hG.up (ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (ν.core_arithmetic_le_lem_1598 hG hπ') (by omega)) (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG matrixLinearDef_1242)) (by omega)
  have h_finrank_hyp : ν.CombinatoricsGraphNs350.size (r.map C) ≤ G^[i + 5] b := ν.core_arithmetic_le_lem_1598 hG hr
  have hrd : r.natDegree ≤ G^[i + 5] b := ν.nat_deg_abs_le_lem_2 hG hr
  have h_dvd_hyp_100 : m ≤ G^[i + 5] b := hG.up hm' (by omega)
  obtain ⟨a', b', -, -, hab, -, hb'⟩ :=
    ν.witt_subspace_eq_of_mvpoly_poly_lem.deg_le_of_nat_deg_lem hG h_le_hyp_10072 h_finrank_hyp h_dvd_hyp_100 hrd h_nat_deg_le_hyp_98 natDegree_map_le (Or.inl hm.ne')
  have hD : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (resultant h_eq_hyp_9476 (r.map C) m r.natDegree) ≤ G^[i + 10] b :=
    ν.witt_subspace_eq_of_mvpoly_poly_lem.linear_recurrence_le_lem_6 hG h_le_hyp_10072 h_finrank_hyp h_dvd_hyp_100 hrd
  set w : R[X] := C ρ' * (π - C c)
  have hw : ν.witt_subspace_eq_of_mvpoly_poly_lem.size w ≤ G^[i + 2] b :=
    ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ν.core_arithmetic_le_lem_4586 hG h_le_hyp_13762) (by omega)) (ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG hπ' (ν.core_arithmetic_le_lem_4586 hG hc))
  set ψ : R[X][X] →+* R[X] := eval₂RingHom (compRingHom w) X
  have h_eq_hyp_188 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (ψ b') ≤ G^[i + 24] b := by
    have he : ψ b' = (b'.map (compRingHom w)).eval X := by
      rw [eval_map]
      rfl
    have IsPolyCoeffNatDegLePred6 : (b'.map (compRingHom w)).natDegree ≤ G^[i + 19] b :=
      natDegree_map_le.trans (hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hb') (by omega))
    have h_step_hyp_40776 : ∀ j, ν.witt_subspace_eq_of_mvpoly_poly_lem.size ((b'.map (compRingHom w)).coeff j) ≤ G^[i + 19] b := by
      intro j
      rw [coeff_map, coe_compRingHom_apply]
      exact ν.sum_eq_lem_1878 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hb' j) (hG.up hw (by omega))
    rw [he]
    exact ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_exists_lem_222 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG IsPolyCoeffNatDegLePred6 h_step_hyp_40776) (ν.core_arithmetic_le_lem_4300 hG)
  have h_step_hyp_14316 : ∀ s : R[X], ψ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [ψ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have h_ne_zero_hyp_1598 : ∀ s : R[X], ψ (C s) = s.comp w := fun s => by
    simp [ψ]
  have h_ne_zero_hyp_992 : ψ h_eq_hyp_9476 = 0 := by
    have h_le_hyp_10960 : C ρ * C ρ' = (1 : R[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_eq_hyp_9476, map_sub, h_step_hyp_14316, h_ne_zero_hyp_1598, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C c)) * h_le_hyp_10960
  have hcomp : (resultant h_eq_hyp_9476 (r.map C) m r.natDegree).comp w = r * ψ b' := by
    have := congrArg ψ hab
    rw [map_add, map_mul, map_mul, h_ne_zero_hyp_992, zero_mul, zero_add, h_step_hyp_14316, h_ne_zero_hyp_1598] at this
    exact this.symm
  refine ⟨C (ψ b') * v, resultant h_eq_hyp_9476 (r.map C) m r.natDegree,
    hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (i := i + 24) (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG h_eq_hyp_188) (hG.up core_arithmetic_eq_lem_15176 (by omega))) (by omega),
    hG.up hD (by omega), ⟨-(C (ψ b') * u), ?_⟩, ?_⟩
  · rw [hcomp, C_mul]
    linear_combination (C (ψ b')) * huv
  · intro k K _ _ _ φ x y hxy h_ne_zero_hyp_604
    have hr0 : r.map φ ≠ 0 := nat_deg_ne_zero_lem_22 φ hE hxy Q h_ne_zero_hyp_604
    have hc0 : φ ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_eq_hyp_9476 (r.map C) m r.natDegree).map φ =
        resultant ((π.map φ).map C - C (C (φ ρ) * X + C (φ c))) ((r.map φ).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_eq_hyp_9476, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact PolynomialRingsNs822.core_arithmetic_ne_zero_of_nat_deg_lem hm (hπ.map _) hr0 natDegree_map_le hc0

theorem PolynomialRingsNs822.nat_deg_le_lem_40 {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} (D : (PolynomialRingsNs822 F H)[X]) (hD : ∀ o, D.map (PolynomialRingsNs822.value_2 o) ≠ 0) :
    ∃ l : (PolynomialRingsNs822 F H)[X], CoreArithmeticNs3932 D.natDegree l D ∧ l.natDegree ≤ D.natDegree := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value_2 o)).natDegree
  obtain ⟨l, hl', hl⟩ := poly_coeff_ne_zero_of_mvpoly_lem
    (fun o => X ^ s o * (C (D.map (value_2 o)).leadingCoeff⁻¹ * (1 : (PolynomialRingsNs822 F H)[X]).map (value_2 o)))
    (D.natDegree + (1 : (PolynomialRingsNs822 F H)[X]).natDegree)
    (fun o => (nat_deg_le_lem_86 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (witt_subspace_prop_lem_82 1 D s)
  refine ⟨l, coeff_mem_lem_72.polynomial_rings_prop_lem_1514 fun o => ?_, by simpa using hl'⟩
  unfold CoreArithmeticNs3932
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (nat_deg_prop_lem_6 (hD o) natDegree_map_le).1

end Arithmetic2.CurveReduction
