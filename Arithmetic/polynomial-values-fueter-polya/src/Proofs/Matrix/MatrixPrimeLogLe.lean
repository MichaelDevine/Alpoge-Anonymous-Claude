module

public import Proofs.Matrix.MatrixDetFinsetEq2
import Proofs.Measure.MeasureIntegrableIntegralDefs

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs4796
open aux_sym_279 aux_sym_10033 AuxStruct26.Sub aux_sym_223
variable {A : aux_sym_279} (ℓ : Nat.Primes)

theorem nnreal_le_lem_45 {z : A.M.F} (hz : A.AuxNs1526 z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.aux_sym_9569 (j * q) (A.aux_sym_2528 ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.aux_sym_9569 (R * q) ((A.pl ℓ).fld_2693 ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [aux_sym_6440.aux_sym_8603]
    · rw [aux_sym_6440.aux_sym_10291 (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.aux_sym_2528 ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.fld_288 ℓ S).1.1
  have lub := ((A.pl ℓ).fld_791 _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, aux_lem_19528 _ _ (mem _),
    aux_sym_4375 _ ((A.pl ℓ).T.aux_sym_7336 _ _ (mem _)) ((A.pl ℓ).T.fld_1412 _ ((A.pl ℓ).fld_2693 _).pt.2)]
  refine le_trans ((aux_sym_4375 _ (mem _) (mem _)).2 ((A.aux_sym_2528 ℓ).mono step)) ?_
  rwa [A.fld_2772]

theorem nnreal_le_lem_22 {z : A.M.F} (hz : A.AuxNs1526 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.aux_sym_2528 ℓ (aux_sym_3244 fun j : Fin e => z.step (R - j))).map (aux_sym_8762 (u, u') e) ≤
      (A.pl ℓ).T.aux_sym_9569 (R * padicValInt ℓ u) ((A.pl ℓ).fld_2693 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine aux_sym_9938 (i := ()) fun j => aux_mem_lem_1645 (a := u ^ (j : ℕ)) (nnreal_le_lem_45 ℓ hz _ R j ?_) _
  rw [finset_lem_87] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.aux_sym_2528 ℓ (z.step (R - j))).1 :=
    aux_iff_lem_77.1 (iff_of_finset_lem_65.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.aux_sym_3447 ℓ _ (A.fld_288 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matrix_mem_lem_7 coord _

variable {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem nnreal_le_lem_75 (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) (e : ℕ) :
    (A.aux_sym_2528 ℓ (E.aux_decl_973 e)).map (aux_sym_8762 p e) ≤ (A.pl ℓ).T.aux_sym_9569 (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).fld_2693 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.aux_decl_973 e ≤ aux_sym_4418 (matrixDef_277 (E.aux_sym_9587 v) e) (aux_sym_3244 fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [aux_sym_4418, eq_of_matrix_lem_456, ← E.cast]
    exact iInf_le _ v
  refine (aux_lem_91 _ ((A.aux_sym_2528 ℓ).mono le)).trans ?_
  rw [eq_of_matrix_lem_125 ℓ (matrix_eq_of_det_lem_5 (E.one v) e), aux_eq_lem_195, of_matrix_lem_360]
  exact nnreal_le_lem_22 ℓ (E.fin v) (aux_ne_zero_lem_900 E hp v) _ _ e

theorem le_of_matrix_lem_169 (d : AuxNs273 A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.AuxNs457 S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.aux_sym_2528 ℓ S).map t ≤ (A.pl ℓ).T.aux_sym_9569 ϑ n.pt.1) :
    ϑ * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) - A.aux_sym_7820 ℓ (aux_sym_4418 t S) n ≤ A.aux_sym_9836 ℓ t S := by
  obtain ⟨pure, rk⟩ := A.fld_288 ℓ (aux_sym_4418 t S)
  have low := aux_le_lem_7345 (φ := 0) pure (aux_mem_lem_1060 ϑ n.pt.2) (h.trans_eq (AuxStruct26.Sub.aux_eq_lem_16223 _).symm)
    (by rw [neg_zero, aux_eq_lem_845 pure.1]; exact A.aux_sym_6195 ℓ t S) (aux_ne_lem_227 ℓ (d.summable t S hS))
  have shift := aux_eq_lem_15594 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, aux_sym_204, (A.pl ℓ).T.aux_sym_7315 (A.aux_sym_6195 ℓ t S), ENNReal.toReal_zero] at low
  rw [aux_sym_7820, aux_sym_9836]
  linarith

theorem nnreal_le_lem_19 (d : AuxNs273 A) (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).aux_sym_181) * padicValInt ℓ (E.u v p) * aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_8762 p e) (E.aux_decl_973 e)) -
      A.aux_sym_7820 ℓ (aux_sym_4418 (aux_sym_8762 p e) (E.aux_decl_973 e)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.aux_sym_9836 ℓ (aux_sym_8762 p e) (E.aux_decl_973 e) := by
  refine le_of_matrix_lem_169 ℓ d (aux_lem_26930 _ E.fin e) ((nnreal_le_lem_75 ℓ E hp v e).trans_eq ?_)
  rw [aux_sym_9762.aux_eq_lem_4658, ← aux_lem_19528 _ _ ((A.pl ℓ).T.fld_1412 _ ((A.pl ℓ).fld_2693 _).pt.2), aux_sym_6440.aux_sym_1080, NNReal.coe_natCast]
  congr 1
  ring

theorem log_le_lem_25 (u : ℤ) (y z : A.M.F) :
    |A.logNnrealDef ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  have h := (A.pl ℓ).dist_le_lem_175 y ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [aux_sym_9762.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, NNReal.coe_natCast] at h
  rw [logNnrealDef, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end AuxNs4796
end aux_sym_4249
