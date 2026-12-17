module
public import Proofs.Matrix.MatrixDetFinsetEq7
import Proofs.Measure.MeasurableMeasureIntegrableDefs4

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
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.fld_2772]
  have hC : ∀ S, P.aux_sym_2528 S ∈ P.T.C Unit := fun S => (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, aux_sym_6440.aux_sym_8603], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_6440.aux_sym_8603]
      split_ifs <;> simp
    · have hs := aux_sym_6440.aux_sym_10291 (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ => ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (aux_sym_4375 (R * q) (P.T.aux_sym_7336 _ _ (hC _)) (P.T.fld_1412 Unit (P.fld_2693 y).pt.2)).2
    (((aux_sym_4375 _ (hC _) (hC _)).2 (P.aux_sym_2528.monotone hle)).trans ((P.fld_791 y hfin).1 ⟨_, rfl⟩))
  rw [← aux_lem_19528 _ _ (hC _)] at h2
  convert h2 using 2
  ring

theorem nnreal_le_lem_22 {z : A.M.F} (hz : A.AuxNs1526 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.aux_sym_2528 ℓ (aux_sym_3244 fun j : Fin e => z.step (R - j))).map (aux_sym_8762 (u, u') e) ≤
      (A.pl ℓ).T.aux_sym_9569 (R * padicValInt ℓ u) ((A.pl ℓ).fld_2693 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have aux_sym_5406 : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n => by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [aux_sym_279.finset_lem_87]
  rintro _ ⟨x, hx, rfl⟩
  refine AuxNs4796.aux_sym_9938 (i := ()) fun j => AuxNs4796.aux_mem_lem_1645 (a := u ^ (j : ℕ)) ?_ _
  have hm := AuxNs4796.matrix_mem_lem_7 (N := A.aux_sym_2528 ℓ (z.step (R - j))) (x := fun _ => x j) (by
    simpa [aux_sym_47, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      iff_of_matrix_lem.1 (iff_of_finset_lem_65.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.aux_sym_3447 ℓ _ (A.fld_288 ℓ _).1.1 _ (pow_ne_zero _ hu), aux_sym_5406] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (nnreal_le_lem_45 ℓ hz (padicValInt ℓ u) R j) hm

variable {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem nnreal_le_lem_75 (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) (e : ℕ) :
    (A.aux_sym_2528 ℓ (E.aux_decl_973 e)).map (aux_sym_8762 p e) ≤ (A.pl ℓ).T.aux_sym_9569 (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).fld_2693 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.aux_decl_973 e ≤
      aux_sym_4418 (matrixDef_277 (E.aux_sym_9587 v) e) (aux_sym_3244 fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [aux_sym_4418, AuxNs4796.eq_of_matrix_lem_456, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (aux_lem_91 _ ((A.aux_sym_2528 ℓ).monotone hG)) ?_
  rw [aux_sym_279.eq_of_matrix_lem_125 ℓ (AuxNs4796.matrix_eq_of_det_lem_5 (E.one v) e), aux_eq_lem_195, of_matrix_lem_360]
  exact nnreal_le_lem_22 ℓ (E.fin v) (AuxNs4796.aux_ne_zero_lem_900 E hp v) _ _ e

theorem le_of_matrix_lem_169 (d : AuxNs273 A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.AuxNs457 S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.aux_sym_2528 ℓ S).map t ≤ (A.pl ℓ).T.aux_sym_9569 ϑ n.pt.1) :
    ϑ * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) - A.aux_sym_7820 ℓ (aux_sym_4418 t S) n ≤ A.aux_sym_9836 ℓ t S := by
  have hP := (A.fld_288 ℓ (aux_sym_4418 t S)).1
  have hX := A.aux_sym_6195 ℓ t S
  have hn := aux_mem_lem_1060 ϑ n.pt.2
  have key := aux_le_lem_7345 hP hn (φ := 0) (by rwa [aux_sym_223.aux_eq_lem_16223])
    (by rwa [neg_zero, aux_eq_lem_845 hP.1]) (aux_sym_279.aux_ne_lem_227 ℓ (d.summable t S hS))
  rw [aux_sym_223.aux_sym_204, (A.pl ℓ).T.aux_sym_7315 hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, aux_eq_lem_15594 hP n.pt.2, (A.fld_288 ℓ _).2] at key
  delta aux_sym_279.aux_sym_7820; rw [aux_sym_279.aux_sym_9836]; linarith

theorem nnreal_le_lem_19 (d : AuxNs273 A) (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).aux_sym_181) * padicValInt ℓ (E.u v p) * aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_8762 p e) (E.aux_decl_973 e)) -
      A.aux_sym_7820 ℓ (aux_sym_4418 (aux_sym_8762 p e) (E.aux_decl_973 e)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.aux_sym_9836 ℓ (aux_sym_8762 p e) (E.aux_decl_973 e) := by
  refine le_of_matrix_lem_169 ℓ d (aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin e) ?_
  rw [(A.pl ℓ).aux_eq_lem_4658, ← aux_lem_19528 _ _ ((A.pl ℓ).T.fld_1412 Unit ((A.pl ℓ).fld_2693 _).pt.2), aux_sym_6440.aux_sym_1080]
  convert nnreal_le_lem_75 ℓ E hp v e using 2
  push_cast
  ring

theorem log_le_lem_25 (u : ℤ) (y z : A.M.F) :
    |A.logNnrealDef ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).dist_le_lem_175 y ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871] at h1
  rw [aux_sym_279.logNnrealDef, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end AuxNs4796
end aux_sym_4249
