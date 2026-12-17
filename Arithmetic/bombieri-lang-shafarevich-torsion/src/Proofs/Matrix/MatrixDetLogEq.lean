module

public import Proofs.Matrix.MatrixSubmoduleFinsetEq3
import Proofs.Prime.PrimeLogFinsupp

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs5324
open aux_sym_279 AuxStruct26.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : aux_sym_279} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem eq_of_matrix_lem_614 (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ aux_sym_254 (aux_sym_9362 ℚ t - aux_sym_9362 ℚ t') ⊥) :
    A.matrixEnnrealNnrealDef_2 ℓ t S = A.matrixEnnrealNnrealDef_2 ℓ t' S := by
  have h_step_36098 : A.aux_sym_2528 ℓ S ≤ aux_sym_254 (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← aux_eq_lem_103, of_matrix_lem_71]
    exact inf_le_right
  rw [matrixEnnrealNnrealDef_2, matrixEnnrealNnrealDef_2, aux_eq_lem_31 h, aux_eq_lem_31 h_step_36098]

theorem matrix_eq_lem_344 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : aux_sym_4418 t' S' ≤ aux_sym_4418 t S) :
    A.matrixEnnrealNnrealDef_2 ℓ t S = A.matrixEnnrealNnrealDef_2 ℓ (fromCols t t') (aux_decl_764 S S') +
      A.matrixEnnrealNnrealDef_2 ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) := by
  have hle : (A.aux_sym_2528 ℓ S).map t ⊔ (A.aux_sym_2528 ℓ S').map t' ≤ A.aux_sym_2528 ℓ (aux_sym_4418 t S) :=
    sup_le (A.aux_sym_6195 ℓ t S) ((A.aux_sym_6195 ℓ t' S').trans ((A.aux_sym_2528 ℓ).monotone h))
  have h_step_23906 := matrix_lem_72 S S' (aux_sym_9362 ℚ t) (aux_sym_9362 ℚ t')
  rw [inf_eq_left.2 (iff_of_matrix_lem_2.1 h)] at h_step_23906
  rw [matrixEnnrealNnrealDef_2, matrixEnnrealNnrealDef_2, matrixEnnrealNnrealDef_2, of_matrix_lem_71, A.fld_2377, matrix_lem_72, aux_decl_255, eq_of_matrix_lem_423, eq_of_matrix_lem_423, matrix_eq_zero_lem,
    matrix_eq_lem_6, h_step_23906, (A.pl ℓ).T.fld_2898, ← AuxStruct318.eq_of_matrix_lem_12, matrix_eq_lem_72, matrix_eq_lem_72, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, AuxStruct318.aux_eq_lem_3497]

theorem eq_of_matrix_lem_67 {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ t S = A.matrixEnnrealNnrealDef_2 ℓ t' S') :
    A.aux_sym_358 t S = A.aux_sym_358 t' S' := by simp only [aux_sym_358, eq_of_matrix_lem_838, h]

theorem eq_zero_of_matrix_lem_4 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ t S = 0) : A.aux_sym_358 t S = 0 := by
  simp [aux_sym_358, eq_of_matrix_lem_838, h]

theorem eq_zero_of_matrix_lem_31 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.aux_sym_358 t S = 0 :=
  eq_zero_of_matrix_lem_4 fun ℓ => eq_zero_of_matrix_lem_19 ℓ h S

def aux_decl_1018 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem eq_of_ennreal_nnreal_lem_2 (f g : Nat.Primes → ℝ≥0∞) : aux_decl_1018 (fun ℓ => f ℓ + g ℓ) = aux_decl_1018 f + aux_decl_1018 g := by
  simp only [aux_decl_1018, mul_add, ENNReal.tsum_add]

theorem eq_of_matrix_lem_487 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.auxDef_10820 t S = aux_decl_1018 fun ℓ => A.matrixEnnrealNnrealDef_2 ℓ t S := rfl

theorem log_ennreal_eq_lem (q : ℤ) : aux_decl_1018 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := log_lem q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_le_lem_10 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : AuxNs273 A)
include d

theorem aux_lem_14930 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.aux_sym_358 t S + A.aux_sym_358 t' S' = (aux_decl_1018 fun ℓ => A.matrixEnnrealNnrealDef_2 ℓ t S + A.matrixEnnrealNnrealDef_2 ℓ t' S').toReal := by
  rw [eq_of_ennreal_nnreal_lem_2, aux_eq_lem_10292 (d.summable t S hS), aux_eq_lem_10292 (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), eq_of_matrix_lem_487, eq_of_matrix_lem_487]

theorem eq_of_matrix_lem_63 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.AuxNs457 X) (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ u X = A.matrixEnnrealNnrealDef_2 ℓ t S + A.matrixEnnrealNnrealDef_2 ℓ t' S') : A.aux_sym_358 u X = A.aux_sym_358 t S + A.aux_sym_358 t' S' := by
  rw [aux_lem_14930 d hS hS', aux_eq_lem_10292 (d.summable u X hX), eq_of_matrix_lem_487, funext h]

theorem log_eq_of_matrix_lem (hS : A.AuxNs457 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.aux_sym_358 (q • t) S = A.aux_sym_358 t S + aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)| := by
  rw [aux_eq_lem_10292 (d.summable _ S hS), aux_eq_lem_10292 (d.summable t S hS), log_ennreal_eq_of_matrix_lem_2 hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (aux_sym_3844.aux_le_lem_9167 _) (log_le_lem_10 q))]

theorem det_log_eq_of_matrix_lem [DecidableEq κ] (hS : A.AuxNs457 S) {t : Matrix κ ι ℤ} (ht : aux_sym_4418 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.aux_sym_358 (p * t) S = A.aux_sym_358 t S + Real.log |(p.det : ℝ)| := by
  rw [aux_eq_lem_10292 (d.summable _ S hS), aux_eq_lem_10292 (d.summable t S hS), eq_of_matrix_lem_487, funext fun ℓ => det_eq_of_matrix_lem_5 ℓ hp ht,
    eq_of_ennreal_nnreal_lem_2, log_ennreal_eq_lem, ← eq_of_matrix_lem_487, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_le_lem_10 _)]

theorem aux_lem_18931 (hS : A.AuxNs457 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.aux_sym_358 (s * t) S + A.aux_sym_358 t (aux_decl_255 (s * t) S) = A.aux_sym_358 s (aux_sym_4418 t S) + A.aux_sym_358 t S := by
  rw [aux_lem_14930 d hS (of_matrix_lem_368 _ hS), aux_lem_14930 d (of_matrix_lem_316 _ hS) hS]
  refine congrArg (fun f => (aux_decl_1018 f).toReal) (funext fun ℓ => ?_)
  rw [← of_matrix_lem_37, ← eq_of_matrix_lem_233]
  rfl

theorem aux_eq_lem_12039 (hS : A.AuxNs457 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 S (q • t) = d.aux_sym_10069 S t + aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [AuxNs273.aux_sym_10069, AuxNs273.aux_sym_10069, log_eq_of_matrix_lem d hS hq, aux_lem_24248 hq' (eq_of_matrix_lem_299 q t), aux_lem_578 hq' (eq_of_matrix_lem_299 q t), add_assoc]

theorem aux_eq_lem_13753 {t t' : Matrix κ ι ℤ} (h : S ≤ aux_sym_254 (aux_sym_9362 ℚ t - aux_sym_9362 ℚ t') ⊥) : d.aux_sym_10069 S t = d.aux_sym_10069 S t' := by
  rw [AuxNs273.aux_sym_10069, AuxNs273.aux_sym_10069, eq_of_matrix_lem_67 fun ℓ => eq_of_matrix_lem_614 ℓ h, aux_decl_255, aux_eq_lem_6030 h, aux_sym_4418, aux_eq_lem_31 h]

theorem eq_zero_of_matrix_lem_6 {t : Matrix κ ι ℤ} (h : aux_sym_4418 t S = ⊥) : d.aux_sym_10069 S t = 0 := by
  have aux_sym_5181 : aux_decl_255 t S = S := inf_eq_left.2 (iff_of_matrix_lem_2.1 h.le)
  have h_step_13495 : A.aux_sym_358 t S = 0 := eq_zero_of_matrix_lem_4 fun ℓ => (A.pl ℓ).T.aux_sym_7315 (by
    rw [show S.map (aux_sym_9362 ℚ t) = ⊥ from h, aux_eq_lem_7196]
    exact bot_le)
  rw [AuxNs273.aux_sym_10069, aux_sym_5181, h, h_step_13495, aux_lem_32774]
  ring

theorem eq_of_matrix_lem_818 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.aux_sym_10069 S t = d.deg S - d.deg (aux_sym_4418 t S) := by
  have h' : aux_sym_9362 ℚ s * aux_sym_9362 ℚ t = 1 := by rw [← eq_of_matrix_lem_2, h, matrix_eq_lem_6]
  rw [AuxNs273.aux_sym_10069, eq_zero_of_matrix_lem_31 h, aux_decl_255, eq_of_matrix_lem_11 h', inf_bot_eq, aux_lem_32774, sub_zero, add_zero]

theorem eq_of_matrix_lem_28 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.aux_sym_10069 (aux_decl_764 S S') (fromBlocks t 0 0 t') = d.aux_sym_10069 S t + d.aux_sym_10069 S' t' := by
  rw [AuxNs273.aux_sym_10069, eq_of_matrix_lem_63 d (aux_lem_33532 hS hS') hS hS' fun ℓ => matrix_eq_lem_135 ℓ t t' S S', aux_decl_255, aux_sym_4418,
    eq_of_matrix_lem_925, eq_of_matrix_lem_545, matrix_eq_lem_95, d.aux_sym_6126 _ _ hS hS', d.aux_sym_6126 _ _ (of_matrix_lem_368 t hS) (of_matrix_lem_368 t' hS'),
    d.aux_sym_6126 _ _ (of_matrix_lem_316 _ hS) (of_matrix_lem_316 _ hS'), AuxNs273.aux_sym_10069, AuxNs273.aux_sym_10069]
  ring

theorem eq_of_matrix_lem_847 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 (aux_decl_290 e S) (t.submatrix f.symm e.symm) = d.aux_sym_10069 S t := by
  have cast : aux_sym_9362 ℚ (t.submatrix f.symm e.symm) = (aux_sym_9362 ℚ t).submatrix f.symm e.symm := rfl
  rw [AuxNs273.aux_sym_10069, eq_of_matrix_lem_67 fun ℓ => eq_of_matrix_lem_39 ℓ e f t S, aux_decl_255, aux_sym_4418, cast, eq_of_matrix_lem_257, eq_of_matrix_lem_389, d.reindex e _ hS,
    d.reindex e _ (of_matrix_lem_368 t hS), d.reindex f _ (of_matrix_lem_316 _ hS), AuxNs273.aux_sym_10069]

theorem eq_of_matrix_lem_618 (g : aux_sym_4202 aux_sym_247) (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 ((A.act.hom g).app ι S) t = d.aux_sym_10069 S t := by
  have aux_sym_5181 : aux_decl_255 t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (aux_decl_255 t S) := by
    rw [AuxStruct26.Hom.aux_eq_lem_2067, (A.act.hom g).matrix_fld_24, AuxStruct26.Hom.aux_sym_7875]
  rw [AuxNs273.aux_sym_10069, eq_of_matrix_lem_67 fun ℓ => eq_of_matrix_lem_625 ℓ g t S, aux_sym_5181, aux_sym_4418, ← (A.act.hom g).aux_sym_2216, d.act g _ hS,
    d.act g _ (of_matrix_lem_368 t hS), d.act g _ (of_matrix_lem_316 _ hS), AuxNs273.aux_sym_10069]

theorem det_log_eq_of_matrix_lem_2 [DecidableEq κ] (hS : A.AuxNs457 S) {t : Matrix κ ι ℤ} (ht : aux_sym_4418 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.aux_sym_10069 S (p * t) = d.aux_sym_10069 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (aux_sym_9362 ℚ p).det := by
    rw [aux_sym_9362, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have h_step_5657 : aux_sym_4418 (p * t) S = aux_sym_4418 t S := by
    rw [aux_eq_lem_5628, ht]
    exact AuxStruct26.Sub.eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hu)
  have aux_sym_5181 : aux_decl_255 (p * t) S = aux_decl_255 t S := by
    rw [aux_decl_255, eq_of_matrix_lem_2, ← aux_eq_lem_255, eq_of_matrix_lem_11 (Matrix.nonsing_inv_mul _ hu)]
  rw [AuxNs273.aux_sym_10069, h_step_5657, aux_sym_5181, det_log_eq_of_matrix_lem d hS ht hp, AuxNs273.aux_sym_10069, add_assoc]

theorem eq_of_matrix_lem_767 (hS : A.AuxNs457 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 S (s * t) + d.aux_sym_10069 (aux_decl_255 (s * t) S) t = d.aux_sym_10069 S t + d.aux_sym_10069 (aux_sym_4418 t S) s := by
  have := aux_lem_18931 d hS s t
  simp only [AuxNs273.aux_sym_10069, of_matrix_lem_255, eq_of_matrix_lem_233, aux_eq_lem_5628]
  linarith

theorem matrix_eq_lem_243 [DecidableEq ι'] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : aux_sym_4418 t' S' ≤ aux_sym_4418 t S) :
    d.aux_sym_10069 (aux_decl_764 S S') (fromCols t t') = d.aux_sym_10069 S t -
      d.aux_sym_10069 (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := aux_lem_33532 hS hS'
  have h_step_13495 := eq_of_matrix_lem_63 d hS hX (of_matrix_lem_368 _ hX) fun ℓ => matrix_eq_lem_344 ℓ h
  have h_step_5657 : aux_sym_4418 (fromCols t t') (aux_decl_764 S S') = aux_sym_4418 t S := by
    rw [aux_sym_4418, eq_of_matrix_lem_423, matrix_eq_lem_72, sup_eq_left.2 h]
  have h_step_23906 : aux_sym_4418 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) = S' := by
    rw [aux_sym_4418, aux_decl_255, eq_of_matrix_lem_423, eq_of_matrix_lem_423, matrix_eq_zero_lem, matrix_eq_lem_6, matrix_lem_72]
    exact inf_eq_left.2 (iff_of_matrix_lem_2.1 h)
  have aux_sym_5181 : aux_decl_255 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) =
      aux_decl_764 (aux_decl_255 t S) ⊥ := by
    rw [aux_decl_255, aux_decl_255, eq_of_matrix_lem_423, eq_of_matrix_lem_423, matrix_eq_zero_lem, matrix_eq_lem_6, matrix_lem_32]
  simp only [AuxNs273.aux_sym_10069, h_step_5657, h_step_23906, aux_sym_5181]
  rw [d.aux_sym_6126 _ _ hS hS', d.aux_sym_6126 _ _ (of_matrix_lem_368 t hS) aux_sym_9692, aux_lem_32774]
  linarith

end AuxNs5324
end aux_sym_4249
