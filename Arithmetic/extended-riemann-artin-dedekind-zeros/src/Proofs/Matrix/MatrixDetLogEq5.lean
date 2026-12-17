module
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq23
import Proofs.Prime.PrimeLogFinsupp2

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
  have e := A.of_matrix_lem_71 ℓ (t - t') S
  rw [show aux_decl_255 (t - t') S = S from inf_eq_left.2 (by rwa [aux_eq_lem_103])] at e
  simp only [aux_sym_279.matrixEnnrealNnrealDef_2]
  rw [aux_eq_lem_31 h, aux_eq_lem_31 (inf_eq_left.1 e.symm)]

private theorem eq_of_matrix_lem_263 {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : aux_sym_4418 t' S' ≤ aux_sym_4418 t S) :
    aux_sym_4418 (fromCols t t') (aux_decl_764 S S') = aux_sym_4418 t S := by
  simp only [aux_sym_279.aux_sym_4418, eq_of_matrix_lem_423, AuxStruct26.Sub.matrix_eq_lem_72]
  exact sup_eq_left.2 h

private theorem matrix_eq_lem_81 [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : aux_sym_4418 t' S' ≤ aux_sym_4418 t S) :
    aux_sym_4418 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) = S' := by
  simp only [aux_sym_279.aux_sym_4418, aux_sym_279.aux_decl_255, eq_of_matrix_lem_423, matrix_eq_zero_lem, matrix_eq_lem_6, matrix_lem_72]
  exact inf_eq_left.2 (AuxStruct26.Sub.iff_of_matrix_lem_2.1 h)

theorem matrix_eq_lem_344 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : aux_sym_4418 t' S' ≤ aux_sym_4418 t S) :
    A.matrixEnnrealNnrealDef_2 ℓ t S = A.matrixEnnrealNnrealDef_2 ℓ (fromCols t t') (aux_decl_764 S S') +
      A.matrixEnnrealNnrealDef_2 ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) := by
  simp only [aux_sym_279.matrixEnnrealNnrealDef_2, eq_of_matrix_lem_263 h, matrix_eq_lem_81 h]
  rw [A.of_matrix_lem_71, A.fld_2377, matrix_lem_72, AuxStruct26.Sub.matrix_eq_lem_72, (A.pl ℓ).T.fld_2898]
  have hle : AuxStruct26.Sub.map t (A.aux_sym_2528 ℓ S) ⊔ AuxStruct26.Sub.map t' (A.aux_sym_2528 ℓ S') ≤ A.aux_sym_2528 ℓ (aux_sym_4418 t S) :=
    sup_le (A.aux_sym_6195 ℓ t S) ((A.aux_sym_6195 ℓ t' S').trans ((A.aux_sym_2528 ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem eq_of_matrix_lem_67 {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ t S = A.matrixEnnrealNnrealDef_2 ℓ t' S') :
    A.aux_sym_358 t S = A.aux_sym_358 t' S' := by simp only [aux_sym_279.aux_sym_358, eq_of_matrix_lem_838, h]

theorem eq_zero_of_matrix_lem_4 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ t S = 0) : A.aux_sym_358 t S = 0 := by
  simp [aux_sym_279.aux_sym_358, eq_of_matrix_lem_838, h]

theorem eq_zero_of_matrix_lem_31 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.aux_sym_358 t S = 0 :=
  eq_zero_of_matrix_lem_4 fun ℓ => eq_zero_of_matrix_lem_19 ℓ h S

def aux_decl_1018 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem eq_of_ennreal_nnreal_lem_2 (f g : Nat.Primes → ℝ≥0∞) : aux_decl_1018 (fun ℓ => f ℓ + g ℓ) = aux_decl_1018 f + aux_decl_1018 g := by
  simp only [aux_decl_1018, mul_add, ENNReal.tsum_add]

theorem eq_of_matrix_lem_487 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.auxDef_10820 t S = aux_decl_1018 fun ℓ => A.matrixEnnrealNnrealDef_2 ℓ t S := rfl

theorem log_ennreal_eq_lem (q : ℤ) : aux_decl_1018 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hs := log_lem q
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    hs.summable]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_le_lem_10 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| :=
  Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q

variable (d : AuxNs273 A)
include d

theorem aux_lem_14930 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.aux_sym_358 t S + A.aux_sym_358 t' S' = (aux_decl_1018 fun ℓ => A.matrixEnnrealNnrealDef_2 ℓ t S + A.matrixEnnrealNnrealDef_2 ℓ t' S').toReal := by
  have e : (aux_decl_1018 fun ℓ => A.matrixEnnrealNnrealDef_2 ℓ t S + A.matrixEnnrealNnrealDef_2 ℓ t' S') = A.auxDef_10820 t S + A.auxDef_10820 t' S' :=
    eq_of_ennreal_nnreal_lem_2 _ _
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), aux_eq_lem_10292 (d.summable t S hS),
    aux_eq_lem_10292 (d.summable t' S' hS')]

theorem eq_of_matrix_lem_63 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.AuxNs457 X) (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ u X = A.matrixEnnrealNnrealDef_2 ℓ t S + A.matrixEnnrealNnrealDef_2 ℓ t' S') : A.aux_sym_358 u X = A.aux_sym_358 t S + A.aux_sym_358 t' S' := by
  rw [aux_lem_14930 d hS hS', aux_eq_lem_10292 (d.summable u X hX), eq_of_matrix_lem_487]
  simp only [h]

theorem log_eq_of_matrix_lem (hS : A.AuxNs457 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.aux_sym_358 (q • t) S = A.aux_sym_358 t S + aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (log_le_lem_10 q)
  rw [aux_eq_lem_10292 (d.summable (q • t) S hS), log_ennreal_eq_of_matrix_lem_2 hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, aux_eq_lem_10292 (d.summable t S hS)]

theorem det_log_eq_of_matrix_lem [DecidableEq κ] (hS : A.AuxNs457 S) {t : Matrix κ ι ℤ} (ht : aux_sym_4418 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.aux_sym_358 (p * t) S = A.aux_sym_358 t S + Real.log |(p.det : ℝ)| := by
  have e : (aux_decl_1018 fun ℓ => A.matrixEnnrealNnrealDef_2 ℓ (p * t) S) = A.auxDef_10820 t S + ENNReal.ofReal (Real.log |(p.det : ℝ)|) := by
    rw [eq_of_matrix_lem_487, ← log_ennreal_eq_lem, ← eq_of_ennreal_nnreal_lem_2]
    exact congrArg aux_decl_1018 (funext fun ℓ => det_eq_of_matrix_lem_5 ℓ hp ht)
  rw [aux_eq_lem_10292 (d.summable (p * t) S hS), eq_of_matrix_lem_487, e, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_le_lem_10 _), aux_eq_lem_10292 (d.summable t S hS)]

theorem aux_lem_18931 (hS : A.AuxNs457 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.aux_sym_358 (s * t) S + A.aux_sym_358 t (aux_decl_255 (s * t) S) = A.aux_sym_358 s (aux_sym_4418 t S) + A.aux_sym_358 t S := by
  have loc : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ (s * t) S + A.matrixEnnrealNnrealDef_2 ℓ t (aux_decl_255 (s * t) S) =
      A.matrixEnnrealNnrealDef_2 ℓ s (aux_sym_4418 t S) + A.matrixEnnrealNnrealDef_2 ℓ t S := fun ℓ => by
    rw [← of_matrix_lem_37 ℓ s t S, ← eq_of_matrix_lem_233]
    rfl
  rw [aux_lem_14930 d hS (of_matrix_lem_368 _ hS), aux_lem_14930 d (of_matrix_lem_316 _ hS) hS]
  simp only [loc]

theorem aux_eq_lem_12039 (hS : A.AuxNs457 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 S (q • t) = d.aux_sym_10069 S t + aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold AuxNs273.aux_sym_10069
  rw [aux_lem_24248 hq' (eq_of_matrix_lem_299 q t) S, aux_lem_578 hq' (eq_of_matrix_lem_299 q t) S, log_eq_of_matrix_lem d hS hq t]
  ring

theorem aux_eq_lem_13753 {t t' : Matrix κ ι ℤ} (h : S ≤ aux_sym_254 (aux_sym_9362 ℚ t - aux_sym_9362 ℚ t') ⊥) : d.aux_sym_10069 S t = d.aux_sym_10069 S t' := by
  unfold AuxNs273.aux_sym_10069
  rw [show aux_decl_255 t S = aux_decl_255 t' S from aux_eq_lem_6030 h, show aux_sym_4418 t S = aux_sym_4418 t' S from aux_eq_lem_31 h,
    eq_of_matrix_lem_67 fun ℓ => eq_of_matrix_lem_614 ℓ h]

theorem eq_zero_of_matrix_lem_6 {t : Matrix κ ι ℤ} (h : aux_sym_4418 t S = ⊥) : d.aux_sym_10069 S t = 0 := by
  have hk : aux_decl_255 t S = S := inf_eq_left.2 (AuxStruct26.Sub.iff_of_matrix_lem_2.1 h.le)
  have ht : A.aux_sym_358 t S = 0 := eq_zero_of_matrix_lem_4 fun ℓ =>
    (A.pl ℓ).T.aux_sym_7315 (((congrArg (A.aux_sym_2528 ℓ) h).trans (aux_eq_lem_7196 ℓ)).le.trans bot_le)
  unfold AuxNs273.aux_sym_10069
  rw [hk, h, ht, aux_lem_32774 d]
  ring

theorem eq_of_matrix_lem_818 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.aux_sym_10069 S t = d.deg S - d.deg (aux_sym_4418 t S) := by
  have hk : aux_decl_255 t S = ⊥ := by
    simp only [aux_sym_279.aux_decl_255, AuxStruct26.Sub.eq_of_matrix_lem_11 (s := aux_sym_9362 ℚ s) (by rw [← eq_of_matrix_lem_2, h, matrix_eq_lem_6]), inf_bot_eq]
  unfold AuxNs273.aux_sym_10069
  rw [hk, aux_lem_32774 d, eq_zero_of_matrix_lem_31 h]
  ring

theorem eq_of_matrix_lem_28 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.aux_sym_10069 (aux_decl_764 S S') (fromBlocks t 0 0 t') = d.aux_sym_10069 S t + d.aux_sym_10069 S' t' := by
  unfold AuxNs273.aux_sym_10069
  simp only [aux_sym_279.aux_decl_255, aux_sym_279.aux_sym_4418, eq_of_matrix_lem_925, eq_of_matrix_lem_545, AuxStruct26.Sub.matrix_eq_lem_95]
  rw [d.aux_sym_6126 _ _ hS hS', d.aux_sym_6126 _ _ (of_matrix_lem_368 _ hS) (of_matrix_lem_368 _ hS'),
    d.aux_sym_6126 _ _ (of_matrix_lem_316 _ hS) (of_matrix_lem_316 _ hS'),
    eq_of_matrix_lem_63 d (aux_lem_33532 hS hS') hS hS' fun ℓ => matrix_eq_lem_135 ℓ t t' S S']
  ring

theorem eq_of_matrix_lem_847 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 (aux_decl_290 e S) (t.submatrix f.symm e.symm) = d.aux_sym_10069 S t := by
  unfold AuxNs273.aux_sym_10069
  rw [show aux_decl_255 (t.submatrix f.symm e.symm) (aux_decl_290 e S) = aux_decl_290 e (aux_decl_255 t S) from eq_of_matrix_lem_257 e f (aux_sym_9362 ℚ t) S,
    show aux_sym_4418 (t.submatrix f.symm e.symm) (aux_decl_290 e S) = aux_decl_290 f (aux_sym_4418 t S) from eq_of_matrix_lem_389 e f (aux_sym_9362 ℚ t) S,
    d.reindex e S hS, d.reindex e _ (of_matrix_lem_368 t hS), d.reindex f _ (of_matrix_lem_316 _ hS),
    eq_of_matrix_lem_67 fun ℓ => eq_of_matrix_lem_39 ℓ e f t S]

theorem eq_of_matrix_lem_618 (g : aux_sym_4202 aux_sym_247) (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 ((A.act.hom g).app ι S) t = d.aux_sym_10069 S t := by
  have hk : aux_decl_255 t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (aux_decl_255 t S) := by
    simp only [aux_sym_279.aux_decl_255, AuxStruct26.Hom.aux_eq_lem_2067, AuxStruct26.Hom.matrix_fld_24, AuxStruct26.Hom.aux_sym_7875]
  have hi : aux_sym_4418 t ((A.act.hom g).app ι S) = (A.act.hom g).app κ (aux_sym_4418 t S) :=
    ((A.act.hom g).aux_sym_2216 _ S).symm
  unfold AuxNs273.aux_sym_10069
  rw [hk, hi, d.act g S hS, d.act g _ (of_matrix_lem_368 t hS), d.act g _ (of_matrix_lem_316 _ hS),
    eq_of_matrix_lem_67 fun ℓ => eq_of_matrix_lem_625 ℓ g t S]

theorem det_log_eq_of_matrix_lem_2 [DecidableEq κ] (hS : A.AuxNs457 S) {t : Matrix κ ι ℤ} (ht : aux_sym_4418 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.aux_sym_10069 S (p * t) = d.aux_sym_10069 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (aux_sym_9362 ℚ p).det := by
    rw [show (aux_sym_9362 ℚ p).det = (p.det : ℚ) from ((Int.castRingHom ℚ).map_det p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hk : aux_decl_255 (p * t) S = aux_decl_255 t S := by
    simp only [aux_sym_279.aux_decl_255, eq_of_matrix_lem_2, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_11 (Matrix.nonsing_inv_mul _ hu)]
  have hi : aux_sym_4418 (p * t) S = aux_sym_4418 t S := by
    rw [aux_eq_lem_5628, ht]
    exact AuxStruct26.Sub.eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hu)
  unfold AuxNs273.aux_sym_10069
  rw [hk, hi, det_log_eq_of_matrix_lem d hS ht hp]
  ring

theorem eq_of_matrix_lem_767 (hS : A.AuxNs457 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.aux_sym_10069 S (s * t) + d.aux_sym_10069 (aux_decl_255 (s * t) S) t = d.aux_sym_10069 S t + d.aux_sym_10069 (aux_sym_4418 t S) s := by
  unfold AuxNs273.aux_sym_10069
  rw [of_matrix_lem_255, eq_of_matrix_lem_233, aux_eq_lem_5628]
  linarith [aux_lem_18931 d hS s t]

theorem matrix_eq_lem_243 [DecidableEq ι'] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : aux_sym_4418 t' S' ≤ aux_sym_4418 t S) :
    d.aux_sym_10069 (aux_decl_764 S S') (fromCols t t') = d.aux_sym_10069 S t -
      d.aux_sym_10069 (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have h_step_3248 : aux_decl_255 (fromCols (0 : Matrix ι' ι ℤ) 1) (aux_decl_255 (fromCols t t') (aux_decl_764 S S')) = aux_decl_764 (aux_decl_255 t S) ⊥ := by
    simp only [aux_sym_279.aux_decl_255, eq_of_matrix_lem_423, matrix_eq_zero_lem, matrix_eq_lem_6, matrix_lem_32]
  have e := eq_of_matrix_lem_63 d hS (aux_lem_33532 hS hS') (of_matrix_lem_368 _ (aux_lem_33532 hS hS')) fun ℓ => matrix_eq_lem_344 ℓ h
  unfold AuxNs273.aux_sym_10069
  rw [h_step_3248, eq_of_matrix_lem_263 h, matrix_eq_lem_81 h, d.aux_sym_6126 _ _ hS hS', d.aux_sym_6126 _ _ (of_matrix_lem_368 t hS) (aux_sym_9692), aux_lem_32774 d]
  linarith

end AuxNs5324
end aux_sym_4249
