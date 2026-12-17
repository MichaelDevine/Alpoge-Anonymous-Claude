module

public import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Matrix.MatrixDetEnnrealEq
import Proofs.Prime.PrimeLogFinsupp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable {A : aux_sym_279} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open AuxStruct26 AuxStruct26.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem matrix_eq_lem_6 [DecidableEq ι] : aux_sym_9362 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem eq_of_matrix_lem_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem aux_eq_lem_15505 (f : κ → ι) : aux_sym_9362 R (matrixDef_26 ℤ f) = matrixDef_26 R f := eq_of_ring_hom_lem_13 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem matrix_eq_lem_125 (f : κ → ι) : aux_sym_9362 R (matrixDef_26 ℤ f).transpose = (matrixDef_26 R f).transpose := by
  rw [← aux_eq_lem_15505 R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem aux_eq_lem_15409 (e : ι ≃ κ) : aux_sym_2775 R e = matrixDef_26 R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [aux_sym_2775, matrixDef_26, h, e.eq_symm_apply]
end Cast
private theorem aux_eq_lem_5628 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (s * t) S = aux_sym_4418 s (aux_sym_4418 t S) := by
  rw [aux_sym_4418, eq_of_matrix_lem_2, ← Sub.aux_eq_lem_195]
private theorem aux_eq_lem_5026 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (U : ι → M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 U = Finset.univ.inf fun j => (U j).aux_sym_254 (matrixDef_26 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem aux_lem_276 (S : A.M.Sub ι) : (A.pl ℓ).T.AuxNs94 (A.aux_sym_2528 ℓ S) := (A.fld_288 ℓ S).1
private theorem aux_sym_5596 (S : A.M.Sub ι) : A.aux_sym_2528 ℓ S ∈ (A.pl ℓ).T.C ι := (aux_lem_276 ℓ S).1
private theorem aux_le_lem_8866 (S : A.M.Sub ι) : A.aux_sym_2528 ℓ S ≤ (A.pl ℓ).T.o.pow ι := (aux_lem_276 ℓ S).2.1
theorem aux_eq_lem_9487 : A.aux_sym_2528 ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  AuxNs2181.aux_eq_lem_7948 (aux_lem_276 ℓ ⊤) AuxNs2181.aux_lem_29874 (aux_le_lem_8866 ℓ ⊤) (by
    rw [(A.fld_288 ℓ ⊤).2, AuxNs2181.card_eq_lem_178, aux_sym_3844.aux_eq_lem_930, A.mass, mul_one])
theorem aux_eq_lem_7196 : A.aux_sym_2528 ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (AuxNs2181.aux_eq_lem_7948 AuxNs2181.aux_lem_25738 (aux_lem_276 ℓ ⊥) bot_le (by rw [(A.fld_288 ℓ ⊥).2, AuxNs2181.aux_eq_zero_lem_1615, aux_sym_3844.aux_eq_zero_lem_1398])).symm
theorem aux_eq_lem_9675 (S S' : A.M.Sub ι) : A.aux_sym_2528 ℓ (S ⊓ S') = A.aux_sym_2528 ℓ S ⊓ A.aux_sym_2528 ℓ S' := by
  classical
  simpa only [matrix_eq_lem_6, aux_lem_27450] using A.aux_sym_4424 ℓ 1 S S'
theorem of_matrix_lem_71 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.aux_sym_2528 ℓ (aux_decl_255 t S) = A.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
  rw [A.aux_sym_4424, aux_eq_lem_7196]
private theorem of_matrix_finset_lem_6 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.aux_sym_2528 ℓ (s.inf fun j => (S j).aux_sym_254 (aux_sym_9362 ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.aux_sym_2528 ℓ (S j)).aux_sym_254 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_lem_9487 ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.aux_sym_4424, ih, inf_assoc, inf_comm (s.inf _)]
theorem aux_eq_lem_6194 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.aux_sym_2528 ℓ (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = AuxStruct26.Sub.aux_decl_151 fun j => A.aux_sym_2528 ℓ (S j) := by
  have h := of_matrix_finset_lem_6 ℓ Finset.univ (fun j => matrixDef_26 ℤ fun i : ι => (i, j)) S
  simp only [aux_eq_lem_15505, ← finset_eq_lem_34] at h
  rw [h, inf_eq_right]
  exact fun x hx => aux_lem_614.2 fun p => aux_lem_614.1 (aux_le_lem_8866 ℓ (S p.2) (aux_sym_46.1 hx p.2)) p.1
open Classical in
theorem finset_lem_87 (U : ι → A.M.Sub Unit) : A.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_3244 U) =
    Finset.univ.inf fun j => (A.aux_sym_2528 ℓ (U j)).aux_sym_254 fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := of_matrix_finset_lem_6 ℓ Finset.univ (fun j : ι => matrixDef_26 ℤ fun _ : Unit => j) U
  simp only [aux_eq_lem_15505] at h
  rw [aux_eq_lem_5026, h]
  refine inf_eq_right.2 fun x hx => aux_lem_614.2 fun j => ?_
  have := aux_le_lem_8866 ℓ (U j) (aux_iff_lem_77.1 (iff_of_finset_lem_65.1 hx j (Finset.mem_univ j)))
  rwa [aux_eq_lem_16223] at this
theorem eq_of_matrix_lem_125 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.aux_sym_2528 ℓ (aux_sym_4418 t S) = (A.aux_sym_2528 ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.aux_sym_6195 ℓ t S)
  have h' : aux_sym_9362 ℚ s * aux_sym_9362 ℚ t = 1 := by rw [← eq_of_matrix_lem_2, h, matrix_eq_lem_6]
  have e : (1 - aux_sym_9362 ℚ t * aux_sym_9362 ℚ s) = aux_sym_9362 ℚ (1 - t * s) := by
    rw [← eq_of_matrix_lem_2, ← matrix_eq_lem_6 ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [aux_sym_4418, aux_eq_lem_11470 h', aux_eq_lem_11470 h, A.aux_sym_4424, e, ← top_inf_eq (Sub.aux_sym_254 _ ⊥), of_matrix_lem_71]
  exact inf_le_inf_right _ inf_le_right
theorem ennreal_of_matrix_lem_3 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ S).map t) ((A.pl ℓ).T.aux_sym_9569 ϑ ((A.aux_sym_2528 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S)) := by
  have e := AuxNs2181.ennreal_of_matrix_lem t (aux_lem_276 ℓ S) (of_matrix_lem_71 ℓ t S ▸ aux_lem_276 ℓ (aux_decl_255 t S)) h
  rw [← of_matrix_lem_71, (A.fld_288 ℓ S).2, (A.fld_288 ℓ _).2, aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _)) (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem det_eq_of_matrix_lem_5 [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : aux_sym_4418 t S = ⊤) :
    A.matrixEnnrealNnrealDef_2 ℓ (p * t) S = A.matrixEnnrealNnrealDef_2 ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (aux_sym_9362 ℚ p).det := by
    rw [aux_sym_9362, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : aux_sym_4418 (p * t) S = ⊤ := by
    rw [aux_eq_lem_5628, hS]
    exact Sub.eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.aux_sym_2528 ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.aux_sym_6195 ℓ t S).trans (aux_le_lem_8866 ℓ _)
  unfold aux_sym_4418 at hS hS'
  rw [matrixEnnrealNnrealDef_2, matrixEnnrealNnrealDef_2, hS, hS', aux_eq_lem_9487, ← Sub.aux_eq_lem_195,
    AuxNs2181.of_matrix_det_lem_5 A ℓ hp ((A.pl ℓ).T.matrix_fld_28 t _ (aux_sym_5596 ℓ S)) hle, AuxNs2181.det_of_matrix_lem_15 A ℓ hp, add_comm]

theorem eq_zero_of_matrix_lem_19 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ t S = 0 := 
  (A.pl ℓ).T.aux_sym_7315 (eq_of_matrix_lem_125 ℓ h S).le
theorem of_matrix_lem_37 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (s * t) S + (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (aux_decl_255 s (aux_sym_4418 t S))) ((A.aux_sym_2528 ℓ (aux_decl_255 (s * t) S)).map t) =
      A.matrixEnnrealNnrealDef_2 ℓ s (aux_sym_4418 t S) + A.matrixEnnrealNnrealDef_2 ℓ t S := by
  have hXY : (A.aux_sym_2528 ℓ S).map t ≤ A.aux_sym_2528 ℓ (aux_sym_4418 t S) := A.aux_sym_6195 ℓ t S
  have hK : A.aux_sym_2528 ℓ (aux_sym_4418 t S) ⊓ Sub.aux_sym_254 s ⊥ ⊓ (A.aux_sym_2528 ℓ S).map t = (A.aux_sym_2528 ℓ S ⊓ Sub.aux_sym_254 (s * t) ⊥).map t := by
    rw [← Sub.aux_eq_lem_255, eq_of_matrix_lem_378, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.matrixEnnrealNnrealDef_2 ℓ (s * t) S = A.matrixEnnrealNnrealDef_2 ℓ s (aux_sym_4418 t S) +
      (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ (aux_sym_4418 t S)).map s) (((A.aux_sym_2528 ℓ S).map t).map s) := by
    rw [matrixEnnrealNnrealDef_2, eq_of_matrix_lem_2, ← Sub.aux_eq_lem_195, ← Sub.aux_eq_lem_195]
    exact (A.pl ℓ).T.rel_add (Sub.aux_lem_91 s hXY) (A.aux_sym_6195 ℓ s (aux_sym_4418 t S))
  have h₂ := (A.pl ℓ).T.eq_of_matrix_lem_835 s hXY
  rw [← (A.pl ℓ).T.fld_2898 (_ ⊓ _), hK] at h₂
  rw [h₁, of_matrix_lem_71, of_matrix_lem_71, add_assoc, ← h₂]
  rfl
theorem le_of_matrix_lem_185 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (s * t) S ≤ A.matrixEnnrealNnrealDef_2 ℓ s (aux_sym_4418 t S) + A.matrixEnnrealNnrealDef_2 ℓ t S := 
  le_self_add.trans (of_matrix_lem_37 ℓ s t S).le
theorem ennreal_eq_of_matrix_lem {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (q • t) S = A.matrixEnnrealNnrealDef_2 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S)) := by
  classical
  have e : aux_sym_9362 ℚ (q • t) = (q : ℚ) • aux_sym_9362 ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.matrix_fld_28 t _ (aux_sym_5596 ℓ S)
  have e' : (A.aux_sym_2528 ℓ S).map (q • t) = (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ q) ((A.aux_sym_2528 ℓ S).map t) := by
    rw [← A.aux_sym_3447 ℓ _ hC q hq, Sub.aux_eq_lem_195, Matrix.smul_mul, Matrix.one_mul]
  rw [matrixEnnrealNnrealDef_2, e, eq_of_matrix_lem_555 (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (aux_le_lem_6595 q t _) (A.aux_sym_6195 ℓ t S), e', ennreal_of_matrix_lem_3 ℓ t S (Nat.cast_nonneg _), matrixEnnrealNnrealDef_2]
theorem matrix_eq_lem_135 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = A.matrixEnnrealNnrealDef_2 ℓ t S + A.matrixEnnrealNnrealDef_2 ℓ t' S' := by
  have e : aux_sym_9362 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (aux_sym_9362 ℚ t) 0 0 (aux_sym_9362 ℚ t') := by
    simp [aux_sym_9362, Matrix.fromBlocks_map]
  rw [matrixEnnrealNnrealDef_2, e, matrix_eq_lem_95, A.fld_2377, A.fld_2377, matrix_eq_lem_95, AuxStruct318.aux_eq_lem_368, matrixEnnrealNnrealDef_2, matrixEnnrealNnrealDef_2]
theorem eq_of_matrix_lem_39 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.matrixEnnrealNnrealDef_2 ℓ (t.submatrix f.symm e.symm) (aux_decl_290 e S) = A.matrixEnnrealNnrealDef_2 ℓ t S := by
  classical
  have he : matrixDef_26 ℤ e * matrixDef_26 ℤ e.symm = 1 := by ext; simp [eq_of_matrix_lem_103, matrixDef_26, Matrix.one_apply, eq_comm]
  have hf : matrixDef_26 ℤ f * matrixDef_26 ℤ f.symm = 1 := by ext; simp [eq_of_matrix_lem_103, matrixDef_26, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * matrixDef_26 ℤ e.symm = matrixDef_26 ℤ f.symm * t := by
    rw [eq_of_matrix_lem_103 f.symm]
    ext; simp [matrixDef_26, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : aux_sym_4418 (t.submatrix f.symm e.symm) (aux_sym_4418 (matrixDef_26 ℤ e.symm) S) = aux_sym_4418 (matrixDef_26 ℤ f.symm) (aux_sym_4418 t S) := by
    rw [← aux_eq_lem_5628, hc, aux_eq_lem_5628]
  have h₂ := eq_of_matrix_lem_125 ℓ he S
  have h₃ := eq_of_matrix_lem_125 ℓ hf (aux_sym_4418 t S)
  unfold aux_sym_4418 at h₁ h₂ h₃
  rw [matrixEnnrealNnrealDef_2, aux_decl_290, aux_eq_lem_15409, ← aux_eq_lem_15505, h₁, h₂, h₃, Sub.aux_eq_lem_195, hc, ← Sub.aux_eq_lem_195, AuxStruct318.of_matrix_lem_44 _ hf,
    matrixEnnrealNnrealDef_2]
theorem eq_of_matrix_lem_625 (g : aux_sym_4202 aux_sym_247) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ t ((A.act.hom g).app ι S) = A.matrixEnnrealNnrealDef_2 ℓ t S := by
  rw [matrixEnnrealNnrealDef_2, ← (A.act.hom g).aux_sym_2216, ← A.fld_1185, ← A.fld_1185, ← (A.aux_sym_2198 ℓ).map g t _ (aux_sym_5596 ℓ S),
    (A.aux_sym_2198 ℓ).rel g _ (aux_sym_5596 ℓ _) _ ((A.pl ℓ).T.matrix_fld_28 t _ (aux_sym_5596 ℓ S)), matrixEnnrealNnrealDef_2]
theorem matrix_eq_lem_88 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.auxDef_9267 ℓ S S' = A.aux_sym_9836 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 S S') := by
  have e : aux_sym_9362 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [aux_sym_9362, Matrix.fromCols_map, ← aux_sym_9362, matrix_eq_lem_6]
  rw [aux_sym_9836, e, matrix_eq_lem_72, A.fld_2377, matrix_eq_lem_72, auxDef_9267]
  simp only [Sub.aux_lem_78]
theorem eq_of_matrix_lem_838 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.aux_sym_9836 ℓ t S = (A.matrixEnnrealNnrealDef_2 ℓ t S).toReal := rfl
theorem aux_ne_lem_227 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.auxDef_10820 t S ≠ ∞) : A.matrixEnnrealNnrealDef_2 ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem log_ennreal_eq_of_matrix_lem (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.matrixEnnrealNnrealDef_2 ℓ t S).toReal = Real.log ℓ * A.aux_sym_9836 ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), eq_of_matrix_lem_838]
theorem aux_eq_lem_10292 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.auxDef_10820 t S ≠ ∞) : A.aux_sym_358 t S = (A.auxDef_10820 t S).toReal := by
  rw [auxDef_10820, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), aux_sym_358]
  simp only [log_ennreal_eq_of_matrix_lem]
theorem log_of_matrix_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.auxDef_10820 t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.aux_sym_9836 ℓ t S := by
  simpa only [log_ennreal_eq_of_matrix_lem] using ENNReal.summable_toReal h
theorem log_ennreal_eq_of_matrix_lem_2 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 (q • t) S = A.auxDef_10820 t S + ENNReal.ofReal (aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)|) := by
  have hsum := (log_lem q).mul_left (aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (aux_sym_3844.aux_le_lem_9167 _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, auxDef_10820, auxDef_10820, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [ennreal_eq_of_matrix_lem ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem aux_sym_8649 : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  aux_sym_3844.aux_eq_lem_8229 le_top (by rw [A.aux_sym_9838, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, A.mass, (A.res P).mass])
theorem aux_eq_lem_8812 : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (aux_sym_3844.aux_eq_lem_8229 bot_le (by rw [A.aux_sym_9838, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398])).symm
private theorem le_of_matrix_lem_184 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (aux_sym_9362 ℚ t) ≤ S') :
    (A.red P S).map (aux_sym_9362 _ t) ≤ A.red P S' := (A.aux_sym_8319 P t S).1.trans ((A.red P).monotone h)
theorem aux_eq_lem_7621 (U : ι → A.M.Sub Unit) : A.red P (aux_sym_10033.aux_sym_3244 U) = aux_sym_10033.aux_sym_3244 fun j => A.red P (U j) := by
  classical
  rw [aux_eq_lem_5026, aux_eq_lem_5026]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (finset_le_of_matrix_sum_lem _ _ (matrix_sum_eq_lem _ ι) fun j => ?_)
  · rw [← aux_eq_lem_15505]
    exact iff_of_matrix_lem_2.1 (le_of_matrix_lem_184 P (iff_of_matrix_lem_2.2 (aux_eq_lem_15505 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← matrix_eq_lem_125]
    exact le_of_matrix_lem_184 P (matrix_eq_lem_125 ℚ _ ▸ matrix_finset_le_lem U j)
theorem aux_eq_lem_15439 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = AuxStruct26.Sub.aux_decl_151 fun j => A.red P (S j) := by
  classical
  rw [finset_eq_lem_34 fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (finset_le_of_matrix_sum_lem _ _ (matrix_sum_eq_lem_5 _ ι J) fun j => ?_)
  · rw [← aux_eq_lem_15505, finset_eq_lem_34]
    exact iff_of_matrix_lem_2.1 (le_of_matrix_lem_184 P (iff_of_matrix_lem_2.2 (aux_eq_lem_15505 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← matrix_eq_lem_125]
    exact le_of_matrix_lem_184 P (matrix_eq_lem_125 ℚ _ ▸ matrix_le_lem_55 S j)
theorem le_of_matrix_lem_131 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.aux_sym_254 (aux_sym_9362 ℚ t)) ≤ A.red P S ⊓ (A.red P S').aux_sym_254 (aux_sym_9362 _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (iff_of_matrix_lem_2.1 (le_of_matrix_lem_184 P (iff_of_matrix_lem_2.2 inf_le_right)))
theorem le_of_matrix_lem_45 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.matrixEnnrealNnrealDef_2 P t S ≠ ∞) :
    AuxStruct315.aux_decl_247 (A.red P (aux_sym_4418 t S)) (X.map (aux_sym_9362 _ t) : (A.res P).M.Sub κ) +
      AuxStruct315.aux_decl_247 (A.red P (aux_decl_255 t S)) (X ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 _ t) ⊥) ≤
    AuxStruct315.aux_decl_247 (A.red P S) X + 2 * A.aux_sym_9836 P t S := by
  obtain ⟨hle, hrel⟩ := A.aux_sym_8319 P t S
  have aux_sym_5181 : A.red P (aux_decl_255 t S) ≤ A.red P S ⊓ Sub.aux_sym_254 (aux_sym_9362 _ t) ⊥ := aux_eq_lem_8812 (ι := κ) P ▸ le_of_matrix_lem_131 P t S ⊥
  have h₁ : AuxStruct315.aux_decl_247 (A.red P (aux_sym_4418 t S)) ((A.red P S).map (aux_sym_9362 _ t) : (A.res P).M.Sub κ) ≤ A.aux_sym_9836 P t S := by
    rw [aux_sym_3844.aux_eq_lem_3923 hle, ← aux_sym_3844.aux_eq_lem_7888 hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : AuxStruct315.aux_decl_247 (A.red P (aux_decl_255 t S)) (A.red P S ⊓ Sub.aux_sym_254 (aux_sym_9362 _ t) ⊥) =
      AuxStruct315.aux_decl_247 (A.red P (aux_sym_4418 t S)) ((A.red P S).map (aux_sym_9362 _ t) : (A.res P).M.Sub κ) := by
    have e := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S
    have e' := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 _ t) (A.red P S)
    rw [AuxStruct315.aux_eq_lem_10867, aux_sym_3844.aux_eq_lem_3923 aux_sym_5181, aux_sym_3844.aux_eq_lem_3923 hle, A.aux_sym_9838, A.aux_sym_9838]
    rw [A.aux_sym_9838] at e'
    linarith
  have h₃ := aux_sym_3844.le_of_matrix_lem_153 (aux_sym_9362 _ t) (A.red P S) X
  have h₄ := AuxStruct315.aux_le_lem_7107 (A.red P (aux_sym_4418 t S)) ((A.red P S).map (aux_sym_9362 _ t) : (A.res P).M.Sub κ)
    (X.map (aux_sym_9362 _ t))
  have h₅ := AuxStruct315.aux_le_lem_7107 (A.red P (aux_decl_255 t S)) (A.red P S ⊓ Sub.aux_sym_254 (aux_sym_9362 _ t) ⊥)
    (X ⊓ Sub.aux_sym_254 (aux_sym_9362 _ t) ⊥)
  linarith

end aux_sym_279
end aux_sym_4249
