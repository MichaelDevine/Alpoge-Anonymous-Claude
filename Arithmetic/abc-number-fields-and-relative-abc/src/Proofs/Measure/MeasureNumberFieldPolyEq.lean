import Proofs.NumberField.NumberFieldZmodDist2
import Proofs.NumberField.NumberFieldNnrealFinset7
import Proofs.NumberField.NumberFieldMatrixLog10
import Proofs.Measure.MeasurePolyMatrixEq11
import Proofs.Polynomial.PolyMatrixDet16

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6508

theorem det_eq_lem_53 (N : ℤ) : (AuxNs2799.aux_sym_118 N).det = 1 := by
  simp [AuxNs2799.aux_sym_118, Matrix.det_fin_two_of]

theorem aux_le_lem_1220 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    aux_sym_109 (AuxNs2799.aux_sym_118 N) ≤ H := by
  unfold aux_sym_109
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [AuxNs2799.aux_sym_118]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem aux_ne_lem_206 {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => aux_sym_9362 F (AuxNs2799.aux_sym_118 (N v)) 0 0 * aux_sym_9362 F
        (AuxNs2799.aux_sym_118 (N w)) 0 1 ≠
      aux_sym_9362 F (AuxNs2799.aux_sym_118 (N v)) 0 1 * aux_sym_9362 F (AuxNs2799.aux_sym_118 (N w)) 0 0 := by
  intro v w hvw h
  simp [AuxNs2799.aux_sym_118, aux_sym_9362] at h
  exact hvw (hN h).symm

end AuxNs6508

open AuxNs6508 in
theorem aux_sym_1451 : AuxNs6508 := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => aux_sym_9362 A.F (AuxNs2799.aux_sym_118 (N v))
                  det := fun v => by rw [← Int.cast_det, det_eq_lem_53, Int.cast_one]; exact one_ne_zero
                  aux_sym_6434 := aux_ne_lem_206 hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  aux_sym_9587 := fun v => AuxNs2799.aux_sym_118 (N v)
                  cast := fun _ => rfl
                  one := fun v => det_eq_lem_53 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => aux_le_lem_1220 (hle v) hH }
           aux_sym_9587 := fun _ => rfl
           aux_sym_5829 := fun _ => rfl
           range := fun _ => rfl
           aux_sym_7207 := rfl
           inj := hN
           le := hle }⟩

end aux_sym_5167.aux_sym_10058.AuxNs263

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs3749

theorem aux_iff_lem_1672 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem finset_indicator_eq_lem_3 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : A.F × A.F} (hp : E.aux_sym_10349 p) (a : ℝ) :
    A.aux_sym_377 ((E.aux_sym_347 p).step a) = ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
      (Set.Ioc ((E.aux_sym_5734 : ℝ) - j - 1) (E.aux_sym_5734 - j)).indicator
        (fun _ => A.aux_sym_377 ((E.aux_decl_973 (j + 1)).map (aux_sym_8762 p (j + 1)))) a := by
  rw [E.aux_eq_lem_9223 hp]
  simp only [Set.indicator_apply, aux_iff_lem_1672]
  have hidx : E.aux_sym_204 a = ((E.aux_sym_5734 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.aux_sym_204 a = e at hidx ⊢
  by_cases h1 : (E.aux_sym_5734 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), AuxStruct26.Sub.aux_eq_lem_13290 (E.aux_decl_973 0) ⊥,
        AuxStruct26.Sub.eq_of_matrix_lem_14,
      A.aux_lem_32774]
  by_cases h2 : ⌈a⌉ ≤ -(E.aux_sym_5734 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.aux_eq_lem_4543 hp (by omega), A.aux_eq_zero_lem_858]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end AuxNs3749

open AuxNs3749 in
theorem aux_lem_14420 : AuxNs3749 := by
  intro A k E p hp
  rw [AuxStruct6.D, funext (finset_indicator_eq_lem_3 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_lem_9347 : auxDef_1260 := by
  intro A S
  rw [AuxStruct26.Sub.aux_eq_lem_13290 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.aux_sym_6126 ⊥ ⊥ (AuxStruct26.AuxNs457.bot _) (AuxStruct26.AuxNs457.bot _), AuxStruct26.Sub.aux_eq_lem_2298]
  have h_step_3546 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (AuxStruct26.AuxNs457.bot _), AuxStruct26.Sub.eq_of_matrix_lem_14]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033 Polynomial

namespace AuxNs3790

variable {K : Type} [Field K]

def auxDef_2267 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem aux_eq_lem_16502 (e : ℕ) : aux_sym_2775 K (auxDef_2267 e).symm * aux_sym_2775 K
    (auxDef_2267 e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_14471 (e : ℕ) : aux_sym_2775 K (auxDef_2267 e) * aux_sym_2775 K
    (auxDef_2267 e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_7278 (e : ℕ) :
    aux_sym_9362 K (aux_sym_2340 Unit (Fin e)) * aux_sym_2775 K (auxDef_2267 e) = aux_sym_8762 ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, aux_sym_2340, aux_sym_2775, auxDef_2267, aux_sym_8762, aux_sym_9362]

theorem aux_eq_lem_903 (e : ℕ) :
    aux_sym_2775 K (auxDef_2267 e).symm * aux_sym_9362 K (aux_sym_8832 Unit (Fin e)) = auxDef_4167 (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_8832, aux_sym_2775, auxDef_2267, auxDef_4167, aux_sym_9362, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem coeff_eq_lem_69 (a : K) (n : ℕ) (i j : Fin n) :
    matrixDef_277 (matrixDef_184 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [matrixDef_277, polyMatrixDef_9, matrixDef_184]

theorem aux_eq_lem_3144 (a : K) (n : ℕ) :
    matrixDef_277 (matrixDef_184 a) n * matrixDef_277 (matrixDef_184 (-a)) n = 1 := by
  rw [← eq_of_matrix_lem_552, ← matrix_eq_lem_212 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_184]

theorem aux_eq_lem_13755 (a : K) (n : ℕ) :
    matrixDef_277 (matrixDef_184 (-a)) n * matrixDef_277 (matrixDef_184 a) n = 1 := by
  simpa using aux_eq_lem_3144 (-a) n

theorem aux_lem_32570 (a : K) (e : ℕ) :
    matrixDef_277 (matrixDef_184 a) (e + 1) * auxDef_4167 (1 : K) 0 e = auxDef_4167 1 a e * matrixDef_277 (matrixDef_184 a) e := by
  ext i j
  have aux_sym_8921 : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (matrixDef_277 (matrixDef_184 a) (e + 1) * auxDef_4167 (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [coeff_eq_lem_69, auxDef_4167]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [auxDef_4167, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) aux_sym_8921, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_eq_lem_69, aux_sym_1805, polyMatrixCoeffDef_3, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end AuxNs3790

open AuxNs3790

theorem aux_lem_19828 : AuxNs3790 := by
  intro A k E s hs e
  have hσ : ∀ n, aux_sym_137 (matrixDef_277 (matrixDef_184 s) n) = matrixDef_277 (matrixDef_184 (s : A.F)) n := by
    intro n
    rw [aux_sym_137, eq_of_matrix_ring_hom_lem_38]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixDef_184]
  have h_step_36073 : ∀ n, A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 n) :=
      fun n => (E.aux_lem_23312 (fun v => (E.fin v).2) n n).2
  have h_step_45987 : A.B.toAuxStruct53.AuxNs457 (auxDef_12954 E s (e + 1)) := AuxStruct26.AuxNs457.map _ (h_step_36073 _)
  have h_step_39233 : A.B.toAuxStruct53.AuxNs457 ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))) :=
    AuxStruct26.AuxNs457.map _ h_step_45987
  have h_step_26491 := A.dg.cut _ h_step_39233
  have aux_sym_8919 := A.dg.reindex (auxDef_2267 e) _ h_step_45987
  have h_step_13495 : 0 ≤ A.B.aux_sym_358 (aux_sym_2340 Unit (Fin e))
      ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h_step_43446 : ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))).map
      (aux_sym_9362 A.F (aux_sym_2340 Unit (Fin e))) =
      (E.aux_decl_973 (e + 1)).map (aux_sym_8762 ((s : A.F), 1) (e + 1)) := by
    rw [auxDef_12954, hσ, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_7278, of_matrix_lem_360]
    simp [matrixDef_184]
  have hoff : E.aux_sym_10349 (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have aux_sym_10493 : ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))).aux_sym_254
      (aux_sym_9362 A.F (aux_sym_8832 Unit (Fin e))) =
      auxDef_12954 E s e := by
    rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_14471 e) (aux_eq_lem_16502 e), AuxStruct26.Sub.aux_eq_lem_255,
      aux_eq_lem_903, auxDef_12954, auxDef_12954, hσ, hσ,
      AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_3144 _ _) (aux_eq_lem_13755 _ _),
      AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_3144 _ _) (aux_eq_lem_13755 _ _),
      AuxStruct26.Sub.aux_eq_lem_255, aux_lem_32570, ← AuxStruct26.Sub.aux_eq_lem_255, aux_sym_10033.AuxStruct29.aux_eq_lem_15587 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [aux_sym_8919, h_step_43446, aux_sym_10493, hcard] at h_step_26491
  unfold AuxStruct6.aux_sym_377
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs4483

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_lem_8687 {R : Type} [CommRing R] (s : R) : matrixDef_184 s * matrixDef_184 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_184, Matrix.mul_apply, Fin.sum_univ_two]

theorem matrix_injective_lem_13 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (matrixDef_277 (matrixDef_184 s) e).mulVec := by
  have h : matrixDef_277 (matrixDef_184 (-s)) e * matrixDef_277 (matrixDef_184 s) e = 1 := by
    rw [← eq_of_matrix_lem_552, aux_eq_lem_8687, matrix_eq_lem_212]
  intro v w hvw
  have := congrArg (matrixDef_277 (matrixDef_184 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem aux_le_lem_8260 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem log_le_lem_459 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    aux_sym_2211 (matrixDef_277 (matrixDef_184 s) e k i) ≤ e * (Real.log 2 + aux_sym_2211 s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_step_1308 : matrixDef_277 (matrixDef_184 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    AuxNs2728.aux_eq_lem_1548 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have aux_sym_5406 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((matrixDef_277 (matrixDef_184 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_step_1308]
    refine (aux_le_lem_8260 s _ _ _).trans ?_
    exact mul_le_mul hch aux_sym_5406 (pow_nonneg (house_nonneg _) _) (by positivity)
  have aux_sym_5417 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at aux_sym_5417
  unfold aux_sym_2211
  rw [← hm]
  linarith

end AuxNs4483

theorem aux_lem_20975 : AuxNs4483 := by
  intro A s e S hS
  have h := A.dg.matrix_fld_5 (matrixDef_277 (matrixDef_184 s) e) S (e * (Real.log 2 + aux_sym_2211 s)) hS
    (AuxNs4483.matrix_injective_lem_13 s e) (AuxNs4483.log_le_lem_459 s e)
  rwa [Fintype.card_fin] at h

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6820

theorem aux_eq_lem_14374 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    aux_sym_9362 K (aux_sym_2340 ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [aux_sym_2340, Matrix.one_apply, eq_comm]

theorem log_le_lem_525 (m : ℕ) : m * Real.log 2 ≤ aux_sym_9945 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [aux_sym_9945]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end AuxNs6820

open AuxNs6820 in
theorem aux_lem_16602 : AuxNs6820 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := AuxNs6798.aux_sym_38 (aux_sym_9362 A.F t) Λ
  have hX : A.B.toAuxStruct53.AuxNs457 X :=
    AuxStruct26.AuxNs457.inf (AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.top ι) hΛ) (AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.bot κ))
  have cut := A.dg.cut X hX
  have aux_sym_5060 : X.map (aux_sym_9362 A.F (aux_sym_2340 ι κ)) = Λ.aux_sym_254 (aux_sym_9362 A.F t) := by
    rw [aux_eq_lem_14374]; exact AuxNs6798.aux_eq_lem_12115 _ _
  have hbot : A.dg.deg (X.aux_sym_254 (aux_sym_9362 A.F (aux_sym_8832 ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (AuxStruct26.AuxNs457.comap _ hX)
  have h_step_13495 : 0 ≤ A.B.aux_sym_358 (aux_sym_2340 ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have aux_sym_6613 := log_le_lem_525 (Fintype.card ι + Fintype.card κ)
  rw [aux_sym_5060, Fintype.card_sum] at cut
  push_cast at aux_sym_6613 cut
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end
