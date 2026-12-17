import Proofs.NumberField.NumberFieldMatrixLog8
import Proofs.Measure.MeasurableMeasureIntegrableEq11
import Proofs.Measure.MeasureIntegralFilter2
import Proofs.NumberField.NumberFieldNnreal9
import Proofs.Matrix.MatrixDistNnrealLe3
import Proofs.Measure.MeasureIntegrableIntegralLe2
import Proofs.Measure.MeasureFilterDistEqZero2

section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs5213

variable (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k)

theorem aux_eq_zero_lem_1641 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.aux_sym_7820 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_800 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.aux_sym_68 ℓ).aux_sym_10069 n = 0) :
    A.B.aux_sym_7820 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := aux_sym_223.card_eq_lem_13 (ι := Unit) n.pt.2
  rw [aux_sym_223.aux_eq_lem_16223] at top
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_9487, top]
  exact mul_eq_zero_of_right _ hn

theorem finset_sum_eq_lem_53 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) {n : A.X ℓ}
    (hn : (A.aux_sym_68 ℓ).aux_sym_10069 n = 0) :
    (A.aux_sym_68 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.aux_sym_7820 ℓ (y.step i) n := by
  rw [(A.aux_sym_68 ℓ).integral_eq_lem_105 y ((aux_iff_lem_984.2 hy).aux_lem_204 one_pos) n hn]
  simp only [← A.B.fld_2772]
  exact hy.integral_lem_8 (fun S => A.B.aux_sym_7820 ℓ S n) (aux_eq_zero_lem_1641 A ℓ n) (aux_eq_zero_lem_800 A ℓ hn)

theorem aux_eq_lem_10654 (u : ℤ) (e : ℕ) : aux_sym_9362 A.F (AuxNs4651.ev u e) = aux_sym_8762 ((u : A.F), 1) e := by
  ext r i
  simp [aux_sym_8762]

theorem sum_lem_28 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, f (E.aux_sym_204 i) =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.aux_sym_5734 - i).toNat) (fun e => E.aux_sym_5734 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, AuxStruct29.aux_sym_204, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_lem_208 : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), E.aux_sym_7793 (e + 1) = E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181 := by
  have aux_sym_9646 := E.sum_eq_lem_808 0
  have zero : aux_sym_3844.aux_sym_6360 (E.aux_decl_973 0) = 0 := by rw [AuxStruct26.Sub.aux_eq_lem_13290 (E.aux_decl_973 0) ⊥, aux_sym_3844.aux_eq_zero_lem_1398]
  rw [zero_add (2 * E.aux_sym_5734)] at aux_sym_9646
  refine (Finset.sum_range_sub (fun e => aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) _).trans ?_
  rw [zero, aux_sym_9646, A.aux_sym_127, Finset.sum_add_distrib]
  simp [AuxStruct29.aux_sym_5734, add_comm]

theorem aux_eq_zero_lem_496 (z : A.M.F) (R : ℕ) : (E.aux_sym_7152 0).matrixDef_241 1 z R = 0 := by
  have e : E.aux_sym_7152 0 = AuxNs4727.const ⊥ := AuxNs4727.ext
      (funext fun e' => (E.aux_eq_lem_9561 e').trans (AuxNs4727.aux_eq_lem_1469 e').symm)
  rw [e, AuxNs4727.matrixDef_241, AuxNs4727.aux_eq_lem_8431 _ (by simp), AuxNs4727.aux_eq_lem_12304, aux_eq_lem_12432, bot_inf_eq, aux_sym_3844.aux_eq_zero_lem_1398,
      aux_sym_3844.aux_eq_zero_lem_1398,
    mul_zero, sub_zero]

theorem aux_eq_lem_12541 {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) {e : ℕ} (he : 2 * E.aux_sym_5734 < e) :
    (E.aux_sym_7152 e).matrixDef_241 1 z R = z.aux_sym_181 := by
  have top : E.aux_sym_7152 e = AuxNs4727.const ⊤ := AuxNs4727.ext
      (funext fun e' => (E.aux_eq_lem_7189 he e').trans (AuxNs4727.aux_eq_lem_15885 e').symm)
  rw [top, AuxNs4727.matrixDef_241, AuxNs4727.aux_eq_lem_8431 _ (by simp), AuxNs4727.aux_eq_lem_12304, aux_eq_lem_13467, top_inf_eq, aux_sym_640, sum_eq_lem_866,
    Fin.sum_univ_eq_sum_range fun i => aux_sym_3844.aux_sym_6360 (z.step (R - i)), ← hz.aux_sym_5814, aux_sym_3844.aux_sym_127,
        add_sub_cancel_right]

theorem finset_sum_mem_lem_89 {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) : (E.h A.aux_sym_127).matrixDef_241 1 z R =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (E.aux_sym_7152 (e + 1)).matrixDef_241 1 z R - E.aux_sym_5734 * z.aux_sym_181 := by
  have ae : (fun a : ℝ => (E.aux_sym_7152 (E.aux_sym_204 a)).matrixDef_241 1 z R - if a < 0 then z.aux_sym_181 else 0) =ᵐ[volume]
      fun a => (E.aux_sym_7152 (E.aux_sym_204 a)).matrixDef_241 1 z R - if a ≤ 0 then z.aux_sym_181 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, (if (i : ℝ) ≤ 0 then z.aux_sym_181 else 0) =
      E.aux_sym_5734 * z.aux_sym_181 := by
    have : (Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.aux_sym_5734 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_lem_28 A E fun e => (E.aux_sym_7152 e).matrixDef_241 1 z R]
  · simp only [div_one, one_mul, AuxStruct29.aux_sym_204, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.aux_sym_5734 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [aux_eq_lem_12541 A E hz (by rw [AuxStruct29.aux_sym_204]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.aux_sym_204 a = 0 by rw [AuxStruct29.aux_sym_204]; omega, aux_eq_zero_lem_496,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end AuxNs5213

open AuxNs5213 in
theorem aux_lem_2243 (h : AuxNs6017) : AuxNs5213 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have aux_sym_5829 := E.aux_lem_3719 hoff.1
  rw [E.aux_eq_lem_13012 hoff] at aux_sym_5829
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.aux_sym_5734)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [finset_sum_eq_lem_53 A ℓ aux_sym_5829 ((A.aux_sym_68 ℓ).dist_nnreal_eq_zero_lem _ 0).2.1]
  simp only [E.aux_eq_lem_9223 hoff, ← aux_eq_lem_10654]
  rw [sum_lem_28 A E fun e => A.B.aux_sym_7820 ℓ ((E.aux_decl_973 e).map (aux_sym_9362 A.F (AuxNs4651.ev u e))) _,
      finset_sum_mem_lem_89 A E hz, finsetSumDef_89]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    sum_lem_208 A E]
  ring

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_10020 aux_sym_4249.AuxStruct26.Sub aux_sym_5167.aux_sym_10058

theorem aux_lem_9419 : auxDef_3878 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : aux_sym_1536 g = (s, 1) := by simp [hg, aux_sym_1536]
  have idx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - j) = j + 1 := by
    rw [AuxStruct29.aux_sym_204, show ((E.aux_sym_5734 : ℝ) - j : ℝ) =
        ((E.aux_sym_5734 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have aux_sym_3864 := AuxNs231.le_of_matrix_det_lem_42 E.toAuxStruct29 hk det (pt ▸ hs) ((E.aux_sym_5734 : ℝ) - j) (j + 1)
  rw [pt, E.aux_eq_lem_13012 hs, show E.aux_sym_228.step ((E.aux_sym_5734 : ℝ) - j) =
      E.aux_sym_7152 (j + 1) from congrArg E.aux_sym_7152 idx] at aux_sym_3864
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.aux_decl_973 (j + 1)).aux_sym_254 (matrixDef_277 g (j + 1)) ≤ (E.aux_sym_7152 (j + 1)).aux_sym_3864 g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, AuxStruct26.Sub.aux_lem_78]; exact aux_lem_427 _ (E.aux_le_lem_2179 le_rfl))
  have unit := (det_ne_zero_of_matrix_lem_22 det (j + 1)).isUnit
  have back : E.aux_decl_973 (j + 1) = ((E.aux_decl_973 (j + 1)).aux_sym_254 (matrixDef_277 g (j + 1))).map
      (matrixDef_277 g (j + 1)) := by
    rw [eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), aux_eq_lem_255,
      Matrix.mul_nonsing_inv _ unit, aux_lem_27450]
  refine back.le.trans (aux_lem_91 _ ((low.trans aux_sym_3864).trans (aux_le_lem_1151 fun i => aux_sym_6440.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs3947

theorem matrix_eq_lem_137 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem matrix_eq_lem_313 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem sum_lem_145 {R : Type} [CommRing R] (a : R) (e : ℕ) :
    aux_sym_10033.aux_sym_8762 (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • aux_sym_10033.aux_sym_271 R e i := by
  ext x c
  simp [aux_sym_10033.aux_sym_8762, aux_sym_10033.aux_sym_271, Matrix.sum_apply, Fin.val_inj]

theorem aux_le_lem_9434 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (aux_sym_10033.aux_sym_3244 V).map (aux_sym_10033.aux_sym_271 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (aux_sym_10033.aux_iff_lem_857 V x).1 hx i
  convert hx' using 1
  funext k
  simp [aux_sym_9294, aux_sym_10033.aux_sym_271, Fin.val_inj]

variable (A : AuxStruct6) (ℓ : Nat.Primes)

theorem le_of_matrix_lem_63 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4) {S S' : (A.aux_sym_68 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem le_of_matrix_lem_110 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.AuxStruct4) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.aux_sym_2528 ℓ S) ≤ (A.aux_sym_68 ℓ).T.o := by
  refine (A.B.matrix_fld_13 ℓ t S).trans ?_
  rw [← (A.aux_sym_68 ℓ).aux_eq_lem_9487, ← A.B.fld_2772]
  exact (A.B.aux_sym_2528 ℓ).mono le_top

theorem matrix_le_lem_53 (a : A.AuxStruct4) (V : A.M.Sub Unit) :
    V.map (aux_sym_137 (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : aux_sym_47 A.M.W (aux_sym_137 (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [aux_sym_9294]
  rw [e]
  exact V.1.smul_mem _ hx

end AuxNs3947

open AuxNs3947 in
theorem aux_lem_19750 : ∀ (h : auxDef_3878), AuxNs3947 := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.aux_sym_347 ((s : A.F), 1)).step ((E.aux_sym_5734 : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.aux_sym_2528 ℓ ((E.aux_sym_347 ((s : A.F), 1)).step ((E.aux_sym_5734 : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.aux_sym_68 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.AuxStruct4 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.AuxStruct4 :=
      fun i => aux_sym_10033.aux_sym_271 A.AuxStruct4 (j + 1) i * aux_sym_10033.matrixDef_277 g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))) ≤ A.B.aux_sym_2528 ℓ (V i) := by
    intro i
    refine (A.B.matrix_fld_13 ℓ _ _).trans ((A.B.aux_sym_2528 ℓ).mono ((AuxStruct26.Sub.aux_lem_91 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.AuxStruct4 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (aux_sym_10033.aux_sym_271 A.AuxStruct4 (j + 1) i).map (algebraMap A.AuxStruct4 A.F) = aux_sym_10033.aux_sym_271 A.F (j + 1) i := by
      ext x c
      simp [aux_sym_10033.aux_sym_271, apply_ite (algebraMap A.AuxStruct4 A.F)]
    have ht : aux_sym_137 (C i) * aux_sym_10033.matrixDef_277 !![1, -(s : A.F); 0, 1] (j + 1) =
        aux_sym_10033.aux_sym_271 A.F (j + 1) i := by
      rw [aux_sym_137, Matrix.map_mul, hc, aux_sym_10033.eq_of_matrix_ring_hom_lem_38, Matrix.mul_assoc, ← aux_sym_10033.eq_of_matrix_lem_552, hg,
          aux_sym_10033.matrix_eq_lem_212,
        Matrix.mul_one]
    rw [AuxStruct26.Sub.aux_eq_lem_195, ht]
    exact aux_le_lem_9434 _ i
  have aux_sym_398 : aux_sym_9362 A.AuxStruct4 (AuxNs4651.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1) * aux_sym_10033.matrixDef_277 g (j + 1) = 1 := by
      rw [← aux_sym_10033.eq_of_matrix_lem_552]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, aux_sym_10033.matrix_eq_lem_212]
    have h0 : aux_sym_9362 A.AuxStruct4 (AuxNs4651.ev 0 (j + 1)) = aux_sym_10033.aux_sym_8762 ((0 : A.AuxStruct4), 1) (j + 1) := by
      simpa [aux_sym_9362] using aux_sym_10033.eq_of_ring_hom_lem_368 (Int.castRingHom A.AuxStruct4) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc aux_sym_9362 A.AuxStruct4 (AuxNs4651.ev 0 (j + 1))
        = aux_sym_10033.aux_sym_8762 ((0 : A.AuxStruct4), 1) (j + 1) * aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1) * aux_sym_10033.matrixDef_277 g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = aux_sym_10033.aux_sym_8762 (-s, 1) (j + 1) * aux_sym_10033.matrixDef_277 g (j + 1) := by
          rw [aux_sym_10033.of_matrix_lem_360]
          simp
      _ = _ := by
          rw [sum_lem_145, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrix_eq_lem_137]
  have key : (A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrix_fld_17, aux_sym_398]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.AuxStruct4))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (le_of_matrix_lem_63 A ℓ _ (le_of_matrix_lem_110 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((le_of_matrix_lem_63 A ℓ _ (coef i)).trans ((A.B.matrix_fld_13 ℓ _ _).trans
        ((A.B.aux_sym_2528 ℓ).mono ((matrix_le_lem_53 A _ _).trans (aux_sym_6440.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrix_eq_lem_313, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (le_of_matrix_lem_63 A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact le_of_matrix_lem_110 A ℓ _ _
  have e0 : (E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j) =
      (E.aux_decl_973 (j + 1)).map (aux_sym_9362 A.F (AuxNs4651.ev 0 (j + 1))) := by
    rw [AuxNs6798.aux_eq_lem_7220 E.toAuxStruct29 h₀ j]
    congr 1
    simpa [aux_sym_9362] using (aux_sym_10033.eq_of_ring_hom_lem_368 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j))) Y
      ≤ (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j)))
          ((A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1))) +
        (A.aux_sym_68 ℓ).T.rel ((A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1))) Y :=
        AuxStruct318.aux_le_lem_7259 _ _ _ _
    _ = A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) := by
        rw [(A.aux_sym_68 ℓ).T.aux_sym_7315 key, add_zero, e0]
        rfl

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs2271

theorem finset_sum_mem_lem_15 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : A.F × A.F} (hp : E.aux_sym_10349 p) :
    aux_sym_2804 (E.aux_sym_347 p).aux_sym_2728 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.aux_sym_5734), aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (e + 1)) -
        (2 * E.aux_sym_5734 + 1) * ∑ v, (E.z v).aux_sym_181 - E.aux_sym_5734 *
            (E.aux_sym_5734 + 1) * A.M.aux_sym_127 - (∑ v, (E.z v).aux_sym_181) ^ 2 := by
  have a := aux_sym_10033.AuxStruct29.finset_sum_mem_lem_51 E.toAuxStruct29 hp.1
  have b := aux_sym_10033.AuxStruct29.sum_eq_lem_765 E.toAuxStruct29 hp.1
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hp] at a b
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  rw [aux_sym_6440.aux_eq_lem_10909 hm, b]
  linarith

theorem aux_eq_lem_10444 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p p' : A.F × A.F} (hp : E.aux_sym_10349 p)
    (hp' : E.aux_sym_10349 p') :
    aux_sym_2804 (E.aux_sym_347 p).aux_sym_2728 = aux_sym_2804 (E.aux_sym_347 p').aux_sym_2728 := by
  rw [← Real.sqrt_sq (aux_sym_6881 (E.aux_sym_347 p).aux_sym_2728), ← Real.sqrt_sq (aux_sym_6881 (E.aux_sym_347 p').aux_sym_2728),
    finset_sum_mem_lem_15 A E hp, finset_sum_mem_lem_15 A E hp']

end AuxNs2271

open AuxNs2271 in
theorem aux_lem_19894 (h_step_5812 : AuxNs2064.AuxNs5136) (h_step_23767 : AuxNs2064.AuxNs5213) : distNnrealSumDef := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_10213 : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  have hs0 : ∀ v, (0 : A.AuxStruct4) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_step_19014 : C.E.aux_sym_10349 (0, 1) := by simpa using AuxNs3802.AuxNs1164.aux_sym_90 C hs0
  have aux_sym_2477 : A.AuxNs1526 (C.E.aux_sym_347 (0, 1)) := by
    simpa [AuxStruct6.AuxStruct209.aux_sym_347] using AuxNs3802.AuxNs1164.fin C hs0
  have aux_sym_3998 : aux_sym_10033.AuxNs2652 (C.E.aux_sym_347 (0, 1)) (k * R) := by
    simpa [AuxStruct6.AuxStruct209.aux_sym_347] using AuxNs3802.AuxNs1164.aux_lem_5670 C hs0
  refine ⟨AuxNs2064.finsetSumDef_89 A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_step_5812 A C.E h_step_19014 s).trans ?_
    have hD := A.aux_sym_3481 aux_sym_2477
    have aux_sym_5417 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [aux_sym_10964, C.aux_sym_5829, h_step_10213, C.aux_sym_7207]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) aux_sym_5417]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have aux_sym_7870 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have aux_sym_10045 : ∀ v, (((q : ℕ) ^ m : ℕ) : A.AuxStruct4) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_step_9979 : C.E.aux_sym_10349 ((u : A.F), 1) := by simpa [hu] using AuxNs3802.AuxNs1164.aux_sym_90 C aux_sym_10045
  have e0 : C.aux_sym_347 0 = C.E.aux_sym_347 (0, 1) := by simp [AuxStruct6.AuxStruct209.aux_sym_347]
  have e1 : C.aux_sym_347 ((q : ℕ) ^ m) = C.E.aux_sym_347 ((u : A.F), 1) := by simp [AuxStruct6.AuxStruct209.aux_sym_347, hu]
  obtain ⟨z', aux_sym_403, aux_sym_7502, -, aux_sym_9322⟩ := A.dist_le_of_nnreal_lem_53 aux_sym_2477 (aux_sym_10033.AuxNs2652.aux_sym_7862 aux_sym_3998) ((k : ℝ≥0)⁻¹)
  have h_step_34924 : aux_sym_10033.AuxNs2652 z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at aux_sym_7502
  have G := h_step_23767 A C.E q h_step_19014 aux_sym_7870.ne' h_step_9979 aux_sym_403 h_step_34924
  rw [hvu] at G
  push_cast at G
  have aux_sym_1771 := aux_sym_10033.aux_sym_1771 A.aux_sym_127 C.E.toAuxStruct29 hk 1 (by simp) (by simpa using h_step_19014) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_step_34924
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at aux_sym_1771
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have short := aux_sym_6440.dist_le_lem_184 hm z' ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 (0, 1))
  rw [aux_sym_6440.eq_of_nnreal_lem_268] at short
  have aux_sym_3415 : 0 ≤ aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 := aux_sym_6881 _
  have hQ : aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 ^ 2 / k - 2 * aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 ≤
      (C.E.h A.aux_sym_127).matrixDef_241 1 z' (R + 1) - z'.aux_sym_181 * ∑ v, (C.E.z v).aux_sym_181 := by
    nlinarith [aux_sym_1771, mul_le_mul_of_nonneg_right (short.trans aux_sym_9322) aux_sym_3415]
  have hb : ((m : ℝ≥0) : ℝ) * ((aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k) ^ 2 - 2 *
      (aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k)) -
      2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k ≤
      (A.aux_sym_68 q).b ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 ((u : A.F), 1)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • z')) := by
    have h := (A.aux_sym_68 q).aux_sym_1544 (k : ℝ≥0)⁻¹ 0 (C.E.aux_sym_347 ((u : A.F), 1)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • z'))
    rw [aux_sym_6440.aux_eq_lem_6083, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_step_54353 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 (0, 1)).aux_sym_2728 = aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 ((u : A.F), 1)).aux_sym_2728 = aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, aux_eq_lem_10444 A C.E h_step_9979 h_step_19014, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := AuxNs549.aux_le_lem_3027 hm (Nat.cast_nonneg _) (aux_iff_lem_984.2 aux_sym_3998)
    push_cast at h
    linarith
  have step := aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs3206.aux_sym_3431 (A.aux_sym_68 q) _ _ z' (m : ℝ≥0) _ _ h_step_54353 hX1 aux_sym_9322 hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aux_sym_7472 : (m : ℝ) ^ 2 * (8 * (aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k) =
        4 * m * (R + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt aux_sym_7472]

end aux_sym_5167.aux_sym_10058.AuxNs263

end

end
