module
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Measure.MeasurePolyMatrix14
import Proofs.Polynomial.PolyMatrixIdealEq
import Proofs.Matrix.MatrixIdealFinsetEq
import Proofs.Matrix.MatrixSubmoduleIdealEq2
import Proofs.Matrix.MatrixIdealEnnrealEq2
import Proofs.Measure.MeasurePolyMatrixEq22
import Proofs.Measure.MeasurePolyMatrixEq15
import Proofs.Measure.MeasurePolySubmoduleLe
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5
import Proofs.Measure.MeasureMatrixSubmoduleIff2
import Proofs.Measure.MeasureMatrixTendstoMem3
import Proofs.Matrix.MatrixSubmoduleEnnrealLe3
import Proofs.Measure.MeasureIntegralEnnrealLe

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033 Polynomial

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

theorem aux_lem_11716 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem nnreal_le_lem_79 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {s u : O} (aux_sym_10045 : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) :
    (B.val (s - u) : ℝ) * (𝔟.matrixDef_241 (toF (auxDef_653 u)) z R - z.aux_sym_181 * 𝔟.aux_sym_332 - B.iInfDef_5 𝔟 s (2 * R)) ≤
      B.T.aux_sym_6907 (B.aux_sym_2528 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1))) (B.aux_sym_195.aux_sym_344 ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with h_step_21501
  set aux_sym_521 : ℝ≥0 := (w : ℝ≥0) with aux_sym_5980
  have h_step_34699 : s - u ≠ 0 := sub_ne_zero.2 aux_sym_10045
  have hw1 : 1 ≤ w := by
    have h := (B.aux_sym_1310 (s - u) h_step_34699 1).1 (by rw [pow_one]; exact hP)
    exact h
  set I := B.aux_sym_2528 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.fld_288 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1))
  have hrk : T.aux_sym_332 I = 𝔟.aux_sym_332 := by rw [hpure.2, AuxNs4727.aux_sym_5305 𝔟 hp]
  have h_step_9421 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (toF (auxDef_653 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [auxDef_653, Matrix.det_fin_two]
  set h_step_46476 : M.Sub (Fin n) := 𝔟.aux_sym_3864 (toF (auxDef_653 u)) n with h_step_38515
  have hN : h_step_46476.map (aux_sym_10033.polyMatrixCoeffDef_3 (Polynomial.X : 𝔽[X]) n n) ≤ h_step_46476 := AuxNs4727.aux_lem_29262 𝔟 hg Polynomial.X n
  have h_step_27367 : aux_sym_3844.aux_sym_6360 h_step_46476 = n * 𝔟.aux_sym_332 := AuxNs4727.aux_eq_lem_8157 𝔟 hg n
  have hfin : (Set.range z.step).Finite := aux_lem_11716 hz
  let U : ℕ → M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((aux_sym_521 : ℝ≥0) : ℝ) = (w : ℝ) := by simp [aux_sym_5980]
  set N := T.aux_sym_9569 ((R : ℝ) * (aux_sym_521 : ℝ)) (B.aux_sym_195.fld_2693 (aux_sym_521 • z)).pt.1 with h_step_50861
  have hnq : ∀ i : ℕ, T.aux_sym_9569 ((i * w : ℕ) : ℝ) (B.aux_sym_2528 (U i)) ≤ N := by
    intro i
    have h' := AuxNs4651.le_of_nnreal_lem_7 B.aux_sym_195 hfin aux_sym_521 (R : ℝ) (i : ℝ)
    have e : ((i * w : ℕ) : ℝ) = (i : ℝ) * (aux_sym_521 : ℝ) := by rw [hqr]; push_cast; ring
    rw [e]
    exact h'
  set Y := T.aux_sym_9569 ((n * w : ℕ) : ℝ) (T.o.pow Unit) with h_step_47949
  have h_step_11863 : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.aux_eq_lem_9487] at h'
  have aux_sym_10106 := B.ennreal_le_lem_2 h_step_34699 mono top hnq hN
  set aux_sym_1849 := B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s - u, 1) n) (B.aux_sym_2528 h_step_46476) with h_step_22194
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) ⊔ T.aux_sym_9569 (2 * R) I) + T.rel aux_sym_1849 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := aux_sym_10033.matrixDef_277 !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have h_step_55292 : toF F' = aux_sym_10033.matrixDef_277 ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      aux_sym_10033.eq_of_matrix_ring_hom_lem_38 (algebraMap O 𝔽) _ e
    have aux_sym_8200 : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (auxDef_653 u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, Matrix.mul_apply, Fin.sum_univ_two]
    have h_step_14939 : G'.map (aux_sym_10033.matrixDef_277 (toF (auxDef_653 u)) e) = 𝔟.b e := by
      rw [hG', h_step_55292, AuxStruct26.Sub.aux_eq_lem_195, ← aux_sym_10033.eq_of_matrix_lem_552, aux_sym_8200, aux_sym_10033.matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_78]
    have aux_sym_5952 : G'.map (aux_sym_10033.trunc 𝔽 n e) ≤ h_step_46476 := by
      have h_step_51441 : G' ≤ (𝔟.b e).aux_sym_254 (aux_sym_10033.matrixDef_277 (toF (auxDef_653 u)) e) := by
        rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, h_step_14939]
      exact le_trans (AuxStruct26.Sub.aux_lem_91 _ h_step_51441) (le_iSup (fun e' =>
        ((𝔟.b e').aux_sym_254 (aux_sym_10033.matrixDef_277 (toF (auxDef_653 u)) e')).map (aux_sym_10033.trunc 𝔽 n e')) e)
    have aux_sym_398 : aux_sym_10033.aux_sym_8762 (s - u, 1) e * F' = aux_sym_10033.aux_sym_8762 (s, 1) e := by
      rw [hF', aux_sym_10033.of_matrix_lem_360]
      congr 1
      simp
    have h2 : B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) ≤ B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s - u, 1) e) (B.aux_sym_2528 G') := by
      rw [← aux_sym_398, ← B.eq_of_matrix_lem_531]
      exact (B.of_matrix_lem_375 _).monotone_l (B.aux_sym_6195 F' (𝔟.b e))
    have h3 := B.aux_le_lem_1584 h_step_34699 aux_sym_5952
    set h_step_33592 := B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) with h_step_20093
    have h_step_21972 : h_step_33592 ∈ T.C Unit := B.matrix_fld_21 _ _ (B.fld_288 (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (h_step_33592 ⊔ T.aux_sym_9569 ((w : ℕ) * (2 * R : ℝ)) I) +
        T.rel (h_step_33592 ⊔ T.aux_sym_9569 ((w : ℕ) * (2 * R : ℝ)) I) N :=
      AuxStruct318.aux_le_lem_7259 _ _ _ _
    have h_step_40193 : T.aux_sym_9569 ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ h_step_11863
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]; push_cast; ring
      rw [h_step_47949, e1]
      exact (T.aux_sym_4375 _ hpure.1.1 T.aux_mem_lem_2553).2 h_step_9421
    have t2 : T.rel (h_step_33592 ⊔ T.aux_sym_9569 ((w : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel aux_sym_1849 N := by
      calc _ ≤ T.rel h_step_33592 N + T.rel (T.aux_sym_9569 ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using AuxNs2399.aux_le_lem_1911 _ h_step_33592 N _ N
        _ = T.rel h_step_33592 N := by rw [T.aux_sym_7315 h_step_40193, add_zero]
        _ ≤ T.rel (aux_sym_1849 ⊔ Y) N := AuxNs2399.aux_le_lem_5168 _ (h2.trans h3) N
        _ ≤ T.rel aux_sym_1849 N + T.rel Y N := by simpa using AuxNs2399.aux_le_lem_1911 _ aux_sym_1849 N Y N
        _ = T.rel aux_sym_1849 N := by rw [T.aux_sym_7315 h_step_11863, add_zero]
    have aux_sym_9222 := AuxNs4651.aux_le_lem_157 (T := T) hpure.1.1 h_step_21972 (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add aux_sym_9222 t2
      _ = _ := rfl
  have h_step_24036 : 0 ≤ 𝔟.aux_sym_332 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have h_step_22472 : 0 < wr := by rw [hwr]; exact_mod_cast hw1
  set h_step_14035 := aux_sym_3844.aux_sym_6360 (h_step_46476 ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U j) with h_step_24813
  have h_step_33962 : T.rel aux_sym_1849 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add aux_sym_10106)
  have h_step_55049 : (T.rel aux_sym_1849 N).toReal ≤ wr * (2 * R * 𝔟.aux_sym_332 - h_step_14035) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top aux_sym_10106
    rw [ENNReal.toReal_add h_step_33962 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [h_step_27367, hn'] at e2
    have h1 := le_max_left (wr * h_step_14035) 0
    have h2 : max (wr * (2 * R * 𝔟.aux_sym_332)) 0 = wr * (2 * R * 𝔟.aux_sym_332) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have h_step_12338 : ∀ e : ℕ, ((T.rel I N).toReal - wr * (2 * R * 𝔟.aux_sym_332 - h_step_14035)) / wr ≤
      (T.rel I (B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) ⊔ T.aux_sym_9569 (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I (B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) ⊔ T.aux_sym_9569 (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (AuxNs2399.aux_le_lem_9646 _ _ le_sup_right)
      have h' := AuxNs4651.ennreal_eq_lem_11 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.aux_sym_7315 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (w : ENNReal) *
        T.rel I (B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) ⊔ T.aux_sym_9569 (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_step_33962⟩) (key e)
    rw [ENNReal.toReal_add hm h_step_33962, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_step_22472, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.aux_sym_332 - h_step_14035)) / wr ≤ B.iInfDef_5 𝔟 s (2 * R) :=
    le_ciInf h_step_12338
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.aux_sym_332 - h_step_14035) + wr * B.iInfDef_5 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_step_22472] at hτ
    linarith [mul_comm (B.iInfDef_5 𝔟 s (2 * R)) wr]
  have hb : ((R : ℝ) - z.aux_sym_181) * (aux_sym_521 : ℝ) * T.aux_sym_332 I - (T.rel I N).toReal ≤
      T.aux_sym_6907 I (B.aux_sym_195.aux_sym_344 (aux_sym_521 • z)).pt.1 := AuxNs4651.le_of_nnreal_lem_15 B.aux_sym_195 hpure.1 z aux_sym_521 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrixDef_241 (toF (auxDef_653 u)) z R = h_step_14035 - R * 𝔟.aux_sym_332 := rfl
  show wr * (𝔟.matrixDef_241 (toF (auxDef_653 u)) z R - z.aux_sym_181 * 𝔟.aux_sym_332 - B.iInfDef_5 𝔟 s (2 * R)) ≤
    T.aux_sym_6907 I (B.aux_sym_195.aux_sym_344 (aux_sym_521 • z)).pt.1
  rw [hcon]
  calc wr * (h_step_14035 - R * 𝔟.aux_sym_332 - z.aux_sym_181 * 𝔟.aux_sym_332 - B.iInfDef_5 𝔟 s (2 * R))
      = ((R : ℝ) - z.aux_sym_181) * wr * 𝔟.aux_sym_332 -
          (wr * (2 * R * 𝔟.aux_sym_332 - h_step_14035) + wr * B.iInfDef_5 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.aux_sym_181) * wr * 𝔟.aux_sym_332 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

end AuxNs281
end aux_sym_9833.Field
