module

public import Proofs.Measure.MeasurableMeasureIntegrableEq55
public import Proofs.Metric.DistNnrealLe19
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5
import Proofs.Measure.MeasureIntegrableIntegralEq64
import Proofs.Measure.MeasurableMeasureIntegrableLe64
import Proofs.Measure.MeasureMatrixTendstoMem3
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasureIntegralMatrixEq7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

def iInfDef_5 (𝔟 : AuxNs4727 A.M) (s : ℤ) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, ((A.pl P).T.rel (A.aux_sym_2528 P (𝔟.aux_sym_347 ((s : ℚ), 1)))
    ((A.aux_sym_2528 P (𝔟.b e)).map (AuxNs4651.ev s e) ⊔ (A.pl P).T.aux_sym_9569 E (A.aux_sym_2528 P (𝔟.aux_sym_347 ((s : ℚ), 1))))).toReal

theorem aux_le_lem_9908 (𝔟 : AuxNs4727 A.M) (s : ℤ) (E : ℝ) : 0 ≤ iInfDef_5 P 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem aux_le_lem_1558 (𝔟 : AuxNs4727 A.M) (s : ℤ) {E : ℝ} (hE : 0 ≤ E) : iInfDef_5 P 𝔟 s E ≤ E * 𝔟.aux_sym_332 := by
  set T := (A.pl P).T
  set I := A.aux_sym_2528 P (𝔟.aux_sym_347 ((s : ℚ), 1))
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.fld_288 P (𝔟.aux_sym_347 ((s : ℚ), 1))
  have hrk : T.aux_sym_332 I = 𝔟.aux_sym_332 := by rw [hpure.2, AuxNs4727.aux_sym_5305 𝔟 hp]
  have h_step_3053 : T.rel I (T.aux_sym_9569 E I) = ENNReal.ofReal (E * 𝔟.aux_sym_332) := by
    have h := AuxNs4651.ennreal_eq_lem_11 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.aux_sym_7315 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      ((A.aux_sym_2528 P (𝔟.b e)).map (AuxNs4651.ev s e) ⊔ T.aux_sym_9569 E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I ((A.aux_sym_2528 P (𝔟.b 0)).map (AuxNs4651.ev s 0) ⊔ T.aux_sym_9569 E I) ≤ T.rel I (T.aux_sym_9569 E I) :=
    AuxNs2399.aux_le_lem_9646 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.aux_sym_332 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.aux_sym_9569 E I)).toReal := ENNReal.toReal_mono (by rw [h_step_3053]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.aux_sym_332 := by rw [h_step_3053, ENNReal.toReal_ofReal hnn]

theorem aux_eq_zero_lem_1446 (s : ℤ) (E : ℝ) : iInfDef_5 P (AuxNs4727.const (⊤ : A.M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (aux_le_lem_9908 P _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      ((A.pl P).T.rel (A.aux_sym_2528 P ((AuxNs4727.const (⊤ : A.M.Sub Unit)).aux_sym_347 ((s : ℚ), 1)))
        ((A.aux_sym_2528 P ((AuxNs4727.const (⊤ : A.M.Sub Unit)).b e)).map (AuxNs4651.ev s e) ⊔
          (A.pl P).T.aux_sym_9569 E (A.aux_sym_2528 P ((AuxNs4727.const (⊤ : A.M.Sub Unit)).aux_sym_347 ((s : ℚ), 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  set t : Matrix Unit (Fin 1) ℤ := AuxNs4651.ev s 1 with ht
  set r : Matrix (Fin 1) Unit ℤ := Matrix.of fun _ _ => 1 with hr
  have aux_sym_1417 : r * t = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    simp [hr, ht, AuxNs4651.aux_eq_lem_10329]
  have aux_sym_6778 : aux_sym_9362 ℚ t * aux_sym_9362 ℚ r = 1 := by
    ext i j
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    rw [Matrix.mul_apply]
    simp [hr, ht, AuxNs4651.aux_eq_lem_10329, aux_sym_9362]
  have h_step_5657 : (⊤ : A.M.Sub Unit) ≤ aux_sym_279.aux_sym_4418 t ⊤ := by
    calc (⊤ : A.M.Sub Unit) = AuxStruct26.Sub.map (aux_sym_9362 ℚ t * aux_sym_9362 ℚ r) ⊤ := by rw [aux_sym_6778, AuxStruct26.Sub.aux_lem_78]
      _ = AuxStruct26.Sub.map (aux_sym_9362 ℚ t) (AuxStruct26.Sub.map (aux_sym_9362 ℚ r) ⊤) := by rw [AuxStruct26.Sub.aux_eq_lem_195]
      _ ≤ aux_sym_279.aux_sym_4418 t ⊤ := AuxStruct26.Sub.aux_lem_91 _ le_top
  have hsplit := aux_sym_279.eq_of_matrix_lem_125 (A := A) (ℓ := P) aux_sym_1417 (⊤ : A.M.Sub (Fin 1))
  rw [AuxNs4727.aux_eq_lem_3140, AuxNs4727.aux_eq_lem_15885, ← hsplit]
  have hle : A.aux_sym_2528 P (⊤ : A.M.Sub Unit) ≤ A.aux_sym_2528 P (aux_sym_279.aux_sym_4418 t ⊤) := (A.aux_sym_2528 P).monotone h_step_5657
  rw [(A.pl P).T.aux_sym_7315 (le_sup_of_le_left hle)]
  simp

theorem aux_eq_zero_lem_43 (s : ℤ) (E : ℝ) : iInfDef_5 P (AuxNs4727.const (⊥ : A.M.Sub Unit)) s E = 0 := by
  unfold iInfDef_5
  simp only [AuxNs4727.aux_eq_lem_3140, aux_sym_279.aux_eq_lem_7196]
  simp [(A.pl P).T.aux_sym_7315 bot_le]

theorem aux_lem_25485 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) :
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

theorem nnreal_le_lem_79 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) {s u : ℤ} (aux_sym_10045 : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) :
    (padicValInt P (s - u) : ℝ) * (𝔟.matrixDef_241 (aux_sym_3825 u) z R - z.aux_sym_181 * 𝔟.aux_sym_332 - iInfDef_5 P 𝔟 s (2 * R)) ≤
      A.aux_sym_7820 P (𝔟.aux_sym_347 ((s : ℚ), 1)) ((A.pl P).aux_sym_344 ((padicValInt P (s - u) : ℝ≥0) • z)) := by
  classical
  set T := (A.pl P).T with hT
  set n := 2 * R with hn
  set aux_sym_521 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with aux_sym_5980
  have h_step_34699 : s - u ≠ 0 := sub_ne_zero.2 aux_sym_10045
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 h_step_34699) hd
  set I := A.aux_sym_2528 P (𝔟.aux_sym_347 ((s : ℚ), 1)) with hI
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.fld_288 P (𝔟.aux_sym_347 ((s : ℚ), 1))
  have hrk : T.aux_sym_332 I = 𝔟.aux_sym_332 := by rw [hpure.2, AuxNs4727.aux_sym_5305 𝔟 hp]
  have h_step_9421 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (aux_sym_3825 u).det ≠ 0 := by simp [aux_sym_3825, Matrix.det_fin_two]
  set h_step_46476 : A.M.Sub (Fin n) := 𝔟.aux_sym_3864 (aux_sym_3825 u) n with h_step_38515
  have hN : aux_sym_279.aux_sym_4418 (AuxNs4651.shift n) h_step_46476 ≤ h_step_46476 := by
    rw [aux_sym_279.aux_sym_4418, AuxNs4651.aux_eq_lem_5640]
    exact AuxNs4727.aux_lem_29262 𝔟 hg Polynomial.X n
  have h_step_27367 : aux_sym_3844.aux_sym_6360 h_step_46476 = n * 𝔟.aux_sym_332 := AuxNs4727.aux_eq_lem_8157 𝔟 hg n
  have hfin : (Set.range z.step).Finite := aux_lem_25485 hz
  let U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((aux_sym_521 : ℝ≥0) : ℝ) = (padicValInt P (s - u) : ℝ) := by simp [aux_sym_5980]
  have hnq : ∀ i : ℕ, T.aux_sym_9569 ((i : ℝ) * (padicValInt P (s - u) : ℝ)) (A.aux_sym_2528 P (U i)) ≤
      T.aux_sym_9569 ((R : ℝ) * (aux_sym_521 : ℝ)) ((A.pl P).fld_2693 (aux_sym_521 • z)).pt.1 := by
    intro i
    have h' := AuxNs4651.le_of_nnreal_lem_7 (A.pl P) hfin aux_sym_521 (R : ℝ) (i : ℝ)
    rw [A.fld_2772, ← hqr]
    exact h'
  set N := T.aux_sym_9569 ((R : ℝ) * (aux_sym_521 : ℝ)) ((A.pl P).fld_2693 (aux_sym_521 • z)).pt.1 with h_step_50861
  set Y := T.aux_sym_9569 ((n : ℝ) * (padicValInt P (s - u) : ℝ)) (T.o.pow Unit) with h_step_47949
  have h_step_11863 : Y ≤ N := by
    have h' := hnq n
    rwa [top, aux_sym_279.aux_eq_lem_9487] at h'
  have aux_sym_10106 := AuxNs4651.ennreal_le_lem_2 P h_step_34699 mono top hnq hN
  set aux_sym_1849 := AuxStruct26.Sub.map (AuxNs4651.ev (s - u) n) (A.aux_sym_2528 P h_step_46476) with h_step_22194
  have key : ∀ e : ℕ, T.rel I N ≤ (padicValInt P (s - u) : ENNReal) *
      T.rel I ((A.aux_sym_2528 P (𝔟.b e)).map (AuxNs4651.ev s e) ⊔ T.aux_sym_9569 (2 * R) I) + T.rel aux_sym_1849 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) ℤ := aux_sym_10033.matrixDef_277 !![1, u; 0, 1] e with hF'
    set G' : A.M.Sub (Fin e) := aux_sym_279.aux_sym_4418 F' (𝔟.b e) with hG'
    have h_step_55292 : aux_sym_9362 ℚ F' = aux_sym_10033.matrixDef_277 !![1, (u : ℚ); 0, 1] e := by
      have hm : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = !![1, (u : ℚ); 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hm, ← aux_sym_10033.eq_of_matrix_ring_hom_lem_38]
      rfl
    have aux_sym_8200 : (!![1, (u : ℚ); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * aux_sym_3825 u = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [aux_sym_3825]
    have h_step_14939 : AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (aux_sym_3825 u) e) G' = 𝔟.b e := by
      rw [hG', aux_sym_279.aux_sym_4418, h_step_55292, AuxStruct26.Sub.aux_eq_lem_195, ← aux_sym_10033.eq_of_matrix_lem_552, aux_sym_8200, aux_sym_10033.matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_78]
    have aux_sym_5952 : aux_sym_279.aux_sym_4418 (aux_sym_10033.trunc ℤ n e) G' ≤ h_step_46476 := by
      have h_step_51441 : G' ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.matrixDef_277 (aux_sym_3825 u) e) (𝔟.b e) := by
        rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, h_step_14939]
      rw [aux_sym_279.aux_sym_4418, AuxNs4651.aux_eq_lem_13288]
      exact le_trans (AuxStruct26.Sub.aux_lem_91 _ h_step_51441) (le_iSup (fun e' =>
        AuxStruct26.Sub.map (aux_sym_10033.trunc ℚ n e') (AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.matrixDef_277 (aux_sym_3825 u) e') (𝔟.b e'))) e)
    have aux_sym_398 : AuxNs4651.ev (s - u) e * F' = AuxNs4651.ev s e := by
      rw [hF']
      erw [aux_sym_10033.of_matrix_lem_360]
      congr 1
      simp
    have h2 : AuxStruct26.Sub.map (AuxNs4651.ev s e) (A.aux_sym_2528 P (𝔟.b e)) ≤ AuxStruct26.Sub.map (AuxNs4651.ev (s - u) e) (A.aux_sym_2528 P G') := by
      rw [← aux_sym_398, ← AuxStruct26.Sub.aux_eq_lem_195]
      exact AuxStruct26.Sub.aux_lem_91 _ (A.aux_sym_6195 P F' (𝔟.b e))
    have h3 := AuxNs4651.aux_le_lem_1584 P h_step_34699 aux_sym_5952
    set h_step_33592 := AuxStruct26.Sub.map (AuxNs4651.ev s e) (A.aux_sym_2528 P (𝔟.b e)) with h_step_20093
    have h_step_21972 : h_step_33592 ∈ T.C Unit := T.matrix_fld_28 _ _ (A.fld_288 P (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (h_step_33592 ⊔ T.aux_sym_9569 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) +
        T.rel (h_step_33592 ⊔ T.aux_sym_9569 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N :=
      AuxStruct318.aux_le_lem_7259 _ _ _ _
    have h_step_40193 : T.aux_sym_9569 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ h_step_11863
      have e1 : ((padicValInt P (s - u) : ℕ) : ℝ) * (2 * R : ℝ) = (n : ℝ) * (padicValInt P (s - u) : ℝ) := by
        simp [hn]; ring
      rw [h_step_47949, e1]
      exact (T.aux_sym_4375 _ hpure.1.1 T.aux_mem_lem_2553).2 h_step_9421
    have t2 : T.rel (h_step_33592 ⊔ T.aux_sym_9569 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel aux_sym_1849 N := by
      calc _ ≤ T.rel h_step_33592 N + T.rel (T.aux_sym_9569 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using AuxNs2399.aux_le_lem_1911 _ h_step_33592 N _ N
        _ = T.rel h_step_33592 N := by rw [T.aux_sym_7315 h_step_40193, add_zero]
        _ ≤ T.rel (aux_sym_1849 ⊔ Y) N := AuxNs2399.aux_le_lem_5168 _ (h2.trans h3) N
        _ ≤ T.rel aux_sym_1849 N + T.rel Y N := by simpa using AuxNs2399.aux_le_lem_1911 _ aux_sym_1849 N Y N
        _ = T.rel aux_sym_1849 N := by rw [T.aux_sym_7315 h_step_11863, add_zero]
    have aux_sym_9222 := AuxNs4651.aux_le_lem_157 (T := T) hpure.1.1 h_step_21972 (by positivity : (0 : ℝ) ≤ 2 * R)
      (padicValInt P (s - u))
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add aux_sym_9222 t2
      _ = _ := rfl
  have h_step_24036 : 0 ≤ 𝔟.aux_sym_332 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_step_22472 : 0 < w := by rw [hw]; exact_mod_cast hw1
  set h_step_14035 := aux_sym_3844.aux_sym_6360 (h_step_46476 ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U j) with h_step_24813
  have h_step_33962 : T.rel aux_sym_1849 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add aux_sym_10106)
  have h_step_55049 : (T.rel aux_sym_1849 N).toReal ≤ w * (2 * R * 𝔟.aux_sym_332 - h_step_14035) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top aux_sym_10106
    rw [ENNReal.toReal_add h_step_33962 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [h_step_27367, hn'] at e2
    have h1 := le_max_left (w * h_step_14035) 0
    have h2 : max (w * (2 * R * 𝔟.aux_sym_332)) 0 = w * (2 * R * 𝔟.aux_sym_332) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have h_step_12338 : ∀ e : ℕ, ((T.rel I N).toReal - w * (2 * R * 𝔟.aux_sym_332 - h_step_14035)) / w ≤
      (T.rel I ((A.aux_sym_2528 P (𝔟.b e)).map (AuxNs4651.ev s e) ⊔ T.aux_sym_9569 (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I ((A.aux_sym_2528 P (𝔟.b e)).map (AuxNs4651.ev s e) ⊔ T.aux_sym_9569 (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (AuxNs2399.aux_le_lem_9646 _ _ le_sup_right)
      have h' := AuxNs4651.ennreal_eq_lem_11 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.aux_sym_7315 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (padicValInt P (s - u) : ENNReal) *
        T.rel I ((A.aux_sym_2528 P (𝔟.b e)).map (AuxNs4651.ev s e) ⊔ T.aux_sym_9569 (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_step_33962⟩) (key e)
    rw [ENNReal.toReal_add hm h_step_33962, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_step_22472, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - w * (2 * R * 𝔟.aux_sym_332 - h_step_14035)) / w ≤ iInfDef_5 P 𝔟 s (2 * R) :=
    le_ciInf h_step_12338
  have hτ' : (T.rel I N).toReal ≤ w * (2 * R * 𝔟.aux_sym_332 - h_step_14035) + w * iInfDef_5 P 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_step_22472] at hτ
    linarith [mul_comm (iInfDef_5 P 𝔟 s (2 * R)) w]
  have hb : ((R : ℝ) - z.aux_sym_181) * (aux_sym_521 : ℝ) * T.aux_sym_332 I - (T.rel I N).toReal ≤
      T.aux_sym_6907 I ((A.pl P).aux_sym_344 (aux_sym_521 • z)).pt.1 := AuxNs4651.le_of_nnreal_lem_15 (A.pl P) hpure.1 z aux_sym_521 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrixDef_241 (aux_sym_3825 u) z R = h_step_14035 - R * 𝔟.aux_sym_332 := rfl
  show w * (𝔟.matrixDef_241 (aux_sym_3825 u) z R - z.aux_sym_181 * 𝔟.aux_sym_332 - iInfDef_5 P 𝔟 s (2 * R)) ≤
    T.aux_sym_6907 I ((A.pl P).aux_sym_344 (aux_sym_521 • z)).pt.1
  rw [hcon]
  calc w * (h_step_14035 - R * 𝔟.aux_sym_332 - z.aux_sym_181 * 𝔟.aux_sym_332 - iInfDef_5 P 𝔟 s (2 * R))
      = ((R : ℝ) - z.aux_sym_181) * w * 𝔟.aux_sym_332 -
          (w * (2 * R * 𝔟.aux_sym_332 - h_step_14035) + w * iInfDef_5 P 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.aux_sym_181) * w * 𝔟.aux_sym_332 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

theorem measure_integrable_lem_2 (c : AuxStruct209 A.M) (s : ℤ) (E : ℝ) :
    MeasureTheory.Integrable fun a => iInfDef_5 P (c.step a) s E := by
  have h := aux_sym_10033.AuxNs784.integrable_lem_91 c (fun 𝔟 => iInfDef_5 P 𝔟 s E) (aux_eq_zero_lem_43 P s E)
    (aux_eq_zero_lem_1446 P s E)
  simpa using h

theorem integral_le_lem_16 (c : AuxStruct209 A.M) {s u : ℤ} (aux_sym_10045 : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) :
    c.matrixDef_241 (aux_sym_3825 u) z R - z.aux_sym_181 * (c.aux_sym_347 ((s : ℚ), 1)).aux_sym_181 - ∫ a, iInfDef_5 P (c.step a) s (2 * R) ≤
      (A.pl P).b (c.aux_sym_347 ((s : ℚ), 1)) ((A.pl P).aux_sym_344 z) := by
  classical
  set p : ℚ × ℚ := ((s : ℚ), 1) with h_step_12248
  have hp : p ≠ 0 := by simp [h_step_12248, Prod.ext_iff]
  have h_step_34699 : s - u ≠ 0 := sub_ne_zero.2 aux_sym_10045
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 h_step_34699) hd
  set aux_sym_521 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with aux_sym_5980
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_step_22472 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((aux_sym_521 : ℝ≥0) : ℝ) = w := by simp [aux_sym_5980, hw]
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_sym_4249.aux_sym_1256.aux_eq_lem_4943 A
  set y := c.aux_sym_347 p with hy
  have aux_sym_5024 : ∀ a, y.step a = (c.step a).aux_sym_347 p := fun a => AuxNs639.aux_sym_1662 _ a
  have h_step_8513 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : AuxNs4727 A.M => 𝔟.aux_sym_347 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (aux_sym_5024 a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := (A.pl P).aux_sym_344 (aux_sym_521 • z) with aux_sym_1930
  have h_step_53565 : (A.pl P).aux_sym_10069 n0 = 0 := ((A.pl P).dist_nnreal_eq_zero_lem (aux_sym_521 • z) 0).2.1
  have hg : (aux_sym_3825 u).det ≠ 0 := by simp [aux_sym_3825, Matrix.det_fin_two]
  set f : AuxNs4727 A.M → ℝ := fun 𝔟 =>
    𝔟.matrixDef_241 (aux_sym_3825 u) z R - z.aux_sym_181 * 𝔟.aux_sym_332 - iInfDef_5 P 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_241 (aux_sym_3825 u) z R - if a < 0 then z.aux_sym_181 else 0 :=
    aux_sym_10033.AuxNs784.integrable_lem_91 c (fun 𝔟 => 𝔟.matrixDef_241 (aux_sym_3825 u) z R)
      (by simp only [aux_sym_10033.AuxNs784.eq_of_matrix_det_lem_94 hg hz, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076])
      (by simp only [aux_sym_10033.AuxNs784.eq_of_matrix_det_lem_94 hg hz, aux_sym_6440.aux_eq_lem_4633])
  have hI2 := aux_sym_6440.integrable_lt_lem y
  have aux_sym_6526 := measure_integrable_lem_2 P c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrixDef_241 (aux_sym_3825 u) z R - if a < 0 then z.aux_sym_181 else 0) -
        z.aux_sym_181 * (AuxStruct315.val (y.step a) - if a < 0 then aux_sym_127 (A.M.Sub Unit) else 0) -
          iInfDef_5 P (c.step a) s (2 * R) := by
    funext a
    rw [aux_sym_5024 a, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_sym_5305 _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have aux_sym_5952 : MeasureTheory.Integrable fun a =>
      ((c.step a).matrixDef_241 (aux_sym_3825 u) z R - if a < 0 then z.aux_sym_181 else 0) -
        z.aux_sym_181 * (AuxStruct315.val (y.step a) - if a < 0 then aux_sym_127 (A.M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_step_21752 : ∫ a, f (c.step a) =
      c.matrixDef_241 (aux_sym_3825 u) z R - z.aux_sym_181 * y.aux_sym_181 - ∫ a, iInfDef_5 P (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub aux_sym_5952 aux_sym_6526,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← aux_sym_6440.integral_lt_lem_2]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact aux_sym_5952.sub aux_sym_6526
  have hgint : MeasureTheory.Integrable fun a => A.aux_sym_7820 P ((c.step a).aux_sym_347 p) n0 := by
    have h' := aux_sym_10033.AuxNs784.integrable_lem_91 c (fun 𝔟 => A.aux_sym_7820 P (𝔟.aux_sym_347 p) n0)
      (by simp only [AuxNs4727.aux_eq_lem_3140]; exact aux_sym_279.aux_eq_zero_lem_1641 P n0)
      (by simp only [AuxNs4727.aux_eq_lem_3140]; exact aux_sym_279.aux_eq_zero_lem_800 P h_step_53565)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have aux_sym_2202 : ∀ a, w * f (c.step a) ≤ A.aux_sym_7820 P ((c.step a).aux_sym_347 p) n0 :=
    fun a => nnreal_le_lem_79 P (c.deg a) aux_sym_10045 hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, A.aux_sym_7820 P ((c.step a).aux_sym_347 p) n0 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint aux_sym_2202
  rw [MeasureTheory.integral_const_mul, h_step_21752] at hmono
  have hby : (A.pl P).b y n0 = ∫ a, A.aux_sym_7820 P ((c.step a).aux_sym_347 p) n0 := by
    rw [aux_sym_279.integral_eq_lem_46 P h_step_8513 h_step_53565]
    simp_rw [aux_sym_5024]
  rw [← hby] at hmono
  have h_step_25184 : ∀ n, (A.pl P).b y n = (A.pl P).b y.aux_sym_2728 n := fun n => by
    have h' := (A.pl P).aux_sym_1544 1 (-y.aux_sym_181) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have h_step_13830 : ∀ (x : A.M.F) (t : ℝ≥0), (A.pl P).aux_sym_344 (t • x) = (A.pl P).aux_sym_344 (t • x.aux_sym_2728) := by
    intro x t
    show (A.pl P).fld_2693 (t • x).aux_sym_2728 = (A.pl P).fld_2693 (t • x.aux_sym_2728).aux_sym_2728
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.aux_eq_lem_9342 hm]
  have hy0 : y.aux_sym_2728.aux_sym_181 = 0 := aux_sym_6440.aux_eq_zero_lem_991 hm y
  have hx0 : (aux_sym_521 • z.aux_sym_2728).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_zero_lem_991 hm, mul_zero]
  have aux_sym_1386 : (1 : ℝ≥0) ≤ aux_sym_521 := by rw [aux_sym_5980]; exact_mod_cast hw1
  have h_step_44071 : aux_sym_521⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_1386
  have aux_sym_9897 := le_of_nnreal_lem_52 (A.pl P) hy0 hx0 h_step_44071
  have aux_sym_2439 : aux_sym_521 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos aux_sym_1386)
  have h_step_55426 : aux_sym_521⁻¹ • aux_sym_521 • z.aux_sym_2728 = z.aux_sym_2728 := by rw [smul_smul, inv_mul_cancel₀ aux_sym_2439, one_smul]
  rw [h_step_55426] at aux_sym_9897
  have e1 : (A.pl P).b y n0 = (A.pl P).b y.aux_sym_2728 ((A.pl P).aux_sym_344 (aux_sym_521 • z.aux_sym_2728)) := by
    rw [h_step_25184, aux_sym_1930, h_step_13830]
  have e2 : (A.pl P).b y ((A.pl P).aux_sym_344 z) = (A.pl P).b y.aux_sym_2728 ((A.pl P).aux_sym_344 z.aux_sym_2728) := by
    rw [h_step_25184]
    have h' := h_step_13830 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_step_13440 : ((aux_sym_521⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_step_13440, ← e1] at aux_sym_9897
  calc _ = 1 / w * (w * (c.matrixDef_241 (aux_sym_3825 u) z R - z.aux_sym_181 * y.aux_sym_181 -
          ∫ a, iInfDef_5 P (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * (A.pl P).b y n0 := by gcongr
    _ ≤ _ := aux_sym_9897

end aux_sym_9833
