module

public import Proofs.Measure.MeasureZmodFilter11
import Proofs.Measure.MeasureMatrixDetEqZero4
import Proofs.Measure.MeasureDistNnrealEq6
import Proofs.Measure.MeasureMatrixDetEqZero5
import Proofs.Measure.MeasureMatrixDet24
import Proofs.General.AuxEqLemmas43
import Proofs.Matrix.MatrixLogNnreal
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolyDet3
import Proofs.Matrix.MatrixDetFinsetEq7
import Proofs.Measure.MeasureMatrixDet33
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.AuxNs6590

variable {w : aux_sym_9833.AuxNs1686}

def zmodDef_28 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

private theorem eq_of_zmod_finset_lem_14 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    (w.core P).aux_decl_62 (aux_sym_312 (P : ℕ) C Z r) = aux_sym_10283 (P : ℕ) (C.map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)))
      (fun s => (w.core P).aux_decl_62 (Z (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))) (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) r) := by
  unfold aux_sym_312 Core.aux_decl_62
  rw [aux_eq_lem_12801]

private theorem aux_iff_lem_1933 (P : Nat.Primes) (x y : ℤ) : (x : aux_sym_7243 P) = (y : aux_sym_7243 P) ↔ ((P : ℕ) : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (aux_sym_7243 P) (P : ℕ)]

private theorem aux_eq_zero_lem_1773 (P : Nat.Primes) {k : ℕ} {ν : Fin k → ℤ} {pt : ℤ × ℤ}
    (hd : ∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') (ho : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2) :
    (Function.Injective fun v => ((ν v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ∧
      (∀ v, aux_sym_4479 (aux_sym_439 (ν v)) (aux_sym_10033.aux_sym_283 ((ν v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) = 0) ∧
      aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (zmodDef_28 (P : ℕ) pt) ∉ Set.range (fun v => ((ν v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ∧
      (aux_sym_10033.aux_sym_283 (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (zmodDef_28 (P : ℕ) pt))).1 * (pt.2 : aux_sym_7243 P) =
        (aux_sym_10033.aux_sym_283 (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (zmodDef_28 (P : ℕ) pt))).2 * (pt.1 : aux_sym_7243 P) ∧
      (∀ v, aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (AuxNs269.aux_sym_205 (P : ℕ) (some (ν v))) = ((ν v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ∧
      Function.Injective fun v => AuxNs269.aux_sym_205 (P : ℕ) (some (ν v)) := by
  have aux_sym_8683 : ∀ a : ℤ, aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (AuxNs269.aux_sym_205 (P : ℕ) (some a)) = ((a : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) :=
    fun a => by simp [aux_sym_4249.aux_sym_1256.aux_sym_138, AuxNs269.aux_sym_205]
  have hinj : Function.Injective fun v => ((ν v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
    intro v v' h
    by_contra aux_sym_8036
    exact hd v v' aux_sym_8036 ((aux_iff_lem_1933 P _ _).1 (OnePoint.coe_injective h))
  refine ⟨hinj, fun v => ?_, ?_, ?_, fun v => aux_sym_8683 (ν v), ?_⟩
  · simp [aux_sym_4479, aux_sym_439, aux_sym_10033.aux_sym_283]
  · rintro ⟨v, aux_sym_6589⟩
    unfold zmodDef_28 at aux_sym_6589
    split_ifs at aux_sym_6589 with h0
    · simp [aux_sym_4249.aux_sym_1256.aux_sym_138] at aux_sym_6589
    · have h2 : (pt.2 : aux_sym_7243 P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective
        simpa using h
      simp [aux_sym_4249.aux_sym_1256.aux_sym_138] at aux_sym_6589
      apply ho v
      rw [← aux_iff_lem_1933]
      push_cast
      rw [aux_sym_6589]
      field_simp
  · unfold zmodDef_28
    split_ifs with h0
    · have h2 : (pt.2 : aux_sym_7243 P) = 0 := by
        have := congrArg (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)) h0
        simpa using this
      simp [aux_sym_4249.aux_sym_1256.aux_sym_138, aux_sym_10033.aux_sym_283, h2]
    · have h2 : (pt.2 : aux_sym_7243 P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective
        simpa using h
      simp [aux_sym_4249.aux_sym_1256.aux_sym_138, aux_sym_10033.aux_sym_283]
      field_simp
  · intro v v' h
    apply hinj
    have := congrArg (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P)) h
    simp only [aux_sym_8683] at this
    exact this

open Classical in
theorem zmod_dist_le_lem_30 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_step_33949 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (aux_sym_2202 : auxDef_4804 ν pt) (aux_sym_2965 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_step_25335 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_step_50127 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (z : Fin k → AuxStruct302 w Γ) {o : ℝ} (ho : ∀ v, AuxNs5581 (z v) (R / t) o)
    (hz : ∀ v, AuxNs207.AuxNs243 (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    sc.ω.AuxNs6603 (1 / sc.T) fun P =>
      (Function.Injective fun v => AuxNs269.aux_sym_205 (P : ℕ) (some (ν v))) ∧
      ∀ (y : Fin k → (w.core P).W'.M.F) (Z : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F),
        (∀ v, Z (AuxNs269.aux_sym_205 (P : ℕ) (some (ν v))) = t • y v) →
        dist (w.A.auxDef_6224 P ((aux_sym_5632 hν pt t R z).Y X))
          ((w.core P).aux_decl_62 (((k : ℝ≥0) * t)⁻¹ •
            aux_sym_312 (P : ℕ) (Finset.univ.image fun v => AuxNs269.aux_sym_205 (P : ℕ) (some (ν v))) Z (zmodDef_28 (P : ℕ) pt))) ≤
          2 * (∑ v, dist (w.A.auxDef_6224 P ((z v).Y X)) ((w.core P).aux_decl_62 (y v))) / k + 10 * o + 20 / t + 10 / sc.T := by
  classical
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have h_step_13020 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_12154 : (0 : ℝ) < t := lt_of_lt_of_le h_step_41466 htT
  have aux_sym_9449 : 0 < t := by exact_mod_cast h_step_12154
  have aux_sym_9068 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  set H : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_41540
  have h_step_6656 : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT : H ≤ sc.T := by
    calc H ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_6475 : 0 ≤ o := by
    obtain ⟨u, -, hud⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hud
  have h_step_43166 : ∀ v, ∃ aux_sym_5312 : w.A.M.F, w.A.AuxNs1526 aux_sym_5312 ∧ aux_sym_10033.AuxNs2652 aux_sym_5312 (2 * R + 2) ∧ w.d.D aux_sym_5312 ≤ t * sc.G ^ 20 ∧
      dist aux_sym_5312 (t • (z v).Y X) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) := by
    intro v
    obtain ⟨u, h_step_1129, hud⟩ := ho v X hX
    exact dist_le_of_nnreal_lem_73 w ((z v).mean X hX) aux_sym_9449 h_step_1129 hud (hz v X hX)
  choose aux_sym_5312 h_step_44836 h_step_31652 h_step_37703 h_step_246 using h_step_43166
  have hℓ : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) (t • (z v).Y X) ≤ 2 * (t * o) + 1 := by
    intro v
    obtain ⟨u, h_step_1129, hud⟩ := ho v X hX
    exact dist_le_lem_372 aux_sym_9449 h_step_1129 hud
  set aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => aux_sym_439 (ν v) with h_step_5611
  have aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1 := fun v => det_lem_46 (ν v)
  have hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0 := aux_lem_11125 hν
  set D₂ := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_5312 (2 * R + 2) h_step_31652 with h_step_1551
  set F₂ := D₂.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) with hF₂
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 aux_sym_2202.1
  have aux_sym_2439 : ((pt.1 : ℚ), (pt.2 : ℚ)) ≠ 0 := aux_ne_zero_lem_1058 0 zero_ne_one hp
  set cc : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hcc
  have h_step_45617 : (cc : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hcc]; push_cast; ring
  have hY : (aux_sym_5632 hν pt t R z).Y X = cc • ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728 := rfl
  have h_step_23817 := aux_sym_10033.dist_sum_le_lem_20 (nnrealDef_29 hν t R z X) D₂ rfl _ aux_sym_2439
  have aux_sym_1439 : ∀ v, (nnrealDef_29 hν t R z X).z v = aux_sym_10033.aux_decl_664 R (t • (z v).Y X) := fun v => rfl
  have h_step_43703 : ∀ v, D₂.z v = aux_sym_5312 v := fun v => rfl
  simp only [aux_sym_1439, h_step_43703] at h_step_23817
  have aux_sym_9320 : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) (aux_sym_5312 v) ≤ 3 + 2 * (t * (1 / sc.T)) + 6 * (t * o) := by
    intro v
    have := dist_triangle (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) (t • (z v).Y X) (aux_sym_5312 v)
    linarith [hℓ v, h_step_246 v, dist_comm (aux_sym_5312 v) (t • (z v).Y X)]
  have h_step_4924 : dist ((aux_sym_5632 hν pt t R z).Y X) (cc • F₂.aux_sym_2728) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := by
    rw [hY, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    gcongr
    calc _ ≤ _ := aux_sym_6440.dist_le_lem_184 (aux_eq_lem_4943 w.A) _ _
      _ ≤ _ := h_step_23817
      _ ≤ ∑ _v : Fin k, (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o)) := Finset.sum_le_sum fun v _ => aux_sym_9320 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  set Hn : ℕ := ⌈H⌉₊ with h_step_38948
  have h_step_12313 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (by
    rw [h_step_38948]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have h_step_44082 : (Hn : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsup : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn := by
    intro v
    have hν' : (ν v).natAbs ≤ Hn := by
      have h1 : ((ν v).natAbs : ℝ) ≤ H := by rw [Nat.cast_natAbs, Int.cast_abs]; exact aux_sym_2965.1 v
      exact_mod_cast h1.trans (Nat.le_ceil H)
    unfold aux_sym_109
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [aux_sym_9587, aux_sym_439, h_step_12313, hν']
  have hoff : ∀ v, aux_sym_9587 v 0 0 * pt.1 + aux_sym_9587 v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply aux_sym_2202.2 v
    simp [aux_sym_9587, aux_sym_439] at h
    linarith
  have hB : ∑ v, w.d.D (aux_sym_5312 v) ≤ k * (t * sc.G ^ 20) := by
    calc _ ≤ ∑ _v : Fin k, t * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_step_37703 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_515 : (k : ℝ) ≤ sc.G := h_step_33949.trans (hHT.trans h_step_13020)
  have hQ : (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 5 := by
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
    have h_step_2433 : ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 4 := by push_cast; linarith
    calc (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ sc.G * (4 * sc.G ^ 4) := by gcongr
      _ = 4 * sc.G ^ 5 := by ring
  have h_step_27561 : (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G ^ 22 := by
    calc (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G * (sc.G * sc.G ^ 20) := by gcongr
      _ = sc.G ^ 22 := by ring
  have hL : Real.log (2 * Hn * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ))) ≤ 16 * sc.G ^ 6 := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : (Hn : ℝ) ≤ 2 * sc.G := by linarith
    calc 2 * (Hn : ℝ) * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ)) ≤ 2 * (2 * sc.G) * (4 * sc.G ^ 5) := by gcongr
      _ = 16 * sc.G ^ 6 := by ring
  have h_step_29987 := aux_le_lem_6610 h_step_49552 h_step_13020 hΛ (by positivity) hQ h_step_27561 hL
  have hM1 := dist_finset_eq_zero_of_matrix_lem_2 w.aux_sym_8186 sc.ω (by positivity : (0 : ℝ) < 1 / (2 * sc.T)) aux_sym_9587 aux_sym_6395 hap h_step_12313 hsup hp hoff aux_sym_5312
    h_step_31652 h_step_44836 hB h_step_29987
  have hM2 := aux_ne_lem_68 sc.ω hν aux_sym_2202 h_step_6656 h_step_33949 aux_sym_2965.1 aux_sym_2965.2.1 aux_sym_2965.2.2
  have hn := aux_le_lem_3337 h_step_49552 h_step_13020 hΛ (by linarith) hHT
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hM2 hM1) (by
    have : 1 / (2 * sc.T) + 1 / (2 * sc.T) = 1 / sc.T := by field_simp; ring
    linarith) ?_
  intro P _ hPQ
  obtain ⟨⟨hd, h_step_28783⟩, hfP⟩ := hPQ
  obtain ⟨h_step_36340, aux_sym_10077, h_step_21342, aux_sym_8119, h_step_50318, h_step_38312⟩ := aux_eq_zero_lem_1773 P hd h_step_28783
  refine ⟨h_step_38312, fun y Z aux_sym_5944 => ?_⟩
  set nd : Fin k → OnePoint (aux_sym_7243 P) := fun v => ((ν v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with hnd
  set s : OnePoint (aux_sym_7243 P) := aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (zmodDef_28 (P : ℕ) pt) with hs
  set h_step_48239 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
    fun u => (w.core P).aux_decl_62 (Z (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) u)) with h_step_27525
  have h_step_26856 : ∀ v, h_step_48239 (nd v) = t • (w.core P).aux_decl_62 (y v) := by
    intro v
    simp only [h_step_27525, hnd]
    rw [← h_step_50318 v, Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective, aux_sym_5944 v, Core.eq_of_nnreal_lem_250]
  have hC : (Finset.univ.image fun v => AuxNs269.aux_sym_205 (P : ℕ) (some (ν v))).map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) =
      Finset.univ.image nd := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  have htarget : (w.core P).aux_decl_62 (cc • aux_sym_312 (P : ℕ) (Finset.univ.image fun v => AuxNs269.aux_sym_205 (P : ℕ) (some (ν v))) Z
      (zmodDef_28 (P : ℕ) pt)) = cc • aux_sym_10283 (P : ℕ) (Finset.univ.image nd) h_step_48239 s := by
    rw [Core.eq_of_nnreal_lem_250, eq_of_zmod_finset_lem_14, hC]
  rw [htarget]
  have h_step_7890 : aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := AuxNs57.aux_sym_1852 (w.A.res P)
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  set H₀ := aux_sym_10283 (P : ℕ) (Finset.univ.image nd) h_step_48239 s with h_step_265
  set aux_sym_3308 : Fin k → ℝ := fun v => dist (w.A.auxDef_6224 P ((z v).Y X)) ((w.core P).aux_decl_62 (y v)) with h_step_37899
  have h_step_12800 := hfP nd h_step_36340 aux_sym_10077 s h_step_21342 aux_sym_8119 h_step_48239
  have h_step_28276 : ∀ v, |((w.core P).aux_decl_62 (y v)).aux_sym_181| ≤ aux_sym_3308 v := by
    intro v
    have h := aux_sym_6440.dist_le_lem_339 h_step_7890 (w.A.auxDef_6224 P ((z v).Y X)) ((w.core P).aux_decl_62 (y v))
    rw [(aux_eq_lem_3563 P _).1, (z v).mean X hX, zero_sub, abs_neg] at h
    exact h
  have h_step_19254 : |H₀.aux_sym_181| ≤ t * ∑ v, aux_sym_3308 v := by
    rw [h_step_265, sum_eq_lem_879 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := h_step_48239) (s := s),
      Finset.sum_image (fun a _ b _ h => h_step_36340 h)]
    simp only [h_step_26856, aux_sym_6440.aux_sym_1080]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg h_step_12154.le]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => h_step_28276 v)
  have h_step_46732 : dist (w.A.auxDef_6224 P F₂).aux_sym_2728 H₀ ≤ dist (w.A.auxDef_6224 P F₂) H₀ + |H₀.aux_sym_181| := by
    set G₀ := w.A.auxDef_6224 P F₂
    have h1 := aux_sym_6440.dist_eq_lem_100 h_step_7890 G₀.aux_sym_2728 H₀
    rw [aux_sym_6440.aux_eq_lem_9342 h_step_7890, aux_sym_6440.aux_eq_zero_lem_991 h_step_7890] at h1
    have h2 := aux_sym_6440.dist_le_lem_184 h_step_7890 G₀ H₀
    have h3 := dist_nonneg (x := G₀.aux_sym_2728) (y := H₀.aux_sym_2728)
    have h4 := dist_nonneg (x := G₀.aux_sym_2728) (y := H₀)
    have h5 := dist_nonneg (x := G₀) (y := H₀)
    have aux_sym_10106 := abs_nonneg H₀.aux_sym_181
    have h7 := sq_abs H₀.aux_sym_181
    have hb2 : dist G₀.aux_sym_2728 H₀.aux_sym_2728 ^ 2 ≤ dist G₀ H₀ ^ 2 := by nlinarith only [h2, h3]
    have aux_sym_2090 : dist G₀.aux_sym_2728 H₀ ^ 2 ≤ (dist G₀ H₀ + |H₀.aux_sym_181|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, aux_sym_10106]
    nlinarith only [aux_sym_2090, h4, h5, aux_sym_10106]
  have h_step_51359 : ∀ v, dist (w.A.auxDef_6224 P (aux_sym_5312 v)) (h_step_48239 (nd v)) ≤ (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * aux_sym_3308 v := by
    intro v
    rw [h_step_26856 v]
    have h1 : dist (w.A.auxDef_6224 P (aux_sym_5312 v)) (w.A.auxDef_6224 P (t • (z v).Y X)) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) :=
      (aux_lem_20003 P _ _).trans (h_step_246 v)
    have h2 : dist (w.A.auxDef_6224 P (t • (z v).Y X)) (t • (w.core P).aux_decl_62 (y v)) = t * aux_sym_3308 v := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    linarith [dist_triangle (w.A.auxDef_6224 P (aux_sym_5312 v)) (w.A.auxDef_6224 P (t • (z v).Y X)) (t • (w.core P).aux_decl_62 (y v))]
  have hsum : ∑ v, dist (w.A.auxDef_6224 P (aux_sym_5312 v)) (h_step_48239 (nd v)) ≤
      k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, aux_sym_3308 v := by
    calc _ ≤ ∑ v, ((2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * aux_sym_3308 v) := Finset.sum_le_sum fun v _ => h_step_51359 v
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
  have h_step_54089 : dist (w.A.auxDef_6224 P (cc • F₂.aux_sym_2728)) (cc • H₀) ≤
      (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, aux_sym_3308 v) +
        t * ∑ v, aux_sym_3308 v) := by
    rw [aux_sym_279.eq_of_nnreal_lem_449, Lift.aux_eq_lem_12875, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    gcongr
    linarith
  have h_step_37109 : dist (w.A.auxDef_6224 P ((aux_sym_5632 hν pt t R z).Y X)) (w.A.auxDef_6224 P (cc • F₂.aux_sym_2728)) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := (aux_lem_20003 P _ _).trans h_step_4924
  have h_step_35581 := dist_triangle (w.A.auxDef_6224 P ((aux_sym_5632 hν pt t R z).Y X)) (w.A.auxDef_6224 P (cc • F₂.aux_sym_2728)) (cc • H₀)
  set aux_sym_2788 := ∑ v, aux_sym_3308 v with hSd
  have aux_sym_7550 : (0 : ℝ) < k * t := by positivity
  have e1 : (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) = 3 / t + 2 / sc.T + 6 * o := by
    rw [h_step_45617]; field_simp
  have e2 : (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * aux_sym_2788) + t * aux_sym_2788) =
      1 / (4 * sc.T * (k * t)) + (2 / t + 2 / sc.T + 4 * o) + 2 * aux_sym_2788 / k := by
    rw [h_step_45617]; field_simp; ring
  have aux_sym_7858 : 1 / (4 * sc.T * (k * t)) ≤ 1 / t := by
    apply one_div_le_one_div_of_le h_step_12154
    have h1 : (1 : ℝ) ≤ 4 * sc.T * k := by nlinarith only [h_step_49552, aux_sym_9068]
    calc (t : ℝ) = 1 * t := (one_mul _).symm
      _ ≤ (4 * sc.T * k) * t := by gcongr
      _ = 4 * sc.T * (k * t) := by ring
  have aux_sym_755 : 2 * aux_sym_2788 / k = 2 * (∑ v, dist (w.A.auxDef_6224 P ((z v).Y X)) ((w.core P).aux_decl_62 (y v))) / k := rfl
  have aux_sym_6565 : 0 ≤ 1 / (t : ℝ) := by positivity
  have h_step_53039 : 0 ≤ 1 / sc.T := by positivity
  have f1 : 20 / (t : ℝ) = 20 * (1 / t) := by ring
  have f2 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  have aux_sym_2616 : 3 / (t : ℝ) = 3 * (1 / t) := by ring
  have aux_sym_9157 : 2 / (t : ℝ) = 2 * (1 / t) := by ring
  have aux_sym_3991 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [h_step_35581, h_step_37109, h_step_54089, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6565, h_step_53039, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991]

end aux_sym_10207.aux_sym_86.AuxNs4733
