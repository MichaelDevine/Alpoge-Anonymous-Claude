module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureDistNnreal16
import Proofs.General.NnrealIInfISupEq
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolyMatrixNeZero2
import Proofs.Measure.MeasureDetPrimeNe2
import Proofs.Matrix.MatrixDetZmodEq20
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Measure.MeasureZmodPrimeLe66
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Metric.ZmodDistLog7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}
variable {h_step_19213 Γ aux_sym_9070 : Type} [Fintype h_step_19213] [Fintype Γ] [Fintype aux_sym_9070] {k : ℕ} {ν : Fin k → ℤ}

private theorem dist_le_lem_346 (u x F : w.A.M.F) :
    dist u (x ⊞₂ F) ^ 2 ≤ dist u x ^ 2 + aux_sym_2804 F ^ 2 + 2 * aux_sym_6129 x F - 2 * aux_sym_6129 u F := by
  have h1 := dist_lem u (x ⊞₂ F)
  have h2 := dist_lem u x
  have h3 := aux_eq_lem_15214 x F
  have h4 := aux_lem_27896 u x F
  nlinarith

private theorem aux_lem_24703 {Δ : Type} {Z : aux_sym_1797 → Δ} {y : w.A.M.F} (h : aux_sym_34 Z y) (R : ℕ) (t : ℝ≥0) :
    aux_sym_34 Z (aux_sym_10033.aux_decl_664 R (t • y)) := by
  intro g hg
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_192, AuxNs1811.aux_eq_lem_7620, ← AuxStruct53.aux_sym_192,
    ← AuxStruct53.aux_eq_lem_22, smul_comm g t y, h g hg]

private theorem nnreal_eq_lem_76 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : aux_sym_10033.AuxNs2652 L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
      (fun _ => L) R (fun _ => hL)).aux_sym_228.aux_sym_347 p = (k : ℝ≥0) • L := by
  set D := matrixDetDef_15 (A := w.A) (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.aux_sym_127 = 1 := aux_eq_lem_4943 w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with h_step_50861
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = aux_sym_10033.aux_sym_439 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, matrixDetDef_15, aux_sym_439, aux_sym_10033.aux_sym_439, N, ]
  have h_step_14260 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ k * aux_sym_2804 L := by
    have h1 := (AuxNs1028.dist_sum_le_lem_25 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [AuxNs1028.aux_eq_lem_15758 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, aux_sym_6129 (D.z v) L ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 p) L := aux_sym_10033.aux_sym_233 D p hp L
  have hsum : ∑ v, aux_sym_6129 (D.z v) L = k * aux_sym_2804 L ^ 2 := by
    have hz : ∀ v, aux_sym_6129 (D.z v) L = aux_sym_2804 L ^ 2 := fun _ => aux_sym_2604 L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_lem (D.aux_sym_228.aux_sym_347 p) ((k : ℝ≥0) • L)
  rw [aux_eq_lem_14871, eq_of_nnreal_lem_359] at hd
  have hF0 := aux_sym_6881 (D.aux_sym_228.aux_sym_347 p)
  have h_step_14704 := aux_sym_6881 L
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2 ≤ (k * aux_sym_2804 L) ^ 2 := pow_le_pow_left₀ hF0 h_step_14260 2
  have hle : dist (D.aux_sym_228.aux_sym_347 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.aux_sym_228.aux_sym_347 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.aux_sym_228.aux_sym_347 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem nnreal_eq_lem_15 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : aux_sym_740 u (R / t)) : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ aux_sym_9449, neg_mul, div_mul_cancel₀ _ aux_sym_9449.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) aux_sym_9449

private theorem dist_le_lem_252 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u x ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have aux_sym_3783 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • x)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • x).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [nnreal_eq_lem_15 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)), dist_comm (t • u) (t • x)]


private theorem dist_le_of_nnreal_lem_47 (x : w.A.M.F) (t : ℝ≥0) :
    ∃ R' : ℕ, dist (aux_sym_10033.aux_decl_664 R' (t • x)) (t • x) ≤ 2 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  obtain ⟨n, hn⟩ := ((aux_sym_6440.tendsto_nhds_lem_263 (t • x)).eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have aux_sym_3783 : dist ((t • x).aux_decl_133 (n : ℝ≥0)) (aux_sym_10033.aux_decl_664 n (t • x)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • x).aux_decl_133 (n : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h3 := dist_triangle (aux_sym_10033.aux_decl_664 n (t • x)) ((t • x).aux_decl_133 (n : ℝ≥0)) (t • x)
  linarith [dist_comm (aux_sym_10033.aux_decl_664 n (t • x)) ((t • x).aux_decl_133 (n : ℝ≥0)),
    dist_comm ((t • x).aux_decl_133 (n : ℝ≥0)) (t • x)]

private theorem aux_le_lem_8524 {D d h_step_46425 e₀ e₁ o t : ℝ} (hD : 0 ≤ D) (h_step_27243 : 0 ≤ h_step_46425) (he₀ : 0 ≤ e₀) (ho : 0 ≤ o)
    (ht : 0 < t) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ h_step_46425 + (e₀ + 4 * o + 16 / t))
    (hsq : D ^ 2 ≤ d ^ 2 + h_step_46425 ^ 2 + 2 * e₁ - 2 * h_step_46425 ^ 2) :
    D ≤ 100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (h_step_46425 + 1)) + o + 1 / t) := by
  set b := e₀ + o + 1 / t with hb
  set a := e₀ + 4 * o + 16 / t with ha
  have aux_sym_799 : 0 < 1 / t := by positivity
  have aux_sym_989 : 0 < b := by rw [hb]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : a ≤ 16 * b := by
    rw [ha, hb]
    have : 16 / t = 16 * (1 / t) := by ring
    linarith
  set S1 := √e₁ with hS1
  set aux_sym_7370 := √(b * (h_step_46425 + 1)) with hS2
  have h_step_36010 : 0 ≤ S1 := Real.sqrt_nonneg _
  have h_step_14798 : 0 ≤ aux_sym_7370 := Real.sqrt_nonneg _
  have he1 : e₁ ≤ S1 ^ 2 := by
    rcases le_or_gt 0 e₁ with h | h
    · rw [hS1, Real.sq_sqrt h]
    · nlinarith [sq_nonneg S1]
  have h_step_34255 : aux_sym_7370 ^ 2 = b * (h_step_46425 + 1) := by
    rw [hS2, Real.sq_sqrt]
    positivity
  have h_step_28296 : d ^ 2 ≤ (h_step_46425 + a) ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
  have aux_sym_8433 : D ^ 2 ≤ (100 * (b + S1 + aux_sym_7370)) ^ 2 := by
    have h1 : D ^ 2 ≤ 2 * a * h_step_46425 + a ^ 2 + 2 * S1 ^ 2 := by nlinarith
    have h2 : 2 * a * h_step_46425 ≤ 32 * (b * h_step_46425) := by nlinarith
    have h3 : a ^ 2 ≤ 256 * b ^ 2 := by nlinarith
    have h4 : b * h_step_46425 ≤ aux_sym_7370 ^ 2 := by rw [h_step_34255]; nlinarith
    nlinarith [mul_nonneg aux_sym_989.le h_step_36010, mul_nonneg aux_sym_989.le h_step_14798, mul_nonneg h_step_36010 h_step_14798]
  have h_step_12408 : 0 ≤ 100 * (b + S1 + aux_sym_7370) := by positivity
  have h_step_19628 : D ≤ 100 * (b + S1 + aux_sym_7370) := by
    by_contra h
    have h' : 100 * (b + S1 + aux_sym_7370) < D := lt_of_not_ge h
    nlinarith
  have h_step_12015 : 100 * (e₀ + S1 + aux_sym_7370 + o + 1 / t) = 100 * (b + S1 + aux_sym_7370) := by rw [hb]; ring
  rw [h_step_12015]
  exact h_step_19628

theorem dist_le_of_nnreal_lem_75 (hk : 0 < k) (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (ξ : Fin k → AuxStruct302 w h_step_19213) (h_step_55555 : Fin k → AuxStruct302 w Γ) (j : aux_sym_9070 × Γ → h_step_19213)
    (hj : AuxNs234 j) {e₀ e₁ o : ℝ} (he₀ : 0 ≤ e₀) (ho : 0 ≤ o) (hξ : ∀ v, AuxNs5581 (ξ v) (R / t) o)
    (h_step_12211 : ∀ v, AuxNs5581 (h_step_55555 v) (R / t) o) {B : aux_sym_1797 → aux_sym_9070} {X : aux_sym_1797 → Γ} (hBX : AuxNs2909 fun o => (B o, X o))
    (h₀ : ∀ v, dist ((ξ v).Y (fun o => j (B o, X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B)
      ((h_step_55555 v).Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ e₀)
    (h₁ : aux_sym_6129 ((aux_sym_5632 hν pt t R ξ).Y fun o => j (B o, X o)) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ e₁) :
    dist ((aux_sym_5632 hν pt t R ξ).Y (fun o => j (B o, X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B)
      ((aux_sym_5632 hν pt t R h_step_55555).Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤
      100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) + 1)) + o + 1 / t) := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hB, hX, h_step_23585⟩ := aux_sym_3104.1 hBX
  have aux_sym_5944 : AuxNs2909 fun o => j (B o, X o) := aux_lem_24513 hj _ hBX
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := aux_sym_2202.1
    rw [e1, e2] at hg
    norm_num at hg
  set F := aux_sym_9505 w.A.toAuxStruct53 B with h_step_29193
  set Z : aux_sym_1797 → h_step_19213 := fun o => j (B o, X o) with h_step_28647
  obtain ⟨R', hR'⟩ := dist_le_of_nnreal_lem_47 F t
  set aux_sym_5183 := aux_sym_10033.aux_decl_664 R' (t • F) with h_step_28971
  set h_step_43083 : Fin k → w.A.M.F := fun v => aux_sym_10033.aux_decl_664 R (t • (h_step_55555 v).Y X) with h_step_29646
  have hL : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y Z)) (t • (ξ v).Y Z) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hξ v Z aux_sym_5944
    exact dist_le_lem_252 ht hu hud
  have h_step_14704 : ∀ v, dist (h_step_43083 v) (t • (h_step_55555 v).Y X) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := h_step_12211 v X hX
    exact dist_le_lem_252 ht hu hud
  have aux_sym_9320 : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y Z)) (aux_sym_5183 ⊞₂ h_step_43083 v) ≤
      t * (aux_sym_2804 F + e₀) + 4 * (t * o) + 4 := by
    intro v
    have a1 : dist ((ξ v).Y Z) (F ⊞₂ (h_step_55555 v).Y X) ≤ aux_sym_2804 F + e₀ := by
      have h := dist_triangle ((ξ v).Y Z) ((ξ v).Y Z ⊞₂ F) (F ⊞₂ (h_step_55555 v).Y X)
      rw [dist_eq_lem_127, aux_sym_7494 F] at h
      rw [aux_sym_7494 F]
      linarith [h₀ v]
    have a2 : dist (t • (ξ v).Y Z) (t • F ⊞₂ t • (h_step_55555 v).Y X) ≤ t * (aux_sym_2804 F + e₀) := by
      rw [← aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left a1 t.2
    have a3 : dist (t • F ⊞₂ t • (h_step_55555 v).Y X) (aux_sym_5183 ⊞₂ h_step_43083 v) ≤ 2 + (2 * (t * o) + 1) := by
      refine (dist_lem_19 _ _ _ _).trans ?_
      rw [dist_comm (t • F), dist_comm (t • (h_step_55555 v).Y X)]
      exact add_le_add hR' (h_step_14704 v)
    have h4 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y Z)) (t • (ξ v).Y Z)
      (t • F ⊞₂ t • (h_step_55555 v).Y X) (aux_sym_5183 ⊞₂ h_step_43083 v)
    linarith [hL v]

  have hsL : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_5183 ⊞₂ h_step_43083 v) (R' + R) := fun v =>
    AuxNs1981.aux_lem_19965 (aux_sym_10033.aux_lem_6400 R' _) (aux_sym_10033.aux_lem_6400 R _)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with h_step_4024
  set f := (nnrealDef_29 hν t R ξ Z).aux_sym_228.aux_sym_347 q with h_step_21895
  set aux_sym_1305 := (nnrealDef_29 hν t R h_step_55555 X).aux_sym_228.aux_sym_347 q with h_step_33558
  have h_step_46168 := aux_sym_10033.dist_sum_le_lem_20 (nnrealDef_29 hν t R ξ Z)
    (auxDef_7061 hν (fun v => aux_sym_5183 ⊞₂ h_step_43083 v) (R' + R) hsL) rfl q aux_sym_2439
  have aux_sym_1264 := dist_le_lem_100 hν aux_sym_2202 (A := B) (X := X) hBX (y := fun _ => aux_sym_5183) (y' := h_step_43083)
    (R := R') (R' := R) (fun _ => aux_sym_10033.aux_lem_6400 R' _) (fun v => aux_sym_10033.aux_lem_6400 R _) hsL
    (fun _ => aux_lem_24703 (aux_sym_9660 hB.1) R' t) (fun v => aux_lem_24703 ((h_step_55555 v).fix X hX) R t)
  have hconst : (auxDef_7061 hν (fun _ => aux_sym_5183) R' (fun _ => aux_sym_10033.aux_lem_6400 R' _)).aux_sym_228.aux_sym_347 q =
      (k : ℝ≥0) • aux_sym_5183 := nnreal_eq_lem_76 hν aux_sym_5183 R' (aux_sym_10033.aux_lem_6400 R' _) aux_sym_2439
  rw [hconst] at aux_sym_1264
  have hsum : ∑ v, dist (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y Z)) (aux_sym_5183 ⊞₂ h_step_43083 v) ≤
      k * (t * (aux_sym_2804 F + e₀) + 4 * (t * o) + 4) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => aux_sym_9320 v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have h_step_15720 : dist f ((auxDef_7061 hν (fun v => aux_sym_5183 ⊞₂ h_step_43083 v) (R' + R) hsL).aux_sym_228.aux_sym_347 q) ≤
      k * (t * (aux_sym_2804 F + e₀) + 4 * (t * o) + 4) := le_trans h_step_46168 hsum
  have h_step_23817 : dist f ((k : ℝ≥0) • aux_sym_5183 ⊞₂ aux_sym_1305) ≤ k * (t * (aux_sym_2804 F + e₀) + 4 * (t * o) + 4) + 10 * k := by
    have h := dist_triangle f ((auxDef_7061 hν (fun v => aux_sym_5183 ⊞₂ h_step_43083 v) (R' + R) hsL).aux_sym_228.aux_sym_347 q)
      ((k : ℝ≥0) • aux_sym_5183 ⊞₂ aux_sym_1305)
    have h' : dist ((auxDef_7061 hν (fun v => aux_sym_5183 ⊞₂ h_step_43083 v) (R' + R) hsL).aux_sym_228.aux_sym_347 q) ((k : ℝ≥0) • aux_sym_5183 ⊞₂ aux_sym_1305) ≤ 10 * k :=
      aux_sym_1264
    linarith

  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with h_step_2211
  set c := (aux_sym_5632 hν pt t R ξ).Y Z with h_step_47321
  set c0 := (aux_sym_5632 hν pt t R h_step_55555).Y X with h_step_17458
  have hc : c = s • f.aux_sym_2728 := rfl
  have hc0 : c0 = s • aux_sym_1305.aux_sym_2728 := rfl
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hsk : s * (k : ℝ≥0) = t⁻¹ := by
    rw [h_step_2211, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hM : s • ((k : ℝ≥0) • aux_sym_5183 ⊞₂ aux_sym_1305) = t⁻¹ • aux_sym_5183 ⊞₂ s • aux_sym_1305 := by
    rw [aux_sym_7451, smul_smul, hsk]
  have h5 : dist c (t⁻¹ • aux_sym_5183 ⊞₂ s • aux_sym_1305).aux_sym_2728 ≤ s * dist f ((k : ℝ≥0) • aux_sym_5183 ⊞₂ aux_sym_1305) := by
    rw [hc, ← aux_sym_6440.eq_of_nnreal_lem_268, ← hM]
    refine (aux_sym_6440.dist_le_lem_184 hm _ _).trans ?_
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  have h_step_39290 : c0 = (s • aux_sym_1305).aux_sym_366 (-(s • aux_sym_1305).aux_sym_181) := by
    rw [hc0, ← aux_sym_6440.eq_of_nnreal_lem_268]
    rfl
  have h_step_46732 : (t⁻¹ • aux_sym_5183 ⊞₂ s • aux_sym_1305).aux_sym_2728 = (t⁻¹ • aux_sym_5183 ⊞₂ c0).aux_sym_2728 := by
    rw [h_step_39290, aux_sym_7494 (t⁻¹ • aux_sym_5183) ((s • aux_sym_1305).aux_sym_366 _), aux_sym_6440.aux_eq_lem_14433, aux_sym_6440.aux_eq_lem_14391 hm,
      aux_sym_7494 (t⁻¹ • aux_sym_5183) (s • aux_sym_1305)]
  have h_step_8736 : (c0 ⊞₂ F).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_eq_lem_2289, (aux_sym_5632 hν pt t R h_step_55555).mean X hX, h_step_29193, AuxNs1182.aux_eq_zero_lem_590 _ hB.1]
    ring
  have hT : (c0 ⊞₂ F).aux_sym_2728 = c0 ⊞₂ F := by
    have h := aux_sym_1256.AuxNs284.dist_eq_lem_154 hm (c0 ⊞₂ F)
    rw [h_step_8736, abs_zero] at h
    exact dist_eq_zero.1 h
  have h_step_36822 : dist (t⁻¹ • aux_sym_5183) F ≤ 2 / t := by
    have hF' : F = t⁻¹ • (t • F) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hF', aux_sym_10020.dist_eq_of_nnreal_lem]
    calc ((t⁻¹ : ℝ≥0) : ℝ) * dist aux_sym_5183 (t • F) ≤ ((t⁻¹ : ℝ≥0) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = 2 / t := by push_cast; ring
  have aux_sym_10106 : dist (t⁻¹ • aux_sym_5183 ⊞₂ s • aux_sym_1305).aux_sym_2728 (c0 ⊞₂ F) ≤ 2 / t := by
    rw [h_step_46732, ← hT, aux_sym_7494 c0 F]
    refine (aux_sym_6440.dist_le_lem_184 hm _ _).trans ?_
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_step_36822
  have h_step_14040 : dist c (c0 ⊞₂ F) ≤ aux_sym_2804 F + (e₀ + 4 * o + 16 / t) := by
    have h7 : (s : ℝ) * dist f ((k : ℝ≥0) • aux_sym_5183 ⊞₂ aux_sym_1305) ≤ aux_sym_2804 F + e₀ + 4 * o + 14 / t := by
      calc (s : ℝ) * dist f ((k : ℝ≥0) • aux_sym_5183 ⊞₂ aux_sym_1305)
          ≤ (s : ℝ) * (k * (t * (aux_sym_2804 F + e₀) + 4 * (t * o) + 4) + 10 * k) :=
            mul_le_mul_of_nonneg_left h_step_23817 s.2
        _ = aux_sym_2804 F + e₀ + 4 * o + 14 / t := by
            rw [h_step_2211]
            push_cast
            field_simp
            ring
    have h_step_17156 : (16 : ℝ) / t = 14 / t + 2 / t := by ring
    linarith [dist_triangle c (t⁻¹ • aux_sym_5183 ⊞₂ s • aux_sym_1305).aux_sym_2728 (c0 ⊞₂ F)]
  have h_step_43524 : aux_sym_6129 c0 F = 0 := (aux_eq_zero_lem_205 h_step_23585.symm ((aux_sym_5632 hν pt t R h_step_55555).fix X hX)).2
  have h_step_25445 : aux_sym_2804 F ^ 2 ≤ aux_sym_6129 (c0 ⊞₂ F) F := by
    have h := aux_lem_27896 F c0 F
    rw [aux_sym_876 F c0, h_step_43524, aux_sym_2604, aux_sym_876 F (c0 ⊞₂ F)] at h
    linarith
  have hcone := dist_le_lem_346 (c0 ⊞₂ F) c F
  rw [dist_comm]
  exact aux_le_lem_8524 (D := dist (c0 ⊞₂ F) (c ⊞₂ F)) (d := dist (c0 ⊞₂ F) c) dist_nonneg (aux_sym_6881 F)
    he₀ ho aux_sym_9449 dist_nonneg (by rw [dist_comm]; exact h_step_14040) (by linarith)

end aux_sym_10207.aux_sym_7357
