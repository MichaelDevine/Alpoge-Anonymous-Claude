module

public import Proofs.Measure.MeasureAlgHomZmod6
import Proofs.Measure.MeasureZmodPrimeLe52
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Measure.MeasureIntegrableIntegralLe76
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasurePolyMatrixEq16
import Proofs.Measure.MeasurableMeasureIntegrableEqZero8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs6597
export _root_.aux_sym_4249.AuxNs1028.AuxNs6597 (dist_le_of_nnreal_lem_63)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs6597
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
export _root_.aux_sym_4249.AuxNs1028 (aux_le_lem_6351)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_le_lem_8290 dist_le_lem_249 aux_eq_lem_14502 aux_eq_lem_14450 aux_eq_lem_981 aux_lem_17755)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_12151)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_10020

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ} (hM : M.aux_sym_127 = 1)

private theorem aux_ne_lem_99 {a b : OnePoint K} (h : a ≠ b) :
    aux_sym_10033.aux_sym_439 a 0 0 * aux_sym_10033.aux_sym_439 b 0 1 ≠ aux_sym_10033.aux_sym_439 a 0 1 * aux_sym_10033.aux_sym_439 b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  all_goals first
    | exact absurd rfl h
    | (simp [aux_sym_10033.aux_sym_439]; done)
    | (intro e; apply h; simp_all [aux_sym_10033.aux_sym_439])

private def auxDef_7061 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) (ρ v)) : aux_sym_10033.AuxStruct29 M k where
  g v := aux_sym_10033.aux_sym_439 (N v)
  det v := by rw [aux_sym_10033.det_eq_lem_43]; exact one_ne_zero
  aux_sym_6434 _ _ h := aux_ne_lem_99 (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem aux_injective_lem_197 (D : aux_sym_10033.AuxStruct29 M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • aux_sym_10033.aux_sym_439 (N v) 0) : Function.Injective N := by
  intro v w hvw
  by_contra aux_sym_8036
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨d, hd⟩ := hg w
  have ev : ∀ j, D.g v 0 j = c * aux_sym_10033.aux_sym_439 (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have aux_sym_8790 : ∀ j, D.g w 0 j = d * aux_sym_10033.aux_sym_439 (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, hvw] using congrFun hd j
  apply D.aux_sym_6434 aux_sym_8036
  rw [ev, ev, aux_sym_8790, aux_sym_8790]
  ring

theorem aux_eq_lem_6417 (D : aux_sym_10033.AuxStruct29 M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • aux_sym_10033.aux_sym_439 (N v) 0)
    {s : K × K} (hs : s ≠ 0) : auxDef_205 hM N D.z s = (D.h hM).aux_sym_347 s := by
  have ex : ∃ E : aux_sym_10033.AuxStruct29 M k, (∀ v, E.g v = aux_sym_10033.aux_sym_439 (N v)) ∧ E.z = D.z :=
    ⟨auxDef_7061 (aux_injective_lem_197 D hg) D.int, fun _ => rfl, rfl⟩
  unfold auxDef_205
  rw [dite_cond_eq_true (eq_true ex)]
  obtain ⟨h_step_5022, h_step_18620⟩ := ex.choose_spec
  have key := aux_sym_10033.sum_eq_lem_482 ex.choose D (Function.Embedding.refl _) 0
    (fun v => by obtain ⟨c, hc⟩ := hg v; exact ⟨c, by rw [h_step_5022 v]; exact hc⟩)
    (fun v => by rw [h_step_18620]; simp [aux_sym_6440.aux_eq_lem_6083])
    (fun w hw => (hw ⟨w, rfl⟩).elim) s 1 one_ne_zero
  simpa [aux_sym_6440.aux_eq_lem_6083] using key.symm

theorem aux_lem_22550 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) (ρ v)) : ∃ D : aux_sym_10033.AuxStruct29 M k, (∀ v, D.g v = aux_sym_10033.aux_sym_439 (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨auxDef_7061 hN hz, fun _ => rfl, rfl, rfl⟩
private theorem aux_eq_lem_11629 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : auxDef_205 hM N z s = (auxDef_7061 hN hz).aux_sym_228.aux_sym_347 s := by
  exact aux_eq_lem_6417 hM (auxDef_7061 hN hz) N (fun _ => ⟨1, (one_smul K _).symm⟩) hs

private theorem aux_lem_23205 (D : aux_sym_10033.AuxStruct29 M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.aux_sym_228.aux_sym_347 s = 0 := by
  let D₀ : aux_sym_10033.AuxStruct29 M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := aux_sym_10033.sum_eq_lem_482 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [aux_sym_10033.aux_eq_zero_lem_1907 D₀ s hs, aux_sym_6440.aux_eq_lem_6083] using drop
theorem dist_sum_le_lem_25 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, aux_sym_10033.AuxNs2652 (z v) ρ) (hz' : ∀ v, ∃ ρ, aux_sym_10033.AuxNs2652 (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (auxDef_205 hM N z s) (auxDef_205 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ aux_sym_10020.aux_sym_2804 (auxDef_205 hM N z s) ≤ ∑ v, aux_sym_10020.aux_sym_2804 (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [aux_eq_lem_11629 hM hN hz hs, aux_eq_lem_11629 hM hN hz' hs]
  constructor
  · exact aux_sym_10033.dist_sum_le_lem_20 (auxDef_7061 hN hz) (auxDef_7061 hN hz') rfl s hs
  · have key := aux_sym_10033.dist_sum_le_lem_20 (auxDef_7061 hN hz) (auxDef_7061 (M := M) hN fun _ => aux_sym_10033.AuxNs2652.aux_sym_256) rfl s hs
    rwa [aux_lem_23205 (M := M) (auxDef_7061 hN fun _ => aux_sym_10033.AuxNs2652.aux_sym_256) (fun _ => rfl) hs] at key
theorem aux_eq_lem_5957 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, aux_sym_10033.AuxNs2652 (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    aux_sym_10020.aux_sym_2804 (auxDef_205 hM N z s) = aux_sym_10020.aux_sym_2804 (auxDef_205 hM N z s') := by
  choose ρ hz using hz
  rw [aux_eq_lem_11629 hM hN hz hs, aux_eq_lem_11629 hM hN hz hs', ← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _),
    aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, aux_sym_10033.AuxStruct209.aux_eq_lem_3856 _ hs hs']
theorem aux_injective_lem_281 : Function.Injective (aux_sym_5246 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [aux_sym_5246]
theorem aux_lem_5621 (ρ : ℕ) (x : M.F) : aux_sym_10033.AuxNs2652 (aux_sym_267 ρ x) ρ := by
  refine .aux_lem_33218 (fun a => ?_) (aux_sym_6440.of_nnreal_lem_371 _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [aux_sym_267, aux_sym_6440.aux_sym_7525, NNReal.coe_natCast, low, high, aux_sym_6440.aux_eq_lem_12189, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem finset_eq_lem_150 (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem sum_eq_lem_539 {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := by
  exact Finset.sum_image fun _ _ _ _ h => hN h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem aux_eq_lem_7822 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, aux_sym_10033.AuxNs2652 (z v) ρ) (s : OnePoint K) : aux_decl_254 p N z s = auxDef_205 hM N z (aux_sym_10033.aux_sym_283 s) := by
  classical
  choose ρ hz using hz
  have aux_sym_4985 : aux_sym_10033.aux_sym_283 s ≠ 0 := by induction s using OnePoint.rec <;> simp [aux_sym_10033.aux_sym_283]
  have aux_sym_3240 : ∀ v, (auxDef_7061 hN hz).aux_sym_378 v (aux_sym_10033.aux_sym_283 (N v)) = 0 := fun v => by
    show aux_sym_10033.aux_sym_439 (N v) 0 0 * (aux_sym_10033.aux_sym_283 (N v)).1 + aux_sym_10033.aux_sym_439 (N v) 0 1 * (aux_sym_10033.aux_sym_283 (N v)).2 = 0
    generalize N v = t
    induction t using OnePoint.rec <;> simp [aux_sym_10033.aux_sym_439, aux_sym_10033.aux_sym_283]
  have H := aux_sym_10033.AuxStruct29.aux_lem_29606 (auxDef_7061 hN hz) (aux_sym_10033.AuxNs1460.aux_decl_111 K p) (Finset.univ.image N)
    (Function.extend N z 0) N (fun v => by simp) aux_sym_3240 fun v => (hN.extend_apply z 0 v).symm
  have e := (aux_sym_1256.aux_lem_17755 p (Finset.univ.image N) (Function.extend N z 0)).aux_le_lem_87 H
  simp only [dist_self, Finset.sum_const_zero] at e
  rw [aux_eq_lem_11629 hM hN hz aux_sym_4985, aux_decl_254, ← aux_sym_1256.aux_eq_lem_14502, dist_le_zero.1 e]
  simp only [aux_sym_10033.AuxStruct209.aux_eq_lem_3806, aux_sym_10033.AuxNs1460.aux_eq_lem_237]

theorem dist_sum_le_lem_23 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (aux_decl_254 p N z s) (aux_decl_254 p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ aux_sym_10020.aux_sym_2804 (aux_decl_254 p N z s) ≤ ∑ v, aux_sym_10020.aux_sym_2804 (z v) := by
  have dist_le : ∀ z z' : Fin k → M.F,
      dist (aux_decl_254 p N z s) (aux_decl_254 p N z' s) ≤ ∑ v, dist (z v) (z' v) := fun z z' => by
    classical
    have aux_sym_10973 := aux_sym_6440.aux_lem_22837 (aux_sym_10033.aux_sym_8690.ev (Λ := aux_sym_10033.AuxNs1460.aux_decl_111 K p) (M := M) s) (aux_sym_10033.aux_sym_8690.aux_sym_4922 s)
      (aux_sym_10033.aux_sym_8690.aux_eq_lem_975 s)
    have d := aux_sym_10973.dist_le_mul (aux_sym_1256.aux_sym_48 p (Finset.univ.image N) (Function.extend N z 0))
      (aux_sym_1256.aux_sym_48 p (Finset.univ.image N) (Function.extend N z' 0))
    have H := (aux_sym_1256.aux_lem_17755 p (Finset.univ.image N) (Function.extend N z 0)).aux_le_lem_87
      (aux_sym_1256.aux_lem_17755 p (Finset.univ.image N) (Function.extend N z' 0))
    rw [sum_eq_lem_539 hN] at H
    simp only [hN.extend_apply] at H
    rw [NNReal.coe_one, one_mul] at d
    rw [aux_decl_254, aux_decl_254, ← aux_sym_1256.aux_eq_lem_14502, ← aux_sym_1256.aux_eq_lem_14502]
    exact d.trans H
  refine ⟨dist_le z z', ?_⟩
  have zero : aux_decl_254 p N (fun _ => (0 : M.F)) s = 0 := by
    have aux_sym_4985 : aux_sym_10033.aux_sym_283 s ≠ 0 := by induction s using OnePoint.rec <;> simp [aux_sym_10033.aux_sym_283]
    rw [aux_eq_lem_7822 hM p hN (fun _ => ⟨0, aux_sym_10033.AuxNs2652.aux_sym_256⟩) s,
      aux_eq_lem_11629 hM hN (ρ := fun _ => 0) (fun _ => aux_sym_10033.AuxNs2652.aux_sym_256) aux_sym_4985]
    exact aux_lem_23205 _ (fun _ => rfl) aux_sym_4985
  have := dist_le z fun _ => 0
  rwa [zero] at this

theorem aux_eq_lem_5773 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    aux_sym_10020.aux_sym_2804 (aux_decl_254 p N z s) = aux_sym_10020.aux_sym_2804 (aux_decl_254 p N z s') := aux_sym_1256.aux_eq_lem_14450 p _ _ s s'
theorem aux_lem_19279 (x y z : M.F) : let h := aux_decl_254 p (aux_sym_5246 K) ![x, y, z] (0 : K)
    aux_sym_10020.aux_sym_2804 h ^ 2 ≤ aux_sym_10020.aux_sym_6129 x h + aux_sym_10020.aux_sym_6129 (y ⊞₂ z) h := by
  rw [aux_decl_254, finset_eq_lem_150]
  have inj := aux_injective_lem_281 (K := K)
  have main := aux_le_lem_6351 p hM (aux_sym_5246 K 0) (aux_sym_5246 K 1) (aux_sym_5246 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (aux_sym_5246 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  exact main
omit hM in
theorem aux_eq_lem_9876 (W : AuxStruct53 K) (g : aux_sym_4202) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • aux_decl_254 p N z s = aux_decl_254 p N (fun v => g • z v) s := by
  classical
  refine (aux_sym_1256.aux_eq_lem_12801 p _ _ s (W.act.hom g) (W.fld_1840 g Unit)).symm.trans (aux_sym_1256.aux_eq_lem_12947 p _ _ _ s fun v aux_sym_6589 => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
  simp only [hN.extend_apply]; rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : AuxStruct53 K) {Γ Δ : Type}
theorem eq_of_nnreal_lem_545 (l : ℝ≥0) {Z : aux_sym_1797 → Γ} (h : Loc Z) : aux_sym_10020.aux_sym_2804 (aux_sym_5829 W l Z) ^ 2 = l ^ 2 * aux_sym_1256.H Z := by
  rw [← aux_sym_1256.aux_eq_lem_12804 (W := W) h, ← mul_pow, ← aux_eq_lem_14871]
  rfl
theorem eq_of_nnreal_lem_520 (l l' : ℝ≥0) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : aux_sym_1256.auxDef_10189 Z' Z) :
    aux_sym_10020.aux_sym_6129 (aux_sym_5829 W l Z) (aux_sym_5829 W l' Z') = l * l' * aux_sym_1256.H Z' := by
  rw [← aux_sym_1256.aux_eq_lem_981 (W := W) h h', ← aux_sym_3973]
  rfl
theorem dist_le_lem_40 (l : ℝ≥0) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') : dist (aux_sym_5829 W l Z) (aux_sym_5829 W l Z') ≤
    l * (√(aux_sym_1256.H (aux_sym_1256.aux_sym_352 Z Z') - aux_sym_1256.H Z') + √(aux_sym_1256.H (aux_sym_1256.aux_sym_352 Z Z') - aux_sym_1256.H Z)) :=
  (aux_sym_10020.dist_eq_of_nnreal_lem l _ _).trans_le (mul_le_mul_of_nonneg_left (aux_sym_1256.dist_le_lem_249 h h') l.coe_nonneg)
theorem aux_eq_lem_14205 (g : aux_sym_4202) (l : ℝ≥0) {Z : aux_sym_1797 → Γ} (h : Loc Z) : g • aux_sym_5829 W l Z = aux_sym_5829 W l (aux_decl_574 g Z) :=
  (W.eq_of_nnreal_lem_290 g l _).trans (congrArg (l • ·) (aux_sym_1256.aux_sym_7913 g h))
private theorem eq_of_nnreal_lem_365 (l : ℝ≥0) {Z : aux_sym_1797 → Γ} (h : Loc Z) :
    (aux_sym_5829 W l Z).aux_decl_3 = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(aux_sym_1256.H Z) * z := by
  have law : (W.F (aux_sym_1917.F (Setoid.ker Z))).aux_decl_3 = _ := aux_sym_1256.aux_eq_lem_12151 h
  rw [aux_sym_5829, aux_sym_6440.eq_of_nnreal_lem_522, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (aux_sym_1256.aux_le_lem_8290 Z), aux_sym_1256.aux_le_lem_8290 Z]
theorem dist_le_of_nnreal_lem_46 (l : ℝ≥0) {Z : aux_sym_1797 → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (aux_sym_5829 W l Z) (aux_sym_267 ρ (aux_sym_5829 W l Z)) ≤ 2 + 2 * (l ^ 2 * aux_sym_1256.H Z) / ρ := by
  have tail := AuxNs6597.dist_le_of_nnreal_lem_63 (eq_of_nnreal_lem_365 W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (aux_sym_5829 W l Z)
  have clip := (aux_sym_6440.of_nnreal_lem_366 (ρ : ℝ≥0)).dist_le_mul (aux_sym_5829 W l Z) ((aux_sym_5829 W l Z).aux_decl_82 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (aux_sym_1256.aux_le_lem_8290 Z), NNReal.coe_natCast] at tail
  rw [show aux_sym_4249.aux_sym_127 (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  refine (dist_triangle _ ((aux_sym_5829 W l Z).aux_decl_133 ρ) _).trans ?_
  unfold aux_sym_267; linarith [clip.trans round]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
