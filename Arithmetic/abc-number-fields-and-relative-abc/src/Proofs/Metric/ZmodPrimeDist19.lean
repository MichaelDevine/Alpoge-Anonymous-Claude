import Proofs.Metric.ZmodPrimeDist21
import Proofs.Measure.MeasurableMeasureIntegralEq7
import Proofs.ZMod.AlgHomZmodPrime
import Proofs.Measure.MeasurePrimeFilter5

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs1983
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {η l : ℝ}

omit [W.IsDense] in
theorem aux_sym_10656 (L : AuxNs896 D η l) (j : ℕ) : Le (L.G j) (aux_sym_9505 W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem aux_lem_2224 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    AuxStruct273 (aux_decl_243 W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (aux_decl_243 W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.of_nnreal_lem_220 h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := AuxNs4037.measurable_indicator_subset_lem h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.aux_sym_2841, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : aux_sym_18 η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.aux_lem_369 μ).2.1 e))
    simp [this]

omit [NeZero p] [W.IsDense] in
private theorem eq_of_zmod_lem_144 {j : ℕ} (x y : aux_sym_6687 W (j + 1)) (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) {s : ℕ}
    (hs : s < p) :
    aux_sym_5829 x y A₁ A₂ (aux_sym_5838.aux_sym_118 p s) = x (aux_decl_292 A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [aux_sym_5829, aux_sym_5838.aux_sym_118, Int.cast_natCast]
  have hl : aux_decl_292 A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by
    simp [aux_decl_292]
  simp only [aux_sym_4010, aux_sym_8286, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem aux_sym_1586 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def aux_sym_4169 (L : AuxNs896 D η l) (j : ℕ) (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • auxDef_6216 (L.G j) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) {j n : ℕ} (hp : 7 ≤ p)
    (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (nnrealDef_214 η l : ℝ) ≤ 2 * l) {Δ : Type}
    (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1)))
    (Z : aux_sym_1797 → Δ) (c : Fin 3 → W.M.F) (hE : AuxNs2909 (aux_sym_352 A₁ A₂)) (hi : Indep (aux_sym_352 A₁ A₂) Z)
    (hc : ∀ v, aux_sym_34 Z (c v)) :
    dist (nnrealDef_28 (nnrealDef_214 η l) fun v => aux_sym_4169 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η l • (L.G j).up (j + 1) A₂) ⊞₂ nnrealDef_28 (nnrealDef_214 η l) c) ^ 2 ≤
        20 * l * t * aux_sym_2804 (aux_sym_10645 (nnrealDef_28 (nnrealDef_214 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.aux_sym_1247]
  obtain ⟨S, hS, hA, hx⟩ := AuxNs4037.measurable_indicator_subset_lem h hG hG' (x := auxDef_6216 (L.G j)) (Or.inl rfl)
  obtain ⟨aux_sym_3123, h_step_48855⟩ := AuxNs4037.zmod_of_measurable_indicator_lem h hG hq hS hA hx hE
  set x := aux_sym_4169 L j A₁ A₂ with h_step_5469
  set X := aux_sym_5829 (fun E => l.toNNReal • auxDef_6216 (L.G j) E)
      (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, aux_sym_1186 v < p := fun v => by fin_cases v <;> simp [aux_sym_1186] <;> omega
  have h_step_15075 : ∀ v : Fin 3, X (aux_sym_5838.aux_sym_118 p (aux_sym_1186 v)) = x v := fun v => by
    exact eq_of_zmod_lem_144 (fun E => l.toNNReal • auxDef_6216 (L.G j) E)
        (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => aux_sym_5838.aux_sym_118 p (aux_sym_1186 v)) c fun _ => 0
  have ext : ∀ v, c' (aux_sym_5838.aux_sym_118 p (aux_sym_1186 v)) = c v :=
    (aux_sym_5838.aux_injective_lem_112 (aux_sym_5838.zmod_injective_lem_8 hp)).extend_apply c _
  have aux_sym_843 : aux_sym_5838.aux_sym_118 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [aux_sym_5838.aux_sym_118]
  have hx₁ : aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) x 6 = aux_sym_312 p (aux_sym_1150 p) X (6 : ZMod p) := by
    rw [aux_sym_5838.eq_of_zmod_lem_11 h_step_15075, aux_sym_5838.aux_eq_lem_3067, aux_sym_843]
  have hc₁ : aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) c 6 = aux_sym_312 p (aux_sym_1150 p) c' (6 : ZMod p) := by
    rw [aux_sym_5838.eq_of_zmod_lem_11 ext, aux_sym_5838.aux_eq_lem_3067, aux_sym_843]
  have hy : ∀ v ∈ aux_sym_1150 p, aux_sym_34 Z (c' v) := fun v aux_sym_6589 => by
    rw [← aux_sym_5838.aux_eq_lem_3067] at aux_sym_6589
    obtain ⟨i, rfl⟩ : ∃ i, aux_sym_5838.aux_sym_118 p (aux_sym_1186 i) = v := by simpa [aux_sym_5838.aux_decl_114] using aux_sym_6589
    exact (ext i).symm ▸ hc i
  have box := hx.of_zmod_lem_119 h hG hE (aux_sym_1150 p) hi c' hy (6 : ZMod p)
  have hsum : aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) x 6 ⊞₂ aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, aux_sym_5838.eq_of_zmod_lem_11 (w := fun s => X s ⊞₂ c' s)
        (fun v => by simp only [h_step_15075, ext]),
      aux_sym_5838.aux_eq_lem_3067, aux_sym_843]
  set u₁ := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) x 6
  set aux_sym_2424 := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) c 6
  have h_step_46415 := (aux_sym_3104.1 hE).2.1
  have aux_sym_6904 : aux_sym_34 A₂ ((L.G j).up (j + 1) A₂) := (O.aux_lem_27726 h hG).aux_sym_2841.eqv.aux_sym_35 h_step_46415
  have fx : ∀ v, aux_sym_34 (aux_sym_352 A₁ A₂) (x v) := fun v => AuxNs5947.aux_sym_459
    (AuxNs5947.of_nnreal_lem_478 (((O.aux_lem_468 h hG).aux_sym_2841.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE _)).1).mono
      (aux_lem_12929 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _)
          (AuxNs5947.of_nnreal_lem_478 (aux_sym_6904.mono fun _ _ e => congrArg Prod.snd e) _)
  have h_step_39785 : aux_sym_23 W (nnrealDef_214 η l) u₁ = L.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine h_step_48855.trans ?_
    have e := eq_of_zmod_lem_144 (L.q j) (fun E => aux_sym_5292 η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← aux_sym_843]
    exact e
  obtain ⟨h_step_54936, -, iL⟩ := aux_sym_3104.1 (aux_lem_31063 hE 6)
  have h_step_37438 : AuxNs3846 u₁ := by rw [hx₁]; exact aux_sym_3123
  have h_step_26540 : AuxNs3846 (aux_sym_23 W (nnrealDef_214 η l) u₁) := by
    rw [h_step_39785]
    exact (aux_eq_lem_716 iL (hq.aux_sym_2841.aux_sym_3123 _ h_step_54936) (hq.aux_sym_2841.eqv.aux_sym_35 h_step_54936) (AuxNs5947.of_nnreal_lem_478 aux_sym_6904 _)).2
      (((O.aux_lem_27726 h hG).aux_sym_2841.aux_sym_3123 _ h_step_46415).smul _)
  have key := dist_le_of_nnreal_lem_48 hE hi (of_zmod_lem_33 (zmod_injective_lem hp) fx 6) (of_zmod_lem_33 (zmod_injective_lem hp) hc 6) (nnrealDef_214 η l) h_step_37438 h_step_26540
  rw [h_step_39785] at key
  have aux_sym_5417 := aux_sym_1586 (by omega) hj hn
  have h_step_46425 : ∀ {y : aux_sym_6687 W (j + 1)}, AuxStruct273 y → Le y (aux_sym_9505 W) → ∀ E, AuxNs2909 E → aux_sym_2804 (y E) ≤ t :=
      fun hy hle E h_step_42058 =>
    (log_card_le_lem_110 hy hle h_step_42058).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt aux_sym_5417).trans (Real.sqrt_sq ht).le)
  have aux_sym_8270 : ∀ v, aux_sym_2804 (x v) ≤ 2 * l * t := fun v => by
    refine (AuxNs5947.aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871, aux_eq_lem_14871, Real.coe_toNNReal _ hl]
    have a := h_step_46425 (O.aux_lem_468 h hG).aux_sym_2841 (by simpa using (O.aux_lem_468 h hG).le) _
        (aux_sym_3104.1 (aux_lem_31063 hE (aux_sym_1186 v))).1
    have b := h_step_46425 (O.aux_lem_27726 h hG).aux_sym_2841 (by simpa using (O.aux_lem_27726 h hG).le) _ h_step_46415
    nlinarith
  have hu₁ : aux_sym_2804 u₁ ≤ 6 * l * t := (sum_le_lem_52 p (zmod_injective_lem hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [aux_sym_8270 0, aux_sym_8270 1, aux_sym_8270 2])
  have hH : √(H (aux_sym_352 A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h_step_26014 : (nnrealDef_214 η l : ℝ) * √(H (aux_sym_352 A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (aux_sym_23 W (nnrealDef_214 η l) (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (aux_sym_6881 _))
  nlinarith [mul_nonneg hl ht]

end AuxNs1983
theorem aux_lem_10543 : AuxNs1983 := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, h_step_27317⟩ := AuxNs1983.aux_lem_2224 h L j hρ
  rw [hl] at nm h_step_27317
  refine ⟨⟨⟨(O.aux_lem_468 h hG).aux_sym_2841, hG.aux_sym_2841, hq.aux_sym_2841⟩,
      ⟨by simpa using (O.aux_lem_468 h hG).le, AuxNs1983.aux_sym_10656 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, h_step_27317⟩
  have e := AuxNs1983.split h L hN.aux_sym_650 hj hN.aux_sym_6188.1 (by linarith [hN.aux_sym_6188.2.1])
      (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [AuxNs1983.aux_sym_4169, hl] using e

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs1999

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem of_zmod_lem_190 {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E E₂)) (v : Fin 3) :
    aux_sym_34 (aux_sym_352 E E₂) (y (aux_decl_292 E E₂ ((aux_sym_1186 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  aux_sym_459 ((hy.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE _)).1).mono
      (aux_lem_12929 (aux_sym_1069.aux_sym_10186 _ _) (aux_sym_1069.aux_sym_2975 _ _) _))
    (((hy'.comp (zmod_lem_146 (Nat.le_succ j))).aux_sym_35 (aux_sym_3104.1 hE).2.1).mono
      (aux_sym_1069.aux_sym_2975 _ _))

theorem eq_of_zmod_nnreal_lem_6 (hp : 7 ≤ p) (θ : ℝ≥0) {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E E₂)) (g : auxDef_4947) :
    g • zmodNnrealDef_17 θ y y' E E₂ = zmodNnrealDef_17 θ y y' (aux_decl_574 g E) (aux_decl_574 g E₂) := by
  unfold zmodNnrealDef_17
  rw [eq_of_nnreal_lem_342 hp hE.1 (of_zmod_lem_190 hy hy' hE) θ g]
  congr 1
  funext v
  rw [aux_sym_5795, hy g _ (aux_sym_3104.1 (aux_lem_31063 hE _)).1, aux_eq_lem_11925,
    (hy'.comp (zmod_lem_146 (Nat.le_succ j))) g _ (aux_sym_3104.1 hE).2.1]

end AuxNs1999

open AuxNs1999 in
theorem aux_lem_9722 : AuxNs1999 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := aux_lem_9289 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : aux_sym_1797 => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : AuxNs2909 (aux_sym_352 A₁ A₂) := hA
  have u₁ := (aux_sym_3104.1 hA).1
  obtain ⟨eqv, -⟩ := aux_eq_lem_10563 u₁ (aux_lem_12094 A₁ (zmodNnrealDef_17 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : aux_decl_574 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : aux_decl_574 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, aux_eq_lem_8032 (aux_lem_12094 _ _), aux_eq_lem_10587, eq_of_zmod_nnreal_lem_6 hp θ hy hy' hA, g₂]

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs1405

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

theorem dist_le_of_zmod_log_lem_20 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : AuxNs4519 p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : aux_sym_1797 → ZMod Q} (hA : AuxNs2909 A) (hB : AuxNs2909 B)
    (hAB : aux_sym_297 (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • aux_sym_9505 W A) (l • aux_sym_9505 W B) ≤ 1 := by
  have aux_sym_5952 : 16 ≤ J := by nlinarith [hN.aux_sym_6188.2.1, hN.aux_sym_6188.2.2]
  have aux_sym_9446 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) aux_sym_5952 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have h_step_31128 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := dist_log_le_of_nnreal_lem_6 (x := fun E : aux_sym_1797 → ZMod Q => l • aux_sym_9505 W E) (of_nnreal_lem_157 aux_lem_13833 l)
      (aux_sym_85.1 (aux_lem_10197.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.aux_sym_2300, mul_le_mul_of_nonneg_left hs hl]

end AuxNs1405

open AuxNs1405 in
theorem aux_lem_2871 (h_step_22599 : auxDef_7960) : AuxNs1405 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V aux_sym_7007 hV E aux_sym_1326 hat
  obtain ⟨g, h_step_43406, h_step_43384⟩ := h_step_22599 aux_sym_7007 aux_sym_1326.1
  have h_step_8013 : AuxNs2909 (aux_decl_574 g E) := aux_sym_1326.aux_decl_574 g
  have h_step_41739 : aux_sym_297 (fun ω => aux_decl_574 g E ω ≠ aux_sym_4713 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ aux_sym_4713 (p ^ j) V ω := (aux_sym_1326.1.aux_sym_352 aux_sym_7007.1).aux_decl_1006 (by aux_lem_18450)
    rw [← h_step_43406]
    exact (aux_eq_lem_7317 g loc).trans_le hat
  have red : dist (nnrealDef_212 Z x a l V) (Y E) = dist (nnrealDef_212 Z x a l V) (Y (aux_decl_574 g E)) := by
    have aux_sym_6060 : g • nnrealDef_212 Z x a l V = nnrealDef_212 Z x a l V := aux_lem_12094 V _ g h_step_43406
    rw [← hY.1 g E aux_sym_1326, ← _root_.dist_smul g, aux_sym_6060]
  rw [red, hY.2 _ h_step_8013 (AuxNs1721.aux_lem_28188 h_step_43384 (AuxNs1721.aux_sym_10186 _ _))]
  clear red hat
  generalize aux_decl_574 g E = E' at h_step_8013 h_step_41739 h_step_43384
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 =
      (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = aux_sym_4713 _ V ω → S (aux_sym_352 E' V ω) = V ω - aux_sym_1850 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_step_45126⟩, ha⟩ := hP (aux_sym_352 E' V) S h_step_43384 fun ω => by
    have hm := hS.size.1
    have aux_sym_6589 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = aux_sym_4713 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [aux_sym_1850]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - aux_sym_1850 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, AuxNs1721.zmod_eq_lem_6, e, aux_sym_4713, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (aux_sym_352 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith
                  [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h_step_42058 : aux_decl_574 h E' = E' := aux_eq_lem_16666 hT (AuxNs1721.aux_sym_10186 _ _)
  have iX : Indep (x ∘ Z) (aux_sym_352 E' V) := AuxNs1721.aux_lem_28188 h_step_43384.symm fun _ _ e => congrArg x e
  obtain ⟨aux_sym_9707, -⟩ := AuxNs1721.of_zmod_lem_109 (V := aux_sym_1850 E') hS.aux_sym_4795 iX (by aux_lem_18450)
  obtain ⟨h_step_51756, -⟩ := AuxNs1721.of_zmod_lem_109 (V := V) hS.aux_sym_4795 iX (by aux_lem_18450)
  have aux_sym_4717 : aux_decl_574 h (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')) = aux_sym_76 (aux_decl_574 h (x ∘ Z)) (aux_sym_1850 E') := by
    conv_rhs => rw [← h_step_42058]
    rfl
  have aux_sym_3399 : aux_sym_297 (fun ω => aux_sym_76 (aux_decl_574 h (x ∘ Z)) (aux_sym_1850 E') ω ≠ aux_sym_76 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have aux_sym_5952 : 1 ≤ J := by nlinarith [hN.aux_sym_6188.2.1, hN.aux_sym_6188.2.2]
    have h_step_53731 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ aux_sym_5952)
        (by norm_num)
    refine (AuxNs1721.aux_le_lem_2945 h_step_45126 h_step_41739 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [aux_sym_76] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')))) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) V)) ≤
      d + 1 := by
    rw [aux_sym_5795, smul_comm h l, aux_lem_13833 h _ aux_sym_9707, aux_sym_4717]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add ha
      (dist_le_of_zmod_log_lem_20 hN hS.size.2.2 (aux_sym_4717 ▸ aux_sym_9707.aux_decl_574 h) h_step_51756 aux_sym_3399))
  have f₁ : aux_sym_34 (aux_sym_352 Z E') (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))) :=
    aux_sym_459 (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _))
        (of_nnreal_lem_478 ((aux_lem_13833.aux_sym_35 aux_sym_9707).mono (by aux_lem_18450)) l)
  have f₂ : aux_sym_34 (aux_sym_352 Z V) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) V)) :=
    aux_sym_459 (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _))
        (of_nnreal_lem_478 ((aux_lem_13833.aux_sym_35 h_step_51756).mono (by aux_lem_18450)) l)
  have p₁ := aux_eq_lem_8637 h_step_43384.symm (AuxNs1721.aux_sym_10186 _ _) f₁
  rw [aux_eq_lem_9214 (AuxNs1721.of_zmod_lem_250 E') (by aux_lem_18450)] at p₁
  have p₂ := aux_eq_lem_8637 h_step_43384.symm (AuxNs1721.aux_sym_2975 _ _) f₂
  have p₃ := aux_eq_lem_10587 h (aux_sym_352 E' V) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')))
  rw [hT, aux_lem_12094 _ _ h hT] at p₃
  unfold nnrealDef_212
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (dist_le_lem_83 _ _ _).trans hu

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.AuxNs1721 aux_sym_10020

namespace AuxNs997

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Q : ℕ} [NeZero Q]
  {Δ Γ Θ : Type}

omit [NeZero p] in
theorem of_nnreal_lem_422 {D : aux_sym_1797 → Γ} {T : aux_sym_1797 → Θ} {V : aux_sym_1797 → Δ} (h : Indep D T) (hV : auxDef_10189 V T) {a : W.M.F}
    (ha : aux_sym_1256.aux_sym_34 T a) (l : ℝ≥0) : l • aux_sym_9505 W D ⊞₂ (a ⊞₂ l • aux_sym_9505 W V) =
        a ⊞₂ l • aux_sym_9505 W (aux_sym_352 D V) := by
  have aux_sym_4206 := (aux_lem_13361 (W := W) h.1).smul l
  have aux_sym_9992 : aux_sym_1256.aux_sym_34 D (l • aux_sym_9505 W D) := of_nnreal_lem_478 (aux_sym_9660 h.1) l
  have aux_sym_3082 : aux_sym_1256.aux_sym_34 T (l • aux_sym_9505 W V) := (of_nnreal_lem_478 (aux_sym_9660 (h.2.1.aux_decl_1006 hV)) l).mono hV
  rw [(aux_sym_9780 (aux_lem_22720 h hV)).1, aux_sym_7451, aux_sym_7494 a, (dist_eq_lem_62 h aux_sym_4206 aux_sym_9992 aux_sym_3082 ha).2]
  exact aux_sym_7494 _ _

omit [NeZero Q] in
theorem eq_of_zmod_nnreal_lem_82 {j : ℕ} {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : aux_sym_6687 W j}
    (hY : nnrealDef_100 Z x a l Y) (ha : aux_sym_1256.aux_sym_34 Z a) {D E : aux_sym_1797 → ZMod (p ^ j)}
    (hu : AuxNs2909 (aux_sym_352 D E))
    (hi : Indep (aux_sym_352 D E) Z) :
    l • aux_sym_9505 W D ⊞₂ Y E = aux_decl_921 (aux_sym_352 D E) (a ⊞₂ l • aux_sym_9505 W (aux_sym_352 D (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)))) := by
  obtain ⟨-, aux_sym_1326, h_step_1060⟩ := aux_sym_3104.1 hu
  have aux_sym_10537 : Indep D (aux_sym_352 Z E) := aux_lem_22720 (aux_lem_14674 h_step_1060 hi)
      (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))
  have aux_sym_3082 : auxDef_10189 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)) (aux_sym_352 Z E) := by aux_lem_18450
  have aux_sym_4002 : aux_sym_1256.aux_sym_34 (aux_sym_352 Z E) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E))) :=
    aux_sym_459 (ha.mono (aux_sym_10186 _ _)) (of_nnreal_lem_478 (aux_sym_9660 ((aux_sym_10537.2.1).aux_decl_1006 aux_sym_3082)) l |>.mono aux_sym_3082)
  rw [hY.2 E aux_sym_1326 (aux_lem_28188 hi (aux_sym_2975 _ _)), nnrealDef_212, aux_eq_lem_9214 (by aux_lem_18450) (of_zmod_lem_250 E),
    ← aux_eq_lem_11515 aux_sym_10537 (aux_sym_2975 _ _) ((aux_lem_13361 (W := W) aux_sym_10537.1).smul l)
        (of_nnreal_lem_478 (aux_sym_9660 aux_sym_10537.1) l) aux_sym_4002,
    of_nnreal_lem_422 aux_sym_10537 aux_sym_3082 (ha.mono (aux_sym_10186 _ _))]

theorem aux_le_lem_3715 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : AuxNs4519 p n l θ R t J) (hj : j ≤ n)
    (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
          (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.aux_sym_6188
  have aux_sym_5952 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_step_23458 : 0 < J⁻¹ ^ 3 := by positivity
  have h_step_31902 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) aux_sym_5952
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_step_23458.le, by linarith⟩ ⟨by linarith, h_step_31902⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.aux_sym_2300
  have aux_sym_7933 : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root aux_sym_7933]⟩

end AuxNs997

open AuxNs997 in
theorem aux_lem_29093 : AuxNs997 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, aux_sym_1326, h_step_38355⟩ := aux_lem_9289 (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, aux_sym_10537⟩ := aux_lem_9289 (ZMod (p ^ j)) (aux_sym_1326.1.aux_sym_352 hs.loc)
  have h_step_1060 : Indep D E := aux_lem_22720 aux_sym_10537 (aux_sym_10186 _ _)
  have h_step_43384 : Indep (aux_sym_352 D E) Z := (aux_lem_9066 aux_sym_10537 h_step_38355).symm
  set E' : aux_sym_1797 → ZMod (p ^ j) := fun ω => E ω + D ω with h_step_42058
  have h_step_43305 : auxDef_10189 E' (aux_sym_352 D E) := by rw [h_step_42058]; aux_lem_18450
  obtain ⟨h_step_8013, h_step_44207⟩ := shift aux_sym_1326 h_step_1060.symm (aux_lem_22342 D)
  have part : auxDef_10189 (aux_sym_352 D E) (aux_sym_352 D E') := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq, h_step_42058] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_step_22559 : Indep (aux_sym_352 D E') Z := aux_lem_28188 h_step_43384 (aux_lem_27302 (aux_sym_10186 _ _) h_step_43305)
  refine of_dist_lem_5 hY.1 (of_nnreal_lem_157 aux_lem_13833 l) (aux_lem_10183 aux_sym_1326 uD h_step_1060.symm) ?_
  rw [aux_sym_7494 (Y _), aux_sym_7494 (Y E), eq_of_zmod_nnreal_lem_82 hY hs.fix (aux_lem_10183 uD h_step_8013 h_step_44207.symm) h_step_22559,
    eq_of_zmod_nnreal_lem_82 hY hs.fix (aux_lem_10183 uD aux_sym_1326 h_step_1060) h_step_43384, aux_eq_lem_9214 (aux_lem_27302 (aux_sym_10186 _ _) h_step_43305) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ :=
      fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (aux_sym_352 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (aux_sym_352 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ :=
          ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, aux_sym_352]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, aux_sym_352]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨aux_sym_7642, aux_sym_3776⟩, ga⟩ := hP (aux_sym_352 D E) S h_step_43384 size
  have aux_sym_10916 : aux_decl_574 g D = D := aux_eq_lem_16666 aux_sym_7642 (aux_sym_10186 _ _)
  have h_step_27899 : aux_decl_574 g E' = E' := aux_eq_lem_16666 aux_sym_7642 h_step_43305
  set V := aux_sym_352 D (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')) with hV
  have aux_sym_3082 : auxDef_10189 V (aux_sym_352 Z (aux_sym_352 D E)) := by rw [hV, h_step_42058]; aux_lem_18450
  have h_step_12565 : Loc V := (hs.loc.aux_sym_352 h_step_43384.1).aux_decl_1006 aux_sym_3082
  rw [← aux_lem_12094 (aux_sym_352 D E) _ g aux_sym_7642, aux_eq_lem_10587, aux_sym_7642]
  refine (dist_le_lem_83 _ _ _).trans ?_
  have h_step_43406 : aux_decl_574 g V = aux_sym_352 D (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 E')) := by
    show aux_sym_352 (aux_decl_574 g D) (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 (aux_decl_574 g E'))) = _
    rw [aux_sym_10916, h_step_27899]
  rw [aux_sym_5795, smul_comm, aux_sym_7913 g h_step_12565, h_step_43406]
  refine (dist_lem_19 _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (aux_sym_352 D E) := aux_lem_28188 h_step_43384.symm fun ω ω' e => by
    simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := of_zmod_lem_109 (V := aux_sym_1850 E') hs.aux_sym_4795 iX (by rw [h_step_42058]; aux_lem_18450)
  obtain ⟨aux_sym_2424, i₂⟩ := of_zmod_lem_109 (V := aux_sym_1850 E) hs.aux_sym_4795 iX (by aux_lem_18450)
  obtain ⟨u₃, i₃⟩ := of_zmod_lem_109 (V := aux_sym_1850 D) aux_sym_2424 i₂ (by aux_lem_18450)
  have h_step_20920 : AuxNs2909 V := aux_lem_10183 uD u₁ (aux_lem_22720 i₁ (aux_sym_10186 _ _)).symm
  have h_step_6388 := h_step_20920.aux_decl_574 g
  rw [h_step_43406] at h_step_6388
  have h_step_22887 := aux_lem_10183 uD u₃ (aux_lem_22720 i₃ (aux_sym_10186 _ _)).symm
  have aux_sym_1626 : aux_sym_9505 W (aux_sym_352 D (aux_sym_76 (x ∘ Z) (aux_sym_1850 E))) =
      aux_sym_9505 W (aux_sym_352 D (aux_sym_76 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)) (aux_sym_1850 D))) := by
    refine aux_eq_lem_12077 (fun ω ω' e => ?_) fun ω ω' e =>
        ?_ <;> simp only [aux_sym_352, aux_sym_76, aux_sym_1850, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : aux_sym_297 (fun ω => aux_sym_352 D (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 E')) ω ≠ aux_sym_352 D
      (aux_sym_76 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)) (aux_sym_1850 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (aux_le_lem_3747 fun ω aux_sym_8036 => ?_).trans aux_sym_3776
    intro heq
    apply aux_sym_8036
    simp only [aux_sym_352, aux_sym_76, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [aux_sym_76, hS, aux_sym_1850, h_step_42058, aux_sym_352, Function.comp]
    push_cast
    ring
  obtain ⟨aux_sym_8482, aux_sym_4185⟩ := aux_le_lem_3715 hN hj hs.size.2.2
  have aux_sym_3679 := dist_log_le_of_nnreal_lem_6 (of_nnreal_lem_157 (aux_lem_13833 (W := W)) l)
      (aux_sym_85.1 ((aux_lem_10197 (W := W)).smul l)) h_step_6388 h_step_22887 hpr aux_sym_8482
  rw [aux_sym_1626]
  linarith

end aux_sym_5167.E.AuxNs6906

end

end
