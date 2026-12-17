import Proofs.Metric.ZmodPrimeDist9
import Proofs.Measure.MeasurableMeasureIntegrable166
import Proofs.ZMod.AlgHomZmodPrime3
import Proofs.Measure.MeasureIntegralPrime11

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
private theorem eq_of_zmod_lem_144 {j : ℕ} (x y : aux_sym_6687 W (j + 1)) (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    aux_sym_5829 x y A₁ A₂ (aux_sym_5838.aux_sym_118 p s) = x (aux_decl_292 A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [aux_sym_5829, aux_sym_5838.aux_sym_118, Int.cast_natCast]
  have hl : aux_decl_292 A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [aux_decl_292]
  simp only [aux_sym_4010, aux_sym_8286, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem aux_sym_1586 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def aux_sym_4169 (L : AuxNs896 D η l) (j : ℕ) (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • auxDef_6216 (L.G j) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (nnrealDef_214 η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1)))
    (Z : aux_sym_1797 → Δ) (c : Fin 3 → W.M.F) (hE : AuxNs2909 (aux_sym_352 A₁ A₂)) (hi : Indep (aux_sym_352 A₁ A₂) Z) (hc : ∀ v, aux_sym_34 Z (c v)) :
    dist (nnrealDef_28 (nnrealDef_214 η l) fun v => aux_sym_4169 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η l • (L.G j).up (j + 1) A₂) ⊞₂ nnrealDef_28 (nnrealDef_214 η l) c) ^ 2 ≤
        20 * l * t * aux_sym_2804 (aux_sym_10645 (nnrealDef_28 (nnrealDef_214 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.aux_sym_1247]
  obtain ⟨S, hS, hA, hx⟩ := AuxNs4037.measurable_indicator_subset_lem h hG hG' (x := auxDef_6216 (L.G j)) (Or.inl rfl)
  obtain ⟨aux_sym_3123, h_step_48855⟩ := AuxNs4037.zmod_of_measurable_indicator_lem h hG hq hS hA hx hE
  set x := aux_sym_4169 L j A₁ A₂ with h_step_5469
  set X := aux_sym_5829 (fun E => l.toNNReal • auxDef_6216 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, aux_sym_1186 v < p := fun v => by fin_cases v <;> simp [aux_sym_1186] <;> omega
  have h_step_15075 : ∀ v : Fin 3, X (aux_sym_5838.aux_sym_118 p (aux_sym_1186 v)) = x v := fun v => by
    exact eq_of_zmod_lem_144 (fun E => l.toNNReal • auxDef_6216 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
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
    rw [hx₁, hc₁, ← box, aux_sym_5838.eq_of_zmod_lem_11 (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [h_step_15075, ext]),
      aux_sym_5838.aux_eq_lem_3067, aux_sym_843]
  set u₁ := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) x 6
  set aux_sym_2424 := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) c 6
  have h_step_46415 := (aux_sym_3104.1 hE).2.1
  have aux_sym_6904 : aux_sym_34 A₂ ((L.G j).up (j + 1) A₂) := (O.aux_lem_27726 h hG).aux_sym_2841.eqv.aux_sym_35 h_step_46415
  have fx : ∀ v, aux_sym_34 (aux_sym_352 A₁ A₂) (x v) := fun v => AuxNs5947.aux_sym_459
    (AuxNs5947.of_nnreal_lem_478 (((O.aux_lem_468 h hG).aux_sym_2841.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE _)).1).mono
      (aux_lem_12929 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (AuxNs5947.of_nnreal_lem_478 (aux_sym_6904.mono fun _ _ e => congrArg Prod.snd e) _)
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
  have h_step_46425 : ∀ {y : aux_sym_6687 W (j + 1)}, AuxStruct273 y → Le y (aux_sym_9505 W) → ∀ E, AuxNs2909 E → aux_sym_2804 (y E) ≤ t := fun hy hle E h_step_42058 =>
    (log_card_le_lem_110 hy hle h_step_42058).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt aux_sym_5417).trans (Real.sqrt_sq ht).le)
  have aux_sym_8270 : ∀ v, aux_sym_2804 (x v) ≤ 2 * l * t := fun v => by
    refine (AuxNs5947.aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871, aux_eq_lem_14871, Real.coe_toNNReal _ hl]
    have a := h_step_46425 (O.aux_lem_468 h hG).aux_sym_2841 (by simpa using (O.aux_lem_468 h hG).le) _ (aux_sym_3104.1 (aux_lem_31063 hE (aux_sym_1186 v))).1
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
  refine ⟨⟨⟨(O.aux_lem_468 h hG).aux_sym_2841, hG.aux_sym_2841, hq.aux_sym_2841⟩, ⟨by simpa using (O.aux_lem_468 h hG).le, AuxNs1983.aux_sym_10656 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, h_step_27317⟩
  have e := AuxNs1983.split h L hN.aux_sym_650 hj hN.aux_sym_6188.1 (by linarith [hN.aux_sym_6188.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [AuxNs1983.aux_sym_4169, hl] using e

end aux_sym_5167.E.AuxNs6906
