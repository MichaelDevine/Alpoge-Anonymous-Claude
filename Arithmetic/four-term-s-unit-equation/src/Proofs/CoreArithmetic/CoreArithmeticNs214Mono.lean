module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214Mono

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop}

lemma MatrixLinearNs1270.mono {𝒜 c nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ c' h_step_hyp_61794 N' K' h_step_hyp_40306 h_eq_hyp_3230 Φ'} (h : MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ) (hc : c ≤ c')
    (hR : nR ≤ h_step_hyp_61794) (hN : N ≤ N') (hK : K ≤ K') (hY : coreArithmeticDef_1150 ≤ h_step_hyp_40306) (hX : prop_fld_2348 ≤ h_eq_hyp_3230) (hΦ : Φ ≤ Φ') :
    MatrixLinearNs1270 𝒜 c' D h_step_hyp_61794 N' K' h_step_hyp_40306 s h_eq_hyp_3230 Φ' := by
  obtain ⟨X, _, _, π, Ψ, h_step_hyp_17376, ⟨Y, _, e, h_step_hyp_38592, comm⟩, state, tensorLiouvilleDef_76⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_step_hyp_17376.trans hX, ⟨Y, _, e, h_step_hyp_38592.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    tensorLiouvilleDef_76.trans hΦ⟩

lemma MatrixLinearNs1270.core_arithmetic_le_lem_6138 {𝒜 c nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ} (h : MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ) : 0 ≤ prop_fld_2348 := by
  obtain ⟨X, _, _, _, _, h_step_hyp_17376, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) h_step_hyp_17376

lemma MatrixLinearNs1270.up {𝒜 c q nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ} (h : MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    MatrixLinearNs1270 (𝒜.up q) 0 D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ := by
  obtain ⟨X, _, _, π, Ψ, h_step_hyp_17376, sym, state, tensorLiouvilleDef_76⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_step_hyp_17376, sym, state.up hK hq, tensorLiouvilleDef_76⟩

lemma CoreArithmeticNs3622.core_arithmetic_eq_lem_6076 (𝒜 : CoreArithmeticNs3622) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [CoreArithmeticNs3622.next, Nat.add_assoc]

structure CoreArithmeticNs1360 (𝒜 : CoreArithmeticNs3622) (c nR K coreArithmeticDef_1150 s B : ℕ) (prop_fld_2348 : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  core_arithmetic_eq_lem_12122 : c * coreArithmeticDef_1150 < 2 ^ s
  nodes : prop_fld_2348 ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ 𝒜.nb
  IsCombinatoricsGraphLePred68 : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ prop_fld_2348

def CoreArithmeticNs1660 (hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : CoreArithmeticNs3622) nR N K coreArithmeticDef_1150 s (B : ℕ) (prop_fld_2348 Φ : ℝ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.MatrixLinearNs104 hyp → 𝒜.k + e ≤ 𝒜.km →
    CoreArithmeticNs1360 𝒜 c' nR K coreArithmeticDef_1150 s B prop_fld_2348 → Φ ≤ B ^ 2 → MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 (s + f) prop_fld_2348 Φ →
    MatrixLinearNs1270 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * coreArithmeticDef_1150) s (w * prop_fld_2348) (l * Φ + c' * prop_fld_2348 ^ 2)

lemma core_arithmetic_iff_lem_104 {e l w} : CombinatoricsGraphNs820 hyp D D' e l w ↔ ∀ c, ∃ c' f, CoreArithmeticNs1660 hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy hk sd.load sd.core_arithmetic_eq_lem_12122 sd.nodes hΦ sd.index sd.size sd.IsCombinatoricsGraphLePred68
  · intro 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy hk h1 h2 h3 hΦ h4 h5 core_arithmetic_eq_lem_23628
    exact h 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy hk ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ hΦ

namespace CoreArithmeticNs1360
variable {𝒜 : CoreArithmeticNs3622} {t c nR K coreArithmeticDef_1150 s s' B : ℕ} {prop_fld_2348 : ℝ}

lemma core_arithmetic_le_lem_3390 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma core_arithmetic_le_lem_1730 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) : c * coreArithmeticDef_1150 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.core_arithmetic_eq_lem_12122

lemma sum_prop_of_witt_mvpoly_lem (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma core_arithmetic_le_lem_6522 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ 𝒜.nb := (Nat.mul_le_mul hn (core_arithmetic_le_lem_6024 hc)).trans h.size

lemma core_arithmetic_le_lem_2440 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ prop_fld_2348 :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.IsCombinatoricsGraphLePred68

lemma sum_le_lem_976 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ prop_fld_2348 := by
  simpa using h.core_arithmetic_le_lem_2440 ht

lemma mono (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) (hs : s ≤ s') : CoreArithmeticNs1360 𝒜 c nR K coreArithmeticDef_1150 s' B prop_fld_2348 where
  load := h.core_arithmetic_le_lem_3390 hc
  core_arithmetic_eq_lem_12122 := (h.core_arithmetic_le_lem_1730 hc).trans_le (core_arithmetic_eq_lem_192 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.core_arithmetic_le_lem_6522 (by gcongr) hc
  IsCombinatoricsGraphLePred68 := h.core_arithmetic_le_lem_2440 hc

end CoreArithmeticNs1360

structure CoreArithmeticNs3100 (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  sum_le_lem_506 : l + a ≤ m
  wittSubspaceDef_534 : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  tensorLiouvilleDef_76 : a * m + b ≤ t
  IsCombinatoricsGraphLePred68 : b ≤ w * t

lemma core_arithmetic_exists_lem_1354 {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, CoreArithmeticNs3100 l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace CoreArithmeticNs3100
variable {l l' w : ℝ} {a b m t : ℕ} (h : CoreArithmeticNs3100 l l' w a b m t)
include h

lemma sum_le_lem_454 (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma core_arithmetic_le_lem_5756 (coreArithmeticDef_1150 : ℕ) : b * (a * coreArithmeticDef_1150) ≤ t * coreArithmeticDef_1150 := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma matrix_linear_prop_of_poly_inj_lem (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma sum_prop_of_witt_mvpoly_lem (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.matrix_linear_prop_of_poly_inj_lem B)) _

lemma fourCycleEndpoints {𝒜 : CoreArithmeticNs3622} {nR K coreArithmeticDef_1150 s B : ℕ} {prop_fld_2348 : ℝ} (sd : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ prop_fld_2348) :
    CoreArithmeticNs1360 (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * coreArithmeticDef_1150) s (m * B) (w * prop_fld_2348) where
  load := (h.sum_le_lem_454 K).trans_lt sd.load
  core_arithmetic_eq_lem_12122 := (h.core_arithmetic_le_lem_5756 coreArithmeticDef_1150).trans_lt sd.core_arithmetic_eq_lem_12122
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.sum_prop_of_witt_mvpoly_lem nR B 𝒜.z).trans sd.index
  size := sd.core_arithmetic_le_lem_6522 ((Nat.le_add_left _ _).trans (h.matrix_linear_prop_of_poly_inj_lem B)) ((Nat.le_add_left _ _).trans h.load)
  IsCombinatoricsGraphLePred68 := by
    have IsCombinatoricsGraphLePred68 := sd.IsCombinatoricsGraphLePred68
    push_cast at IsCombinatoricsGraphLePred68 ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.IsCombinatoricsGraphLePred68 (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * prop_fld_2348 := mul_le_mul_of_nonneg_left IsCombinatoricsGraphLePred68 hw0

lemma core_arithmetic_le_lem_1234 {B : ℕ} {prop_fld_2348 Φ : ℝ} (hl : 0 ≤ l) (h_step_hyp_61424 : 0 ≤ prop_fld_2348) (hX : prop_fld_2348 ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * prop_fld_2348 ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * prop_fld_2348 ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.sum_le_lem_506.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma core_arithmetic_le_lem_1534 {prop_fld_2348 Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ prop_fld_2348) :
    l' * (l * Φ + a * prop_fld_2348 ^ 2) + b * (w * prop_fld_2348) ^ 2 ≤ l' * l * Φ + t * prop_fld_2348 ^ 2 := by
  have h_ideal_mem_hyp_12 : w * prop_fld_2348 ≤ prop_fld_2348 := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.tensorLiouvilleDef_76
  calc l' * (l * Φ + a * prop_fld_2348 ^ 2) + b * (w * prop_fld_2348) ^ 2 = l' * l * Φ + (a * l' * prop_fld_2348 ^ 2 + b * (w * prop_fld_2348) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * prop_fld_2348 ^ 2 + b * prop_fld_2348 ^ 2) := by gcongr; exact h.wittSubspaceDef_534
    _ = l' * l * Φ + (a * m + b) * prop_fld_2348 ^ 2 := by ring
    _ ≤ l' * l * Φ + t * prop_fld_2348 ^ 2 := by gcongr

end CoreArithmeticNs3100

lemma CoreArithmeticNs1660.core_arithmetic_eq_lem_114 (c : ℕ) : CoreArithmeticNs1660 hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma CoreArithmeticNs1660.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : CoreArithmeticNs1660 hyp D D' e l w c a f)
    (h' : CoreArithmeticNs1660 hyp D' D'' e' l' w' a b g) (hc : CoreArithmeticNs3100 l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : CoreArithmeticNs1660 hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy hk sd hΦ H
  have hX := H.core_arithmetic_le_lem_6138
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K coreArithmeticDef_1150 (s + g) B prop_fld_2348 Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.fourCycleEndpoints sd e hw0 hw hX) (hc.core_arithmetic_le_lem_1234 hl hX sd.nodes hΦ) first
  rw [CoreArithmeticNs3622.core_arithmetic_eq_lem_6076] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.sum_prop_of_witt_mvpoly_lem ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.matrix_linear_prop_of_poly_inj_lem B) _)) (hc.sum_le_lem_454 K) (hc.core_arithmetic_le_lem_5756 coreArithmeticDef_1150)
    (mul_assoc ..).ge (hc.core_arithmetic_le_lem_1534 hw0 hw hX)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
