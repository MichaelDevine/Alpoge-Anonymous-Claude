module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214MonoPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D'']
  {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop}

lemma MatrixLinearNs1270.mono {𝒜 c nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ c' h_step_hyp_61794 N' K' h_step_hyp_40306 h_eq_hyp_3230 Φ'}
    (h : MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ) (hc : c ≤ c') (hR : nR ≤ h_step_hyp_61794) (hN : N ≤ N') (hK : K ≤ K')
    (hY : coreArithmeticDef_1150 ≤ h_step_hyp_40306) (hX : prop_fld_2348 ≤ h_eq_hyp_3230) (hΦ : Φ ≤ Φ') :
    MatrixLinearNs1270 𝒜 c' D h_step_hyp_61794 N' K' h_step_hyp_40306 s h_eq_hyp_3230 Φ' := by
  obtain ⟨X, _, hn, π, Ψ, h1, ⟨Y, _, eq, hY', hs⟩, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1.trans hX, ⟨Y, _, eq, hY'.trans hY, hs⟩, h3.mono hc hR hN hK le_rfl,
    h4.trans hΦ⟩

lemma MatrixLinearNs1270.core_arithmetic_le_lem_6138 {𝒜 c nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ} (h : MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ) : 0 ≤ prop_fld_2348 := by
  obtain ⟨X, _, _, π, Ψ, h1, -⟩ := h
  exact (Nat.cast_nonneg _).trans h1

lemma MatrixLinearNs1270.up {𝒜 c q nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ} (h : MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ) (hK : K < 𝒜.z)
    (hq : 2 * c + 412 ≤ q) :
    MatrixLinearNs1270 (𝒜.up q) 0 D nR N K coreArithmeticDef_1150 s prop_fld_2348 Φ := by
  obtain ⟨X, _, hn, π, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1, h2, h3.up hK hq, h4⟩

lemma CoreArithmeticNs3622.core_arithmetic_eq_lem_6076 (𝒜 : CoreArithmeticNs3622) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp [add_assoc]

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
    MatrixLinearNs1270 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * coreArithmeticDef_1150) s (w * prop_fld_2348)
      (l * Φ + c' * prop_fld_2348 ^ 2)

lemma core_arithmetic_iff_lem_104 {e l w} : CombinatoricsGraphNs820 hyp D D' e l w ↔ ∀ c, ∃ c' f, CoreArithmeticNs1660 hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ h1 h2 h3 => ?_⟩
  · exact fun sd hΦ => h 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 hΦ core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902 => h 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ h1 h2 h3 ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ hΦ

namespace CoreArithmeticNs1360
variable {𝒜 : CoreArithmeticNs3622} {t c nR K coreArithmeticDef_1150 s s' B : ℕ} {prop_fld_2348 : ℝ}

lemma core_arithmetic_le_lem_3390 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma core_arithmetic_le_lem_1730 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) : c * coreArithmeticDef_1150 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.core_arithmetic_eq_lem_12122

lemma sum_prop_of_witt_mvpoly_lem (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) : nR ≤ 𝒜.nb :=
  (Nat.le_add_right _ _).trans h.index

lemma core_arithmetic_le_lem_6522 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (core_arithmetic_le_lem_6024 hc)).trans h.size

lemma core_arithmetic_le_lem_2440 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ prop_fld_2348 :=
  le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hc) h.IsCombinatoricsGraphLePred68

lemma sum_le_lem_976 (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ prop_fld_2348 :=
  le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (𝒜.z * 𝒜.σ₁) ht) h.IsCombinatoricsGraphLePred68

lemma mono (h : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (hc : c ≤ t) (hs : s ≤ s') :
    CoreArithmeticNs1360 𝒜 c nR K coreArithmeticDef_1150 s' B prop_fld_2348 :=
  ⟨h.core_arithmetic_le_lem_3390 hc, (h.core_arithmetic_le_lem_1730 hc).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
    le_trans (by gcongr) h.index,
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (core_arithmetic_le_lem_6024 hc)).trans h.size,
    h.core_arithmetic_le_lem_2440 hc⟩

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
  obtain ⟨t, ht⟩ : ∃ t, t = a * b + b + (a + b * m) + (a * m + b) + u := ⟨_, rfl⟩
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hut : (u : ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  rw [div_le_iff₀ hw] at hu
  exact ⟨m, t, by exact_mod_cast (by linarith : (1 : ℝ) ≤ m), by linarith, by linarith, by omega,
    by omega, by omega, by nlinarith⟩

namespace CoreArithmeticNs3100
variable {l l' w : ℝ} {a b m t : ℕ} (h : CoreArithmeticNs3100 l l' w a b m t)
include h

lemma sum_le_lem_454 (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) h.load, Nat.zero_le (b * K)]

lemma core_arithmetic_le_lem_5756 (coreArithmeticDef_1150 : ℕ) : b * (a * coreArithmeticDef_1150) ≤ t * coreArithmeticDef_1150 := by
  calc b * (a * coreArithmeticDef_1150) = (a * b) * coreArithmeticDef_1150 := by ring
    _ ≤ t * coreArithmeticDef_1150 := Nat.mul_le_mul_right _ (by   have := h.load; omega)

lemma matrix_linear_prop_of_poly_inj_lem (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  calc a * B + b * (m * B) = (a + b * m) * B := by ring
    _ ≤ t * B := Nat.mul_le_mul_right _ h.count

lemma sum_prop_of_witt_mvpoly_lem (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  calc nR + a * B * z + b * (m * B) * z = nR + (a * B + b * (m * B)) * z := by ring
    _ ≤ nR + t * B * z := Nat.add_le_add_left (Nat.mul_le_mul_right z (h.matrix_linear_prop_of_poly_inj_lem B)) nR

lemma fourCycleEndpoints {𝒜 : CoreArithmeticNs3622} {nR K coreArithmeticDef_1150 s B : ℕ} {prop_fld_2348 : ℝ} (sd : CoreArithmeticNs1360 𝒜 t nR K coreArithmeticDef_1150 s B prop_fld_2348) (e : ℕ)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ prop_fld_2348) :
    CoreArithmeticNs1360 (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * coreArithmeticDef_1150) s (m * B) (w * prop_fld_2348) := by
  refine ⟨(h.sum_le_lem_454 K).trans_lt sd.load, (h.core_arithmetic_le_lem_5756 coreArithmeticDef_1150).trans_lt sd.core_arithmetic_eq_lem_12122,
    (mul_le_of_le_one_left hX hw).trans
      (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B h.one_le)),
    (h.sum_prop_of_witt_mvpoly_lem nR B 𝒜.z).trans sd.index,
    sd.core_arithmetic_le_lem_6522 (by have := h.matrix_linear_prop_of_poly_inj_lem B; omega) (by have := h.load; omega), ?_⟩
  show ((b * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ w * prop_fld_2348
  have h1 := mul_le_mul_of_nonneg_left sd.IsCombinatoricsGraphLePred68 hw0
  have h2 := mul_le_mul_of_nonneg_right h.IsCombinatoricsGraphLePred68 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
  push_cast at h1 ⊢
  linarith

lemma core_arithmetic_le_lem_1234 {B : ℕ} {prop_fld_2348 Φ : ℝ} (hl : 0 ≤ l) (h_step_hyp_61424 : 0 ≤ prop_fld_2348) (hX : prop_fld_2348 ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * prop_fld_2348 ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  push_cast
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  linarith [mul_le_mul_of_nonneg_left hΦ hl,
    mul_le_mul_of_nonneg_right h.sum_le_lem_506 (sq_nonneg (B : ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_hyp_61424 hX 2) a.cast_nonneg,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]

lemma core_arithmetic_le_lem_1534 {prop_fld_2348 Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ prop_fld_2348) :
    l' * (l * Φ + a * prop_fld_2348 ^ 2) + b * (w * prop_fld_2348) ^ 2 ≤ l' * l * Φ + t * prop_fld_2348 ^ 2 := by
  have matrix_linear_eq_lem_9940 : ((a * m + b : ℕ) : ℝ) ≤ t := by exact_mod_cast h.tensorLiouvilleDef_76
  push_cast at matrix_linear_eq_lem_9940
  linarith [mul_le_mul_of_nonneg_right h.wittSubspaceDef_534 (by positivity : (0 : ℝ) ≤ a * prop_fld_2348 ^ 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hX) (mul_le_of_le_one_left hX hw) 2)
      b.cast_nonneg, mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 (sq_nonneg prop_fld_2348)]

end CoreArithmeticNs3100

lemma CoreArithmeticNs1660.core_arithmetic_eq_lem_114 (c : ℕ) : CoreArithmeticNs1660 hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ _ _ _ _ _ hP
  exact hP.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (one_mul prop_fld_2348).ge
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))

lemma CoreArithmeticNs1660.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : CoreArithmeticNs1660 hyp D D' e l w c a f)
    (h' : CoreArithmeticNs1660 hyp D' D'' e' l' w' a b g) (hc : CoreArithmeticNs3100 l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : CoreArithmeticNs1660 hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ hO hH hk sd hΦ hP
  have h_step_hyp_61424 := hP.core_arithmetic_le_lem_6138
  have h1 := h 𝒜 nR N K coreArithmeticDef_1150 (s + g) B prop_fld_2348 Φ hO hH (by omega) (sd.mono (by have := hc.count; omega)
    (Nat.le_add_right s g)) hΦ (by rwa [add_assoc])
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by show 𝒜.k + e + e' ≤ 𝒜.km; omega)
    (hc.fourCycleEndpoints sd e hw0 hw h_step_hyp_61424) (hc.core_arithmetic_le_lem_1234 hl h_step_hyp_61424 sd.nodes hΦ) h1
  rw [← CoreArithmeticNs3622.core_arithmetic_eq_lem_6076]
  exact h2.mono (by have := hc.load; omega) (hc.sum_prop_of_witt_mvpoly_lem nR B 𝒜.z)
    (by have := hc.matrix_linear_prop_of_poly_inj_lem B; omega) (hc.sum_le_lem_454 K) (hc.core_arithmetic_le_lem_5756 coreArithmeticDef_1150) (mul_assoc _ _ _).symm.le
    (hc.core_arithmetic_le_lem_1534 hw0 hw h_step_hyp_61424)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
