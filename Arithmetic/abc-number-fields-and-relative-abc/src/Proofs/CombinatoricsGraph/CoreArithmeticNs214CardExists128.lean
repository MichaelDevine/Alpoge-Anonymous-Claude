module

public import Proofs.CoreArithmetic.CoreArithmeticNs214Mono
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214AbsLe2380

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop}

lemma card_exists_lem_128 (G₁ G : Type) [Fintype G₁] [Fintype G] : card (MatrixLinearNs1698 G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [combinatoricsGraphDef_26]
  ring

private lemma combinatorics_graph_eq_lem_4338 {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {coreArithmeticDef_1150 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : IsCoreArithmeticExistsPred16 coreArithmeticDef_1150 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (matrix_linear_eq_lem_7668 : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : IsCoreArithmeticExistsPred16 (card H * coreArithmeticDef_1150) s fun q => mvpolyPolySumDef_28 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, h_step_hyp_38592, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ h_step_hyp_38592
  · have mem : ∀ u, pm q u ∈ CoreArithmeticNs782 e := fun u => by
      rcases matrix_linear_eq_lem_7668 q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v core_arithmetic_eq_lem_15176 using fun u => combinatorics_graph_iff_lem_372.1 (mem u)
    exact combinatorics_graph_iff_lem_372.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [core_arithmetic_eq_lem_15176]⟩

private lemma combinatorics_graph_le_lem_1286 {x d h c t lam : ℕ} {g y Ψ h_step_hyp_19362 Φ prop_fld_2348 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ prop_fld_2348)
    (hy0 : 0 ≤ y) (hy : y ≤ prop_fld_2348) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (h_le_hyp_12496 : g * h_step_hyp_19362 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * h_step_hyp_19362 ≤ (192 * lam + 24) * Φ + t * prop_fld_2348 ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ prop_fld_2348 := hy0.trans hy
  calc x * (3 * g) * h_step_hyp_19362 = 3 * x * (g * h_step_hyp_19362) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * prop_fld_2348 + c * prop_fld_2348) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * prop_fld_2348) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (prop_fld_2348 * prop_fld_2348) := by gcongr
    _ = (192 * lam + 24) * Φ + t * prop_fld_2348 ^ 2 := by ring

lemma combinatorics_graph_exists_lem_288 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BitHypercube k) {f₁ : G₁ → Equiv.Perm (BitHypercube k)}
    {fl : G → Equiv.Perm (BitHypercube k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → IsCombinatoricsGraphPropPred20 𝓕 p j fl β ld)
    (hR : ConvexMeasureGenNs f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, CoreArithmeticNs1660 hyp D (MatrixLinearNs1698 G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := IsCoreArithmeticIffPred84 D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (BitHypercube k), fun 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy artin_galois_eq_lem_8704 sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_step_hyp_17376, sym, state, tensorLiouvilleDef_76⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.core_arithmetic_le_lem_1730 (by omega))
  have hXB : card X ≤ B := by exact_mod_cast h_step_hyp_17376.trans sd.nodes
  have IsCombinatoricsGraphLePred68 := sd.sum_le_lem_976 h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast IsCombinatoricsGraphLePred68.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, h_step_hyp_14056, h_step_hyp_19362, matrix_linear_eq_lem_7668, state', h_step_hyp_19244⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.core_arithmetic_le_lem_3390 (by omega)) (tensorLiouvilleDef_76.trans hΦ)
    sd.sum_prop_of_witt_mvpoly_lem (sd.core_arithmetic_le_lem_6522 (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have h_step_hyp_63312 : card (BitHypercube k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, h_step_hyp_38592, comm⟩ := combinatorics_graph_eq_lem_4338 sym' ε h_step_hyp_14056 matrix_linear_eq_lem_7668
  refine ⟨X, _, ‹_›, _, h_step_hyp_19362, by rwa [one_mul], ⟨Y, _, e, h_step_hyp_38592.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card_exists_lem_128]
  push_cast
  exact combinatorics_graph_le_lem_1286 state.tensor_liouville_le_lem_6 (h_step_hyp_63312 ▸ hk) h_step_hyp_17376 (by positivity) IsCombinatoricsGraphLePred68 tensorLiouvilleDef_76 hc h_step_hyp_19244

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
