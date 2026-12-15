module

public import Proofs.CoreArithmetic.CoreArithmeticNs214MonoPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214AbsLe2380Part2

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

lemma card_exists_lem_128 (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (MatrixLinearNs1698 G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [combinatoricsGraphDef_26, Fintype.sum_sum_type] <;> ring

private lemma combinatorics_graph_eq_lem_4338 {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {coreArithmeticDef_1150 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : IsCoreArithmeticExistsPred16 coreArithmeticDef_1150 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (matrix_linear_eq_lem_7668 : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    IsCoreArithmeticExistsPred16 (card H * coreArithmeticDef_1150) s fun q => mvpolyPolySumDef_28 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q => combinatorics_graph_iff_lem_372.2 ?_⟩
  choose σ v core_arithmetic_eq_lem_15176 using fun u => show ∃ σ, ∃ v : Y → BitHypercube s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (matrix_linear_eq_lem_7668 q u).elim
    (fun h1 => ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ => by rw [hi]; exact combinatorics_graph_iff_lem_372.1 (hc i)
  exact ⟨fun p => (fl q p.1, σ p.1 p.2), fun p => v p.1 p.2, fun ⟨u, y⟩ w => by simp [core_arithmetic_eq_lem_15176]⟩

private lemma combinatorics_graph_le_lem_1286 {x d h c t lam : ℕ} {g y Ψ h_step_hyp_19362 Φ prop_fld_2348 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ prop_fld_2348) (hy0 : 0 ≤ y) (hy : y ≤ prop_fld_2348) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (h_le_hyp_12496 : g * h_step_hyp_19362 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * h_step_hyp_19362 ≤ (192 * lam + 24) * Φ + t * prop_fld_2348 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ prop_fld_2348 ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ prop_fld_2348 ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  calc (x : ℝ) * (3 * g) * h_step_hyp_19362 = 3 * x * (g * h_step_hyp_19362) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * x +           c * y) :=
      mul_le_mul_of_nonneg_left (h_le_hyp_12496.trans (by linarith))     (by positivity)
    _ = (192 * lam + 24) * (x * d * Ψ) + 3 * c * (x * x)          + 3 * c * (x * y) := by ring
    _ ≤ (192 * lam + 24) * Φ + 3 * c * prop_fld_2348 ^ 2 + 3 * c *      prop_fld_2348 ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast    ht : (6 * c : ℝ) ≤ t) (sq_nonneg prop_fld_2348)]

lemma combinatorics_graph_exists_lem_288 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BitHypercube k)
    {f₁ : G₁ → Equiv.Perm (BitHypercube k)} {fl : G → Equiv.Perm (BitHypercube k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → IsCombinatoricsGraphPropPred20 𝓕 p j fl β ld) (hR : ConvexMeasureGenNs f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, CoreArithmeticNs1660 hyp D (MatrixLinearNs1698 G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := IsCoreArithmeticIffPred84 D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (BitHypercube k),
    fun 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy artin_galois_eq_lem_8704 sd hΦ mvpolyPolyIdealDef_138 => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_step_hyp_17376, sym, state, tensorLiouvilleDef_76⟩ := mvpolyPolyIdealDef_138
  have hXB : card X ≤ B := by exact_mod_cast h_step_hyp_17376.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.sum_le_lem_976 (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (BitHypercube k) ≤ 4 * card D := by simpa [BitHypercube] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right coreArithmeticDef_1150 (by omega)).trans_lt sd.core_arithmetic_eq_lem_12122)
  obtain ⟨pm, h_step_hyp_14056, h_step_hyp_19362, matrix_linear_eq_lem_7668, st, h_step_hyp_19244⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.core_arithmetic_le_lem_3390 (by omega)) (tensorLiouvilleDef_76.trans hΦ)
    sd.sum_prop_of_witt_mvpoly_lem (sd.core_arithmetic_le_lem_6522 (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := combinatorics_graph_eq_lem_4338 sym' ε h_step_hyp_14056 matrix_linear_eq_lem_7668
  refine ⟨X, _, ‹_›, fun q => mvpolyPolySumDef_28 ε (pm q) (h_step_hyp_14056 q), h_step_hyp_19362, by simpa using h_step_hyp_17376,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [card_exists_lem_128, Nat.cast_mul, Nat.cast_ofNat]
  exact combinatorics_graph_le_lem_1286 state.tensor_liouville_le_lem_6 hH h_step_hyp_17376 (by positivity) (sd.sum_le_lem_976 (by omega)) tensorLiouvilleDef_76 (by omega) h_step_hyp_19244

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
