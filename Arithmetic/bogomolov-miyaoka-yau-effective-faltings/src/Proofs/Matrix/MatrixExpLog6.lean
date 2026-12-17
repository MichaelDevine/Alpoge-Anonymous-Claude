import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldDerivationMvpolyLe4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq13
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq11
import Proofs.Matrix.MatrixDetFinset11

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs5831

open aux_sym_4157 Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938
open Fintype (card)

variable {G : ℕ → ℕ} {X : AuxStruct121} (A : AuxNs4166 X)

theorem aux_lem_31780 (h_step_32240 : AuxNs32.AuxNs2804 G) (hD : AuxNs32.derivationDef_3 G) {g : ℕ} (hy : AlgebraicIndependent ℚ X.y)
    (hms : X.m + X.s ≤ g) (r : Fin (X.m + X.s)) {x : X.K} (hx : aux_sym_9536 (g + 2) X.y x) :
    aux_sym_9536 (G (G (g + 2))) X.y (A.aux_sym_1508 r x / x) := by
  let E := AuxNs2937.AuxStruct121.auxDef_4941 X hy
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have aux_sym_9871 : E.AuxStruct302 (g + 2) fun i => A.aux_sym_1508 r (E.y i) := by
    refine ⟨hcard, hcard, fun (i : Fin X.m ⊕ Fin X.s) => ?_⟩
    change aux_sym_9536 (g + 2) X.y (A.aux_sym_1508 r (X.y i))
    rw [aux_eq_lem_8514]
    split_ifs
    · exact AuxNs2937.aux_sym_10705 (aux_sym_340.AuxNs1808.aux_lem_12297 X.y) (by omega)
    · exact AuxNs32.AuxNs1834.aux_lem_19447 X.y (by omega)
  have hd : aux_sym_9536 (G (g + 2)) X.y (A.aux_sym_1508 r x) := hD E (g + 2) (A.aux_sym_1508 r) x aux_sym_9871 hx
  have hi : aux_sym_9536 (G (g + 2)) X.y x⁻¹ := (h_step_32240 E (g + 2) x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (h_step_32240 E (G (g + 2)) _ _ hd hi).2.1

theorem aux_lem_23656 (hG : aux_sym_8606 G) (h_step_32240 : AuxNs32.AuxNs2804 G) (hD : AuxNs32.derivationDef_3 G) (hR : AuxNs32.aux_sym_309 G) {g : ℕ}
    (hy : AlgebraicIndependent ℚ X.y) (hms : X.m + X.s ≤ g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → Fin (X.m + X.s)) (u : ι → X.K) (hι : card ι ≤ g) (hu : ∀ i, aux_sym_9536 (g + 2) X.y (u i)) :
    aux_sym_9536 (G (G (G (g + 2)))) X.y (aux_sym_7846 (fun a => A.aux_sym_1508 (σ a)) u) := by
  let E := AuxNs2937.AuxStruct121.auxDef_4941 X hy
  unfold aux_sym_7846
  refine (hR E (G (G (g + 2))) ι).2 _ ?_ fun a i => aux_lem_31780 A h_step_32240 hD hy hms (σ a) (hu i)
  exact hι.trans ((by omega : g ≤ g + 2).trans (hG.aux_sym_582 2 (g + 2)))

theorem aux_le_lem_9092 (hG : aux_sym_8606 G) {g aux_sym_6281 n s : ℕ} (hn : n ≤ g) (hs : s ≤ g) (hmn : aux_sym_6281 ≤ g) :
    G (G (G (g + 2))) + aux_sym_6281 + n ^ s * n ≤ G^[6] g := by
  have h1 : G^[3] (g + 2) ≤ G^[3] (G g) := hG.aux_sym_3857 le_rfl (hG.aux_le_lem_2123 g)
  have h_step_48525 : G (G (G (g + 2))) ≤ G^[4] g := h1
  have h2 : aux_sym_6281 ≤ G^[4] g := hmn.trans (hG.aux_sym_582 4 g)
  have h3 : n ^ s * n ≤ G^[4] g := by
    have e1 : n ^ s * n = n ^ (s + 1) := (pow_succ n s).symm
    have e2 : n ^ (s + 1) ≤ (g + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
    have aux_sym_7858 : (g + 2) ^ (s + 1) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have aux_sym_755 : G^[1] g ≤ G^[4] g := hG.aux_sym_3857 (by norm_num) le_rfl
    have aux_sym_6595 : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    rw [e1]
    exact e2.trans (aux_sym_7858.trans (aux_sym_6595.trans aux_sym_755))
  exact hG.aux_sym_266 (hG.up (hG.aux_sym_266 h_step_48525 h2) le_rfl) (hG.up h3 (by norm_num))

theorem aux_le_lem_1514 (M N g : ℕ) (P J σ : ℝ) (hM : 1 ≤ M) (hP : 0 < P) (hPJ : P ≤ J)
    (hσ : σ ≤ M * (N * (1 + g * (J / P)))) (hQ : ((g : ℝ) + 1) * (M + M * N * (g + 1)) ≤ P) :
    (M : ℝ) * Real.exp σ ≤ Real.exp (J / (g + 1)) := by
  have hr : 1 ≤ J / P := (one_le_div hP).2 hPJ
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast hM
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [← Real.exp_log aux_sym_7333, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hMN : (0 : ℝ) ≤ M * N := mul_nonneg aux_sym_7333.le aux_sym_6804
  have e1 : (M : ℝ) * N * 1 ≤ M * N * (J / P) := mul_le_mul_of_nonneg_left hr hMN
  have e2 : (M : ℝ) * 1 ≤ M * (J / P) := mul_le_mul_of_nonneg_left hr aux_sym_7333.le
  have aux_sym_7858 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos aux_sym_7333
  have aux_sym_755 : (M : ℝ) + M * N * (g + 1) ≤ P / (g + 1) := by
    rw [le_div_iff₀ hg]
    linarith
  have aux_sym_6595 : Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := by
    have : σ ≤ M * N + M * N * g * (J / P) := by linarith
    nlinarith
  calc Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := aux_sym_6595
    _ ≤ P / (g + 1) * (J / P) := mul_le_mul_of_nonneg_right aux_sym_755 (by positivity)
    _ = J / (g + 1) := by rw [div_mul_div_comm, mul_comm P J, mul_div_mul_right _ _ hP.ne']

end aux_sym_5167.AuxNs436.AuxNs5831
