module

public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.WittVector.WittMatrixDet24
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.Measure.MeasureMatrixZmodEq7
public import Proofs.Measure.MeasureMatrixZmodEq18
public import Proofs.Measure.MeasurableMeasureMatrix6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs43
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aux_le_lem_7864 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) {k : ℕ} {Y : aux_sym_1797 → Fin k}
    (hY : Indep (fun ω α => Z α ω) Y) {i : Fin (r + 1)} (aux_sym_10077 : ∀ l, l ≠ i → c l = 0) :
    aux_sym_6129 (aux_sym_9505 W (aux_sym_352 (fun ω α => Z α ω) Y)) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) ≤ aux_sym_8858 p (m + 1) (aux_sym_10075 c U) := by
  classical
  obtain ⟨cp, hcp⟩ : ∃ cp : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cp l = c i := ⟨fun _ => c i, fun _ => rfl⟩
  obtain ⟨cm, aux_sym_7610⟩ : ∃ cm : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cm l = if l = i then 0 else c i :=
    ⟨fun l => if l = i then 0 else c i, fun _ => rfl⟩
  have h_step_6312 : nnrealDef_51 (m + 1) cp :=
    ⟨fun l => by rw [hcp l]; exact hc.1 i, fun l j hj => by rw [hcp l]; exact hc.2 i j hj⟩
  have h_step_50485 : nnrealDef_51 (m + 1) cm := by
    refine ⟨fun l => ?_, fun l j hj => ?_⟩
    · rw [aux_sym_7610 l]
      split_ifs
      exacts [antitone_const, hc.1 i]
    · rw [aux_sym_7610 l]
      split_ifs
      exacts [rfl, hc.2 i j hj]
  have h_step_3314 : aux_decl_62 (m + 1) cp = aux_decl_62 (m + 1) c + aux_decl_62 (m + 1) cm := by
    funext q
    obtain ⟨l, j⟩ := q
    simp only [aux_decl_62, Pi.add_apply, hcp, aux_sym_7610]
    by_cases h : l = i
    · rw [h]; simp
    · simp [h, aux_sym_10077 l h]
  have h_step_19844 : AuxNs564 (matrixDef_314 r x) :=
    aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 (by rw [det_eq_lem_36]; exact isUnit_one)
  have aux_sym_3753 : AuxNs564 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) :=
    aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 (by rw [det_one]; exact isUnit_one)
  have aux_sym_6589 : matrixDef_314 r x i i = 1 := by simp [matrixDef_314]
  obtain ⟨h_step_45126, hw'⟩ := MeasureMatrixNs32.matrix_eq_of_nnreal_lem S hξ aux_sym_5944 i (matrixDef_314 r x i) aux_sym_6589 (aux_decl_62 (m + 1) cp)
    (fun l j => by simp only [aux_decl_62, hcp])
  have hrows : ∀ w₁ w₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p), AuxNs564 w₁ → AuxNs564 w₂ →
      ∀ s : Finset (Fin (r + 1)), (∀ l ∈ s, w₁ l = w₂ l) → ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0,
        (∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ s → a q = 0) → ξ Z w₁ a = ξ Z w₂ a := by
    intro w₁ w₂ h₁ h₂ s hs a ha
    have hoff : ∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ Set.range (Function.Embedding.subtype (· ∈ s)) → a q = 0 :=
      fun q hq => ha q fun hs' => hq ⟨⟨q.1, hs'⟩, rfl⟩
    have e : w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id = w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id := by
      funext l k
      exact congrFun (hs l.1 l.2) k
    have e₁ : ξ Z w₁ a = ξ Z (w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₁ (Function.Embedding.subtype (· ∈ s)) a aux_sym_5944 h₁ hoff
    have e₂ : ξ Z w₂ a = ξ Z (w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₂ (Function.Embedding.subtype (· ∈ s)) a aux_sym_5944 h₂ hoff
    rw [e₁, e₂, e]
  have aux_sym_4735 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i (matrixDef_314 r x i)) (aux_decl_62 (m + 1) c) =
      ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c) :=
    hrows _ _ hw' h_step_19844 {i} (fun l hl => by rw [Finset.mem_singleton.1 hl, updateRow_self]) _ fun q hq => by
      have h := aux_sym_10077 q.1 fun h' => hq (Finset.mem_singleton.2 h')
      simp [aux_decl_62, h]
  have aux_sym_2947 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i (matrixDef_314 r x i)) (aux_decl_62 (m + 1) cm) =
      ξ Z 1 (aux_decl_62 (m + 1) cm) :=
    hrows _ _ hw' aux_sym_3753 (Finset.univ.erase i) (fun l hl => updateRow_ne (Finset.ne_of_mem_erase hl)) _ fun q hq => by
      have h : q.1 = i := by
        by_contra h'
        exact hq (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
      simp [aux_decl_62, aux_sym_7610, h]
  have aux_sym_1264 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i (matrixDef_314 r x i))
      (aux_decl_62 (m + 1) c + aux_decl_62 (m + 1) cm) =
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i (matrixDef_314 r x i)) (aux_decl_62 (m + 1) c) ⊞₂
        ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i (matrixDef_314 r x i)) (aux_decl_62 (m + 1) cm) :=
    hξ.2.add Z _ (aux_decl_62 (m + 1) c) (aux_decl_62 (m + 1) cm) aux_sym_5944 hw'
  have hbase : ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0, ξ Z 1 a = S.aux_sym_113 (aux_sym_9676 U) (m + 1) Z a :=
    fun a => hξ.2.base Z a aux_sym_5944
  have h_step_13645 : ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c) ⊞₂ ξ Z 1 (aux_decl_62 (m + 1) cm) =
      aux_sym_9833.Cone.aux_decl_413 S (m + 1) (aux_sym_10075 cp U) (fun ω α => Z α ω) := by
    rw [← aux_sym_4735, ← aux_sym_2947, ← aux_sym_1264, ← h_step_3314, h_step_45126, hbase, eq_of_zmod_nnreal_lem_42 S h_step_6312 hU hUI aux_sym_5944]
  have h_step_16700 : ξ Z 1 (aux_decl_62 (m + 1) cm) = aux_sym_9833.Cone.aux_decl_413 S (m + 1) (aux_sym_10075 cm U) (fun ω α => Z α ω) := by
    rw [hbase, eq_of_zmod_nnreal_lem_42 S h_step_50485 hU hUI aux_sym_5944]
  have hmp := MeasureMatrixNs55.sum_of_zmod_nnreal_lem_2 S
    (fun l => MeasurableMeasureNs72.of_nnreal_lem_480 h_step_6312 hU hUI l) aux_sym_5944 hY
  have hmm := MeasureMatrixNs55.sum_of_zmod_nnreal_lem_2 S
    (fun l => MeasurableMeasureNs72.of_nnreal_lem_480 h_step_50485 hU hUI l) aux_sym_5944 hY
  have aux_sym_903 := aux_lem_27896 (aux_sym_9505 W (aux_sym_352 (fun ω α => Z α ω) Y)) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) (ξ Z 1 (aux_decl_62 (m + 1) cm))
  rw [h_step_13645, hmp, h_step_16700, hmm] at aux_sym_903
  have h_step_42243 : ∑ l, aux_sym_9833.Cone.aux_sym_127 p (m + 1) (aux_sym_10075 cp U l) =
      aux_sym_8858 p (m + 1) (aux_sym_10075 c U) + ∑ l, aux_sym_9833.Cone.aux_sym_127 p (m + 1) (aux_sym_10075 cm U l) := by
    unfold aux_sym_8858
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · rw [h]
      have h0 : aux_sym_10075 cm U i = fun _ _ => 0 := by
        funext j μ
        simp [aux_sym_10075, aux_sym_7610]
      have h1 : aux_sym_10075 cp U i = aux_sym_10075 c U i := by
        funext j μ
        simp [aux_sym_10075, hcp]
      rw [h0, h1, MeasurableMeasureNs72.aux_lem_5270, add_zero]
    · have h0 : aux_sym_10075 c U l = fun _ _ => 0 := by
        funext j μ
        simp [aux_sym_10075, aux_sym_10077 l h]
      have h1 : aux_sym_10075 cp U l = aux_sym_10075 cm U l := by
        funext j μ
        simp [aux_sym_10075, hcp, aux_sym_7610, h]
      rw [h0, h1, MeasurableMeasureNs72.aux_lem_5270, zero_add]
  linarith

end aux_sym_10207.AuxNs829.MeasureMatrixNs43
