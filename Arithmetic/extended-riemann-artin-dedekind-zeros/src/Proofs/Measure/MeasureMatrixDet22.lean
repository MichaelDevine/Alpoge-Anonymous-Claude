module
public import Proofs.Measure.MeasureMatrixZmodEqZero
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.WittVector.WittMatrixDet24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs36
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n r : ℕ}

def nnrealDef_168 (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), α ≤ γ → ∀ k,
    aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j => a (α, j)) k ≤ aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j => a (γ, j)) k

variable {ζ : aux_sym_4249.AuxNs1028.AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ n)}

theorem det_sum_eq_of_matrix_lem_19 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : nnrealDef_168 a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → AuxNs265 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, α < γ) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hαγ : α < γ := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have aux_sym_8036 : α ≠ γ := ne_of_lt hαγ
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l : 1
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne aux_sym_8036.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ aux_sym_8036, hd]
    · have h := hξ.aux_sym_4519 Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) aux_sym_8036 aux_sym_5944
        (aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 hw')
        (fun k => ha α γ hαγ.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem aux_eq_lem_5049 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : nnrealDef_168 a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hT : ∀ i j, j < i → T i j = 0)
    (h_step_73 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p) := fun s =>
    Matrix.of fun i l => if i ∈ s then
      C i l + ∑ γ ∈ Finset.univ.filter (i < ·), (↑(h_step_73 i).unit⁻¹ * T i γ) * C γ l else C i l
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_max s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l : 1
        simp [V]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hmax ih
      have hα : α ∉ s := fun h => lt_irrefl α (hmax α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (α < ·), (↑(h_step_73 α).unit⁻¹ * T α γ) • (V s) γ) := by
        ext i l : 1
        rcases eq_or_ne i α with rfl | hi
        · simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V,
            Matrix.of_apply, if_neg hα, if_pos (Finset.mem_insert_self i s)]
          congr 1
          apply Finset.sum_congr rfl
          intro γ hγ
          have h_step_45636 : i < γ := (Finset.mem_filter.1 hγ).2
          have : γ ∉ s := fun h => lt_asymm h_step_45636 (hmax γ h)
          rw [if_neg this]
        · simp only [Matrix.updateRow_ne hi, V, Matrix.of_apply, Finset.mem_insert, hi, false_or]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := det_sum_eq_of_matrix_lem_19 hξ aux_sym_5944 ha (w := V s) (by rw [hd]; exact hC) α
        (fun γ => ↑(h_step_73 α).unit⁻¹ * T α γ) _ fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_step_45494 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, V, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : j < i := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hji
      rw [hT i j this, zero_mul]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_step_45494]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) aux_sym_5944
          (aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 (by                       rw [hfd]; exact hC)) h_step_73
    _ = ξ Z C a := hfin

theorem finset_sum_le_of_nnreal_lem_5 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, finset_sum_le_of_nnreal_lem_5 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem aux_eq_lem_10323 {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j : Fin (m + 1) => aux_decl_62 (m + 1) c (i, j)) l = c i l := by
  have h := finset_sum_le_of_nnreal_lem_5 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem aux_lt_lem_982 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) :
    ∃ μ ∈ aux_decl_165 p, 0 < aux_sym_9676 U μ := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have h0 : aux_sym_9676 U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (aux_sym_8036 μ (hUI hμ)) (by positivity)
    · simp [aux_sym_9676, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [integralPrimeNnrealDef] at h

theorem aux_le_lem_9973 {a : aux_decl_584 r} (hra : auxDef_11061 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ aux_decl_165 p, a j k μ ≤ a m k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a j k μ ≤ a i.castSucc k μ := ih h2 (by simp [i]; omega) μ hμ
      _ ≤ a i.succ k μ := hra i k μ hμ
      _ = a m k μ := by rw [h1]

theorem of_nnreal_lem_364 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) (hrc : auxDef_11061 p (aux_sym_10075 c U)) :
    nnrealDef_168 (aux_decl_62 (m + 1) c) := by
  intro α γ hαγ k
  rw [aux_eq_lem_10323 hc, aux_eq_lem_10323 hc]
  obtain ⟨μ, hμ, hpos⟩ := aux_lt_lem_982 hUI ok
  have h := aux_le_lem_9973 hrc hαγ k μ hμ
  simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

end aux_sym_10207.AuxNs829.MeasureMatrixNs36

namespace aux_sym_10207.AuxNs829.MeasureMatrixNs3
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs1417 aux_sym_10207.AuxNs829.MeasureMatrixNs36

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem of_nnreal_lem_426 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hξ : auxDef_1628 S U lam m ξ) (hc : nnrealDef_51 (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : nnrealDef_51 (m + 1) y)
    (h_step_52497 : auxDef_11061 p (aux_sym_10075 y U)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {x : AuxNs265 p} (hx : IsUnit x) (v : ℤ) :
    aux_sym_6129 (zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω) v) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) =
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
  classical
  have hE : AuxNs2909 fun ω => aux_sym_8814 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := of_zmod_lem_269 aux_sym_5944 _
  have aux_sym_2202 : ∀ α ω, aux_sym_8814 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((matrixDef_314 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314]
    push_cast
    rfl
  have hL : (fun α ω => aux_sym_8814 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((matrixDef_314 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact aux_sym_2202 α ω
  have h_step_8996 : AuxNs2909 fun ω α => ∑ β, (((matrixDef_314 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((matrixDef_314 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => aux_sym_8814 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (aux_sym_2202 α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) *
      (matrixDef_314 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_314 r (v : AuxNs265 p) := by
    rw [Matrix.one_mul]
    ext i l : 1
    simp only [Matrix.map_apply, matrixDef_314]
    push_cast
    rfl
  have h_step_24489 : zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω) v = ξ Z (matrixDef_314 r (v : AuxNs265 p)) (aux_decl_62 (m + 1) y) :=
    calc zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω) v
        = S.aux_sym_113 (aux_sym_9676 U) (m + 1) (fun α ω => aux_sym_8814 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (aux_decl_62 (m + 1) y) := eq_of_zmod_nnreal_lem_42 S hy hU hUI hE
      _ = ξ (fun α ω => aux_sym_8814 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (aux_decl_62 (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((matrixDef_314 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (aux_decl_62 (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (matrixDef_314 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → AuxNs265 p))
            (aux_decl_62 (m + 1) y) :=
          hξ.2.pull Z _ 1 _ aux_sym_5944 h_step_8996
            (aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2
              (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (matrixDef_314 r (v : AuxNs265 p)) (aux_decl_62 (m + 1) y) := by rw [hM]
  have aux_sym_10764 : ∀ s : AuxNs265 p, ξ Z (matrixDef_314 r s) (aux_decl_62 (m + 1) y) = ξ Z 1 (aux_decl_62 (m + 1) y) := by
    intro s
    have h := aux_eq_lem_5049 hξ.2 aux_sym_5944 (of_nnreal_lem_364 hUI ok hy h_step_52497) (T := matrixDef_314 r s) (C := 1)
      (fun i j hij => (aux_eq_lem_12580 r s).1 hij) (fun i => by rw [(aux_eq_lem_12580 r s).2 i]; exact isUnit_one)
      (by rw [Matrix.det_one]; exact isUnit_one)
    rwa [Matrix.mul_one] at h
  rw [h_step_24489, aux_sym_10764, ← aux_sym_10764 x]
  exact of_nnreal_lem_52 S hU hUI ok hξ hy hc aux_sym_5944 x

end aux_sym_10207.AuxNs829.MeasureMatrixNs3
