module

public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.WittVector.WittMatrixDet24
public import Proofs.Measure.MeasurableMeasurePrimeEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs1417

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n r : ℕ}

theorem of_matrix_det_lem_51 {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hw : IsUnit w.det) : AuxNs564 w :=
  aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 hw

def nnrealDef_81 (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), γ ≤ α → ∀ k,
    aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j => a (α, j)) k ≤ aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j => a (γ, j)) k

variable {ζ : aux_sym_4249.AuxNs1028.AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ n)}

theorem det_sum_eq_of_matrix_lem_24 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : nnrealDef_81 a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → AuxNs265 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, γ < α) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have h_step_39214 : γ < α := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have aux_sym_8036 : α ≠ γ := ne_of_gt h_step_39214
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne aux_sym_8036.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ aux_sym_8036, hd]
    · have h := hξ.aux_sym_4519 Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) aux_sym_8036 aux_sym_5944 (of_matrix_det_lem_51 hw')
        (fun k => ha α γ h_step_39214.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem eq_of_matrix_det_lem_44 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : nnrealDef_81 a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hT : ∀ i j, i < j → T i j = 0)
    (h_step_73 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let e : Fin (r + 1) → Fin (r + 1) → AuxNs265 p := fun i j => ↑(h_step_73 i).unit⁻¹ * T i j
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p) := fun s =>
    Matrix.of fun i => if i ∈ s then C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ else C i
  have h_step_2516 : ∀ s i, i ∈ s → V s i = C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
    fun s i h => by simp only [V]; exact if_pos h
  have h_step_33057 : ∀ s i, i ∉ s → V s i = C i := fun s i h => by simp only [V]; exact if_neg h
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_min s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l
        rw [h_step_33057 ∅ i (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s aux_sym_2099 ih
      have hα : α ∉ s := fun h => lt_irrefl α (aux_sym_2099 α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (· < α), e α γ • (V s) γ) := by
        ext i : 1
        rcases eq_or_ne i α with rfl | hi
        · rw [Matrix.updateRow_self, h_step_2516 _ i (Finset.mem_insert_self i s), h_step_33057 s i hα]
          have hsum : ∑ γ ∈ Finset.univ.filter (· < i), e i γ • V s γ =
              ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
            Finset.sum_congr rfl fun γ hγ => by
              rw [h_step_33057 s γ fun h => lt_asymm (Finset.mem_filter.1 hγ).2 (aux_sym_2099 γ h)]
          rw [hsum]
        · rw [Matrix.updateRow_ne hi]
          by_cases hs : i ∈ s
          · rw [h_step_2516 _ i (Finset.mem_insert_of_mem hs), h_step_2516 s i hs]
          · rw [h_step_33057 _ i (by simp [hi, hs]), h_step_33057 s i hs]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := det_sum_eq_of_matrix_lem_24 hξ aux_sym_5944 ha (w := V s) (by rw [hd]; exact hC) α (e α) _
        fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_step_45494 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, h_step_2516 _ i (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply,
      mul_add, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hA : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), T i j * C j l = T i i * C i l := by
      refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
      have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
      rw [hT i j this, zero_mul]
    have hB : ∑ γ ∈ Finset.univ.filter (· < i), T i i * (e i γ • C γ) l =
        ∑ j ∈ Finset.univ.filter (· < i), T i j * C j l := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [e, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hA, hB, add_comm]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_step_45494]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) aux_sym_5944 (of_matrix_det_lem_51 (by rw [hfd]; exact hC)) h_step_73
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

theorem of_nnreal_lem_26 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) (hfc : AuxNs3837 p (aux_sym_10075 c U)) :
    nnrealDef_81 (aux_decl_62 (m + 1) c) := by
  intro α γ h_step_39214 k
  rw [aux_eq_lem_10323 hc, aux_eq_lem_10323 hc]
  obtain ⟨μ, hμ, hpos⟩ := aux_lt_lem_982 hUI ok
  have h := aux_le_lem_2876 hfc h_step_39214 k μ hμ
  simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

theorem aux_sym_3364 (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, aux_sym_3364 f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem aux_sym_4293 {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (aux_sym_875 : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [aux_sym_4293 (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [aux_sym_3364 f i n hi', aux_sym_3364 g i n hi', aux_sym_875, hgn, sub_zero, sub_zero]

theorem finset_sum_mem_lem_88 (n : ℕ) (f g : ℕ → ℝ) (aux_sym_875 : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g aux_sym_875 hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end aux_sym_10207.AuxNs829.MeasureMatrixNs27

namespace aux_sym_10207.AuxNs829.MeasureMatrixNs48
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs1417 aux_sym_10207.AuxNs829.MeasureMatrixNs27

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem eq_of_matrix_nnreal_lem_6 (hUI : U ⊆ aux_decl_165 p) (hξ : auxDef_1628 S U lam m ξ) (hc : nnrealDef_51 (m + 1) c)
    {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : nnrealDef_51 (m + 1) c') (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω)
    {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hw : AuxNs564 w) :
    aux_sym_6129 (ξ Z w (aux_decl_62 (m + 1) c)) (ξ Z w (aux_decl_62 (m + 1) c')) = primeSumDef p (m + 1) (aux_sym_10075 c U) (aux_sym_10075 c' U) := by
  rw [hξ.2.gram Z w _ _ aux_sym_5944 hw, Fintype.sum_prod_type]
  unfold primeSumDef
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (aux_decl_62 (m + 1) c (α, j) : ℝ) *
      AuxNs1028.aux_decl_156 (Fin (r + 1)) (m + 1) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) (α, j) (β, k) * (aux_decl_62 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (aux_decl_62 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) * (aux_decl_62 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [AuxNs1028.aux_decl_156, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [AuxNs1028.aux_decl_156, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), nnrealDef_51 (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (aux_decl_62 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) * (aux_decl_62 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
    intro j k
    simp only [aux_decl_62]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [finset_sum_mem_lem_88 (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [aux_sym_9833.Cone.aux_decl_156, aux_sym_10075, aux_sym_9833.Cone.AuxNs4630.eq_of_nnreal_lem_120, aux_sym_9833.Cone.AuxNs4630.aux_eq_lem_9078 hUI,
    aux_sym_9833.Cone.AuxNs4630.eq_of_nnreal_lem_320]
  rw [Finset.sum_mul]

theorem of_nnreal_lem_151 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (hfc : AuxNs3837 p (aux_sym_10075 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : nnrealDef_51 (m + 1) y) (hfy : AuxNs3837 p (aux_sym_10075 y U))
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {x : AuxNs265 p} {v : ℤ} (hxv : IsUnit (x - (v : AuxNs265 p))) :
    aux_sym_6129 (zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω) v) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) =
      primeDef_70 p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
  classical
  obtain ⟨C, T₁, T₂, hC, h1, h2, aux_sym_9572, h_step_20074, aux_sym_10464, h_step_55018⟩ := matrix_det_eq_lem_5 r x (v : AuxNs265 p) hxv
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
    ext i l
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
          hξ.2.pull Z _ 1 _ aux_sym_5944 h_step_8996 (of_matrix_det_lem_51 (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (matrixDef_314 r (v : AuxNs265 p)) (aux_decl_62 (m + 1) y) := by rw [hM]
  have e2 : matrixDef_314 r x = T₂.submatrix Fin.rev Fin.rev * C.submatrix Fin.rev id := by
    refine Matrix.ext fun i l => ?_
    have h := congrFun (congrFun h2 (Fin.rev i)) l
    simp only [Matrix.submatrix_apply, id, Fin.rev_rev, Matrix.mul_apply] at h ⊢
    rw [h]
    exact Fintype.sum_equiv Fin.revPerm (fun k => T₂ (Fin.rev i) k * C k l)
      (fun j => T₂ (Fin.rev i) (Fin.rev j) * C (Fin.rev j) l) (fun k => by simp)
  have hC' : IsUnit (C.submatrix Fin.rev id).det := by
    have h := congrArg Matrix.det e2
    rw [det_eq_lem_36, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have h_step_24627 : nnrealDef_51 (m + 1) fun i => c (Fin.rev i) := ⟨fun i => hc.1 _, fun i j hj => hc.2 _ j hj⟩
  have h_step_39066 : ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c) = ξ Z C (aux_decl_62 (m + 1) fun i => c (Fin.rev i)) := by
    rw [e2, eq_of_matrix_det_lem_44 (T := T₂.submatrix Fin.rev Fin.rev) (C := C.submatrix Fin.rev id) hξ.2 aux_sym_5944 (of_nnreal_lem_26 hUI ok hc hfc) (fun i j hij => aux_sym_10464 (Fin.rev_lt_rev.mpr hij))
      (fun i => h_step_55018 _) hC']
    have hs := hξ.2.sub Z C Fin.revPerm.toEmbedding (aux_decl_62 (m + 1) fun i => c (Fin.rev i)) aux_sym_5944 (of_matrix_det_lem_51 hC)
      (fun q hq => (hq ⟨Fin.rev q.1, by simp⟩).elim)
    have hw : (fun q : Fin (r + 1) × Fin (m + 1) =>
        aux_decl_62 (m + 1) (fun i => c (Fin.rev i)) (Fin.revPerm.toEmbedding q.1, q.2)) = aux_decl_62 (m + 1) c := by
      funext q
      simp [aux_decl_62]
    rw [hw] at hs
    exact hs.symm
  rw [h_step_24489, h1, eq_of_matrix_det_lem_44 (T := T₁) (C := C) hξ.2 aux_sym_5944 (of_nnreal_lem_26 hUI ok hy hfy)
    (fun i j hij => aux_sym_9572 (OrderDual.toDual_lt_toDual.mpr hij)) h_step_20074 hC, h_step_39066,
    eq_of_matrix_nnreal_lem_6 S hUI hξ hy h_step_24627 aux_sym_5944 (of_matrix_det_lem_51 hC)]
  rfl

end aux_sym_10207.AuxNs829.MeasureMatrixNs48
