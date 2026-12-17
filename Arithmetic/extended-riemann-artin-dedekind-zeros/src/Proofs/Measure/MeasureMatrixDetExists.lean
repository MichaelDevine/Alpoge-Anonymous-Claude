module

public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureFilterNnrealLe7
public import Proofs.WittVector.WittMatrixDet24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs58
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {ζ : aux_sym_4249.AuxNs1028.AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

section AuxNs6246

theorem aux_lem_8330 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    ∃ (g : ℕ → auxDef_4947) (I : ℕ → Finset aux_sym_247), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, DependsOn (aux_decl_574 (g i) Z) (I i : Set aux_sym_247) := by
  choose f J aux_sym_5952 h_step_32633 using fun K : Finset aux_sym_247 => aux_sym_1069.finset_exists_lem_12 aux_sym_5944 K
  let acc : ℕ → Finset aux_sym_247 := fun k => Nat.rec ∅ (fun _ A => A ∪ J A) k
  refine ⟨fun i => f (acc i), fun i => J (acc i), ?_, fun i => h_step_32633 _⟩
  have hsub : ∀ i j, i < j → J (acc i) ⊆ acc j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      show J (acc i) ⊆ acc j ∪ J (acc j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h).trans Finset.subset_union_left
      · subst h
        exact Finset.subset_union_right
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (aux_sym_5952 (acc j)).mono_left (hsub i j h)
  · exact ((aux_sym_5952 (acc i)).mono_left (hsub j i h)).symm

theorem aux_le_lem_5356 {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ k < N, u k = v k) :
    ∀ K ≤ N, aux_sym_1256.aux_sym_5842 u K = aux_sym_1256.aux_sym_5842 v K := by
  intro K hK
  induction K with
  | zero => rfl
  | succ K ih =>
    show aux_sym_1256.aux_sym_5842 u K ⊞₂ u K = aux_sym_1256.aux_sym_5842 v K ⊞₂ v K
    rw [ih (by omega), h K (by omega)]

end AuxNs6246

theorem eq_of_matrix_zmod_lem {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hξ : MatrixZmodNnrealStruct ζ ξ κ) {w : Matrix ι ι (AuxNs265 p)}
    (hw : AuxNs564 w) {M : Matrix ρ ρ (AuxNs265 p)} (hM : AuxNs564 M) (e : ι ↪ ρ) (L : Matrix ι ρ ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → AuxNs265 p))
    (Z : ρ → aux_sym_1797 → ZMod (p ^ n)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (Y : ι → aux_sym_1797 → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_step_21911 : AuxNs2909 fun ω α => Y α ω)
    (b : ρ × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (aux_sym_989 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have h_step_10613 : AuxNs2909 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_step_21911
  have aux_sym_3375 := hξ.pull Z L w a aux_sym_5944 h_step_10613 hw
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at aux_sym_3375
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b aux_sym_5944 hM aux_sym_989, hML, hb, aux_sym_3375]

theorem of_matrix_det_lem_30 (hξ : MatrixZmodNnrealStruct ζ ξ κ) {w : Matrix ι ι (AuxNs265 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0)
    {E : aux_sym_1797 → ι → ZMod (p ^ n)} (hE : AuxNs2909 E) : AuxNs3846 (ξ (fun α ω => E ω α) w a) := by
  have h_step_35565 : AuxNs564 w := aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 hw
  obtain ⟨g, I, hdisj, h_step_32633⟩ := aux_lem_8330 hE.1
  have h_step_17527 : ∀ i, g i • ξ (fun α ω => E ω α) w a = ξ (fun α ω => aux_decl_574 (g i) E ω α) w a := fun i =>
    hξ.aux_sym_2144 (fun α ω => E ω α) w a (g i) hE h_step_35565
  refine aux_lem_30020 g fun N => ?_
  let aux_sym_8165 : Fin (N + 1) → aux_sym_1797 → ι → ZMod (p ^ n) := fun i => aux_decl_574 (g i) E
  have h_step_8288 : AuxNs2909 fun ω (i : Fin (N + 1)) => aux_sym_8165 i ω :=
    aux_iff_lem_1763.2 ⟨fun i => AuxNs2909.aux_decl_574 hE _, aux_sym_1069.of_finset_lem_367 (I := fun i : Fin (N + 1) => I i)
      (fun i => h_step_32633 i) fun i j hij => hdisj (Fin.val_injective.ne hij)⟩
  let Y : ι × Fin (N + 1) → aux_sym_1797 → ZMod (p ^ n) := fun q ω => aux_sym_8165 q.2 ω q.1
  have hY : AuxNs2909 fun ω q => Y q ω :=
    aux_sym_1069.aux_lem_17925 h_step_8288
      ⟨fun F q => F q.2 q.1, fun G i α => G (α, i), fun F => rfl, fun G => rfl⟩
  let aux_sym_1473 : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) (AuxNs265 p) := Matrix.blockDiagonal fun _ => w
  have h_step_39649 : AuxNs564 aux_sym_1473 := aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2
    (by rw [Matrix.det_blockDiagonal, Finset.prod_const]; exact hw.pow _)
  let aux_sym_6869 : ℕ → (ι × Fin (N + 1)) × Fin n → ℝ≥0 := fun k q => if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0
  have aux_sym_398 : ∀ k (hk : k < N + 1), ξ Y aux_sym_1473 (aux_sym_6869 k) = g k • ξ (fun α ω => E ω α) w a := by
    intro k hk
    rw [h_step_17527 k]
    set t : Fin (N + 1) := ⟨k, hk⟩
    refine eq_of_matrix_zmod_lem hξ h_step_35565 h_step_39649 (Function.Embedding.sectL ι t)
      (Matrix.of fun α q => if q = (α, t) then 1 else 0) ?_ Y hY _ ?_ (AuxNs2909.aux_decl_574 hE (g k)) (aux_sym_6869 k) a ?_
      fun q => if_pos rfl
    · refine Matrix.ext fun α q => ?_
      obtain ⟨β, j⟩ := q
      by_cases h : t = j
      · subst h
        simp [aux_sym_1473, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
      · simp [aux_sym_1473, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h, Ne.symm h]
    · intro α ω
      simp [Y, aux_sym_8165, t, Matrix.of_apply]
    · rintro ⟨⟨β, j⟩, l⟩ h
      show (if (j : ℕ) = k then a (β, l) else 0) = 0
      rw [if_neg]
      intro hj
      exact h ⟨β, Prod.ext rfl (Fin.ext hj.symm)⟩
  have aux_sym_6647 : ξ Y aux_sym_1473 0 = 0 := by
    have h0 := hξ.smul Y aux_sym_1473 0 0 hY h_step_39649
    rw [zero_smul, aux_sym_10020.zero_smul'] at h0
    exact h0
  have hsum : ∀ K, ξ Y aux_sym_1473 (∑ k ∈ Finset.range K, aux_sym_6869 k) = aux_sym_1256.aux_sym_5842 (fun k => ξ Y aux_sym_1473 (aux_sym_6869 k)) K := by
    intro K
    induction K with
    | zero => rw [Finset.sum_range_zero, aux_sym_6647]; rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, hξ.add Y aux_sym_1473 _ _ hY h_step_39649, ih]
      rfl
  have h_step_6597 : aux_sym_6129 (ξ Y aux_sym_1473 (∑ k ∈ Finset.range N, aux_sym_6869 k)) (ξ Y aux_sym_1473 (aux_sym_6869 N)) = 0 := by
    rw [hξ.gram Y aux_sym_1473 _ _ hY h_step_39649]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    simp only [AuxNs1028.aux_decl_156]
    split_ifs with h
    · by_cases hN : (q'.1.2 : ℕ) = N
      · have h0 : (∑ k ∈ Finset.range N, aux_sym_6869 k) q = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          show (if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0) = 0
          rw [if_neg]
          rw [h, hN]
          exact (Finset.mem_range.1 hk).ne'
        rw [h0]
        simp
      · have h0 : aux_sym_6869 N q' = 0 := if_neg hN
        rw [h0]
        simp
    · simp
  have hL : aux_sym_1256.aux_sym_5842 (fun i => g i • ξ (fun α ω => E ω α) w a) N =
      ξ Y aux_sym_1473 (∑ k ∈ Finset.range N, aux_sym_6869 k) := by
    rw [hsum N]
    exact aux_le_lem_5356 (N := N) (fun k hk => (aux_sym_398 k (by omega)).symm) N le_rfl
  rw [hL, ← aux_sym_398 N (Nat.lt_succ_self N)]
  exact h_step_6597

end aux_sym_10207.AuxNs829.MeasureMatrixNs58
