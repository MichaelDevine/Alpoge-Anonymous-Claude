import Proofs.Matrix.MatrixZmodPrime31
import Proofs.Matrix.MatrixAlgHomZmodInjective2
import Proofs.WittVector.MeasureIntegralWitt

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs5965

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def nnrealDef_47 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def sumDef_16 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ n κ x y * b y

def nnrealSumDef_22 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem eq_of_nnreal_lem_231 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    sumDef_16 κ a (b + b') = sumDef_16 κ a b + sumDef_16 κ a b' := by
  simp only [sumDef_16, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem eq_of_nnreal_lem_507 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    sumDef_16 κ (θ • b + r) e = θ * sumDef_16 κ b e + sumDef_16 κ r e := by
  simp only [sumDef_16, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem aux_eq_lem_11221 [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    sumDef_16 κ r (nnrealDef_47 q) = κ * nnrealSumDef_22 r q.1 q.2 := by
  simp only [sumDef_16, nnrealDef_47, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [nnrealSumDef_22, AuxNs1028.aux_decl_156, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [AuxNs1028.aux_decl_156, hρ]
  · simp

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_435 (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    nnrealSumDef_22 r ρ 0 = (aux_sym_5807 (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [nnrealSumDef_22, aux_sym_5807]

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_313 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    nnrealSumDef_22 r ρ (k + 1) = nnrealSumDef_22 r ρ k + (aux_sym_5807 (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [nnrealSumDef_22, aux_sym_5807, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem aux_eq_lem_11952 (α γ : σ) (h : 0 < n) :
    nnrealDef_150 α γ (⟨0, h⟩ : Fin n) = nnrealDef_47 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [nnrealDef_150, nnrealDef_47, Fin.ext_iff]

theorem aux_lem_5585 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    nnrealDef_150 α γ (⟨k + 1, h⟩ : Fin n) =
        nnrealDef_47 (α, ⟨k + 1, h⟩) + nnrealDef_47 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [nnrealDef_150, nnrealDef_47, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [nnrealDef_150, nnrealDef_47, Fin.ext_iff, hl]
    · simp [nnrealDef_150, nnrealDef_47, hl, hl']

theorem eq_of_nnreal_lem_536 [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : aux_sym_5807 (fun i => r (α, i)) j = aux_sym_5807 (fun i => r (γ, i)) j) :
    sumDef_16 κ r (nnrealDef_150 α γ j) = sumDef_16 κ r (nnrealDef_150 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [aux_eq_lem_11952, aux_eq_lem_11952, aux_eq_lem_11221, aux_eq_lem_11221]
    simp only [eq_of_nnreal_lem_435]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [aux_lem_5585 hαγ, aux_lem_5585 hαγ.symm, eq_of_nnreal_lem_231, eq_of_nnreal_lem_231,
      aux_eq_lem_11221, aux_eq_lem_11221, aux_eq_lem_11221, aux_eq_lem_11221]
    simp only [eq_of_nnreal_lem_313]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem aux_le_lem_10641 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_150 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold aux_sym_5807
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [nnrealDef_150, hαγ, hi]) (by simp)]
  simp [nnrealDef_150]

theorem aux_le_lem_4892 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_150 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold aux_sym_5807
  cases k with
  | zero => simp [nnrealDef_150, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [nnrealDef_150, hαγ.symm]
      omega) (by simp)]
    simp [nnrealDef_150, hαγ.symm]

theorem eq_of_nnreal_lem_117 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    aux_sym_5807 (fun i => θ * f i + g i) m = θ * aux_sym_5807 f m + aux_sym_5807 g m := by
  simp only [aux_sym_5807, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem eq_of_nnreal_lem_352 (f : Fin n → ℝ≥0) (i : Fin n) : aux_sym_5807 f i = f i + aux_sym_5807 f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have aux_sym_6589 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [aux_sym_5807, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem nnreal_le_lem_13 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : aux_sym_437 (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • nnrealDef_150 X Y j + r ∧
      (∀ m, aux_sym_5807 (fun i => r (Y, i)) m ≤ aux_sym_5807 (fun i => r (X, i)) m) ∧
      aux_sym_5807 (fun i => r (X, i)) j = aux_sym_5807 (fun i => r (Y, i)) j := by
  set e := nnrealDef_150 X Y j with he
  set θ : ℝ≥0 := aux_sym_5807 (fun i => a (X, i)) j - aux_sym_5807 (fun i => a (Y, i)) j with hθ
  have h_step_14683 : (θ : ℝ) = aux_sym_5807 (fun i => a (X, i)) j - aux_sym_5807 (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, nnrealDef_150]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := eq_of_nnreal_lem_352 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have aux_sym_10106 := NNReal.coe_le_coe.2 h4
      push_cast at h5 aux_sym_10106 ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := eq_of_nnreal_lem_352 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have aux_sym_10106 := NNReal.coe_le_coe.2 h4
      push_cast at h5 aux_sym_10106 ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have h_step_21305 : ∀ ρ m, (aux_sym_5807 (fun i => a (ρ, i)) m : ℝ) =
      θ * aux_sym_5807 (fun i => e (ρ, i)) m + aux_sym_5807 (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := eq_of_nnreal_lem_117 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := h_step_21305 X m
    have h2 := h_step_21305 Y m
    rw [he, aux_le_lem_10641 hXY] at h1
    rw [he, aux_le_lem_4892 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases h_step_13601 : m ≤ (j : ℕ)
      · have h_step_20822 : m = j := by omega
        rw [ite_eq_left h_step_13601] at h1
        subst h_step_20822
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right h_step_13601] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := h_step_21305 X j
    have h2 := h_step_21305 Y j
    rw [he, aux_le_lem_10641 hXY, ite_eq_left le_rfl] at h1
    rw [he, aux_le_lem_4892 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights

section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
  {ξ : matrixZmodNnrealDef_2 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → aux_sym_1797 → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem matrix_lem_107 {M : Matrix σ A (AuxNs265 p)} (hM : AuxNs564 M) (v : σ → AuxNs265 p)
    (aux_sym_6589 : ∀ α, IsUnit (v α)) :
    AuxNs564 (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (aux_sym_6589 α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold AuxNs564
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem matrix_lem_20 {M : Matrix σ A (AuxNs265 p)} {X Y : σ} (hXY : X ≠ Y) (d : AuxNs265 p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : AuxNs265 p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : AuxNs265 p)) Y d α * M α l) Y +
          ((p : AuxNs265 p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : AuxNs265 p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem aux_lem_24934 {Y : σ} {d : AuxNs265 p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : AuxNs265 p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem of_matrix_lem_18 {M : Matrix σ A (AuxNs265 p)} (hM : AuxNs564 M) {X Y : σ} (hXY : X ≠ Y)
    {d : AuxNs265 p}
    (hd : IsUnit d) : AuxNs564 (M.updateRow Y (d • M Y + M X)) := by
  rw [matrix_lem_20 hXY d]
  exact AuxNs4887.AuxNs2398.of_matrix_lem_18 (matrix_lem_107 hM _ (aux_lem_24934 hd)) (Ne.symm hXY) _

theorem eq_of_matrix_nnreal_lem_2 (hr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {M : Matrix σ A (AuxNs265 p)}
    (hM : AuxNs564 M) {X Y : σ} (hXY : X ≠ Y) {d : AuxNs265 p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, aux_sym_5807 (fun i => b (Y, i)) m ≤ aux_sym_5807 (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [matrix_lem_20 hXY d, hr.aux_sym_4519 Z _ b Y X 0 1 (Ne.symm hXY) aux_sym_5944
      (matrix_lem_107 hM _ (aux_lem_24934 hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ aux_sym_5944 hM (aux_lem_24934 hd)

theorem eq_of_matrix_nnreal_lem_8 (hr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {M : Matrix σ A (AuxNs265 p)}
    (hM : AuxNs564 M) {X Y : σ} (hXY : X ≠ Y) {d : AuxNs265 p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, aux_sym_5807 (fun i => b (Y, i)) m ≤ aux_sym_5807 (fun i => b (X, i)) m) :
    ξ Z (matrixDef_187 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : AuxNs564 (matrixDef_187 X Y d M) :=
      AuxNs4887.AuxNs3897.of_matrix_lem_276 (AuxNs2849.aux_injective_lem_164 hXY) d hM
  rw [← eq_of_matrix_nnreal_lem_2 hr aux_sym_5944 hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ aux_sym_5944 (of_matrix_lem_18 hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, matrixDef_187, matrixDef_287, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, matrixDef_187, matrixDef_287, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, matrixDef_187, matrixDef_287, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp

theorem of_matrix_nnreal_lem_2 (hr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {M : Matrix σ A (AuxNs265 p)}
    (hM : AuxNs564 M) {X Y : σ} (hXY : X ≠ Y) {d : AuxNs265 p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, aux_sym_5807 (fun i => r (Y, i)) m ≤ aux_sym_5807 (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : aux_sym_5807 (fun i => r (X, i)) j = aux_sym_5807 (fun i => r (Y, i)) j) :
    aux_sym_6129 (ξ Z M r) (ξ Z (matrixDef_187 X Y d M) (nnrealDef_150 X Y j)) =
             sumDef_16 κ r (nnrealDef_150 X Y j) := by
  have he : ∀ m, aux_sym_5807 (fun i => nnrealDef_150 X Y j (Y, i)) m ≤
      aux_sym_5807 (fun i => nnrealDef_150 X Y j (X, i)) m := by
    intro m
    rw [aux_le_lem_10641 hXY, aux_le_lem_4892 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => nnrealDef_150 X Y j (Equiv.swap X Y q.1, q.2)) =
      nnrealDef_150 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [nnrealDef_150, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [nnrealDef_150, hXY, Ne.symm hXY]
      · simp [nnrealDef_150, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [eq_of_matrix_nnreal_lem_8 hr aux_sym_5944 hM hXY hd he, hswap, ← eq_of_matrix_nnreal_lem_2 hr aux_sym_5944 hM hXY hd hr₁,
    hr.gram Z _ r _ aux_sym_5944 (of_matrix_lem_18 hM hXY hd)]
  exact (eq_of_nnreal_lem_536 κ r hXY j hr₂).symm

end Frames

end AuxNs5965

open Classical in
theorem aux_lem_15516 : AuxNs5965 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c aux_sym_5944 hw hinj hI hP
  obtain ⟨B₀, aux_sym_9408, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, AuxNs564 (matrixDef_287 top bot t w) :=
      fun t => AuxNs4887.AuxNs3897.of_matrix_lem_276 hinj t hw
  have h_step_36085 : ∀ (t : AuxNs265 p) {M : Matrix σ A (AuxNs265 p)}, AuxNs564 M →
      AuxNs564 (matrixDef_187 (top β) (bot β) t M) :=
    fun t _ hM => AuxNs4887.AuxNs3897.of_matrix_lem_276 (AuxNs2849.aux_injective_lem_164 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := nnrealDef_150 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, nnrealDef_150]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have h_step_46747 : ∀ t, ξ Z (matrixDef_287 top bot t w) e = ξ Z (matrixDef_187 (top β) (bot β) t w) e :=
      fun t =>
    AuxNs2849.eq_of_matrix_nnreal_lem_9 hr aux_sym_5944 S (hframe t) (h_step_36085 t hw)
        (AuxNs2849.eq_of_matrix_lem_399 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 aux_sym_9408 h (Finset.mem_insert_self _ _)
  have aux_sym_2955 : ∀ t, ξ Z (matrixDef_287 top bot t w) (θ • e) = θ • ξ Z (matrixDef_287 top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e aux_sym_5944 (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [aux_sym_10033.AuxNs4528.aux_eq_lem_6979, aux_sym_2955]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (h_step_46747 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_step_20935
    apply ht
    rw [aux_sym_10033.AuxNs4528.aux_eq_lem_6979, aux_sym_2955]
    exact congrArg (θ • ·) ((hB t h_step_20935 _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (h_step_46747 _).symm)
  have aux_sym_4448 : (θ • c).aux_sym_92 ≤ θ * (aux_sym_127 n κ (fun i => e (top β, i)) - aux_sym_127 n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).aux_sym_92 = θ * c.aux_sym_92 := by
      simp [aux_sym_10033.AuxNs4528.aux_sym_92, aux_sym_10033.AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have aux_sym_6094 : aux_sym_2564 κ top bot (θ • e) =
      θ * (aux_sym_127 n κ (fun i => e (top β, i)) - aux_sym_127 n κ fun i => e (bot β, i)) := by
    unfold aux_sym_2564
    rw [Finset.sum_eq_single β]
    · simp only [AuxNs1028.aux_sym_127, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ aux_sym_8036
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact aux_sym_8036 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact aux_sym_8036 (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [AuxNs1028.aux_sym_127, h1, h2]
    · simp
  have aux_sym_6589 : ∀ v, aux_sym_6129 (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a)
      (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) e) ≤
      c.aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) := by
    intro v
    set u : AuxNs265 p := (N v : AuxNs265 p) with hu
    set M := matrixDef_287 top bot u w with hM
    obtain ⟨aux_sym_10320, r, hθ₁, hsplit, hr₁, hr₂⟩ := AuxNs5965.nnreal_le_lem_13 hXY (hI β) j
    have aux_sym_2202 : algHomZmodDef_7 (N v : ZMod p) = ((u.coeff 0 : aux_sym_1256.aux_sym_7932 p) : OnePoint (aux_sym_1256.aux_sym_7932 p)) := by
      simp only [algHomZmodDef_7, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 aux_sym_9408 h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have h_step_23817 := hB _ huB u rfl
    have h_step_14260 : aux_sym_2804 (ξ Z M e) ^ 2 = AuxNs5965.sumDef_16 κ e e := by
      rw [← aux_sym_2604]
      exact hr.gram Z M e e aux_sym_5944 (hframe u)
    have h_step_52342 : aux_sym_2804 (ξ Z w e) ^ 2 = AuxNs5965.sumDef_16 κ e e := by
      rw [← aux_sym_2604]
      exact hr.gram Z w e e aux_sym_5944 hw
    have h_step_28918 : aux_sym_2804 c = aux_sym_2804 (ξ Z M e) := by
      rw [← aux_sym_10033.AuxNs4528.aux_eq_lem_8989 c ((u.coeff 0 : aux_sym_1256.aux_sym_7932 p) : OnePoint (aux_sym_1256.aux_sym_7932 p)), h_step_23817.1,
          hM, h_step_46747]
    have hcon : AuxNs5965.sumDef_16 κ e e ≤ c.aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z M e) := by
      rw [← h_step_52342, aux_sym_2202, hM, h_step_46747]
      exact h_step_23817.2
    have hlip := aux_sym_10033.AuxNs4528.dist_le_lem_345 c (algHomZmodDef_7 (N v : ZMod p)) (ξ Z M e) (aux_sym_10320 • ξ Z M e)
    have hdist : dist (ξ Z M e) (aux_sym_10320 • ξ Z M e) = (1 - aux_sym_10320) * aux_sym_2804 (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - aux_sym_10320 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (aux_sym_10320 • ξ Z M e) ^ 2 = ((1 - aux_sym_10320) * aux_sym_2804 (ξ Z M e)) ^ 2 := by
        rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_2604]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (aux_sym_6881 _)) two_ne_zero).1 h2
    have hcst : aux_sym_6129 (aux_sym_10033.AuxNs4528.aux_sym_2745 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) (ξ Z M r)) c =
        AuxNs5965.sumDef_16 κ r e := by
      refine tendsto_nhds_unique (aux_sym_10033.AuxNs4528.tendsto_nhds_lem_252 _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : aux_sym_1256.aux_sym_7932 p => (t : OnePoint (aux_sym_1256.aux_sym_7932 p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_step_20935
        apply hx
        have h_step_23951 : t ∉ B₀ := fun h => h_step_20935 (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => h_step_20935 (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := AuxNs2849.eq_of_matrix_nnreal_lem_9 hr aux_sym_5944 S (h_step_36085 (t' - u) (hframe u))
            (h_step_36085 t' hw)
          (AuxNs2849.of_matrix_lem_116 hinj β t' u w) he0
        beta_reduce
        rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, (hB t h_step_23951 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (AuxNs5965.of_matrix_nnreal_lem_2 hr aux_sym_5944 (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = aux_sym_10320 • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r aux_sym_5944 (hframe u), hr.smul Z _ aux_sym_10320 e aux_sym_5944 (hframe u)]
    have aux_sym_903 := aux_sym_10033.AuxNs4528.aux_le_lem_10053 c (algHomZmodDef_7 (N v : ZMod p)) (aux_sym_10320 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at aux_sym_903
    have hip : aux_sym_6129 (ξ Z M a) (ξ Z M e) = aux_sym_10320 * AuxNs5965.sumDef_16 κ e e + AuxNs5965.sumDef_16 κ
        r e := by
      rw [hr.gram Z M a e aux_sym_5944 (hframe u)]
      conv_lhs => rw [hsplit]
      exact AuxNs5965.eq_of_nnreal_lem_507 κ aux_sym_10320 e r e
    have hsq : (1 - (aux_sym_10320 : ℝ)) * aux_sym_2804 (ξ Z M e) * aux_sym_2804 (ξ Z M e) =
        (1 - aux_sym_10320) * AuxNs5965.sumDef_16 κ e e := by
      rw [mul_assoc, ← sq, h_step_14260]
    rw [hdist, h_step_28918, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, aux_sym_6129 (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a)
      (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) (θ • e)) ≤
      (θ • c).aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) := by
    intro v
    rw [aux_sym_2955, eq_of_nnreal_lem_359, aux_sym_10033.AuxNs4528.eq_of_nnreal_lem_86]
    exact mul_le_mul_of_nonneg_left (aux_sym_6589 v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
