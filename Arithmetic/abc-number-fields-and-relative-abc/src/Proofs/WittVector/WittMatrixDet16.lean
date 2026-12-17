import Proofs.WittVector.WittMatrixDet14
import Proofs.WittVector.WittMatrixDetEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3195

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_det_lem_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (AuxNs265 p)}
    (hM : IsUnit M.det) : AuxNs564 M := by
  have aux_sym_6395 : IsUnit ((WittVector.constantCoeff : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 aux_sym_6395)
  unfold AuxNs564
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrix_lem_9 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → AuxNs265 p}
    (hd : ∀ r, IsUnit (d r)) :
    AuxNs564 (Matrix.diagonal d) :=
  of_matrix_det_lem_2 (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem aux_lem_4473 {v : AuxNs265 p} (aux_sym_6589 : (p : AuxNs265 p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := aux_sym_6589
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem le_of_nnreal_lem_102 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : aux_sym_5807 f (m + c) ≤ aux_sym_5807 f m := by
  unfold aux_sym_5807
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem matrix_lem_142 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : AuxNs265 p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (AuxNs265 p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → AuxNs265 p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases h_step_18595 : l = y
      · subst h_step_18595; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, h_step_18595, Ne.symm hl, Ne.symm h_step_18595]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def auxDef_8469 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (AuxNs265 p)ˣ) : ρ → AuxNs265 p :=
  fun r => if r = x then (v : AuxNs265 p) else if r = y then ((v⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p) else 1

theorem matrix_eq_lem_331 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (AuxNs265 p)ˣ) :
    Matrix.diagonal (auxDef_8469 x y v) = Matrix.transvection x y (v : AuxNs265 p) *
      (Matrix.transvection y x (-((v⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p)) *
          (Matrix.transvection x y (v : AuxNs265 p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : AuxNs265 p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have aux_sym_6589 : (v : AuxNs265 p) * ((v⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, auxDef_8469,
          Matrix.diagonal_apply]
    by_cases h_step_13788 : l = x
    · rw [h_step_13788]; simp [hxy.symm]
    · by_cases h_step_18595 : l = y
      · rw [h_step_18595]; simp [hxy, aux_sym_6589]
      · simp [Ne.symm h_step_13788, Ne.symm h_step_18595]
  · by_cases h_step_52497 : r = y
    · rw [h_step_52497]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, auxDef_8469,
            Matrix.diagonal_apply]
      by_cases h_step_13788 : l = x
      · rw [h_step_13788]; simp [hxy.symm]
      · by_cases h_step_18595 : l = y
        · rw [h_step_18595]; simp [hxy, hxy.symm]
        · simp [Ne.symm h_step_13788, Ne.symm h_step_18595]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ h_step_52497,
        auxDef_8469, Matrix.diagonal_apply, Matrix.one_apply, hrx, h_step_52497, ite_false]

section AuxNs5301

variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def AuxNs5301 (M : Matrix ρ ρ (AuxNs265 p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) → ξ E M b = ζ E b

def matrixZmodDef_45 : Prop :=
  ∀ M : Matrix ρ ρ (AuxNs265 p), AuxNs5301 ζ ξ b M →
      ∀ (Z : ρ → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix ρ ρ (AuxNs265 p)),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z (M * w) b = ξ Z w b

def wittMatrixZmodDef_3 : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : aux_sym_1256.aux_sym_7932 p), x ≠ y →
    (∀ m, aux_sym_5807 (fun j => b (x, j)) (m + c) ≤ aux_sym_5807 (fun j => b (y, j)) m) →
    ∀ E : ρ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (AuxNs265 p)).updateRow x (Pi.single x (1 : AuxNs265 p) +
        ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : AuxNs265 p) : ρ → AuxNs265 p))) b = ζ E b

variable {ζ ξ b}

theorem aux_lem_26345 (h : MatrixZmodSumStruct ζ ξ) : AuxNs5301 ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem AuxNs5301.mul (hR : matrixZmodDef_45 ζ ξ b) {M M' : Matrix ρ ρ (AuxNs265 p)} (hM : AuxNs5301 ζ ξ b M)
    (hM' : AuxNs5301 ζ ξ b M') : AuxNs5301 ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (of_matrix_det_lem_2 hM'.1)]; exact hM'.2 E hE⟩

theorem AuxNs5301.aux_lem_5032 (h : MatrixZmodSumStruct ζ ξ) {M M' : Matrix ρ ρ (AuxNs265 p)} (hM : AuxNs5301 ζ ξ b M)
    (aux_sym_6395 : IsUnit M'.det)
    (hc : ∀ x y, (p : AuxNs265 p) ^ n ∣ M x y - M' x y) : AuxNs5301 ζ ξ b M' :=
  ⟨aux_sym_6395, fun E hE => (h.congr E M M' b hE (of_matrix_det_lem_2 hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem witt_matrix_lem_3 (hS : wittMatrixZmodDef_3 ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : aux_sym_1256.aux_sym_7932 p) : AuxNs5301 ζ ξ b (Matrix.transvection x y
        ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [matrix_lem_142 hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact le_of_nnreal_lem_102 _ m c) E hE

theorem aux_lem_1039 (h : MatrixZmodSumStruct ζ ξ) (hR : matrixZmodDef_45 ζ ξ b) (hS : wittMatrixZmodDef_3 ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : AuxNs265 p) :
        AuxNs5301 ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : AuxNs265 p,
      AuxNs5301 ζ ξ b (Matrix.transvection x y ((p : AuxNs265 p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (aux_lem_26345 h).aux_lem_5032 h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                                     isUnit_one) fun r l => ?_
    have hdvd : (p : AuxNs265 p) ^ n ∣ (p : AuxNs265 p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := AuxNs3209.of_coeff_lem_17
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : AuxNs265 p) ^ j * s =
        (p : AuxNs265 p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : AuxNs265 p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (witt_matrix_lem_3 hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem matrix_lem_105 (h : MatrixZmodSumStruct ζ ξ) (hR : matrixZmodDef_45 ζ ξ b) (hS : wittMatrixZmodDef_3 ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (AuxNs265 p)ˣ) :
        AuxNs5301 ζ ξ b (Matrix.diagonal (auxDef_8469 x y v)) := by
  have T := aux_lem_1039 h hR hS hxy hb
  have T' := aux_lem_1039 h hR hS hxy.symm fun j => (hb j).symm
  rw [matrix_eq_lem_331 hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem matrix_prod_mem_of_finset_lem (h : MatrixZmodSumStruct ζ ξ) (hR : matrixZmodDef_45 ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → AuxNs265 p)
    (hf : ∀ k ∈ s, AuxNs5301 ζ ξ b (Matrix.diagonal (f k))) :
    AuxNs5301 ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_26345 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end AuxNs5301

section Points

variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n}

def nnrealSumDef_13 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * AuxNs1028.aux_decl_156 σ n κ (β, j) (β, j') * a (β, j')

def aux_sym_8912 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def nnrealDef_120 {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def nnrealDef_139 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem eq_zero_of_matrix_zmod_lem_12 (aux_sym_2955 : matrixZmodNnrealDef_3 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix ρ A (AuxNs265 p)) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    (hw : AuxNs564 w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := aux_sym_2955 Z w 0 0 aux_sym_5944 hw
    _ = 0 := zero_smul' _

theorem eq_of_matrix_lem_842 (hsub : matrixZmodDef_26 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) {w w' : Matrix ρ A (AuxNs265 p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w) (hw' : AuxNs564 w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (aux_sym_10077 : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have aux_sym_4595 : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (aux_sym_10077 t) l
  exact (hsub Z w e b aux_sym_5944 hw hb).trans ((congrArg (fun M => ξ Z M _) aux_sym_4595).trans
      (hsub Z w' e b aux_sym_5944 hw' hb).symm)

theorem matrix_of_zmod_nnreal_lem (h : MatrixZmodSumStruct ζ ξ) (hsub : matrixZmodDef_26 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (V : B → aux_sym_1797 → ZMod (p ^ n))
        (hE : AuxNs2909 (fun ω α => E α ω))
    (h_step_41553 : AuxNs2909 (fun ω α => Sum.elim E V α ω)) {d : σ → AuxNs265 p} {g : B → AuxNs265 p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (aux_sym_8912 a) =
        ξ E (Matrix.diagonal d) a := by
  have aux_sym_4448 : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ h_step_41553 (matrix_lem_9 aux_sym_4448)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : AuxNs2909 (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have aux_sym_3375 := h.pull (Sum.elim E V) L (Matrix.diagonal d) a h_step_41553 hLU (matrix_lem_9 hd)
  simp only [hLE] at aux_sym_3375
  refine (Eq.trans ?_ aux_sym_3375.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem sum_lem_61 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * AuxNs1028.aux_decl_156 ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * AuxNs1028.aux_decl_156 ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [AuxNs1028.aux_decl_156, Ne.symm hr']]

theorem sum_eq_of_nnreal_lem_16 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (nnrealDef_120 (B := Fin N) a t x : ℝ) * AuxNs1028.aux_decl_156 (σ ⊕ σ × Fin N) n κ x y *
      nnrealDef_120 (B := Fin N) a t y = (t : ℝ) ^ 2 * N * nnrealSumDef_13 κ a := by
  rw [sum_lem_61, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [nnrealDef_120, nnrealSumDef_13, AuxNs1028.aux_decl_156, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem aux_sym_6078 {ρ : Type} [DecidableEq ρ] {f f' : ρ → AuxNs265 p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem aux_le_lem_8605 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem dist_le_lem_383 {κ : ℝ} (h : MatrixZmodSumStruct ζ ξ) (aux_sym_1264 : matrixZmodDef_28 ξ) (aux_sym_2955 : matrixZmodNnrealDef_3 ξ)
    (hsub : matrixZmodDef_26 ξ)
    (h_step_8739 : matrixZmodSumDef ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        matrixZmodDef_45 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), wittMatrixZmodDef_3 ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → AuxNs265 p}
    (hE : AuxNs2909 (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * nnrealSumDef_13 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.aux_sym_2695 (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → AuxNs265 p := fun r => (((hu r.1).unit⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p) with h_step_39327
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : AuxNs564 (Matrix.diagonal (Sum.elim u g)) :=
    matrix_lem_9 fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : AuxNs564 (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (AuxNs265 p)) :=
      of_matrix_det_lem_2 (by simp)
  have h_step_17527 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (nnrealDef_139 a i) =
      ξ (Sum.elim E V) 1 (nnrealDef_139 a i) := by
    intro i
    have hk := matrix_prod_mem_of_finset_lem (b := nnrealDef_139 a i) h (hR _) Finset.univ
      (fun β => auxDef_8469 (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => matrix_lem_105 h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [nnrealDef_139]) _)
    refine (eq_of_matrix_lem_842 hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (of_matrix_det_lem_2 hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [nnrealDef_139, hi]
    · rintro (β | β) <;> refine aux_sym_6078 ?_ <;>
        simp [auxDef_8469, Finset.prod_ite_eq, h_step_39327, Function.Embedding.sumMap]
  have aux_sym_3246 : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, nnrealDef_139 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, nnrealDef_139 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (eq_zero_of_matrix_zmod_lem_12 aux_sym_2955 _ _ hV hUf).trans (eq_zero_of_matrix_zmod_lem_12 aux_sym_2955 _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (aux_sym_1264 _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (h_step_17527 i) ih).trans
          (aux_sym_1264 _ _ _ _ hV h1f).symm)
  have h_step_47938 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, nnrealDef_139 a i =
      aux_sym_8912 a + nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [nnrealDef_139, aux_sym_8912, nnrealDef_120, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [nnrealDef_139, aux_sym_8912, nnrealDef_120, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (aux_sym_8912 a + nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (aux_sym_8912 a + nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← h_step_47938]
    exact (aux_sym_2955 _ _ _ _ hV hUf).trans ((congrArg _ (aux_sym_3246 Finset.univ)).trans
        (aux_sym_2955 _ _ _ _ hV h1f).symm)
  have aux_sym_903 : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (aux_sym_8912 a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (aux_sym_8912 a) ⊞₂ ξ (Sum.elim E V) 1
          (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (aux_sym_1264 _ _ _ _ hV hUf).symm.trans (heq.trans (aux_sym_1264 _ _ _ _ hV h1f))
  have hX := matrix_of_zmod_nnreal_lem h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (AuxNs265 p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : AuxNs265 p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (aux_sym_8912 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (aux_sym_8912 a)) h1).trans
      ((matrix_of_zmod_nnreal_lem h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (AuxNs265 p), AuxNs564 w →
      aux_sym_2804 (ξ (Sum.elim E V) w (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
              1 / N * nnrealSumDef_13 κ a := by
    intro w hw
    rw [← AuxNs3948.aux_sym_2604]
    refine (h_step_8739 _ _ _ _ hV hw).trans ((sum_eq_of_nnreal_lem_16 κ a N _).trans ?_)
    have aux_sym_3331 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      aux_sym_2804 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
              (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        aux_sym_2804 (ξ (Sum.elim E V) 1 (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (aux_sym_8912 a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [dist_eq_lem_127, aux_sym_903, dist_comm, dist_eq_lem_127]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (aux_sym_2804 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          aux_sym_2804 (ξ (Sum.elim E V) 1 (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (aux_sym_2804 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          aux_sym_2804 (ξ (Sum.elim E V) 1 (nnrealDef_120 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                  aux_le_lem_8605 _ _
    _ = 4 * nnrealSumDef_13 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end AuxNs3195

open AuxNs3195 in
theorem aux_lem_22104 : AuxNs3195 := by
  intro h_step_10567 h_step_109 hSub h_step_28269 h_step_21275 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex h_step_44887 hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, h_step_53304⟩ := h_step_109 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      dist_le_lem_383 h_step_44887 hAdd h_step_53304 (hSub h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT)
    (h_step_28269 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT) 
    (fun b M hM Z w aux_sym_5944 hw => h_step_21275 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT M b hM.1 hM.2 Z w aux_sym_5944 hw)
    (fun b x y c t hxy hl E' h_step_42058 => hTS h_step_10567 h_step_21275 hTU p W n ζ ξ κ hn hp2 hex h_step_44887 hT E' b x y c t
        hxy h_step_42058 hl)
    E a hE (fun β => aux_lem_4473 (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * nnrealSumDef_13 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have aux_sym_5488 : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ aux_sym_5488] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
