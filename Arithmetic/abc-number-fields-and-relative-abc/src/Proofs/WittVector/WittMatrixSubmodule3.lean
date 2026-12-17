import Proofs.Matrix.MatrixZmodPrime35
import Proofs.Submodule.SubmoduleAlgHomZmod
import Proofs.WittVector.WittMatrixAlgHom
import Proofs.WittVector.WittMatrixRingHom2

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs4606

section aux_sym_6141
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
  {ξ : matrixZmodNnrealDef_2 W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def zmodDef_217 : Unit × Bool → aux_sym_1797 → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem aux_lem_20138 (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (h : α ≠ γ) :
    AuxNs2909 (fun ω x => zmodDef_217 Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert aux_sym_5944.comp (aux_lem_30302 f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, zmodDef_217]

omit [NeZero p] in
theorem aux_lem_28162 (h : α ≠ γ) (z : AuxNs265 p) :
    AuxNs564 (matrixDef_187 α γ z (1 : Matrix A A (AuxNs265 p))) := by
  have e : (fun a l => ((matrixDef_187 α γ z (1 : Matrix A A (AuxNs265 p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [matrixDef_187, matrixDef_287, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold AuxNs564
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def nnrealDef_13 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem matrix_lem_148 : AuxNs564 (1 : Matrix A A (AuxNs265 p)) := by
  have e : (fun a l => ((1 : Matrix A A (AuxNs265 p)) a l).coeff 0) = (1 : Matrix A A (aux_sym_7932 p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold AuxNs564
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem aux_lem_14849 (z : AuxNs265 p) : AuxNs564 (matrixDef_179 () z) := by
  unfold AuxNs564
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [matrixDef_179] at this

omit [Fintype A] in
theorem aux_eq_lem_4131 : nnrealDef_150 α γ j = Pi.single (α, j) 1 + nnrealDef_13 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [nnrealDef_150, nnrealDef_13, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem aux_lem_11682 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : AuxNs265 p) :
    ξ Z (matrixDef_187 α γ z 1) (nnrealDef_150 α γ j) =
      ξ (zmodDef_217 Z α γ) (matrixDef_179 () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (nnrealDef_13 γ j) := by
  have hw := aux_lem_28162 h z
  rw [aux_eq_lem_4131, fr.add _ _ _ _ aux_sym_5944 hw]
  let h_step_24263 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let h_step_29008 : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have h_step_7379 : ∀ u, h_step_24263 u = α := fun _ => rfl
  have h_step_45636 : ∀ u, h_step_29008 u = γ := fun _ => rfl
  have s1 := fr.sub Z (matrixDef_187 α γ z 1) h_step_24263 (Pi.single (α, j) 1) aux_sym_5944 hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (matrixDef_187 α γ z 1) h_step_29008 (nnrealDef_13 γ j) aux_sym_5944 hw fun q hq => by
    simp only [nnrealDef_13]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have aux_sym_7098 := fr.sub Z 1 h_step_29008 (nnrealDef_13 γ j) aux_sym_5944 matrix_lem_148 fun q hq => by
    simp only [nnrealDef_13]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : zmodDef_217 Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, zmodDef_217]
  have pl := fr.pull Z L (matrixDef_179 () z) (Pi.single ((), j) 1) aux_sym_5944 (by
    convert aux_lem_20138 aux_sym_5944 h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (aux_lem_14849 z)
  rw [← hL] at pl
  rw [s1, s2, aux_sym_7098, pl]
  congr 1
  · congr 1
    · funext u l
      simp [h_step_7379, matrixDef_187, matrixDef_287, matrixDef_179, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [h_step_7379, Pi.single_apply]
  · congr 1
    funext u l
    simp [h_step_45636, matrixDef_187, matrixDef_287, Matrix.one_apply, h]

omit [Fintype A] in
theorem aux_le_lem_9039 (h : α ≠ γ) (m : ℕ) :
    AuxNs1028.aux_sym_5807 (fun i => nnrealDef_150 α γ j (α, i)) (m + 1) ≤
        AuxNs1028.aux_sym_5807 (fun i => nnrealDef_150 α γ j (γ, i)) m := by
  have hα : ∀ i, nnrealDef_150 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [nnrealDef_150, h]
  have hγ : ∀ i, nnrealDef_150 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [nnrealDef_150, Ne.symm h]
  unfold AuxNs1028.aux_sym_5807
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem witt_coeff_lem_13 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : AuxNs265 p) :
    ξ Z (matrixDef_187 α γ z 1) (nnrealDef_150 α γ j) =
      ξ Z (matrixDef_187 α γ (WittVector.teichmuller p (z.coeff 0)) 1) (nnrealDef_150 α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have aux_sym_5181 : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at aux_sym_5181
  obtain ⟨χ, hχ⟩ := aux_sym_5181
  have e : matrixDef_187 α γ z (1 : Matrix A A (AuxNs265 p)) =
      (matrixDef_187 α γ t (1 : Matrix A A (AuxNs265 p))).updateRow α
      (matrixDef_187 α γ t (1 : Matrix A A (AuxNs265 p)) α +
          ((p : AuxNs265 p) ^ 1 * χ) • matrixDef_187 α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [matrixDef_187, matrixDef_287, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : AuxNs265 p) * χ := by linear_combination (-1 : AuxNs265 p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [matrixDef_187, matrixDef_287, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.aux_sym_4519 Z _ _ α γ 1 χ h aux_sym_5944 (aux_lem_28162 h t) (aux_le_lem_9039 h)]

theorem aux_eq_lem_7732 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : AuxNs2909 (fun ω (_ : Unit) => Z a ω) :=
    aux_sym_5944.comp (aux_lem_30302 (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have aux_sym_6682 := fr.sub Z 1 ia (Pi.single (a, i) 1) aux_sym_5944 matrix_lem_148 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) aux_sym_5944 (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) matrix_lem_148
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, aux_sym_6682]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def nnrealDef_124 (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := nnrealDef_150 γ α j

omit [Fintype A] in
theorem aux_eq_zero_lem_2025 (a : A) (hj : (j : ℕ) = 0) : nnrealDef_13 a j = 0 := by
  funext x
  simp [nnrealDef_13, hj]

omit [Fintype A] in
theorem aux_eq_lem_1914 (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    nnrealDef_13 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [nnrealDef_13, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem nnreal_eq_zero_lem_17 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) aux_sym_5944 matrix_lem_148
  rwa [zero_smul, aux_sym_10020.nnreal_eq_zero_lem_2] at this

def nnrealSumDef_10 (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 A n κ x y * b y

theorem of_nnreal_lem_272 (a a' c : A × Fin n → ℝ≥0) : nnrealSumDef_10 κ (a + a') c =
    nnrealSumDef_10 κ a c + nnrealSumDef_10 κ a' c := by
  simp only [nnrealSumDef_10, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem of_nnreal_lem_209 (a c c' : A × Fin n → ℝ≥0) : nnrealSumDef_10 κ a (c + c') =
    nnrealSumDef_10 κ a c + nnrealSumDef_10 κ a c' := by
  simp only [nnrealSumDef_10, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem eq_zero_of_nnreal_lem_44 (c : A × Fin n → ℝ≥0) : nnrealSumDef_10 κ 0 c = 0 := by simp [nnrealSumDef_10]

theorem eq_zero_of_nnreal_lem_10 (a : A × Fin n → ℝ≥0) : nnrealSumDef_10 κ a 0 = 0 := by simp [nnrealSumDef_10]

theorem aux_lem_26904 (x y : A × Fin n) : nnrealSumDef_10 κ (Pi.single x 1) (Pi.single y 1) =
    aux_decl_156 A n κ x y := by
  simp only [nnrealSumDef_10, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_eq_lem_476 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (h : α ≠ γ) :
    aux_sym_6129 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (nnrealDef_150 α γ j)) = ((j : ℕ) + 1) * κ ∧
    aux_sym_6129 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (nnrealDef_124 α γ j)) = (j : ℕ) * κ ∧
    aux_sym_2804 (ξ Z 1 (nnrealDef_150 α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← aux_sym_2604, fr.gram _ _ _ _ aux_sym_5944 matrix_lem_148, fr.gram _ _ _ _ aux_sym_5944 matrix_lem_148,
      fr.gram _ _ _ _ aux_sym_5944 matrix_lem_148]
  change nnrealSumDef_10 κ _ _ = _ ∧ nnrealSumDef_10 κ _ _ = _ ∧ nnrealSumDef_10 κ _ _ = _
  rw [nnrealDef_124, aux_eq_lem_4131, aux_eq_lem_4131]
  simp only [of_nnreal_lem_272, of_nnreal_lem_209, aux_lem_26904]
  by_cases hj : (j : ℕ) = 0
  · simp only [aux_eq_zero_lem_2025 _ hj, eq_zero_of_nnreal_lem_44, eq_zero_of_nnreal_lem_10, aux_decl_156, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [aux_eq_lem_1914 _ hk, aux_lem_26904, aux_decl_156, hk]
    simp [h, Ne.symm h]
    ring

def matrixDef_126 (α γ : A) : Matrix Bool A (AuxNs265 p) :=
  fun b l => (1 : Matrix A A (AuxNs265 p)) (if b then γ else α) l

def auxDef_5675 (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem aux_eq_lem_7118 (h : α ≠ γ) (b : Bool) : auxDef_5675 h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem matrix_eq_lem_230 (h : α ≠ γ) (z : AuxNs265 p) :
    matrixDef_12 z (matrixDef_126 α γ) = (matrixDef_187 α γ z (1 : Matrix A A (AuxNs265 p))).submatrix
        (auxDef_5675 h) id := by
  funext b l
  cases b <;> simp [matrixDef_12, matrixDef_187, matrixDef_287, matrixDef_126, aux_eq_lem_7118, Matrix.one_apply, h]

omit [NeZero p] in
theorem aux_lem_15481 (h : α ≠ γ) (z : AuxNs265 p) : AuxNs564 (matrixDef_12 z (matrixDef_126 α γ)) := by
  rw [matrix_eq_lem_230 h]
  exact (aux_lem_28162 h z).comp _ (auxDef_5675 h).injective

theorem aux_lem_10863 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : AuxNs265 p) :
    ξ Z (matrixDef_187 α γ z 1) (nnrealDef_150 α γ j) =
        ξ Z (matrixDef_12 z (matrixDef_126 α γ)) (nnrealDef_161 j) := by
  rw [fr.sub Z _ (auxDef_5675 h) _ aux_sym_5944 (aux_lem_28162 h z) fun q hq => ?_, matrix_eq_lem_230 h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [nnrealDef_150, nnrealDef_161, aux_eq_lem_7118, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [aux_eq_lem_7118, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [aux_eq_lem_7118, e]⟩
    simp [nnrealDef_150, hα, hγ]

theorem witt_lem_26 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (h : α ≠ γ) {a b : aux_sym_7932 p}
    (hab : a ≠ b) :
    aux_sym_6129 (ξ Z (matrixDef_187 α γ (WittVector.teichmuller p a) 1) (nnrealDef_150 α γ j))
      (ξ Z (matrixDef_187 α γ (WittVector.teichmuller p b) 1) (nnrealDef_150 α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [aux_lem_10863 fr aux_sym_5944 h, aux_lem_10863 fr aux_sym_5944 h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : AuxNs564 (matrixDef_126 α γ : Matrix Bool A (AuxNs265 p)) :=
      matrix_lem_148.comp _ (auxDef_5675 h).injective
  have P := aux_lem_23489 p W n ζ ξ κ fr Z (matrixDef_126 α γ) j ta tb ta aux_sym_5944 hw hu
  obtain ⟨G₁, G₂, -⟩ := aux_lem_6077 p W n ζ ξ κ fr Z (matrixDef_12 ta (matrixDef_126 α γ)) j aux_sym_5944
      (aux_lem_15481 h ta)
  have box := AuxNs3948.aux_eq_lem_5545 (ξ Z (matrixDef_12 ta (matrixDef_126 α γ)) (nnrealDef_161 j))
    (ξ Z (matrixDef_12 tb (matrixDef_126 α γ)) (nnrealDef_161 j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem aux_eq_lem_4829 (h : α ≠ γ) :
    aux_sym_127 n κ (fun i => nnrealDef_150 α γ j (α, i)) - aux_sym_127 n κ
        (fun i => nnrealDef_150 α γ j (γ, i)) = κ := by
  have hα : ∀ i, nnrealDef_150 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [nnrealDef_150, h]
  have hγ : ∀ i, nnrealDef_150 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [nnrealDef_150, Ne.symm h]
  simp only [AuxNs1028.aux_sym_127, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have aux_sym_8036 : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [aux_sym_8036]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : AuxNs338 ζ κ (fun _ : Unit => (j : ℕ)) (zmodDef_217 Z α γ))

theorem zmod_lem_56 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (side : Bool) :
    aux_sym_2222 (b.aux_sym_6360 ()) ((b.X ()).ζ (aux_sym_251 ((p : ZMod (p ^ ((j : ℕ) + 1))) • aux_sym_253 side.toNat))) =
      ξ Z 1 (nnrealDef_13 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show aux_sym_251 (0 : aux_sym_7019 p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).aux_sym_8186.bot, aux_eq_zero_lem_2025 _ hj,
      nnreal_eq_zero_lem_17 fr aux_sym_5944]
    exact aux_sym_3844.aux_eq_zero_lem_1355 _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have aux_sym_11025 : k < n := by omega
    have hln : ∀ a : aux_sym_7019 p (j : ℕ), aux_sym_251 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        aux_decl_292 a ((⟨k, aux_sym_11025⟩ : Fin n) + 1) := by
      intro a
      simp only [AuxNs4096.aux_decl_292, aux_sym_251]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, aux_eq_lem_1914 _ hk]
    cases side
    · have e := b.zmod_fld_4 () 0 ⟨k, aux_sym_11025⟩ (by simp; omega)
      simp only [aux_sym_27, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact aux_eq_lem_7732 fr aux_sym_5944 α _
    · have e := b.aux_sym_10197 () ⟨k, aux_sym_11025⟩ (by simp; omega)
      refine e.trans ?_
      exact aux_eq_lem_7732 fr aux_sym_5944 γ _

theorem zmod_lem_106 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) :
    aux_sym_2222 (b.aux_sym_6360 ()) ((b.X ()).ζ (aux_sym_251 ((p : ZMod (p ^ ((j : ℕ) + 1))) • aux_sym_253 1))) =
        ξ Z 1 (nnrealDef_13 γ j) :=
  zmod_lem_56 b fr aux_sym_5944 true

theorem aux_eq_lem_2483 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) :
    aux_sym_2222 (b.aux_sym_6360 ()) ((b.X ()).ζ (aux_sym_251 (aux_sym_253 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.zmod_fld_4 () 0 j le_rfl
  simp only [aux_sym_27, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p (j : ℕ)) = AuxNs4096.aux_decl_292 (aux_sym_253 0) ((j : ℕ) + 1) := by
    simp [AuxNs4096.aux_decl_292, aux_sym_251]
  rw [hln]
  exact e.trans (aux_eq_lem_7732 fr aux_sym_5944 α j)

theorem zmod_lem_122 (fr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) :
    aux_sym_2222 (b.aux_sym_6360 ()) ((b.X ()).ζ (aux_sym_251 (aux_sym_253 1)) ⊞₂ (b.X ()).ζ
        (aux_sym_251 ((p : ZMod (p ^ ((j : ℕ) + 1))) • aux_sym_253 0))) =
      ξ Z 1 (nnrealDef_124 α γ j) := by
  rw [aux_sym_2222, aux_sym_3844.aux_sym_1736]
  have e := b.aux_sym_10197 () j le_rfl
  have hln : aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p (j : ℕ)) = AuxNs4096.aux_decl_292 (aux_sym_253 1) ((j : ℕ) + 1) := by
    simp [AuxNs4096.aux_decl_292, aux_sym_251]
  rw [hln, e, show ζ (fun _ : Unit => zmodDef_217 Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from aux_eq_lem_7732 fr aux_sym_5944 γ j]
  have low := zmod_lem_56 b fr aux_sym_5944 false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [aux_sym_2222] at low
  rw [low, nnrealDef_124, aux_eq_lem_4131, fr.add _ _ _ _ aux_sym_5944 matrix_lem_148]
end aux_sym_6141
end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs4606
