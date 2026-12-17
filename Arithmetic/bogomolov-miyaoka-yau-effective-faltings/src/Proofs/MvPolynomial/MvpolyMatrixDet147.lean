module
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5173
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {ι T F : Type} [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}

variable (w J) in
def AuxNs302 (N b : ℕ) (f : MvPowerSeries T F) : Prop :=
  ∃ A : MvPolynomial ι ℤ, aux_sym_388 b A ∧ f * aeval w J ^ N = aeval w A

theorem AuxNs302.mono {N b b' : ℕ} {f : MvPowerSeries T F} (h : AuxNs302 w J N b f) (hb : b ≤ b') :
    AuxNs302 w J N b' f := by
  obtain ⟨A, hA, he⟩ := h
  exact ⟨A, aux_sym_388.mono hb hA, he⟩

theorem aeval_of_mvpoly_lem_60 {b : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 b P) :
    AuxNs302 w J 0 b (aeval w P) :=
  ⟨P, hP, by simp⟩

theorem AuxNs302.aux_sym_60 {N b : ℕ} {f f' : MvPowerSeries T F} (h : AuxNs302 w J N b f)
    (h' : AuxNs302 w J N b f') : AuxNs302 w J N (b + 1) (f - f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', aux_sym_7719⟩ := h'
  exact ⟨A - A', aux_sym_388.aux_sym_60 hA hA', by rw [sub_mul, he, aux_sym_7719, map_sub]⟩

theorem AuxNs302.mul {N N' b b' : ℕ} {f f' : MvPowerSeries T F} (h : AuxNs302 w J N b f)
    (h' : AuxNs302 w J N' b' f') : AuxNs302 w J (N + N') (b + b') (f * f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', aux_sym_7719⟩ := h'
  refine ⟨A * A', aux_sym_388.mul hA hA', ?_⟩
  rw [map_mul, ← he, ← aux_sym_7719, pow_add]
  ring

theorem AuxNs302.aux_sym_39 {κ : Type} {N b : ℕ} (s : Finset κ) {f : κ → MvPowerSeries T F}
    (h : ∀ i ∈ s, AuxNs302 w J N b (f i)) : AuxNs302 w J N (b + s.card) (∑ i ∈ s, f i) := by
  classical
  choose A hA using h
  let B : κ → MvPolynomial ι ℤ := fun i ↦ if hi : i ∈ s then A i hi else 0
  have hB : ∀ i (hi : i ∈ s), B i = A i hi := fun i hi ↦ by simp [B, hi]
  refine ⟨∑ i ∈ s, B i, aux_sym_388.aux_sym_39 s B fun i hi ↦ ?_, ?_⟩
  · rw [hB i hi]
    exact (hA i hi).1
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hB i hi]
    exact (hA i hi).2

theorem AuxNs302.det {κ : Type} [Fintype κ] [DecidableEq κ] {N b : ℕ}
    {M : Matrix κ κ (MvPowerSeries T F)} (h : ∀ i j, AuxNs302 w J N b (M i j)) :
    AuxNs302 w J (Fintype.card κ * N) (Fintype.card κ * (b + Fintype.card κ)) M.det := by
  choose A hA using h
  refine ⟨(Matrix.of A).det, aux_sym_388.det (Matrix.of A) fun i j ↦ (hA i j).1, ?_⟩
  have hM : aeval w J ^ N • M =
      (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] MvPowerSeries T F).mapMatrix (Matrix.of A) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, mul_comm]
    exact (hA i j).2
  rw [AlgHom.map_det, ← hM, Matrix.det_smul]
  ring

end AuxNs3019.AuxNs4389.AuxNs5173
