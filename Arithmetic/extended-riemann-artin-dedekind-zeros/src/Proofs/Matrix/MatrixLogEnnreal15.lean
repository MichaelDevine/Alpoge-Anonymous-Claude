module
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Matrix.MatrixSubmoduleRingHomEq8
public import Proofs.Matrix.MatrixLogFinsetLe5

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs1625
open aux_sym_279

section h_step_22916
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def matrixDef_360 : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def auxDef_3920 (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def matrixDef_275 : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem aux_eq_lem_9210 (v : ι' → ℤ) : auxDef_3920 e v (e none) = 1 := by simp [auxDef_3920]
theorem aux_eq_lem_16106 (v : ι' → ℤ) (j : ι') : auxDef_3920 e v (e (some j)) = v j := by simp [auxDef_3920]

variable [Fintype ι']
theorem matrix_eq_zero_lem_6 (u : ι' → ℤ) : (matrixDef_360 e).mulVec u (e none) = 0 := by simp [matrixDef_360, Matrix.mulVec, dotProduct]
theorem matrix_eq_lem_326 (u : ι' → ℤ) (j : ι') : (matrixDef_360 e).mulVec u (e (some j)) = u j := by
  simp only [matrixDef_360, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [e.injective.eq_iff, Ne.symm hi]) (by simp)]
  simp

def matrixDef_352 {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (auxDef_3920 e v k) fun i => (matrixDef_360 e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem aux_eq_lem_1844 (k : ι) : matrixDef_352 e v w k 0 = auxDef_3920 e v k := rfl
theorem matrix_eq_lem_61 (k : ι) (i : Fin n) :
    matrixDef_352 e v w k i.succ = (matrixDef_360 e).mulVec (fun j => w j i) k := by simp [matrixDef_352]

theorem aux_eq_lem_14160 : aux_sym_6206 (matrixDef_352 e v w) (e none) = 1 := by
  simp [aux_sym_6206, Fin.sum_univ_succ, aux_eq_lem_1844, matrix_eq_lem_61, aux_eq_lem_9210, matrix_eq_zero_lem_6]
theorem aux_eq_zero_lem_1804 (j : ι') :
    aux_sym_6206 (matrixDef_352 e v w) (e (some j)) = (if v j = 0 then 0 else 1) + aux_sym_6206 w j := by
  simp only [aux_sym_6206, Fin.sum_univ_succ, aux_eq_lem_1844, matrix_eq_lem_61, aux_eq_lem_16106, matrix_eq_lem_326]

theorem sum_lem_131 [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end h_step_22916

variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ S') (A.aux_sym_2528 ℓ S ⊔ AuxStruct26.Sub.aux_sym_139 v (A.pl ℓ).T.o)

theorem aux_le_lem_8866 (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.aux_sym_2528 ℓ S ≤ (A.pl ℓ).T.o.pow ι :=
  aux_sym_279.aux_eq_lem_9487 (A := A) (ι := ι) ℓ ▸ (A.aux_sym_2528 ℓ).monotone le_top

theorem aux_sym_4424 (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.aux_sym_2528 ℓ (T.aux_sym_254 (aux_sym_9362 ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.aux_sym_2528 ℓ T).aux_sym_254 s := by
  simpa [aux_sym_279.aux_eq_lem_9487] using A.aux_sym_4424 ℓ s ⊤ T

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : AuxStruct11 s r c d)
include h

theorem AuxStruct11.aux_eq_lem_6766 (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((aux_sym_4418 s S).aux_sym_254 (aux_sym_9362 ℚ s)) S c = A.matrixEnnrealNnrealDef_2 ℓ s S := by
  rw [index, aux_sym_4424, ← h.aux_eq_lem_126 _ (aux_le_lem_8866 ℓ S)]
  exact h.aux_eq_lem_16132 _ _ (aux_le_lem_8866 ℓ _) _

theorem AuxStruct11.matrix_eq_lem_10 (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.aux_sym_254 (aux_sym_9362 ℚ s)) (T.aux_sym_254 (aux_sym_9362 ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, index, aux_sym_4424, aux_sym_4424, ← h.matrix_eq_lem_216]
  exact h.aux_eq_lem_16132 _ _ (aux_le_lem_8866 ℓ _) _

theorem AuxStruct11.aux_eq_lem_16029 (S : A.M.Sub ι) :
    (aux_sym_4418 s S).aux_sym_254 (aux_sym_9362 ℚ s) = S ⊔ AuxStruct26.Sub.aux_sym_139 (fun k => (c k : ℚ)) ⊤ := by
  have := (h.aux_decl_221 (Int.castRingHom ℚ)).aux_eq_lem_126 (M := A.M.toAuxStruct26) ⊤ (Z := S) (by rw [aux_eq_lem_183]; exact le_top)
  rwa [aux_eq_lem_183, top_inf_eq] at this

theorem AuxStruct11.matrix_lem_139 (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ AuxStruct26.Sub.aux_sym_139 (fun j => (u j : ℚ)) ⊤).aux_sym_254 (aux_sym_9362 ℚ s) =
      T.aux_sym_254 (aux_sym_9362 ℚ s) ⊔ AuxStruct26.Sub.aux_sym_139 (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.aux_decl_221 (Int.castRingHom ℚ)).matrix_eq_lem_216 (M := A.M.toAuxStruct26) ⊤ T fun j => (u j : ℚ)
  rw [aux_eq_lem_183, top_inf_eq, top_inf_eq] at this
  convert this using 3
  ext k; simp [Matrix.mulVec, dotProduct]

theorem AuxStruct11.eq_of_card_lem_37 (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (M := A.M) (T.aux_sym_254 (aux_sym_9362 ℚ s)) = aux_sym_3844.aux_sym_6360 T + 1 := by
  rw [← A.mass]; exact (h.aux_decl_221 (Int.castRingHom ℚ)).aux_lem_4361 A.M hc T

end Step

structure AuxNs1628 (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ AuxStruct26.Sub.aux_sym_139 (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  aux_sym_3103 : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (aux_sym_3844.aux_sym_6360 (T (i + 1)) - aux_sym_3844.aux_sym_6360 (T i)) -
    ∑ j, Real.log (c j + aux_sym_6206 v j : ℕ)

omit [Fintype ι] in
theorem aux_eq_lem_6434 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  aux_eq_lem_3783 fun x => by simp [Subsingleton.elim x 0, zero_mem]

theorem AuxNs1628.aux_sym_209 [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    AuxNs1628 S a c 0 0 (n := 0) 0 (fun _ => S) 0 :=
  ⟨rfl, fun i => i.elim0, aux_eq_lem_6434 _ _, fun _ i => i.elim0, by simp, by simp⟩

theorem AuxNs1628.aux_decl_83 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : AuxStruct11 s (matrixDef_360 e) (auxDef_3920 e u) (matrixDef_275 e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : AuxNs1628 (aux_sym_4418 s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    AuxNs1628 S a c (A.auxDef_10820 s S + X) (y + a (e none) * (aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 (aux_sym_4418 s S)) - Real.log (1 + c (e none)))
      (matrixDef_352 e u v) (fun i => i.rec S fun i _ => (T i).aux_sym_254 (aux_sym_9362 ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hc : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_option, Fintype.card_congr e]
  have h_step_14803 (k : ℕ) : aux_sym_3844.aux_sym_6360 (M := A.M) ((T k).aux_sym_254 (aux_sym_9362 ℚ s)) = aux_sym_3844.aux_sym_6360 (T k) + 1 := hs.eq_of_card_lem_37 hc _
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, aux_eq_lem_1844]
      exact h.first ▸ hs.aux_eq_lem_16029 S
    · simp only [Fin.val_succ, matrix_eq_lem_61]
      exact (congrArg _ (h.next i)).trans (hs.matrix_lem_139 _ _)
  · show (T n).aux_sym_254 (aux_sym_9362 ℚ s) = ⊤
    rw [h.last, eq_of_matrix_lem_10]
  · obtain ⟨o, rfl⟩ := e.surjective j
    refine Fin.cases (fun hji => ?_) (fun i hji => ?_) i hji
    · rw [aux_eq_lem_1844] at hji ⊢
      cases o with
      | none => simp [aux_eq_lem_9210]
      | some j => rw [aux_eq_lem_16106] at hji ⊢; exact hu j hji
    · rw [matrix_eq_lem_61] at hji ⊢
      cases o with
      | none => exact absurd (matrix_eq_zero_lem_6 e _) hji
      | some j => rw [matrix_eq_lem_326] at hji ⊢; exact h.aux_sym_3103 j i hji
  · rw [h.ind, aux_sym_279.auxDef_10820, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · simp only [Fin.val_zero, aux_eq_lem_1844]
      exact (h.first ▸ hs.aux_eq_lem_6766 ℓ S).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, matrix_eq_lem_61]
      exact (hs.matrix_eq_lem_10 ℓ _ _ _).symm
  · have hm (j : κ) : ((c (e (some j)) + aux_sym_6206 (matrixDef_352 e u v) (e (some j)) : ℕ) : ℝ) =
        ((c (e (some j)) + if u j = 0 then 0 else 1) + aux_sym_6206 v j : ℕ) := by
      rw [aux_eq_zero_lem_1804, add_assoc]
    rw [sum_lem_131 e a, sum_lem_131 e, Fin.sum_univ_succ, aux_eq_lem_14160]
    simp only [hm, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, h_step_14803, Nat.rec_zero]
    rw [h.first, h.score, add_comm (c (e none))]
    push_cast; simp only [add_sub_add_right_eq_sub]; ring

theorem AuxNs1628.aux_le_lem_613 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.aux_decl_72) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : AuxNs1628 (aux_sym_10033.aux_sym_3244 U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * aux_sym_3844.aux_sym_6360 (U j) + Real.binEntropy (aux_sym_3844.aux_sym_6360 (U j))) := by
  classical
  obtain ⟨w, hw, hX⟩ := A.fld_1892 n U v T hU h.first h.next h.last
  replace hX : X ≤ ENNReal.ofReal (matrixLogSumDef (Matrix.fromCols 1 v) w) := by rw [h.ind]; exact hX
  have hX' : X.toReal ≤ matrixLogSumDef (Matrix.fromCols 1 v) w := ENNReal.toReal_le_of_le_ofReal (le_of_matrix_lem_116 hw) hX
  have hc := aux_le_lem_6962 hw h.aux_sym_3103 c
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  rw [h.score]
  simp only [Finset.sum_add_distrib] at hc ⊢
  linarith

end AuxNs1625
end aux_sym_4249
