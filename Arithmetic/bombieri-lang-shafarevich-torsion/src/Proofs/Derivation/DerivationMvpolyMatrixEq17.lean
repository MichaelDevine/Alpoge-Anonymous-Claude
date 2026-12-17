import Proofs.NumberField.NumberFieldPlaceMvpoly37
import Proofs.MvPolynomial.MvpolyPolyMatrix9

noncomputable section
namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open MvPolynomial Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435
open Fintype (card)
open aux_sym_5167.AuxNs108 (aux_sym_6738 auxDef_10386 aux_decl_136)
variable {F : Type} [Field F]

private theorem mvpoly_aeval_eq_lem_23 {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem aeval_eq_of_mvpoly_lem_230 {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def aux_sym_8614 : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem aux_injective_lem_202 : Function.Injective (aux_sym_8614 (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem aux_ne_lem_160 (l : σ ⊕ ν) : aux_sym_8614 e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [aux_sym_8614]
  · simp [aux_sym_8614, Fin.castSucc_ne_last]

private theorem sum_eq_lem_285 [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (aux_sym_8614 e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, aux_sym_8614, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def mvpolyDef_138 (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (aux_sym_8614 e l) - C (Sum.elim (fun _ => 0) c l)

private def mvpolyAevalDef_33 (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (mvpolyDef_138 e c) (ρ (e.symm k))

private def aux_sym_3019 (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def aux_sym_8308 (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem aux_eq_lem_4958 (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    aux_sym_3019 e c x (aux_sym_8614 e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [aux_sym_3019, aux_sym_8614]

private theorem aux_eq_lem_14115 (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    aux_sym_8308 e v s (aux_sym_8614 e l) = v s l := by
  rcases l with t | j <;> simp [aux_sym_8308, aux_sym_8614]

private theorem aeval_eq_of_mvpoly_lem_12 (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (aux_sym_3019 e c x) (aeval (mvpolyDef_138 e c) p) = aeval x p := by
  have h : (fun l => aeval (aux_sym_3019 e c x) (mvpolyDef_138 e c l)) = x :=
    funext fun l => by simp [mvpolyDef_138, aux_eq_lem_4958]
  rw [aeval_eq_of_mvpoly_lem_230, h]

private theorem mvpoly_aeval_eq_lem_112 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (aux_sym_8614 e l) (aeval (mvpolyDef_138 e c) p) = aeval (mvpolyDef_138 e c) (pderiv l p) := by
  rw [mvpoly_aeval_eq_lem_23]
  simp [mvpolyDef_138, pderiv_X, Pi.single_apply, (aux_injective_lem_202 e).eq_iff]

private theorem mvpoly_aeval_eq_zero_lem_6 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (mvpolyDef_138 (σ := σ) e c) p) = 0 := by
  rw [mvpoly_aeval_eq_lem_23]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [mvpolyDef_138, pderiv_X, (aux_ne_lem_160 e l).symm]

private theorem mvpoly_lem_72 {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    aux_sym_388 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := le_of_mvpoly_lem_32 (X i : MvPolynomial τ ℤ) (-C m)
  rw [eq_of_mvpoly_lem_133, ← sub_eq_add_neg] at h
  have hX : mvpolyCoeffSumDef_18 (X i : MvPolynomial τ ℤ) = 1 := (aux_lem_10125 (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : mvpolyCoeffSumDef_18 (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, aux_lem_10125]
  change mvpolyCoeffSumDef_18 _ ≤ 2 ^ 1
  omega

private theorem mvpoly_aeval_le_lem_16 {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, aux_sym_388 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (aux_lem_8007 p hp Q hQ hd).1

theorem aux_lem_10892 : mvpolyCardSumDef_2 := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨aux_sym_6647, aux_sym_6395, aux_sym_6589, aux_sym_5181⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, aux_sym_388 1 (mvpolyDef_138 (σ := σ) e c l) := by
    intro l
    refine mvpoly_lem_72 _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨mvpolyAevalDef_33 e c ρ, aux_sym_3019 e c x, aux_sym_8308 e v, aux_sym_8614 e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := mvpoly_lem_72 (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [mvpolyAevalDef_33, Fin.lastCases_last]
      exact ⟨h.1.trans hg, aux_sym_6714 (by omega) h⟩
    | cast k =>
      simp only [mvpolyAevalDef_33, Fin.lastCases_castSucc]
      exact ⟨mvpoly_aeval_le_lem_16 (hρ _).1 _ hshift, aux_sym_6714 (by omega) (aeval_of_mvpoly_lem_47 (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [mvpolyAevalDef_33, aux_sym_3019]
    | cast k =>
      simp only [mvpolyAevalDef_33, Fin.lastCases_castSucc, aeval_eq_of_mvpoly_lem_12]
      exact aux_sym_6647 _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have aux_sym_10077 : ∀ j, aeval (aux_sym_3019 e c x) (pderiv (.inr j) (mvpolyAevalDef_33 e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [mvpolyAevalDef_33, pderiv_X, Pi.single_apply, eq_comm]
    have h_step_8435 : (Matrix.of fun i j => aeval (aux_sym_3019 e c x) (pderiv (.inr j) (mvpolyAevalDef_33 e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = aux_sym_8614 e (.inr (e.symm j)) := by simp [aux_sym_8614]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, mvpolyAevalDef_33, Fin.lastCases_castSucc]
      rw [hj, mvpoly_aeval_eq_lem_112, aeval_eq_of_mvpoly_lem_12]
    simp only [Matrix.of_apply] at h_step_8435 ⊢
    simp only [aux_sym_10077, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, h_step_8435, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact aux_sym_6395
  · simp [aux_sym_8308, aux_sym_6589]
  · cases i using Fin.lastCases with
    | last =>
      rw [sum_eq_lem_285 e]
      simp [mvpolyAevalDef_33, aux_sym_8308, pderiv_X, fun l => (aux_ne_lem_160 e l).symm]
    | cast k =>
      rw [sum_eq_lem_285 e]
      simp only [mvpolyAevalDef_33, Fin.lastCases_castSucc, mvpoly_aeval_eq_lem_112, aeval_eq_of_mvpoly_lem_12, aux_eq_lem_14115,
        mvpoly_aeval_eq_zero_lem_6, map_zero, mul_zero, add_zero]
      exact aux_sym_5181 s _
  · rcases l with s | k
    · simpa [aux_sym_3019] using hx s
    · cases k using Fin.lastCases with
      | last => simp [aux_sym_3019]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [aux_sym_3019, hc, h]
  · rw [sum_eq_lem_285 e]
    have hlast : aux_sym_3019 e c x (.inr (Fin.last _)) = 1 := by simp [aux_sym_3019]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_eq_lem_4958]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => aux_eq_lem_14115 e v s l⟩
    rw [aux_eq_lem_4958]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end aux_sym_5167.AuxNs395
