module

public import Proofs.Polynomial.PolyMatrixFinset
public import Proofs.Matrix.MatrixFinsetEq3

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs1519
open AuxStruct26.Sub aux_sym_3844 AuxNs777
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem i_sup_eq_of_matrix_lem_5 (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    aux_sym_254 t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).aux_sym_254 t : M.Sub ι) := by
  refine aux_sym_7861.i_sup_eq_lem_24 (L := M.Sub κ) (L' := M.Sub ι) (f := aux_sym_254 t) (fun _ _ => aux_lem_427 t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, aux_eq_lem_4150, aux_eq_lem_4150, aux_eq_lem_4150, aux_eq_lem_4150, ← aux_eq_lem_7888 hxy,
    ← aux_eq_lem_7888 (aux_lem_427 t hxy)]
  exact ENNReal.toReal_mono (aux_ne_lem_71 _ _) (M.le_of_matrix_lem_122 t x y)

theorem i_sup_le_lem_17 {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, aux_sym_6360 (A j) ≤ c) :
    aux_sym_6360 (⨆ j, A j : M.Sub ι) ≤ c :=
  (aux_sym_7861.i_sup_lem_6 (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive AuxNs2146 : K[X] → ℕ → Prop
  | one : AuxNs2146 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : AuxNs2146 q m → AuxNs2146 ((C α * X + C β) * q) (m + 1)

theorem AuxNs2146.poly_le_lem_3 {q : K[X]} {m : ℕ} (h : AuxNs2146 q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (poly_le_lem_183 _ _) ih).trans_eq (add_comm _ _))

theorem AuxNs2146.mul {q q' : K[X]} {m m' : ℕ} (h : AuxNs2146 q m) (h' : AuxNs2146 q' m') : AuxNs2146 (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem prod_lem_76 {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    AuxNs2146 (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using AuxNs2146.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem AuxNs2146.aux_lem_5088 {q : K[X]} {m : ℕ} (h : AuxNs2146 q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section AuxNs2648
variable {a : AuxStruct302 M}

abbrev polyDef_187 (K : Type) [Field K] := {x : K[X] × ℕ // AuxNs2146 x.1 x.2}

instance : Nonempty (polyDef_187 K) := ⟨⟨(1, 0), .one⟩⟩

def aux_sym_7810 (a : AuxStruct302 M) (e : ℕ) (x : polyDef_187 K) : M.Sub (Fin e) := (a (e + x.1.2)).aux_sym_254 (polyMatrixCoeffDef_3 x.1.1 e (e + x.1.2))

theorem i_sup_eq_lem_44 (a : AuxStruct302 M) (e : ℕ) : a.iSupProdDef e = ⨆ x, aux_sym_7810 a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (aux_sym_7810 a e) ⟨(_, m), prod_lem_76 l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.aux_lem_5088
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [aux_sym_7810, hx]))

theorem le_of_poly_lem_102 {q : K[X]} {m e e' : ℕ} (h : AuxNs2146 q m) (he : e' = e + m) :
    (a e').aux_sym_254 (polyMatrixCoeffDef_3 q e e') ≤ a.iSupProdDef e := by
  subst he
  exact i_sup_eq_lem_44 a e ▸ le_iSup (aux_sym_7810 a e) ⟨(q, m), h⟩

theorem aux_le_lem_10704 (a : AuxStruct302 M) (e : ℕ) : a e ≤ a.iSupProdDef e := by
  simpa [aux_sym_7607] using le_of_poly_lem_102 (a := a) (e := e) (e' := e) AuxNs2146.one rfl

theorem le_of_poly_lem_108 (h : a.AuxNs387) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').aux_sym_254 (polyMatrixCoeffDef_3 q e e') ≤ (a e'').aux_sym_254 (polyMatrixCoeffDef_3 (q' * q) e e'') := by
  rw [← eq_of_poly_lem_68 q' hq, ← aux_eq_lem_255]
  exact aux_lem_427 _ (iff_of_matrix_lem_7.1 (le_of_poly_lem_65 h fun j hj => by omega))

theorem aux_le_lem_8650 (h : a.AuxNs387) (e : ℕ) : Directed (· ≤ ·) (aux_sym_7810 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.poly_le_lem_3
  have d' := hq'.poly_le_lem_3
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, le_of_poly_lem_108 h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [aux_sym_7810, mul_comm q' q] at *
    exact le_of_poly_lem_108 h (by omega) (by omega)

theorem aux_lem_3643 (h : a.AuxNs387) : a.iSupProdDef.aux_sym_305 := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := poly_le_lem_183 α β
    omega
  have lin : AuxNs2146 (C α * X + C β) 1 := by simpa using AuxNs2146.one.cons h₀
  rw [i_sup_eq_lem_44 a (e + 1), i_sup_eq_of_matrix_lem_5 _ (aux_le_lem_8650 h _)]
  simp only [aux_sym_7810, aux_eq_lem_255, aux_sym_1805, eq_of_poly_lem_68 _ hl]
  refine le_antisymm (iSup_le fun x => le_of_poly_lem_102 (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [i_sup_eq_lem_44]
  refine iSup_mono fun x => ?_
  have d := x.2.poly_le_lem_3
  have := poly_le_lem_183 α β
  rw [mul_comm x.1.1]
  exact le_of_poly_lem_108 h (by omega) (by omega)

end AuxNs2648

theorem aux_lem_13448 {J : Type} [Fintype J] (S : M.Sub Unit) : (aux_sym_3244 fun _ : J => S) = S.pow J :=
  aux_eq_lem_16641 fun x => (aux_iff_lem_857 _ x).trans aux_lem_614.symm

theorem aux_lem_29467 (S : M.Sub Unit) : AuxStruct302.aux_sym_305 fun e => aux_sym_3244 fun _ : Fin e => S := fun α β e h₀ => by
  simp only [aux_lem_13448]
  refine le_antisymm ?_ (iff_of_matrix_lem_7.1 (le_of_matrix_lem_94 _ S))
  obtain ⟨s, hs⟩ := matrix_eq_lem_318
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc aux_sym_254 (auxDef_4167 α β e) (S.pow _) ≤ aux_sym_254 (auxDef_4167 α β e) (aux_sym_254 s (S.pow _)) :=
        aux_lem_427 _ (iff_of_matrix_lem_7.1 (le_of_matrix_lem_94 s S))
    _ = S.pow _ := by rw [aux_eq_lem_255, hs, AuxStruct26.Sub.aux_lem_27450]

theorem aux_lem_32570 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    matrixDef_277 g (e + 1) * auxDef_4167 α β e =
      auxDef_4167 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrixDef_277 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * polyMatrixDef_9 g 0 + C β * polyMatrixDef_9 g 1 := by
    simp only [polyMatrixDef_9, map_add, map_mul]
    ring
  rw [aux_sym_1805 (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (eq_of_poly_lem_270 _ (poly_lt_of_matrix_lem g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [eq_of_matrix_lem_275, matrixDef_277, aux_sym_3327, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem matrix_eq_lem_290 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e) = A.aux_sym_254 (matrixDef_277 (γ⁻¹ : GL (Fin 2) K) e) :=
  eq_of_matrix_lem_882 (by rw [← eq_of_matrix_lem_552, Units.inv_mul, matrix_eq_lem_212])
    (by rw [← eq_of_matrix_lem_552, Units.mul_inv, matrix_eq_lem_212]) A

theorem matrix_lem_26 (γ : GL (Fin 2) K) {a : AuxStruct302 M} (h : a.aux_sym_305) :
    AuxStruct302.aux_sym_305 fun e => (a e).aux_sym_254 (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [aux_eq_lem_255, aux_lem_32570, ← aux_eq_lem_255, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem matrix_lem_102 (γ : GL (Fin 2) K) {a : AuxStruct302 M} (h : a.aux_sym_305) :
    AuxStruct302.aux_sym_305 fun e => (a e).map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matrix_eq_lem_290] using matrix_lem_26 γ⁻¹ h

end AuxNs1519
end aux_sym_10033
end aux_sym_4249
