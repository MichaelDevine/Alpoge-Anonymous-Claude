module
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.Matrix.MatrixFinsetEq5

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
  refine aux_sym_7861.i_sup_eq_lem_24 (f := fun B : M.Sub κ => (B.aux_sym_254 t : M.Sub ι))
    (fun _ _ hxy => AuxStruct26.Sub.aux_lem_427 t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 x y) (M.le_of_matrix_lem_122 t x y)
  rw [aux_sym_3844.aux_eq_lem_6490, aux_sym_3844.aux_eq_lem_6490] at h₁
  simp only [AuxStruct315.rel, inf_eq_right.2 hxy, inf_eq_right.2 (AuxStruct26.Sub.aux_lem_427 t hxy)] at h₁
  linarith

theorem i_sup_le_lem_17 {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, aux_sym_6360 (A j) ≤ c) :
    aux_sym_6360 (⨆ j, A j : M.Sub ι) ≤ c :=
  (aux_sym_7861.i_sup_lem_6 h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive AuxNs2146 : K[X] → ℕ → Prop
  | one : AuxNs2146 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : AuxNs2146 q m → AuxNs2146 ((C α * X + C β) * q) (m + 1)

theorem AuxNs2146.poly_le_lem_3 {q : K[X]} {m : ℕ} (h : AuxNs2146 q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := poly_le_lem_183 α β; omega)

theorem AuxNs2146.mul {q q' : K[X]} {m m' : ℕ} (h : AuxNs2146 q m) (h' : AuxNs2146 q' m') : AuxNs2146 (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem prod_lem_76 {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    AuxNs2146 (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using (AuxNs2146.one : AuxNs2146 (1 : K[X]) 0)
  | succ m ih => rw [Fin.prod_univ_succ]; exact AuxNs2146.cons (hl 0) (ih _ fun i => hl i.succ)

theorem AuxNs2146.aux_lem_5088 {q : K[X]} {m : ℕ} (h : AuxNs2146 q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, fun i => Fin.cases h₀ hl i, by simp [Fin.prod_univ_succ]⟩

section AuxNs2648
variable {a : AuxStruct302 M}

abbrev polyDef_187 (K : Type) [Field K] := {x : K[X] × ℕ // AuxNs2146 x.1 x.2}

instance : Nonempty (polyDef_187 K) := ⟨⟨(1, 0), AuxNs2146.one⟩⟩

def aux_sym_7810 (a : AuxStruct302 M) (e : ℕ) (x : polyDef_187 K) : M.Sub (Fin e) := (a (e + x.1.2)).aux_sym_254 (polyMatrixCoeffDef_3 x.1.1 e (e + x.1.2))

theorem i_sup_eq_lem_44 (a : AuxStruct302 M) (e : ℕ) : a.iSupProdDef e = ⨆ x, aux_sym_7810 a e x := by
  dsimp only [AuxStruct302.iSupProdDef]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (aux_sym_7810 a e) ⟨(_, m), prod_lem_76 l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := AuxNs2146.aux_lem_5088 (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem le_of_poly_lem_102 {q : K[X]} {m e e' : ℕ} (h : AuxNs2146 q m) (he : e' = e + m) :
    (a e').aux_sym_254 (polyMatrixCoeffDef_3 q e e') ≤ a.iSupProdDef e := by
  subst he
  rw [i_sup_eq_lem_44]
  exact le_iSup (aux_sym_7810 a e) ⟨(q, m), h⟩

theorem aux_le_lem_10704 (a : AuxStruct302 M) (e : ℕ) : a e ≤ a.iSupProdDef e := by
  have h := le_of_poly_lem_102 (a := a) (AuxNs2146.one (K := K)) (Nat.add_zero e).symm
  rwa [aux_sym_7607, AuxStruct26.Sub.aux_lem_27450] at h

theorem le_of_poly_lem_108 (h : a.AuxNs387) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').aux_sym_254 (polyMatrixCoeffDef_3 q e e') ≤ (a e'').aux_sym_254 (polyMatrixCoeffDef_3 (q' * q) e e'') := by
  rw [← eq_of_poly_lem_68 q' hq e'', ← AuxStruct26.Sub.aux_eq_lem_255]
  exact AuxStruct26.Sub.aux_lem_427 _ (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (le_of_poly_lem_65 h fun j hj => by omega))

theorem aux_le_lem_8650 (h : a.AuxNs387) (e : ℕ) : Directed (· ≤ ·) (aux_sym_7810 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.poly_le_lem_3
  have : q'.natDegree ≤ m' := hq'.poly_le_lem_3
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [aux_sym_7810]
  · exact le_of_poly_lem_108 h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact le_of_poly_lem_108 h (by omega) (by omega)

theorem aux_lem_3643 (h : a.AuxNs387) : a.iSupProdDef.aux_sym_305 := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := poly_le_lem_183 α β; omega
  refine le_antisymm ?_ ?_
  · rw [i_sup_eq_lem_44 a (e + 1), i_sup_eq_of_matrix_lem_5 _ (aux_le_lem_8650 h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [aux_sym_7810]
    rw [AuxStruct26.Sub.aux_eq_lem_255, aux_sym_1805, eq_of_poly_lem_68 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact le_of_poly_lem_102 (hq.cons h₀) (by omega)
  · rw [i_sup_eq_lem_44 a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.poly_le_lem_3
    dsimp only [aux_sym_7810] at *
    refine le_trans ?_ (AuxStruct26.Sub.aux_lem_427 (auxDef_4167 α β e) (le_of_poly_lem_102 (e := e + 1) hq rfl))
    rw [AuxStruct26.Sub.aux_eq_lem_255, aux_sym_1805, eq_of_poly_lem_68 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact le_of_poly_lem_108 h (e' := e + m) (by omega) (by omega)

end AuxNs2648

theorem aux_lem_13448 {J : Type} [Fintype J] (S : M.Sub Unit) : (aux_sym_3244 fun _ : J => S) = S.pow J :=
  AuxStruct26.Sub.ext fun x => (aux_iff_lem_857 _ x).trans AuxStruct26.Sub.aux_lem_614.symm

private theorem aux_lem_328 {α β : K} (h : (α, β) ≠ 0) : IsCoprime α β := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ => h (by rw [hα, hβ]; rfl)
    exact ⟨0, β⁻¹, by simp [hβ]⟩
  · exact ⟨α⁻¹, 0, by simp [hα]⟩

theorem aux_lem_29467 (S : M.Sub Unit) : AuxStruct302.aux_sym_305 fun e => aux_sym_3244 fun _ : Fin e => S := by
  intro α β e h₀
  show (aux_sym_3244 fun _ : Fin (e + 1) => S).aux_sym_254 (auxDef_4167 α β e) = aux_sym_3244 fun _ : Fin e => S
  rw [aux_lem_13448, aux_lem_13448]
  obtain ⟨s, hs⟩ := matrix_eq_lem_318 (aux_lem_328 h₀) e
  refine le_antisymm ?_ (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (AuxStruct26.Sub.le_of_matrix_lem_94 _ S))
  calc _ = ((S.pow (Fin (e + 1))).aux_sym_254 (auxDef_4167 α β e)).map (s * auxDef_4167 α β e) := by
        rw [hs, AuxStruct26.Sub.aux_lem_78]
    _ ≤ (S.pow (Fin (e + 1))).map s := by
        rw [← AuxStruct26.Sub.aux_eq_lem_195]; exact AuxStruct26.Sub.aux_lem_91 s (AuxStruct26.Sub.iff_of_matrix_lem_7.2 le_rfl)
    _ = S.pow (Fin e) := AuxStruct26.Sub.aux_eq_lem_240 hs S

theorem aux_lem_32570 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    matrixDef_277 g (e + 1) * auxDef_4167 α β e =
      auxDef_4167 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrixDef_277 g e := by
  ext r i
  rw [eq_of_matrix_lem_275, aux_sym_1805,
    show matrixDef_277 g e = aux_sym_3327 (fun j : Fin e => polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)) e from rfl,
    eq_of_poly_lem_270 _ (poly_lt_of_matrix_lem g) (e + 1)]
  simp only [matrixDef_277, aux_sym_3327, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  obtain ⟨k, hk⟩ : ∃ k, e - 1 - (i : ℕ) = k := ⟨_, rfl⟩
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = k by omega, show e + 1 - 1 - (i : ℕ) = k + 1 by omega, hk]
  simp only [polyMatrixDef_9, C_add, C_mul]
  ring

theorem matrix_eq_lem_290 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e) = A.aux_sym_254 (matrixDef_277 (γ⁻¹ : GL (Fin 2) K) e) :=
  AuxStruct26.Sub.eq_of_matrix_lem_882 (by rw [← eq_of_matrix_lem_552, Units.inv_mul, matrix_eq_lem_212])
    (by rw [← eq_of_matrix_lem_552, Units.mul_inv, matrix_eq_lem_212]) A

private theorem aux_lem_26783 {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem matrix_lem_26 (γ : GL (Fin 2) K) {a : AuxStruct302 M} (h : a.aux_sym_305) :
    AuxStruct302.aux_sym_305 fun e => (a e).aux_sym_254 (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  intro α β e h₀
  dsimp only
  rw [AuxStruct26.Sub.aux_eq_lem_255, aux_lem_32570, ← AuxStruct26.Sub.aux_eq_lem_255,
    h _ _ _ (aux_lem_26783 (Matrix.isUnits_det_units γ).ne_zero h₀)]

theorem matrix_lem_102 (γ : GL (Fin 2) K) {a : AuxStruct302 M} (h : a.aux_sym_305) :
    AuxStruct302.aux_sym_305 fun e => (a e).map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matrix_eq_lem_290] using matrix_lem_26 γ⁻¹ h

end AuxNs1519
end aux_sym_10033
end aux_sym_4249
