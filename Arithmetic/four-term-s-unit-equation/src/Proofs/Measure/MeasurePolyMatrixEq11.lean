module

public import Proofs.Measure.MeasurePolyMatrix7
import Proofs.Polynomial.PolyMatrixDetSurjective
import Proofs.Matrix.MatrixLinearMapEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem eq_of_matrix_ring_hom_lem_38 (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrixDef_277 g e).map φ = matrixDef_277 (g.map φ) e := AuxNs1672.eq_of_matrix_ring_hom_lem_38 φ g e
theorem eq_of_ring_hom_lem_368 (φ : A →+* B) (p : A × A) (e : ℕ) : (aux_sym_8762 p e).map φ = aux_sym_8762 (φ p.1, φ p.2) e := by
  ext u i
  simp [aux_sym_8762]
theorem eq_of_poly_ring_hom_lem_10 (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (polyMatrixCoeffDef_3 q e e').map φ = polyMatrixCoeffDef_3 (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, polyMatrixCoeffDef_3, polyMatrixCoeffDef_3, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem eq_of_ring_hom_lem_163 (φ : A →+* B) (α β : A) (e : ℕ) : (auxDef_4167 α β e).map φ = auxDef_4167 (φ α) (φ β) e := by
  ext i j
  simp [auxDef_4167, apply_ite φ]
theorem aux_sym_1805 (α β : A) (e : ℕ) : auxDef_4167 α β e = polyMatrixCoeffDef_3 (C α * X + C β) e (e + 1) := by
  ext i j
  rw [polyMatrixCoeffDef_3, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, auxDef_4167]
theorem matrix_eq_lem_212 (e : ℕ) : matrixDef_277 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := AuxNs1672.matrix_eq_lem_212 e
theorem eq_of_matrix_lem_552 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    matrixDef_277 (g * γ) e = matrixDef_277 γ e * matrixDef_277 g e := AuxNs1672.eq_of_matrix_lem_552 g γ e
theorem of_matrix_lem_360 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : aux_sym_8762 p e * matrixDef_277 γ e =
    aux_sym_8762 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := AuxNs1672.of_matrix_lem_360 γ p e
end Ring
theorem det_ne_zero_of_matrix_lem_22 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (matrixDef_277 g e).det ≠ 0 :=
  AuxNs1672.det_ne_zero_of_matrix_lem_22 hg e
theorem det_eq_lem_43 (s : OnePoint K) : (aux_sym_439 s).det = 1 := by
  cases s <;> simp [aux_sym_439]
theorem aux_ne_zero_lem_515 (s : OnePoint K) : aux_sym_283 s ≠ 0 := by
  cases s <;> simp [aux_sym_283]
theorem aux_sym_6708 (s : OnePoint K) : aux_sym_1536 (aux_sym_439 s) = aux_sym_283 s ∨ aux_sym_1536 (aux_sym_439 s) = -aux_sym_283 s := by
  cases s <;> simp [aux_sym_439, aux_sym_1536, aux_sym_283]
theorem aux_iff_lem_201 (v s : OnePoint K) :
    aux_sym_439 v 0 0 * (aux_sym_283 s).1 + aux_sym_439 v 0 1 * (aux_sym_283 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [aux_sym_439, aux_sym_283, add_neg_eq_zero, eq_comm]
theorem aux_lem_27891 {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • aux_sym_283 s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [aux_sym_283]⟩
  · exact ⟨(a / b : K), b, hb, by simp [aux_sym_283, mul_div_cancel₀ a hb]⟩
theorem aux_sym_2531 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (aux_sym_283 s).1 + γ 0 1 * (aux_sym_283 s).2, γ 1 0 * (aux_sym_283 s).1 + γ 1 1 * (aux_sym_283 s).2) = c • aux_sym_283 (γ • s) := by
  have aux_sym_6395 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => aux_sym_6395 (by simp [h, h']), by simp [aux_sym_283, h]⟩
    · exact ⟨γ 1 0, h, by simp [aux_sym_283, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => aux_sym_6395 ?_, by simp [aux_sym_283, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [aux_sym_283, mul_div_cancel₀ _ h]⟩
private theorem eq_zero_of_poly_matrix_lem {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (polyMatrixCoeffDef_3 q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := AuxNs1672.poly_lt_lem_29 x
  rw [AuxNs1672.eq_of_poly_lem_123 q hf] at hx
  rw [(mul_eq_zero.1 (AuxNs1672.eq_of_poly_lem_36 (f' := 0) (AuxNs1672.lt_of_poly_lem_7 hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem eq_of_poly_lem_5 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (polyMatrixCoeffDef_3 q e (e + m)) ⊥ = ⊥ :=
  AuxStruct26.Sub.eq_of_matrix_lem_5 (eq_zero_of_poly_matrix_lem hq hm)
theorem aux_eq_lem_10214 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (aux_sym_8762 p (e + 1)) ⊥ = AuxStruct26.Sub.map (auxDef_4167 p.2 (-p.1) e) ⊤ := by
  have h₀ : aux_sym_8762 p (e + 1) * auxDef_4167 p.2 (-p.1) e = 0 := by
    ext u j
    have h := AuxNs1672.aux_lem_585 p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, AuxNs1672.sum_lem_207 p 1, AuxNs1672.sum_lem_207 p e] at h
    rw [aux_sym_1805]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine AuxStruct26.Sub.eq_of_matrix_lem_789 h₀ (AuxNs1672.eq_of_matrix_card_lem_4 h₀ ?_ ?_ (by simp))
  · rw [aux_sym_1805]
    refine eq_zero_of_poly_matrix_lem (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, aux_sym_8762 p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [aux_sym_8762] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [aux_sym_8762, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / aux_sym_8762 p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem matrix_sum_of_det_lem {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => matrixDef_76 (g i.1) (q i.1) _ i.2 j
    AuxStruct26.Sub.map (M := M.toAuxStruct26) J ⊤ = ⊤ ∧
      AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) J ⊥ = AuxStruct26.Sub.map (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have aux_sym_5952 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (matrixDef_76 (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have aux_sym_5181 : ∀ x, J.mulVec x = 0 → ∃ y, (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := AuxNs1672.poly_lt_lem_29 x
    obtain ⟨u, hu, rfl⟩ := AuxNs1672.prod_lem_88 hg q aux_sym_6434 hf ((aux_sym_5952 _).1 hx)
    exact ⟨_, AuxNs1672.eq_of_poly_lem_123 _ hu _⟩
  refine ⟨AuxStruct26.Sub.eq_of_matrix_lem (AuxNs1672.matrix_surjective_of_card_lem aux_sym_5181 (by simp)),
    AuxStruct26.Sub.eq_of_matrix_lem_789 ?_ aux_sym_5181⟩
  ext i j
  exact congrFun ((aux_sym_5952 _).2 (AuxNs1672.sum_prod_eq_zero_of_poly_lem hg q (AuxNs1672.poly_lt_lem_22 j))) i

namespace AuxNs1460
variable (Λ : AuxNs1460 K)
theorem aux_eq_lem_7907 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.aux_sym_196 f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem aux_eq_lem_7641 (f : ℕ) (s : OnePoint K) : Λ.aux_sym_196 f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem aux_eq_lem_237 (s : OnePoint K) : Λ.aux_sym_196 0 s = s := by
  cases s <;> rfl
@[simp] theorem aux_eq_lem_8916 (f : ℕ) (s : OnePoint K) : (aux_sym_62 K).aux_sym_196 f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem aux_eq_lem_14833 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.aux_sym_196 (f + 1) s) = Λ.aux_sym_196 f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem aux_eq_lem_13448 (f e : ℕ) (s : OnePoint K) : Λ.aux_sym_196 f (Λ.up e s) = Λ.up e (Λ.aux_sym_196 f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem aux_eq_lem_15365 (s : OnePoint K) : aux_sym_283 (Λ.up 1 s) = (Λ.φ (aux_sym_283 s).1, Λ.φ (aux_sym_283 s).2) := by
  cases s <;> simp [aux_sym_283, up]
end AuxNs1460
end aux_sym_10033
end aux_sym_4249
