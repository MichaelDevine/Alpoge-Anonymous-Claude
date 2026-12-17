module
public import Proofs.Measure.MeasurePolyMatrix14
import Proofs.Polynomial.PolyMatrixDetSurjective2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq19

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
  ext; simp [aux_sym_8762]
theorem eq_of_poly_ring_hom_lem_10 (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (polyMatrixCoeffDef_3 q e e').map φ = polyMatrixCoeffDef_3 (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, polyMatrixCoeffDef_3, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem eq_of_ring_hom_lem_163 (φ : A →+* B) (α β : A) (e : ℕ) : (auxDef_4167 α β e).map φ = auxDef_4167 (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, auxDef_4167]; split_ifs <;> simp
theorem aux_sym_1805 (α β : A) (e : ℕ) : auxDef_4167 α β e = polyMatrixCoeffDef_3 (C α * X + C β) e (e + 1) := by
  ext i j; simp [auxDef_4167, polyMatrixCoeffDef_3, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem matrix_eq_lem_212 (e : ℕ) : matrixDef_277 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := AuxNs1672.matrix_eq_lem_212 e
theorem eq_of_matrix_lem_552 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    matrixDef_277 (g * γ) e = matrixDef_277 γ e * matrixDef_277 g e := AuxNs1672.eq_of_matrix_lem_552 g γ e
theorem of_matrix_lem_360 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : aux_sym_8762 p e * matrixDef_277 γ e =
    aux_sym_8762 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := AuxNs1672.of_matrix_lem_360 γ p e
end Ring
theorem det_ne_zero_of_matrix_lem_22 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (matrixDef_277 g e).det ≠ 0 :=
  AuxNs1672.det_ne_zero_of_matrix_lem_22 hg e
theorem det_eq_lem_43 (s : OnePoint K) : (aux_sym_439 s).det = 1 := by
  cases s <;> simp [aux_sym_439, Matrix.det_fin_two]
theorem aux_ne_zero_lem_515 (s : OnePoint K) : aux_sym_283 s ≠ 0 := by
  cases s <;> simp [aux_sym_283, Prod.ext_iff]
theorem aux_sym_6708 (s : OnePoint K) : aux_sym_1536 (aux_sym_439 s) = aux_sym_283 s ∨ aux_sym_1536 (aux_sym_439 s) = -aux_sym_283 s := by
  cases s <;> simp [aux_sym_1536, aux_sym_439, aux_sym_283]
theorem aux_iff_lem_201 (v s : OnePoint K) :
    aux_sym_439 v 0 0 * (aux_sym_283 s).1 + aux_sym_439 v 0 1 * (aux_sym_283 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [aux_sym_439, aux_sym_283, add_neg_eq_zero, eq_comm]
theorem aux_lem_27891 {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • aux_sym_283 s := by
  by_cases h : p.2 = 0
  · refine ⟨OnePoint.infty, p.1, fun h1 => hp (Prod.ext h1 h),
      Prod.ext (by simp [aux_sym_283]) (by simp [aux_sym_283, h])⟩
  · exact ⟨(p.1 / p.2 : K), p.2, h, Prod.ext (by simp [aux_sym_283, mul_div_cancel₀ _ h]) (by simp [aux_sym_283])⟩
theorem aux_sym_2531 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (aux_sym_283 s).1 + γ 0 1 * (aux_sym_283 s).2, γ 1 0 * (aux_sym_283 s).1 + γ 1 1 * (aux_sym_283 s).2) = c • aux_sym_283 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, aux_sym_283]⟩
    · exact ⟨γ 1 0, h, by simp [h, aux_sym_283, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, aux_sym_283]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, aux_sym_283, mul_div_cancel₀ _ h]⟩
private theorem eq_zero_of_poly_matrix_lem {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (polyMatrixCoeffDef_3 q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := AuxNs1672.poly_lt_lem_29 x
  rw [AuxNs1672.eq_of_poly_lem_123 q hf] at hx
  have h0 : q * f = 0 := AuxNs1672.eq_of_poly_lem_36 (AuxNs1672.lt_of_poly_lem_7 hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [AuxNs1672.aux_decl_138]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [AuxNs1672.aux_decl_138]
theorem eq_of_poly_lem_5 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (polyMatrixCoeffDef_3 q e (e + m)) ⊥ = ⊥ :=
  AuxStruct26.Sub.eq_of_matrix_lem_5 (eq_zero_of_poly_matrix_lem hq hm)
theorem aux_eq_lem_10214 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (aux_sym_8762 p (e + 1)) ⊥ = AuxStruct26.Sub.map (auxDef_4167 p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : aux_sym_8762 p (e + 1) * auxDef_4167 p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, aux_sym_8762, auxDef_4167, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    have a1 : e + 1 - 1 - (j + 1) = k := by omega
    have a2 : e + 1 - 1 - j = k + 1 := by omega
    rw [a1, a2]; ring
  have ht : Function.Surjective (aux_sym_8762 p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [aux_sym_8762]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [aux_sym_8762]; field_simp⟩
  have hs : ∀ y, (auxDef_4167 p.2 (-p.1) e).mulVec y = 0 → y = 0 := fun y hy =>
    eq_zero_of_poly_matrix_lem hl natDegree_linear_le y (by rwa [aux_sym_1805] at hy)
  exact AuxStruct26.Sub.eq_of_matrix_lem_789 h0 (AuxNs1672.eq_of_matrix_card_lem_4 h0 hs ht (by simp))
theorem matrix_sum_of_det_lem {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => matrixDef_76 (g i.1) (q i.1) _ i.2 j
    AuxStruct26.Sub.map (M := M.toAuxStruct26) J ⊤ = ⊤ ∧
      AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) J ⊥ = AuxStruct26.Sub.map (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have aux_sym_5952 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (matrixDef_76 (g v) (q v) (e + ∑ w, q w)).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J.mulVec x = 0 → ∃ y, (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e (e + ∑ w, q w)).mulVec y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := AuxNs1672.poly_lt_lem_29 x
    obtain ⟨u, hu, rfl⟩ := AuxNs1672.prod_lem_88 hg q aux_sym_6434 hf ((aux_sym_5952 _).1 hx)
    exact ⟨_, AuxNs1672.eq_of_poly_lem_123 _ hu _⟩
  have h0 : J * polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e (e + ∑ w, q w) = 0 := by
    ext r c
    obtain ⟨u, hu, hc⟩ := AuxNs1672.poly_lt_lem_29 (Pi.single c (1 : K))
    have := congrFun ((aux_sym_5952 ((polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e _).mulVec (Pi.single c 1))).2 fun v => by
      rw [hc, AuxNs1672.eq_of_poly_lem_123 _ hu]; exact AuxNs1672.sum_prod_eq_zero_of_poly_lem hg q hu v) r
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single] using this
  exact ⟨AuxStruct26.Sub.eq_of_matrix_lem (AuxNs1672.matrix_surjective_of_card_lem hex (by simp)),
    AuxStruct26.Sub.eq_of_matrix_lem_789 h0 hex⟩

namespace AuxNs1460
variable (Λ : AuxNs1460 K)
theorem aux_eq_lem_7907 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.aux_sym_196 f s) = s := by
  cases s <;> simp [up, aux_sym_196, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem aux_eq_lem_7641 (f : ℕ) (s : OnePoint K) : Λ.aux_sym_196 f (Λ.up f s) = s := by
  cases s <;> simp [up, aux_sym_196, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem aux_eq_lem_237 (s : OnePoint K) : Λ.aux_sym_196 0 s = s := by
  cases s <;> simp [aux_sym_196]
@[simp] theorem aux_eq_lem_8916 (f : ℕ) (s : OnePoint K) : (aux_sym_62 K).aux_sym_196 f s = s := by
  cases s <;> simp [aux_sym_196, aux_sym_62]
theorem aux_eq_lem_14833 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.aux_sym_196 (f + 1) s) = Λ.aux_sym_196 f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, aux_sym_196, h]
theorem aux_eq_lem_13448 (f e : ℕ) (s : OnePoint K) : Λ.aux_sym_196 f (Λ.up e s) = Λ.up e (Λ.aux_sym_196 f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, aux_sym_196, (hc.iterate_iterate f e).eq]
theorem aux_eq_lem_15365 (s : OnePoint K) : aux_sym_283 (Λ.up 1 s) = (Λ.φ (aux_sym_283 s).1, Λ.φ (aux_sym_283 s).2) := by
  cases s <;> simp [up, aux_sym_283]
end AuxNs1460
end aux_sym_10033
end aux_sym_4249
