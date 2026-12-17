module

public import Proofs.Measure.MeasureMvpolyPoly3
public import Proofs.Matrix.MatrixDetSubmoduleIff
public import Proofs.Polynomial.PolyMatrixDetLt

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033
namespace AuxNs5490
open AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_of_matrix_lem_29 (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (aux_sym_3244 fun _ : ι => S).1) :
    aux_sym_47 M.W t x ∈ (aux_sym_3244 fun _ : κ => S).1 := by
  refine (aux_iff_lem_857 _ _).2 fun k => ?_
  have e : (fun _ : Unit => aux_sym_47 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [aux_sym_9294]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((aux_iff_lem_857 _ _).1 hx i)

theorem mem_of_matrix_det_lem_4 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : aux_sym_47 M.W t x ∈ (aux_sym_3244 fun _ : ι => S).1) : x ∈ (aux_sym_3244 fun _ : ι => S).1 := by
  have := mem_of_matrix_lem_29 t⁻¹ hx
  rwa [aux_sym_2966, Matrix.nonsing_inv_mul t ht.isUnit, aux_sym_324] at this

theorem le_of_matrix_lem_64 (t : Matrix κ ι K) (A : M.Sub ι) : aux_sym_6360 (M := M) (A.map t) ≤ aux_sym_6360 A := by
  rw [eq_of_matrix_lem_354 t A]
  exact le_add_of_nonneg_right (aux_le_lem_9167 _)

theorem le_of_matrix_lem_114 (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    aux_sym_6360 A ≤ aux_sym_6360 (M := M) (A ⊓ Z.aux_sym_254 t) + aux_sym_6360 B := by
  have h₁ := eq_of_matrix_lem_354 t A
  have h₂ := eq_of_matrix_lem_354 t (A ⊓ Z.aux_sym_254 t)
  have h₃ := aux_eq_lem_14465 (M := M) (A.map t) Z
  have h₄ := aux_eq_lem_14465 B Z
  have h₅ := aux_le_lem_1915 (M := M) (sup_le h le_sup_right)
  have h₆ := aux_le_lem_9167 (B ⊓ Z)
  rw [eq_of_matrix_lem_378, inf_assoc, inf_eq_right.2 (aux_lem_427 t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem le_of_matrix_det_lem_4 {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : AuxNs231.aux_sym_140 g A e ≤ AuxNs231.aux_sym_140 g' A e := by
  have hl : polyMatrixDef_9 g 0 = C c * polyMatrixDef_9 g' 0 := by simp [polyMatrixDef_9, h, mul_add, mul_assoc]
  have := AuxNs231.le_of_poly_matrix_lem_2 g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * polyMatrixDef_9 g 1 ^ (e - 1 - i), AuxNs231.lt_of_poly_lem (m := 0) (by rw [← C_pow, natDegree_C]) (AuxNs231.lt_of_matrix_lem_9 g hi) le_rfl, by
      simp only [AuxNs231.aux_decl_33, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [AuxNs231.poly_linear_map_eq_lem, AuxStruct26.Sub.aux_lem_78] at this

theorem sum_le_lem_203 {a : AuxStruct302 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    aux_sym_6360 (a e) ≤ ∑ r ∈ Finset.range e, aux_sym_6360 (M := M) ((a (r + 1)).map (aux_sym_8762 p (r + 1))) := by
  induction e with
  | zero => rw [aux_eq_lem_13290 (a 0) ⊥, aux_eq_zero_lem_1398, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, eq_of_matrix_lem_354 (aux_sym_8762 p (e + 1)), aux_eq_lem_10214 hp, inf_comm, ← aux_eq_lem_36]
    linarith [le_of_matrix_lem_64 (auxDef_4167 p.2 (-p.1) e) ((a (e + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) e)), aux_le_lem_1915 (h e)]

theorem eq_of_poly_lem_177 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    aux_sym_8762 (s, 1) e' * polyMatrixCoeffDef_3 q e e' = q.eval s • aux_sym_8762 (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, aux_sym_8762, polyMatrixCoeffDef_3, this, mul_comm]

variable {k : ℕ} (D : AuxStruct29 M k)

def polyProdDef_6 (i : ℕ) : K[X] := ∏ v, polyMatrixDef_9 (D.g v) 0 ^ i

theorem poly_card_le_of_finset_lem (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, polyMatrixDef_9 (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => AuxNs231.poly_le_of_matrix_lem_3 _ 0 i).trans_eq (smul_eq_mul ..))

theorem poly_le_lem_129 (i : ℕ) : (polyProdDef_6 D i).natDegree ≤ k * i := by
  simpa [polyProdDef_6] using poly_card_le_of_finset_lem D Finset.univ i

def aux_sym_8248 (S : M.Sub Unit) (i : ℕ) : AuxStruct302 M := fun e =>
  (D.aux_decl_973 (k * i + e) ⊓ aux_sym_3244 fun _ => S).aux_sym_254 (polyMatrixCoeffDef_3 (polyProdDef_6 D i) e (k * i + e))

theorem aux_mem_lem_1692 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (aux_sym_3244 fun _ => S).1)
    (hx : ∀ v, x ∈ (AuxNs231.aux_sym_140 (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (aux_sym_8248 D S i e).1 := by
  refine iff_of_matrix_lem.2 ⟨AuxNs777.i_inf_iff_lem.2 fun v => ?_, mem_of_matrix_lem_29 _ hS⟩
  refine AuxNs231.le_of_poly_matrix_lem_2 (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (polyProdDef_6 D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := poly_card_le_of_finset_lem D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, AuxNs231.lt_of_poly_lem hd (AuxNs231.lt_of_matrix_lem_9 (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, polyProdDef_6, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), AuxNs231.aux_decl_33]
    ring

variable [Infinite K]

theorem aux_lem_23348 : ∃ s : K, ∀ v, (polyMatrixDef_9 (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, polyMatrixDef_9 (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [polyMatrixDef_9, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem finset_sum_le_lem_81 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_6360 (aux_sym_8248 D S i e) ≤ ∑ r ∈ Finset.range e, aux_sym_6360 (M := M) (S ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := aux_lem_23348 D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.aux_sym_10349 (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [AuxStruct29.aux_sym_378] at h
    simp only [polyMatrixDef_9, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := poly_le_lem_129 D i
  refine (sum_le_lem_203 hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : polyMatrixCoeffDef_3 (polyProdDef_6 D i) (e + 1) (k * i + e + 1) * auxDef_4167 1 (-s) e =
        auxDef_4167 1 (-s) (k * i + e) * polyMatrixCoeffDef_3 (polyProdDef_6 D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [aux_sym_1805, AuxNs231.linear_map_eq_of_poly_lem]
      rw [AuxNs231.eq_of_poly_linear_map_lem_3 _ _ _ fun j hj => AuxNs231.lt_of_poly_lem h₁ (AuxNs231.poly_lt_lem_14 hj) le_rfl,
        AuxNs231.eq_of_poly_linear_map_lem_3 _ _ _ fun j hj => AuxNs231.lt_of_poly_lem hd (AuxNs231.poly_lt_lem_14 hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (polyProdDef_6 D i)]
    intro x hx
    have hx' : aux_sym_47 M.W (auxDef_4167 1 (-s) (k * i + e)) (aux_sym_47 M.W (polyMatrixCoeffDef_3 (polyProdDef_6 D i) e (k * i + e)) x) ∈
        (D.aux_decl_973 (k * i + e + 1) ⊓ aux_sym_3244 fun _ => S).1 := by
      rw [aux_sym_2966, ← comm, ← aux_sym_2966]
      exact hx
    exact ⟨(D.aux_eq_lem_15587 (α := 1) (β := -s) hoff _).le hx'.1, (AuxStruct302.aux_lem_29467 S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.aux_sym_7152 (k * i + r + 1)).aux_decl_208 (AuxNs4727.const S)
    have h₁ : (aux_sym_8248 D S i (r + 1)).map (aux_sym_8762 (s, 1) (r + 1)) ≤ 𝔟.aux_sym_347 (s, 1) := by
      have hc : (polyProdDef_6 D i).eval s ≠ 0 := by
        rw [polyProdDef_6, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← eq_of_matrix_lem_555 hc.isUnit, ← eq_of_poly_lem_177 s (e' := k * i + (r + 1)) (by omega), ← AuxStruct26.Sub.aux_eq_lem_195]
      refine le_iSup_of_le (k * i + r + 1) (aux_lem_91 _ ((le_of_matrix_lem_3 _ _).trans ?_))
      exact inf_le_inf_right _ (D.aux_le_lem_2179 le_rfl)
    have h₂ : 𝔟.aux_sym_347 p ≤ S ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - (k * i + r : ℕ)) := by
      refine le_inf ((AuxNs4727.aux_le_lem_53 (fun _ => inf_le_right) p).trans_eq (AuxNs4727.aux_eq_lem_3140 S p)) ?_
      have : D.aux_sym_204 (D.aux_sym_5734 - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [AuxStruct29.aux_sym_204, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [AuxStruct29.aux_eq_lem_9634, this]
      exact AuxNs4727.aux_le_lem_53 (fun _ => inf_le_left) p
    exact (aux_le_lem_1915 h₁).trans (((𝔟.aux_sym_5305 hs₀).trans (𝔟.aux_sym_5305 hp).symm).trans_le (aux_le_lem_1915 h₂))

end AuxNs5490
end aux_sym_4249.aux_sym_10033
