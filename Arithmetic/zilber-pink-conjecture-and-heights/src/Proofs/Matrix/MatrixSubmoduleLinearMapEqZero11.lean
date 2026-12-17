import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero8
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinearMapLe16
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263)
open N.A (aux_sym_6353 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176)
open scoped N.aux_sym_10325
theorem submodule_eq_zero_lem (w : AuxNs2779) (z : AuxNs600) : detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 11)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ (B : ℕ) (α : Fin 2 → aux_sym_5046 D.n ℚ) x, 0 < B → (∀ i, D.AuxNs199 D (α i) ∧ matrixDef_334 B (α i) ∧
    aux_sym_816 (α i) x = x) → AuxNs5263 D B x → ∃ v a : Fin D.n → aux_sym_3583 D.n ℤ, (∀ j, (∀ i, aux_sym_1372 (α i) *ᵥ aux_sym_3459 (v j) = aux_sym_3459 (v j) ∧
      aux_sym_1372 (α i) *ᵥ aux_sym_3459 (a j) = aux_sym_3459 (a j)) ∧ aux_sym_8639 D x (aux_sym_3459 (a j)) ≤ (X + B + 2) ^ c) ∧ ∀ u, (∀ i, aux_sym_1372 (α i) *ᵥ u = u) →
        (∀ j, ad D.L ℝ u *ᵥ aux_sym_3459 (a j) = 0) ∧ ((∀ j, ad D.L ℝ (aux_sym_3459 (v j)) *ᵥ u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => aux_sym_3459 (a j))) := fun n => by
  obtain ⟨c, w⟩ := aux_lt_lem_763 w n
  obtain ⟨c1, aux_sym_7014⟩ := linear_map_le_lem_3 z n 4
  obtain ⟨c2, aux_sym_619⟩ := linear_map_le_lem_3 z n (4 + c1)
  refine ⟨c * c2, fun D X l s d B α x aux_sym_9577 h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_8407 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 aux_sym_9577
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  rw [pow_mul]
  generalize (X + B + 2 : ℝ) ^ c = T at S tb ⊢
  have t := S.2.1
  have C := aux_sym_1771 S.1
  choose q q0 aux_sym_1323 aux_sym_9054 using fun i => (h i).2.1
  let A : Fin 2 → aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ := fun i => (q i : ℝ) • ((aux_sym_1372 (α i)).mulVecLin - LinearMap.id)
  have fx : ∀ i u, A i u = 0 ↔ aux_sym_1372 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (aux_sym_1372 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  have sz : ∀ i j, A i (aux_sym_490 P j) ∈ aux_sym_1056 D.n ∧ aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D x) (A i (aux_sym_490 P j)) (A i (aux_sym_490 P j)) ≤ T ^ (4 + 1) := fun i j => by
    show (q i : ℝ) • (aux_sym_1372 (α i) *ᵥ aux_sym_490 P j - aux_sym_490 P j) ∈ _ ∧ aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D x) ((q i : ℝ) • (aux_sym_1372 (α i) *ᵥ aux_sym_490 P j - aux_sym_490 P j)) ((q i : ℝ) • _) ≤ _
    have := aux_eq_lem_3448 (aux_lem_29334 (h i).1).1 x (aux_sym_490 P j) (aux_sym_490 P j)
    have a := aux_lem_18243 t (S.aux_sym_62 j) (S.aux_sym_62 j)
    rw [show aux_sym_1372 (α i) *ᵥ x = x from (h i).2.2] at this
    exact ⟨smul_sub (q i : ℝ) _ (aux_sym_490 P j) ▸ sub_mem (aux_mem_lem_1768 (aux_sym_9054 i) (aux_mem_lem_1109 j)) (aux_mem_lem_1897 ⟨q i, rfl⟩ (aux_mem_lem_1109 j)), (aux_eq_lem_14344 _ _).trans_le
      ((aux_lem_2302 t (aux_le_lem_10494 t (q i).cast_nonneg ((Nat.cast_le.2 (aux_sym_1323 i)).trans tb)) ((C.aux_lem_975 _ _).trans
        (by linarith [aux_lem_18243 t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega)))⟩
  obtain ⟨v, v1, v2, -⟩ := aux_sym_7014 D x P T _ A l S sz
  obtain ⟨a, a1, a2, -⟩ := aux_sym_619 D x P T _ (Sum.elim A fun j => N.A.ad (v j)) l S (Sum.forall.2
    ⟨fun i j => ⟨(sz i j).1, (sz i j).2.trans (aux_sym_5684 t (by omega))⟩, fun j i => ⟨aux_mem_lem_810 (v1 j).1 (aux_mem_lem_1109 i),
      (C.aux_decl_381 _ _).trans ((aux_lem_2302 t (v1 j).2.1 (S.aux_sym_62 i) (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega)))⟩⟩)
  choose v' aux_sym_6589 using fun j => (v1 j).1
  choose a' ha using fun j => (a1 j).1
  obtain rfl : (fun j => aux_sym_3459 (v' j)) = v := funext aux_sym_6589
  obtain rfl : (fun j => aux_sym_3459 (a' j)) = a := funext ha
  refine ⟨v', a', fun j => ⟨fun i => ⟨(fx _ _).1 ((v1 j).2.2 i), (fx _ _).1 ((a1 j).2.2 (.inl i))⟩, (aux_eq_lem_9594 _ _).trans_le (a1 j).2.1⟩,
    fun u f => ⟨fun j => ?_, fun p => a2 u (Sum.forall.2 ⟨fun i => (fx i u).2 (f i), p⟩)⟩⟩
  rw [aux_eq_lem_10312, neg_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (aux_sym_3459 (a' j))).mulVecLin)).2 ?_ (v2 u fun i => (fx i u).2 (f i))
  rintro _ ⟨i, rfl⟩
  exact (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 ((a1 j).2.2 (.inr i)))
end aux_sym_6671.aux_sym_10278.U
