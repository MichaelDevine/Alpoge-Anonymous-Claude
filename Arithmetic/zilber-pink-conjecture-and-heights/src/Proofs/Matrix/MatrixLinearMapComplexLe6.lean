import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.Matrix.MatrixDetTrace40
import Proofs.Matrix.MatrixRingHomComplexDefs3
import Proofs.Matrix.MatrixSubmoduleLinearMapIff13

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs3427
open aux_sym_6671 aux_sym_6671.L Matrix K
variable {F : ℕ → ℕ}

theorem aux_le_lem_7251 {R : ℕ} (b : aux_sym_6058 R) (i j : ℕ) : A i ((aux_sym_10768 b).aux_sym_326 j) ≤ (aux_sym_10768 b).aux_sym_326 (i + j) := (Function.iterate_add_apply _ _ _ _).ge
theorem aux_sym_4094 (D : AuxStruct54) {R : ℕ} (b : aux_sym_6058 R) (l : aux_sym_270 D.L R) : ∃ z ∈ D.X, auxDef_6426 ℝ (A 65 R) z := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 b
  have : aux_sym_9112 (aux_sym_10768 b) D.L 0 := ⟨l⟩
  obtain ⟨⟨y, k, a⟩, -⟩ := aux_le_lem_6270 (β := aux_sym_3583 D.n ℝ) ((aux_sym_10768 b).aux_sym_8675 30) (aux_sym_5 (aux_sym_10768 b) _ 30) (S := fun y => y ∈ aux_sym_8060 D.L) (aux_lem_13881 (aux_sym_10768 b) 30) D.mem
  have : K.aux_sym_8737 ℝ (aux_sym_10768 b) y 35 := ⟨aux_lem_25768 a (aux_le_lem_7251 b 5 30)⟩
  obtain ⟨Y, -, z, k', t, e⟩ := aux_sym_1814 k D.mem
  have m : D.y₀ ∈ aux_sym_94 D.L z := (congrArg (· ∈ aux_sym_94 D.L z) e).mpr ((exp_mem_lem_10 ⟨D.n, D.L, z, k'⟩ Y).2 z (mem_connectedComponentIn k'))
  exact ⟨z, (connectedComponentIn_eq m).le (mem_connectedComponentIn k'), aux_lem_25768 ((aux_le_lem_6270 (β := aux_sym_3583 D.n ℝ) ((aux_sym_10768 b).aux_sym_8675 60) (aux_sym_5 (aux_sym_10768 b) _ 60)
    (S := fun z => z ∈ aux_sym_8060 D.L ∧ N.aux_sym_5344 D z = N.aux_sym_5344 D y) (aux_lem_13881 (aux_sym_10768 b) 60) ⟨k', t⟩).2 (aux_sym_6671.R.aux_sym_818 k).countable).1 (aux_le_lem_7251 b 5 60)⟩
theorem aux_sym_3129 (g : AuxStruct114 F) : aux_sym_3415 (aux_sym_8270 F) := fun n L R b l J m =>
  (aux_sym_4094 ⟨n, L, J, m⟩ b l).imp fun _ h => ⟨h.1, aux_lem_25768 h.2 (aux_sym_4136 g (n := 99) (by omega) R)⟩

theorem aux_sym_8320 {D : AuxStruct54} {R b : ℕ} (s : aux_sym_2788 D R) (l : A 86 R ≤ b) : auxDef_292 D b := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  obtain ⟨c, -, Z⟩ := aux_sym_9159.aux_sym_1389 D.n
  have o : {v | c * aux_sym_10278.aux_decl_452 D D.y₀ v < 1} ∈ nhds D.y₀ :=
    (isOpen_lt (by unfold aux_sym_10278.aux_decl_452 aux_sym_10278.aux_sym_8639; fun_prop) continuous_const).mem_nhds (by simp [aux_sym_10278.aux_decl_452, aux_sym_10278.aux_sym_8639])
  obtain ⟨q, a, h⟩ := AuxNs366.aux_sym_10587 (Fin D.n) _ (fun v => ∃ x ∈ D.X, ad D.L ℝ v *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0)
    ((aux_sym_10768 s.1).aux_sym_8675 60) (aux_sym_5 (aux_sym_10768 s.1) _ 60) (aux_lem_13881 (aux_sym_10768 s.1) 60) ⟨D.y₀, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset o fun v o =>
      (Z D le_rfl _ (mem_connectedComponentIn D.mem) v (le_of_lt o)).imp fun x k => ⟨k.1, (k.2.2.1 x k.1).2 rfl, k.2.2.2⟩)⟩
  have : K.aux_sym_8737 ℚ (aux_sym_10768 s.1) q 65 := ⟨fun y => AuxNs924.aux_sym_8505 (a y.1) (aux_le_lem_7251 s.1 5 60)⟩
  obtain ⟨x, hx⟩ := h (aux_sym_8218 q) ((dist_self _).trans_le (by positivity))
  obtain ⟨⟨z, ⟨m, e, u⟩, a'⟩, -⟩ := aux_le_lem_6270 (β := aux_sym_3583 D.n ℝ) ((aux_sym_10768 s.1).aux_sym_8675 80) (aux_sym_5 (aux_sym_10768 s.1) _ 80) (S := fun x => x ∈ D.X ∧
    ad D.L ℝ (aux_sym_8218 q) *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ (aux_sym_8218 q) *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0) (aux_lem_13881 (aux_sym_10768 s.1) 80) hx
  replace a' := aux_lem_25768 a' (aux_le_lem_7251 s.1 5 80)
  replace l := (aux_sym_5 (aux_sym_10768 s.1) ((aux_sym_10768 s.1).aux_sym_326 (5 + 80) + 1) 86).trans l
  refine ⟨z, ⟨m, (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => (Complex.norm_real _).ge.trans
    ((AuxNs366.aux_sym_1298 _ _ (P.aux_sym_2284 Complex.ofRealHom (a' (i, ())))).1.trans (by exact_mod_cast l))⟩, aux_lem_25768 a' (Nat.le_of_succ_le l),
    Top.U.linear_map_iff_lem_11.2 fun φ ψ => ?_⟩
  have k : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, ad D.L ℝ (aux_sym_8218 x) *ᵥ z = 0 → ad D.L ℚ x *ᵥ (φ ∘ z) = 0 := fun φ x h => by
    rw [← eq_of_matrix_linear_map_lem_13, ← aux_eq_lem_11692, h, Top.U.aux_sym_1870]
  refine k ψ _ ?_
  rw [aux_eq_lem_10312, u _ ((aux_eq_lem_7051 _ _).trans ((congrArg aux_sym_8218 (k φ q e)).trans (funext fun _ => Rat.cast_zero))), neg_zero]
theorem aux_decl_411 (g : AuxStruct114 F) : aux_sym_3590 (aux_sym_8270 F) := fun _ R _ s l => aux_sym_8320 s ((aux_sym_4136 g (n := 99) (by omega) R).trans l)

end aux_sym_4729.aux_sym_3388.AuxNs3427
