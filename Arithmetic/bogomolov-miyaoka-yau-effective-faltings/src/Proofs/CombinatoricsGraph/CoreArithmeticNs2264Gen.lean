import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

namespace CombinatoricsGraphNs728

variable {L : Type} [Field L] {S : MatrixLinearNs2202 L} (G : MatrixLinearNs34 S)

theorem gen (k : ℕ) (i i' : S.ι) (h : (G.σ ^ k) i = i') : ∃ φ : S.K i ≃ₐ[L] S.K i',
    (∀ f, (G.Φ ^ k) f i' = φ (f i)) ∧
      ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i', P.convex_measure_le_lem_14 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩⟩ := by
  induction k generalizing i' with
  | zero =>
    obtain rfl : i = i' := h
    exact ⟨.refl, fun _ => rfl, fun P => congrArg (Sigma.mk i) (Place.core_arithmetic_eq_lem_22752 (by ext a; rfl))⟩
  | succ k ih =>
    obtain ⟨φ, h1, h2⟩ := ih _ rfl
    rw [pow_succ', Equiv.Perm.mul_apply] at h
    subst h
    refine ⟨φ.trans (G.I.φ _), fun f => ?_, fun P => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply]
      exact (G.map _ _).trans (by rw [h1]; rfl)
    · rw [pow_succ', Equiv.Perm.mul_apply, h2, G.matrix_linear_le_of_matrix_lem_2]
      exact congrArg (Sigma.mk _) (Place.core_arithmetic_eq_lem_22752 (by ext a; rfl))

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 {k : ℕ} {i : S.ι} {φ ψ : S.K i ≃ₐ[L] S.K i} (h : G.ArtinGaloisNs1958 k i φ) (h' : ∀ f, (G.Φ ^ k) f i = ψ (f i)) :
    ψ = φ := AlgEquiv.ext fun y => by
  simpa using (h' (Pi.single i y)).symm.trans (h.2.1 (Pi.single i y))

end CombinatoricsGraphNs728

open CombinatoricsGraphNs728 in
theorem combinatorics_graph_eq_lem_3590 : IsMatrixLinearEqPred1580 := by
  intro hC hS hA L _ S G e ζ lam D
  obtain ⟨hd, hcu, -, h_norm_le_hyp_172, h_step_hyp_22738, -, hiso⟩ := hS L S
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := (hiso S G.I).2 fun β => by rw [← G.matrix_linear_le_of_matrix_lem_2, ← G.matrix_linear_le_of_matrix_lem_2, G.matrix_linear_eq_lem_3368]
  have core_arithmetic_le_of_matrix_zmod_lem : ∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.ArtinGaloisNs1958 k i φ := fun k i h =>
    have ⟨φ, h1, h2⟩ := gen G k i i h
    ⟨φ, h, h1, h2⟩
  have linear_recurrence_eq_lem_486 : G.σ ^ e = 1 := Equiv.ext fun i => by
    obtain ⟨φ, h, -⟩ := gen G e i _ rfl
    have := h (Pi.single i 1)
    rw [D.pow, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
    by_contra h'
    rw [Pi.single_eq_of_ne (show (G.σ ^ e) i ≠ i from h')] at this
    exact zero_ne_one this
  have linear_recurrence_eq_lem_844 : ∀ β, (G.π β ∈ S.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14) ∧ (G.π β ∈ S.coreArithmeticDef_324 ↔ β ∈ S.coreArithmeticDef_324) := fun β => by
    refine ⟨G.matrix_linear_le_of_matrix_lem_2 β ▸ n1 β, ?_⟩
    rw [MatrixLinearNs2202.coreArithmeticDef_324, mem_filter, mem_filter, G.matrix_linear_le_of_matrix_lem_2, n1, ← (polynomial_rings_not_lem_24 β.1).1]
    rfl
  have fst : ∀ β, (G.π β).1 = G.σ β.1 := fun β => by rw [G.matrix_linear_le_of_matrix_lem_2]; rfl
  have combinatoricsGraphDef_234 : ∀ (k : ℕ) β, (G.π ^ k) β ∈ S.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14 := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, (linear_recurrence_eq_lem_844 _).1, ih]
  have tensorPower : ∀ k i φ, G.ArtinGaloisNs1958 k i φ → ∀ m, G.ArtinGaloisNs1958 (k * m) i (φ ^ m) := fun k i φ h m => by
    obtain ⟨ψ, hψ⟩ := core_arithmetic_le_of_matrix_zmod_lem (k * m) i (by rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h.1 m)
    rwa [matrix_linear_eq_of_mvpoly_poly_lem_8 G hψ (ψ := φ ^ m) ?_]
    clear hψ
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun f => by rw [Nat.mul_succ, add_comm, pow_add, AlgEquiv.mul_apply, h.2.1, ih, pow_succ',
        AlgEquiv.mul_apply]
  refine ⟨linear_recurrence_eq_lem_486, Equiv.ext fun ⟨i, P⟩ => ?_, fun k β => ?_, linear_recurrence_eq_lem_844, fun β hβ => ?_, core_arithmetic_le_of_matrix_zmod_lem,
    fun k i φ h => ⟨fun ψ h' => matrix_linear_eq_of_mvpoly_poly_lem_8 G h h'.2.1, tensorPower k i φ h, fun hi => ?_⟩,
    fun h => AlgEquiv.ext fun f => funext fun i => (h i).2.1 f⟩
  · obtain ⟨φ, h⟩ := core_arithmetic_le_of_matrix_zmod_lem e i (by rw [linear_recurrence_eq_lem_486]; rfl)
    rw [h.2.2, ← matrix_linear_eq_of_mvpoly_poly_lem_8 G h (ψ := 1) fun f => by rw [D.pow]; rfl, ((hA L _ (S.X i)).1 P).1]
    rfl
  · induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [fst, ih.1, ih.2, G.matrix_linear_eq_lem_3368]
      exact ⟨rfl, rfl⟩
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (linear_recurrence_eq_lem_844 β).1.2 h1
    obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := h_norm_le_hyp_172 β h1 ((h_step_hyp_22738 D.val_fld_652 β h1).2 hβ).1
    obtain ⟨-, -, -, polynomial_rings_exists_lem_690⟩ := h_norm_le_hyp_172 _ h2 ((h_step_hyp_22738 D.val_fld_652 _ h2).2 ((linear_recurrence_eq_lem_844 β).2.2 hβ)).1
    have polynomial_rings_le_lem_1056 := (polynomial_rings_le_lem_1128 _ (S.artin_galois_ne_zero_lem_92.2 a1)).2 (.inr rfl)
    rcases (polynomial_rings_exists_lem_690 (S.matrix_linear_eq_lem_3368 (G.π (S.log_eventually_lem_8 β))) (S.artin_galois_ne_zero_lem_92.2 ((linear_recurrence_eq_lem_844 _).1.2 a1))).1
      (by rw [← G.matrix_linear_eq_lem_3368, ← G.matrix_linear_eq_lem_3368, fst, fst, polynomial_rings_le_lem_1056]) with h | h
    · exact (a2 (G.π.injective (S.inj_bij_eq_lem_2 h))).elim
    · exact (S.inj_bij_eq_lem_2 h).symm
  · have h1 := hd i
    have h2 : S.d i = 2 * genus L (S.K i) - 2 + (S.matrixLinearDef_696 i).deg_ne_lem := by
      rw [MatrixLinearNs2202.d, SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_2456]
    refine ⟨D.pos, D.prim, (matrix_linear_eq_of_mvpoly_poly_lem_8 G (tensorPower k i φ h e) fun f => ?_).symm, fun P => ?_, fun P => ?_, by omega, by omega,
      by omega⟩
    · rw [mul_comm, pow_mul, D.pow, one_pow]
      rfl
    · rw [hcu]
      split_ifs <;> simp
    · rw [hcu, hcu, ← h.2.2]
      simp only [combinatoricsGraphDef_234]

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
