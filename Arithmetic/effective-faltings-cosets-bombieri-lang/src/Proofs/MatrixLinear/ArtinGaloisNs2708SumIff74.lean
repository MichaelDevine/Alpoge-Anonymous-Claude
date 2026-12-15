module
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2708
open Module

theorem sum_iff_lem_74 {F : Type} [Field F] {p g : ℕ} (A : Fin p → Fin g → F) :
    ∃ (m : ℕ) (e : Fin m → Fin g → F) (σ : Fin m → Fin g), (∀ s s', e s (σ s') = if s = s' then 1 else 0) ∧
      ∀ (M : Type) [Field M] [Algebra F M] (v : Fin g → M),
        (∀ i, ∑ b, algebraMap F M (A i b) * v b = 0) ↔ ∀ b, v b = ∑ s, v (σ s) * algebraMap F M (e s b) := by
  classical
  let N : Submodule F (Fin g → F) :=
    { carrier := {v | ∀ i, ∑ b, A i b * v b = 0}
      add_mem' := fun {v w} core_arithmetic_eq_lem_15176 hw i => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib, core_arithmetic_eq_lem_15176 i, hw i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c v core_arithmetic_eq_lem_15176 i => by
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul]
        rw [show ∑ b, A i b * (c * v b) = c * ∑ b, A i b * v b by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring, core_arithmetic_eq_lem_15176 i, mul_zero] }
  obtain ⟨m, e, σ, he, hδ, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs1930.submodule_exists_lem_8 N
  refine ⟨m, e, σ, hδ, fun M _ _ v => ⟨fun core_arithmetic_eq_lem_15176 => ?_, fun core_arithmetic_eq_lem_15176 i => ?_⟩⟩
  · let w : Fin g → M := fun b => v b - ∑ s, v (σ s) * algebraMap F M (e s b)
    have h_step_hyp_44916 : ∀ s i, ∑ b, A i b * e s b = 0 := fun s => he s
    have h_step_hyp_3576 : ∀ i, ∑ b, algebraMap F M (A i b) * w b = 0 := by
      intro i
      simp only [w, mul_sub, Finset.sum_sub_distrib, core_arithmetic_eq_lem_15176 i, zero_sub, neg_eq_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have h := congrArg (algebraMap F M) (h_step_hyp_44916 s i)
      rw [map_sum, map_zero] at h
      calc ∑ b, algebraMap F M (A i b) * (v (σ s) * algebraMap F M (e s b))
          = v (σ s) * ∑ b, algebraMap F M (A i b * e s b) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
        _ = 0 := by rw [h, mul_zero]
    have h_step_hyp_28086 : ∀ s, w (σ s) = 0 := by
      intro s
      have hs : ∑ s', v (σ s') * algebraMap F M (e s' (σ s)) = v (σ s) := by
        rw [Finset.sum_eq_single s (fun b _ hb => by rw [hδ, if_neg hb, map_zero, mul_zero]) (by simp),
          hδ, if_pos rfl, map_one, mul_one]
      simp only [w, hs, sub_self]
    let B := Basis.ofVectorSpace F M
    have hx : ∀ κ, (fun b => B.repr (w b) κ) = 0 := by
      intro κ
      have hmem : (fun b => B.repr (w b) κ) ∈ N := by
        intro i
        have h := congrArg (fun x => B.repr x κ) (h_step_hyp_3576 i)
        simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
          Pi.zero_apply] at h
        simpa only [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using h
      rw [mvpoly_poly_submodule_exists_lem_6 _ hmem]
      simp [h_step_hyp_28086]
    intro b
    have hw0 : w b = 0 := B.repr.injective (by
      ext κ
      simpa using congrFun (hx κ) b)
    exact sub_eq_zero.1 hw0
  · calc ∑ b, algebraMap F M (A i b) * v b
        = ∑ b, algebraMap F M (A i b) * ∑ s, v (σ s) * algebraMap F M (e s b) :=
          Finset.sum_congr rfl fun b _ => by rw [← core_arithmetic_eq_lem_15176 b]
      _ = ∑ s, v (σ s) * ∑ b, algebraMap F M (A i b * e s b) := by
          simp only [Finset.mul_sum, map_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := Finset.sum_eq_zero fun s _ => by rw [← map_sum, he s i, map_zero, mul_zero]

end Corollaries.LogCotangent.ArtinGaloisNs2708
