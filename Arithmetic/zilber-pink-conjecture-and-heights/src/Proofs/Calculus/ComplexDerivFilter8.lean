import Proofs.MvPolynomial.MvpolyComplexDerivMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs2454
open Complex Metric Filter Topology Function Set
variable {a R : ℕ} {f : V a → ℂ} {x : ℂ} {B : ℝ} {y : V a} {j : Fin a}
  (d : DifferentiableOn ℂ f (aux_sym_6279 900 a)) (h : ∀ y ∈ aux_sym_6279 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ B)
include d h

theorem aux_sym_205 (j : Fin a) (k : ℤ) : IsClosed {y : aux_sym_6279 900 a | aux_sym_5701 fun t => f (update y.1 j t) * t ^ k} := by
  have e : {y : aux_sym_6279 900 a | aux_sym_5701 fun t => f (update y.1 j t) * t ^ k} =
      ⋂ t ∈ D, {y : aux_sym_6279 900 a | ‖(∏ i ∈ {j}ᶜ, y.1 i ^ R) * (f (update y.1 j t) * t ^ k)‖ ≤ B * 850 ^ (k - R)} := by
    refine Set.ext fun y => ⟨fun b => mem_iInter₂.2 fun t i => norm_le_of_complex_deriv_lem_3 d y.2 b _ (fun t i e => ?_) i, fun b =>
      aux_decl_679 (j := j) (R := R) (B := B * 850 ^ (k - R)) y.2 fun t i => (mem_iInter₂.1 b t i :)⟩
    rw [show t ^ k = t ^ R * t ^ (k - R) by rw [← zpow_natCast, ← zpow_add₀ (aux_sym_5355 i).1, add_sub_cancel], ← mul_assoc (f _), ← mul_assoc,
      norm_mul, norm_zpow, e]
    exact mul_le_mul_of_nonneg_right (aux_sym_110 h y.2 j i) (by positivity)
  rw [e]
  exact isClosed_biInter fun t i => isClosed_le (.norm (.mul (continuous_finset_prod _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).pow R) (.mul (d.continuousOn.comp_continuous
    (continuous_subtype_val.update j continuous_const) fun y => aux_sym_2698 y.2 j (aux_sym_5355 i)) continuous_const))) continuous_const
theorem aux_sym_4989 (z : ∀ y ∈ aux_sym_6279 900 a, f y ≠ 0) (h' : ∀ y ∈ aux_sym_6279 900 a, ‖(f y)⁻¹‖ * ∏ j, ‖y j‖ ^ R ≤ B) (j : Fin a) : ∃ k : ℤ, |k| ≤ R ∧
    ∀ y ∈ aux_sym_6279 900 a, (aux_sym_5701 fun t => f (update y j t) * t ^ (-k)) ∧ aux_sym_5701 fun t => (f (update y j t))⁻¹ * t ^ (- -k) := by
  let S := fun k : ℤ => {y : aux_sym_6279 900 a | (aux_sym_5701 fun t => f (update y.1 j t) * t ^ (-k)) ∧ aux_sym_5701 fun t => (f (update y.1 j t))⁻¹ * t ^ (- -k)}
  have z' := fun (y : aux_sym_6279 900 a) t (i : t ∈ D) => z _ (aux_sym_2698 y.2 j (aux_sym_5355 i))
  have o : ∀ y, ∃ k ∈ Icc (-R : ℤ) (-R + (R + R : ℕ)), y ∈ S k := fun y => aux_sym_61 (aux_decl_659 d y.2 j aux_sym_6682) (z' y) (R + R) (-R)
    (by simpa using aux_decl_679 (g := fun t => f (update y.1 j t) * t ^ R) y.2 fun t => aux_sym_110 h y.2 j)
    (by simpa using aux_decl_679 (g := fun t => (f (update y.1 j t))⁻¹ * t ^ R) y.2 fun t => aux_sym_110 (f := fun y => (f y)⁻¹) h' y.2 j)
  have c : ∀ k, IsClosed (S k) := fun k => (aux_sym_205 d h j (-k)).inter (aux_sym_205 (f := fun y => (f y)⁻¹) (d.inv z) h' j (- -k))
  obtain ⟨k, l, b⟩ := o ⟨1, fun _ => by simp⟩
  have e : (S k)ᶜ = ⋃ i ∈ Icc (-R : ℤ) (-R + (R + R : ℕ)) \ {k}, S i := Set.ext fun y => ⟨fun n =>
    let ⟨i, m, e⟩ := o y
    mem_iUnion₂.2 ⟨i, ⟨m, fun c => n ((congrArg S c).le e)⟩, e⟩, fun i n =>
    let ⟨_, m, e⟩ := mem_iUnion₂.1 i
    m.2 ((aux_lem_14609 (z' y) e.1 n.2).antisymm (aux_lem_14609 (z' y) n.1 e.2))⟩
  have u : S k = univ := IsClopen.eq_univ ⟨c k, isClosed_compl_iff.1 (by
    rw [e]; exact Finite.isClosed_biUnion ((finite_Icc _ _).subset fun _ m => m.1) fun i _ => c i)⟩ ⟨_, b⟩
  exact ⟨k, abs_le.2 ⟨l.1, by simpa using l.2⟩, fun y m => (u.ge (mem_univ ⟨y, m⟩) :)⟩
end aux_sym_4729.AuxNs475.AuxNs2454
