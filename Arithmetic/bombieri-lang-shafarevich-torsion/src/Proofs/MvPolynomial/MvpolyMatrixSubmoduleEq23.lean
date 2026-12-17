import Proofs.MvPolynomial.MvpolyMatrixSubmodule26
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Matrix.MatrixLinearMapComplexNeZero

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}

theorem aux_eq_lem_3515 {a : V (Fin g)} (h : a ∈ aux_sym_5109 g) : ∃ l, aux_sym_5846 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, aux_sym_6445.aux_eq_zero_lem_1117⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, aux_sym_6445.aux_lem_8507 l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [aux_sym_5846]⟩

theorem of_complex_lem_620 (A : V (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    AuxNs420 ((aux_sym_5109 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := aux_eq_lem_3515 ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i => k _ (((norm_le_pi_norm (aux_sym_5846 l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i => k _ (((norm_le_pi_norm (aux_sym_5846 l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, aux_sym_1305, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := eq_zero_of_linear_map_lem (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact aux_sym_1305 (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem complex_continuous_eq_lem_3 (h : aux_sym_4990 Ω) {l : V (Fin g)} (hl : l ∈ aux_sym_5109 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, aux_sym_7047 4 Ω (z + aux_sym_5201 Ω l) = c z • aux_sym_7047 4 Ω z := by
  obtain ⟨l, rfl⟩ := aux_eq_lem_3515 hl
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  refine ⟨fun z => (ex (((4 : ℕ) : ℂ) ^ 2 * (aux_sym_822 (P.symm z + aux_sym_5846 l).1 ⬝ᵥ P (P.symm z + aux_sym_5846 l))))⁻¹ *
    (ex (((4 : ℕ) : ℂ) ^ 2 * sym (P.symm z) (aux_sym_5846 l)) *
      ex (((4 : ℕ) : ℂ) ^ 2 * (aux_sym_822 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := complex_deriv_lem_148.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => ne_zero_of_complex_lem_37 _) ?_ <;>
      simp only [sym, aux_sym_822, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.aux_eq_lem_8871 (m := 4) (by decide) a l
    rw [h.aux_eq_lem_3278, h.aux_eq_lem_3278, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (ne_zero_of_complex_lem_37 _)]

theorem of_complex_lem_663 {T J : Type} [AddCommGroup T] {x : T → J → ℂ} (h : MvpolyEvalProdStruct2 2 x) (σ : RingAut ℂ) :
    MvpolyEvalProdStruct2 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end aux_sym_2950.T
