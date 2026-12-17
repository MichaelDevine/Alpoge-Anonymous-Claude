import Proofs.Complex.RingHomAlgHomComplex
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.MvPolynomial.MvpolyPolyFinrankNeZero3
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2

namespace AuxNs4304.AuxNs98.AuxNs6242

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m g k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))}

theorem complex_eq_of_mvpoly_eval_lem_3 (Z : AuxNs6204 c u k)
    (period : ∀ l, Z.cover l = 0 → ∀ a, aux_sym_9001 Z (a + l) = ex (256 * sym a l) • aux_sym_9001 Z a)
    (aux_sym_5811 : ∀ i, aux_sym_8435 Z.Ω 256 fun a => aux_sym_9001 Z a i) (ne : ∀ a, (fun p => aux_sym_9001 Z a (.inl p)) ≠ 0)
    {v : auxDef_6468 g m → ℂ} (aux_sym_6589 : v ≠ 0)
    (h : ∀ P : MvPolynomial (auxDef_6468 g m) ℂ, (∀ a (c : ℂ), MvPolynomial.eval (c • aux_sym_9001 Z a) P = 0) →
      MvPolynomial.eval v P = 0) :
    ∃ (a : V (Fin g)) (c : ℂ), v = c • aux_sym_9001 Z a := by
  classical
  obtain ⟨R, hR⟩ := Z.aux_sym_5808.aux_lem_29120
  choose f hf e using aux_sym_5811
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin g → ℂ) → auxDef_6468 g m → ℂ, ∀ z i, ψ z i = f i z := ⟨_, fun _ _ => rfl⟩
  have h_step_36976 : Differentiable ℂ ψ := differentiable_pi.2 fun i => by
    simpa only [hψ] using hf i
  have value (a : V (Fin g)) :
      aux_sym_9001 Z a = ex (((256 : ℝ) : ℂ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Z.Ω a)) • ψ (R a) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hψ, hR]
    exact e i a
  have theta (z : Fin g → ℂ) (b : aux_sym_6119 (Fin g) 4) : ψ z (.inr b) = aux_sym_7047 4 Z.Ω ((4 : ℂ) • z) b := by
    obtain ⟨a, rfl⟩ := R.surjective z
    have h2 : aux_sym_317 4 Z.Ω (4 • a) =
        ex (((256 : ℝ) : ℂ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Z.Ω a)) • aux_sym_7047 4 Z.Ω ((4 : ℂ) • aux_sym_5201 Z.Ω a) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Z.aux_sym_5808.aux_eq_lem_3278, Prod.smul_fst, complex_eq_lem_32, complex_eq_lem_304]
      congr 2
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
    have h1 := congrFun (value a) (.inr b)
    rw [Pi.smul_apply, smul_eq_mul, aux_sym_9001, Sum.elim_inr, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hR] at h1
    exact (mul_left_cancel₀ (ne_zero_of_complex_lem_37 _) h1).symm
  have ne' (z : Fin g → ℂ) : ψ z ≠ 0 := by
    obtain ⟨a, rfl⟩ := R.surjective z
    intro h0
    refine ne a (funext fun p => ?_)
    have h1 := congrFun (value a) (.inl p)
    rw [h0, smul_zero] at h1
    exact h1
  obtain ⟨B, hB, cover⟩ := aux_sym_1701.compact_eq_lem_3 (n := Fin g)
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, ψ z = c • ψ w := by
    refine ⟨(fun x => R ((k : ℝ) • x)) '' B, hB.image (R.continuous.comp (continuous_const_smul _)),
      Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨a, rfl⟩ := R.surjective z
    obtain ⟨x, hx, l, hl⟩ := cover ((k : ℝ)⁻¹ • a)
    have ha : (k : ℝ) • x + k • aux_sym_5846 l = a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, ← hl, smul_inv_smul₀ k₀]
    have p := period (k • aux_sym_5846 l) (Z.exponent l) ((k : ℝ) • x)
    rw [ha, value, value, smul_smul, ← eq_inv_smul_iff₀ (ne_zero_of_complex_lem_37 _), smul_smul] at p
    exact ⟨_, ⟨x, hx, rfl⟩, _, p⟩
  have E := aux_lem_1779 Z.aux_sym_5808 (by decide : Even 4) four_ne_zero
  let π : (auxDef_6468 g m → ℂ) →L[ℂ] (aux_sym_6119 (Fin g) 4 → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : (fun z => π (ψ z)) = fun z => aux_sym_7047 4 Z.Ω ((4 : ℂ) • z) :=
    funext fun z => funext fun b => theta z b
  have aux_sym_8220 (z : Fin g → ℂ) (_ : z ∈ Set.univ) (t : Fin g → ℂ) (c : ℂ) (ht : fderiv ℂ ψ z t = c • ψ z) : t = 0 := by
    have d1 : HasFDerivAt (fun z => aux_sym_7047 4 Z.Ω ((4 : ℂ) • z))
        ((fderiv ℂ (aux_sym_7047 4 Z.Ω) ((4 : ℂ) • z)).comp ((4 : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
      (E.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (4 : ℂ))
    have d2 : HasFDerivAt (fun z => π (ψ z)) (π.comp (fderiv ℂ ψ z)) z :=
      π.hasFDerivAt.comp z (h_step_36976 z).hasFDerivAt
    rw [comp] at d2
    have d3 := DFunLike.congr_fun (d1.unique d2) t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ht, map_smul] at d3
    have h4 := E.complex_fld_17 ((4 : ℂ) • z) ((4 : ℂ) • t) c (by
      rw [map_smul, d3]
      exact congrArg (c • ·) (congrFun comp z))
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have cone : Cone Set.univ ψ := ⟨isOpen_univ, isPreconnected_univ,
    complex_of_deriv_lem_4 isOpen_univ h_step_36976.differentiableOn, fun z _ => ne' z, compact, aux_sym_8220⟩
  obtain ⟨z, -, c, hc⟩ := cone.aux_sym_4807 aux_sym_6589 fun P hP => h P fun a c => by
    rw [value, smul_smul]
    exact hP _ trivial _
  obtain ⟨a, rfl⟩ := R.surjective z
  refine ⟨a, c * (ex (((256 : ℝ) : ℂ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Z.Ω a)))⁻¹, ?_⟩
  rw [hc, value, smul_smul, mul_assoc, inv_mul_cancel₀ (ne_zero_of_complex_lem_37 _), mul_one]

end AuxNs4304.AuxNs98.AuxNs6242
