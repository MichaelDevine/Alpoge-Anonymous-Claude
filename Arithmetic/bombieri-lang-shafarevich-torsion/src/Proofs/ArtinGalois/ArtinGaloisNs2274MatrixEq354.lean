import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2274
open IntermediateField MatrixLinearNs2160.MatrixLinearNs718.J Set

theorem matrix_eq_lem_354 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {z : σ → K}
    (h : ∀ a b, D a (z b) = if a = b then 1 else 0) : IsDerivExistsPred14 D z = 1 := by
  have e : (Matrix.of fun a b => D a (z b)) = 1 := Matrix.ext fun a b => (h a b).trans Matrix.one_apply.symm
  unfold IsDerivExistsPred14
  rw [e, Matrix.det_one]

theorem artin_galois_prop_of_mvpoly_poly_lem_418 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) {k Ω R L L' τ κ I I' : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Field L] [Field L']
    [Algebra k Ω] [Algebra Ω R] [Algebra Ω L] [Algebra Ω L'] [Algebra k L] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {t : τ → Ω} {y : κ → R} {ι : I → R →ₐ[Ω] L} {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (fg : ArtinGaloisNs k L) (tb : IsTranscendenceBasis k (Z t y ι)) {m c l : ℕ} {b : Fin l → Ω} {g : L}
    (h : CoreArithmeticNs3170 k t y ι m c b g) : CoreArithmeticNs3170 k t y ι' m c b (α g) := by
  intro D' hD' O hO
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 k L fg _ _ tb).1
  have := hD.sum_exists_lem_6
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, IsDerivExistsPred14 D' (fun a => α (u (ε.symm a))) = α (IsDerivExistsPred14 D u) := by
    intro u
    have e1 : IsDerivExistsPred14 (D' ∘ ε) (α.restrictScalars k ∘ u) = IsDerivExistsPred14 D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : IsDerivExistsPred14 (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := matrix_eq_lem_354 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, matrix_det_eq_lem_118 (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  have ex : ∃ (u : τ ⊕ I × κ → L) (β a : L), (∀ i, α (u i) ∈ O) ∧ β ∈ insert 1 (range (algebraMap Ω L ∘ b)) ∧ α a ∈ O ∧
      a * (β ^ c * IsDerivExistsPred14 D u ^ m) = g := by
    rcases artin_galois_mem_lem_396 O hO.1 (α : L →+* L') with o | o
    · exact ⟨Z t y ι, 1, g, fun i => o _, mem_insert _ _, o _, by rw [matrix_eq_lem_354 hD.dual, one_pow, one_pow, mul_one, mul_one]⟩
    · obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
        show α.restrictScalars k (algebraMap k L a) ∈ O
        rw [AlgHom.commutes]
        exact hO.2 a⟩
      obtain ⟨β, m, -, eβ⟩ := val_exists_lem_122 (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
      beta_reduce at l
      rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
      obtain ⟨a, matrix_linear_eq_lem_13958⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
      exact ⟨u, β, a, hu, m, a.2, matrix_linear_eq_lem_13958⟩
  obtain ⟨u, β, a, hu, hβ, ha, rfl⟩ := ex
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact artin_galois_le_lem_100 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (val_le_lem_190 (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end UniformBounds.ArtinGaloisNs2274
