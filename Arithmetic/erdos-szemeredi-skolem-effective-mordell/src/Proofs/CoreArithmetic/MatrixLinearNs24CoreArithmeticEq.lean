module
public import Proofs.MatrixLinear.MatrixLinearNs24MvpolyPolyIdeal

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

theorem core_arithmetic_eq_lem_13046 : IsMatrixLinearExistsPred204 := by
  intro B S R K _ _ _ _ _ _ _ _ _ _ _ _ D
  have h := Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)
  let L : K →ₗ[R] K := h.lift ((Algebra.linearMap S K).restrictScalars B ∘ₗ D.toLinearMap)
  have hL (v : S) : L (algebraMap S K v) = algebraMap S K (D v) := h.lift_eq _ v
  have hmul (x y : K) : L (x * y) = x * L y + y * L x := by
    induction x using h.inductionOn with
    | tmul m =>
      induction y using h.inductionOn with
      | tmul n =>
        simp only [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', ← map_mul, hL,
          Derivation.leibniz, smul_eq_mul, map_add]
      | smul r y ih =>
        rw [mul_smul_comm, L.map_smul, L.map_smul, ih]
        simp only [Algebra.smul_def]
        ring
      | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂]; ring
    | smul r x ih =>
      rw [smul_mul_assoc, L.map_smul, L.map_smul, ih]
      simp only [Algebra.smul_def]
      ring
    | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂]; ring
  let D' : Derivation R K K := Derivation.mk' L fun x y => by simp only [smul_eq_mul, hmul]
  refine ⟨D', hL, fun s hs z hz => ?_⟩
  have himage : Algebra.adjoin B s ≤ ((Algebra.adjoin R (algebraMap S K '' s)).restrictScalars
      B).comap (IsScalarTower.toAlgHom B S K) :=
    Algebra.adjoin_le fun v core_arithmetic_eq_lem_15176 => Algebra.subset_adjoin ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem _ core_arithmetic_eq_lem_15176 =>
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := core_arithmetic_eq_lem_15176
    exact (hL v).symm ▸ himage (hs v core_arithmetic_eq_lem_15176)
  | algebraMap r => rw [D'.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul x y hx hy h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx h₂) (mul_mem hy h₁)

end Arithmetic2.AbelianHeights.MatrixLinearNs24
