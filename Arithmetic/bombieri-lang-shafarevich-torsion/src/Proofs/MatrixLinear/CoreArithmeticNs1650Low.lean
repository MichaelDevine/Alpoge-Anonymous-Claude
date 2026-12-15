import Proofs.MatrixLinear.CoreArithmeticNs3620MatrixLinearNs372
import Proofs.CoreArithmetic.CoreArithmeticNs1650CoreArithmeticLt

open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620
open ArtinGaloisNs790 hiding AlgebraicNumbers
open ArtinGaloisNs970 (AlgebraicNumbers)
open scoped InnerProductSpace
noncomputable section
namespace CoreArithmeticNs1650

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgClosureLoc10} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem MatrixLinearNs1312.low {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)} {l : ℕ} {L : AddSubgroup (PolynomialRingsStruct384 n)}
    (h : MatrixLinearNs1312 Φ l L) {a : PolynomialRingsStruct384 n} (ha : a ∈ MatrixLinearNs2444 n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := sum_eq_zero_lem_48 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change IsMatrixLinearEqPred1756 n _ _ = IsMatrixLinearEqPred1756 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem MatrixLinearNs1312.MatrixLinearStruct10 {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)} {l : ℕ} {L : AddSubgroup (PolynomialRingsStruct384 n)}
    (h : MatrixLinearNs1312 Φ l L) : ∃ T : PolynomialRingsStruct384 n ≃ₗ[ℚ] PolynomialRingsStruct384 n,
      (∀ a b, IsMatrixSumEqPred2 (T a) (T b) = IsMatrixSumEqPred2 a b) ∧ ∀ a, T a ∈ L ↔ a ∈ MatrixLinearNs2444 n := by
  have hl := h.ne
  have convexMeasureDef_642 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ MatrixLinearNs2444 n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := MatrixLinearStruct54 (β := IsMatrixLinearEqPred1756 n) (Λ := L) matrix_linear_iff_lem_1260 (fun x hx =>
    matrix_linear_eq_zero_lem_1650 (matrixLinearDef_834 n) fun i => by
      have := hx _ (m _ (matrix_linear_exists_lem_1404 i))
      rw [map_nsmul, matrix_linear_iff_lem_1260] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (matrixLinearDef_834 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ convexMeasureDef_642, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (matrix_linear_exists_lem_1404 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.propIndicator matrix_linear_iff_lem_1260) sp
  have c := Fintype.card_congr ((matrixLinearDef_834 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (matrixLinearDef_834 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (matrixLinearDef_834 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (matrixLinearDef_834 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (IsMatrixLinearEqPred1756 n).comp T T = IsMatrixLinearEqPred1756 n := LinearMap.BilinForm.ext_basis (matrixLinearDef_834 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.sumDef_606]
      simp [IsMatrixLinearEqPred1756, matrixLinearDef_834, IsMatrixSumEqPred2]
    · rw [t1, t2, G.matrixMatrixDef_198]
      simp [IsMatrixLinearEqPred1756, matrixLinearDef_834, IsMatrixSumEqPred2, Pi.single_apply, eq_comm]
    · rw [t2, t1, matrix_linear_iff_lem_1260, G.matrixMatrixDef_198]
      simp [IsMatrixLinearEqPred1756, matrixLinearDef_834, IsMatrixSumEqPred2, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.polynomial_rings_eq_lem_2610]
      simp [IsMatrixLinearEqPred1756, matrixLinearDef_834, IsMatrixSumEqPred2])
  replace k : ∀ a b, IsMatrixSumEqPred2 (T a) (T b) = IsMatrixSumEqPred2 a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => matrix_linear_mem_lem_2572.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [abs_lt_lem_164, Sum.elim_inl, ← (matrix_linear_eq_lem_9466 a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (matrix_linear_eq_lem_9466 a i).2] at hz
      exact ⟨-z, by rw [abs_lt_lem_164, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (matrixLinearDef_834 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := matrix_linear_mem_lem_2572.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end CoreArithmeticNs1650

end
