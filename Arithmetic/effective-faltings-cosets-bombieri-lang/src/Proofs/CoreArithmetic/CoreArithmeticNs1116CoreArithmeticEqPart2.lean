module
public import Proofs.CoreArithmetic.CoreArithmeticNs1116CoreArithmeticEq

@[expose] public section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs1116
open SchemesCurvesPointsNs Arithmetic2.V.SchemeSetting

private theorem core_arithmetic_eq_lem_204 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, core_arithmetic_eq_lem_222 hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

theorem CoreArithmeticStruct196 (hL : WittSubspaceNs188) (hB : PolynomialRingsStruct262) {k : Type} [Field k] [NumberField k]
    {V : SchemesCurvesPointsNs k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : MvpolyPolyIdealStruct80 U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, PolynomialRingsNs314 y g) (hgh : ∀ y ∈ U.1, PolynomialRingsNs314 y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F), P.pt ∈ U.1 →
      PolynomialRingsNs314 P.pt h → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value_2 g) →
        w.norm (P.value_2 h) ≤ w.bound N' := by
  have h_mem_hyp_1034 : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) h_mem_hyp_1034 N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh h_eq_hyp_1834 h_le_hyp_15442 => ?_⟩
  have hreg : ∀ j, PolynomialRingsNs314 P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg h_eq_hyp_1834).2
  have h_step_hyp_13988 : PolynomialRingsNs314 P.pt g := hg _ hP
  rw [P.core_arithmetic_ne_zero_lem_250 ((localRing P.pt).pow_mem h_step_hyp_13988 e) hh, core_arithmetic_eq_lem_20810 P h_step_hyp_13988] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, core_arithmetic_eq_lem_204 hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, abs_prod_le_lem_16 hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have matrix_linear_le_lem_796 : 1 ≤ w.bound M ^ e * w.norm (P.value_2 g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ h_le_hyp_15442
  calc w.norm (P.value_2 h) ≤ w.bound M ^ e * w.norm (P.value_2 g) ^ e * w.norm (P.value_2 h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 matrix_linear_le_lem_796
    _ = w.bound M ^ e * (w.norm (P.value_2 g) ^ e * w.norm (P.value_2 h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _

end Arithmetic2.CompleteVarieties.CoreArithmeticNs1116
