import Proofs.CombinatoricsGraph.EffectiveFormAbsLe322
import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510

namespace Arithmetic2.AllDegreesForm
open E E.CoreArithmeticNs3956 V.EffectiveForm NumberField Module
open AbcStatement (tower)

section
variable {B : ℕ → ℕ} (hB : ∀ j, B j ≤ tower 8 (j + 180))
include hB

theorem polynomial_rings_le_lem_196 (k : ℕ) : Below 6 (k + 20) 170 (WittSubspaceNs612.ExplicitInequalities.baseBound B k) := by
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → Below h (k + 20) 0 j := fun hj =>
    core_arithmetic_le_lem_2822 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), B j ≤ 2 ^ 2 ^ tower 6 (k + 20 + 160) := fun j hj =>
    (hB j).trans (core_arithmetic_le_lem_5722 8 (by have := Finset.mem_range.1 hj; omega))
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have mvpoly_poly_tot_deg_le_lem_206 : Below 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show Below 6 (k + 20) 160 (2 ^ 2 ^ tower 6 (k + 20 + 160)) from le_rfl)).core_arithmetic_le_lem_78 hsum
  exact ((((small le_rfl).core_arithmetic_eq_lem_310 (small (h := 5) le_rfl))).add mvpoly_poly_tot_deg_le_lem_206).mono (by decide)

theorem polynomial_rings_le_lem_1692 (g : ℕ) : WittSubspaceNs612.ExplicitInequalities.vojtaBound B g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  refine (abs_le_lem_224 (fun k => ?_) 7 g).trans (abs_le_lem_322 11 5 g)
  refine le_trans (polynomial_rings_le_lem_196 hB k) (le_trans (abs_le_lem_2360 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := combinatorics_graph_le_lem_2290 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega
end

theorem WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs2120.mono {G G' : ℕ → ℕ} (h : WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs2120 G) (le : ∀ g, G g ≤ G' g) :
    WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs2120 G' := by
  have bounded : ∀ {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}, Bounded2 (G g) H → Bounded2 (G' g) H := fun hH =>
    ⟨hH.1.trans (le _), hH.2.trans (Nat.pow_le_pow_right two_pos (le _))⟩
  have IsSumPrimeExistsPred2 : ∀ {σ F : Type} [CommRing F] {g : ℕ} {t : σ → F}, Exceptional (G g) t → Exceptional (G' g) t :=
    fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, bounded hH, h₁⟩
  have monoAbsDef : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], artinGaloisDef_10 (G g) F ≤ artinGaloisDef_10 (G' g) F :=
    fun g F _ _ => (core_arithmetic_eq_lem_22296 F).2.1 _ _ (le g)
  have rel : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) * artinGaloisDef_10 (G g) F ≤ finrank ℚ F * artinGaloisDef_10 (G' g) F :=
    fun g F _ _ => mul_le_mul_of_nonneg_left (monoAbsDef g F) (Nat.cast_nonneg _)
  obtain ⟨frames, matrix_linear_dvd_of_ideal_prime_lem, sum_eq_lem_2612, ideal_det_eq_lem_2, core_arithmetic_eq_of_log_lem_2⟩ := h
  refine ⟨fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ x v h₃ => ?_, fun g σ ν B _ _ _ _ _ _ β ρ h₁ h₂ F _ _ x v h₃ => ?_,
    fun g n h₁ F _ _ x => ?_, fun g n N Φ h₁ h₂ h₃ h₄ F _ _ x h₅ h₆ => ?_,
    fun g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F _ _ y h₅ => ?_⟩
  · exact (frames g σ ν ρ h₁ h₂ F x v h₃).imp IsSumPrimeExistsPred2 fun h a b ha hb => (h a b ha hb).trans (add_le_add le_rfl (rel g F))
  · exact (matrix_linear_dvd_of_ideal_prime_lem g σ ν B β ρ h₁ h₂ F x v h₃).imp
      (fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, ⟨hH.1, hH.2.1.trans (le g), fun α => (hH.2.2 α).trans (le g)⟩, h₁⟩)
      fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (sum_eq_lem_2612 g n h₁ F x).imp IsSumPrimeExistsPred2 fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (ideal_det_eq_lem_2 g n N Φ h₁ h₂ h₃ h₄ F x h₅ h₆).imp
      (fun ⟨H, k, h₀, hk, hH, h₁⟩ => ⟨H, k, h₀, hk, bounded hH, h₁⟩) fun h => h.trans (rel g F)
  · exact (core_arithmetic_eq_of_log_lem_2 g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F y h₅).imp IsSumPrimeExistsPred2 fun h => h.trans (add_le_add le_rfl (monoAbsDef g F))

end Arithmetic2.AllDegreesForm
