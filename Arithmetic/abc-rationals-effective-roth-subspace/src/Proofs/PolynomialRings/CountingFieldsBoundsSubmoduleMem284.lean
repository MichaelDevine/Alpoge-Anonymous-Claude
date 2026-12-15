import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1646

def submodule_mem_lem_284 (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem mono_le_lem_92 : Monotone submodule_mem_lem_284 := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem core_arithmetic_le_lem_2240 (g : ℕ) : g ≤ submodule_mem_lem_284 g := by
  unfold submodule_mem_lem_284
  nlinarith

theorem abs_le_lem_574 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : submodule_mem_lem_284 b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold submodule_mem_lem_284
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem polynomial_rings_le_lem_1432 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {k g : ℕ} (hk : k ≤ g) :
    submodule_mem_lem_284^[k] g ≤ jump G g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => le_trans (core_arithmetic_le_lem_2240 b) (abs_le_lem_574 hG b)
  have h_step_hyp_53004 : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 99 g)
  calc submodule_mem_lem_284^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le mono_le_lem_92 (abs_le_lem_574 hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 h_step_hyp_53004 g
    _ = jump G g := rfl

theorem prod_prop_lem_40 {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_436 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) (roots : MatrixLinearNs188.IsMvpolyPolyProdExistsPred8) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → Bounded2 g H →
      ∃ R : MvPolynomial τ ℤ, Bounded2 (submodule_mem_lem_284^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = MatrixLinearNs188.coeffDef_2 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : Bounded2 (submodule_mem_lem_284 g) R₁ :=
      (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, core_arithmetic_eq_lem_15176⟩ := ih (submodule_mem_lem_284 g) d τ u R₁ (by have := core_arithmetic_le_lem_2240 g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [core_arithmetic_eq_lem_15176 A z y hy, prod_prop_lem_40]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end PolynomialRingsNs1646

theorem polynomial_rings_eq_lem_2302 : MatrixLinearNs188.PolynomialRingsNs1646 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 roots G G' matrix_eq_zero_lem_168 g d k τ u H hdk hH
  obtain ⟨R, hR, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs1646.polynomial_rings_prop_of_mvpoly_poly_lem_436 witt_subspace_eq_of_mvpoly_poly_lem_350 roots k g d τ u H hdk hH
  refine ⟨R, (witt_subspace_eq_of_mvpoly_poly_lem_350 τ τ _ _ R R).1 ?_ hR, core_arithmetic_eq_lem_15176⟩
  calc PolynomialRingsNs1646.submodule_mem_lem_284^[k] g ≤ jump G g :=
        PolynomialRingsNs1646.polynomial_rings_le_lem_1432 matrix_eq_zero_lem_168.1 (by omega)
    _ ≤ G' g := matrix_eq_zero_lem_168.2 g

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
