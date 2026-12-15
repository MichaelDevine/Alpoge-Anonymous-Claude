import Proofs.PolynomialRings.PolynomialRingsNs1080Abs184
import Proofs.PolynomialRings.PolynomialRingsNs502ConvexMeasureExists
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs502
open MvPolynomial PrimeSpectrum Topology Set
def IsWittSubspaceLtPred2 {α : Type} [Zero α] {m : ℕ} (y : Fin m → α) (i : ℕ) : α := if h : i < m then y ⟨i, h⟩ else 0
theorem mvpoly_poly_eq_lem_2216 {K : Type} [Field K] {m : ℕ} (e : ℕ → K) (y : Fin m → K) :
    (eval₂Hom (ev e) y).comp (ev (absDef_184 (fun i => C (X i)) (IsWittSubspaceLtPred2 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) = ev (absDef_184 e (IsWittSubspaceLtPred2 y)) := by
  rw [mvpoly_poly_exists_lem_188]
  refine congrArg ev (_root_.funext fun n => ?_)
  simp only [Function.comp_apply, absDef_184, IsWittSubspaceLtPred2]
  split_ifs
  · rw [eval₂Hom_C, ideal_eq_lem_354]
  · rw [eval₂Hom_X']
  · rw [map_zero]
theorem convex_measure_le_lem_46 (φ : ArtinGaloisNs1316) : ∀ n, ∃ s, IsConstructible s ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K), φ.IsSaturated K n e ↔ IsConvexMeasureExistsPred2 (ev e) ∈ s := by
  induction φ with
  | add => exact fun _ => ⟨_, matrix_linear_eq_zero_lem_292 (X 0 + X 1 - X 2), fun K _ _ e => show e 0 + e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_add, ideal_eq_lem_354, ideal_eq_lem_354, ideal_eq_lem_354, sub_eq_zero]⟩
  | mul => exact fun _ => ⟨_, matrix_linear_eq_zero_lem_292 (X 0 * X 1 - X 2), fun K _ _ e => show e 0 * e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_mul, ideal_eq_lem_354, ideal_eq_lem_354, ideal_eq_lem_354, sub_eq_zero]⟩
  | one => exact fun _ => ⟨_, matrix_linear_eq_zero_lem_292 (X 0 - 1), fun K _ _ e => show e 0 = 1 ↔ ev e _ = 0 by rw [map_sub, map_one, ideal_eq_lem_354, sub_eq_zero]⟩
  | not φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    exact ⟨sᶜ, hs.compl, fun K _ _ e => not_congr (h K e)⟩
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨s', hs', h'⟩ := ih' n
    exact ⟨s ∩ s', hs.inter hs', fun K _ _ e => and_congr (h K e) (h' K e)⟩
  | ex φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨T, rfl⟩ := polynomial_rings_exists_of_prime_lem_12 hs
    obtain ⟨m, hm⟩ := matrix_linear_eq_of_finrank_lem T
    refine ⟨_, mvpoly_poly_exists_lem_284 (polynomial_rings_eq_of_prime_lem_10 (ev (absDef_184 (fun i => C (X i)) (IsWittSubspaceLtPred2 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) hs), fun K _ _ e => ⟨fun ⟨e', h'⟩ => ?_, ?_⟩⟩
    · refine ⟨IsConvexMeasureExistsPred2 (eval₂Hom (ev e) fun i : Fin m => e' i), ?_, ?_⟩
      · rw [mem_preimage, prime_eq_lem_266, mvpoly_poly_eq_lem_2216]
        refine hm K _ _ (fun i hi => ?_) ((h K _).1 h')
        have : i / 2 < m := (Nat.div_le_self i 2).trans_lt hi
        simp only [absDef_184, IsWittSubspaceLtPred2, this, dite_true]
      · rw [prime_eq_lem_266]
        exact congrArg IsConvexMeasureExistsPred2 (RingHom.ext fun r => eval₂Hom_C _ _ r)
    · rintro ⟨q, ⟨t, ht, h1, h2⟩, hq⟩
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := abs_le_lem_6 (ev e) q hq h2
      exact ⟨IsWittSubspaceLtPred2 y, (h K _).2 ⟨t, ht, fun p hp => (RingHom.congr_fun (mvpoly_poly_eq_lem_2216 e y) p).symm.trans (core_arithmetic_le_lem_1694 _ (h1 p hp)), fun z => y2 ((RingHom.congr_fun (mvpoly_poly_eq_lem_2216 e y) _).trans z)⟩⟩
  | all φ ih =>
    intro n
    choose s hs h using ih
    exact ⟨_, IsConstructible.biInter (finite_Iio n.unpair.2) fun i _ => hs (Nat.pair n.unpair.1 i), fun K _ _ e =>
      (forall₂_congr fun i _ => h _ K e).trans mem_iInter₂.symm⟩
  | core_arithmetic_eq_lem_22754 f r _ _ φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih (f n)
    refine ⟨_, polynomial_rings_eq_of_prime_lem_10 (ev fun i => X (r n i)) hs, fun K _ _ e => (h K _).trans ?_⟩
    rw [mem_preimage, prime_eq_lem_266, mvpoly_poly_exists_lem_188, show (ev e ∘ fun i => X (r n i)) = fun i => e (r n i) from _root_.funext fun i => ideal_eq_lem_354 e _]

theorem polynomial_rings_eq_lem_5644 : PolynomialRingsNs1080.IsMvpolyPolyIffPred26 := fun φ n => by
  obtain ⟨s, hs, h⟩ := convex_measure_le_lem_46 φ n
  obtain ⟨T, rfl⟩ := polynomial_rings_exists_of_prime_lem_12 hs
  exact ⟨T, h⟩
end PolynomialRingsNs1080.PolynomialRingsNs502
