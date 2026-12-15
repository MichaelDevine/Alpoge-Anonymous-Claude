import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.ArtinGalois.CoreArithmeticNs2384ArtinGalois258
import Proofs.PolynomialRings.TMvpolyPolyEq
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790
variable {p : Fin 6 → ℂ × ℂ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {σ τ : RingAut ℂ}

theorem prime_spectrum_ideal_prop_lem (e : AlgebraicNumbers →+* ℂ) (g : RingAut AlgebraicNumbers) : ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact polynomial_rings_eq_lem_7044 e g

theorem schemes_curves_exists_lem_198 : Countable AlgebraicNumbers := Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgebraicNumbers).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem schemes_curves_mem_lem_426 {ι : Type} [Countable ι] (S₀ : Finset AlgebraicNumbers) (C : ι → Set (CoreArithmeticNs92 M))
    (h₁ : ∀ g : CoreArithmeticNs92 M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : CoreArithmeticNs92 M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset AlgebraicNumbers, ∀ g' : CoreArithmeticNs92 M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : CoreArithmeticNs92 M) (S : Finset AlgebraicNumbers), (∀ z ∈ S₀, g₀.1 z = z) ∧ ∀ g : CoreArithmeticNs92 M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := schemes_curves_exists_lem_198
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × AlgebraicNumbers)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : CoreArithmeticNs92 M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgebraicNumbers),
      ∃ y : {g : CoreArithmeticNs92 M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgebraicNumbers, x.2 ⊆ y.2 ∧ (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : CoreArithmeticNs92 M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 coreArithmeticDef_2204
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 using st
  let x : ℕ → {g : CoreArithmeticNs92 M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgebraicNumbers :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (linear_recurrence_eq_lem_228 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : AlgebraicNumbers => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have det_eq_lem_342 : ∀ a b c, ∃ g : RingAut AlgebraicNumbers, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : AlgebraicNumbers →+* AlgebraicNumbers := ⟨⟨⟨G, (det_eq_lem_342 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (det_eq_lem_342 a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (det_eq_lem_342 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (det_eq_lem_342 a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : CoreArithmeticNs92 M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have matrixLinearDef_936 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g matrixLinearDef_936
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine linear_recurrence_eq_lem_836 n (x n) g matrixLinearDef_936 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end SchemesCurvesNs286.T
