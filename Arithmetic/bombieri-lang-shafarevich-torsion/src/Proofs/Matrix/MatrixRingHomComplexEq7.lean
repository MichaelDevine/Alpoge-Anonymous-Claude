import Proofs.Computability.PrimeComputableFinset
import Proofs.Galois.GaloisAlgHomPrime
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq14
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944
variable {p : Fin 6 → ℂ × ℂ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {σ τ : RingAut ℂ}

theorem aux_lem_5192 (e : aux_sym_4014 →+* ℂ) (g : RingAut aux_sym_4014) : ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact complex_eq_of_ring_hom_lem_21 e g

theorem aux_lem_20802 : Countable aux_sym_4014 := Set.countable_univ_iff.1 ((Algebraic.countable ℚ aux_sym_4014).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem aux_lem_32623 {ι : Type} [Countable ι] (S₀ : Finset aux_sym_4014) (C : ι → Set (AuxNs181 M))
    (h₁ : ∀ g : AuxNs181 M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : AuxNs181 M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset aux_sym_4014, ∀ g' : AuxNs181 M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : AuxNs181 M) (S : Finset aux_sym_4014), (∀ z ∈ S₀, g₀.1 z = z) ∧ ∀ g : AuxNs181 M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := aux_lem_20802
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × aux_sym_4014)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : AuxNs181 M // ∀ z ∈ S₀, g.1 z = z} × Finset aux_sym_4014),
      ∃ y : {g : AuxNs181 M // ∀ z ∈ S₀, g.1 z = z} × Finset aux_sym_4014, x.2 ⊆ y.2 ∧ (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : AuxNs181 M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, aux_sym_8244⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 aux_sym_8244
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 aux_sym_2616 aux_sym_9157 using st
  let x : ℕ → {g : AuxNs181 M // ∀ z ∈ S₀, g.1 z = z} × Finset aux_sym_4014 :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (aux_sym_2616 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : aux_sym_4014 => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have aux_sym_9805 : ∀ a b c, ∃ g : RingAut aux_sym_4014, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : aux_sym_4014 →+* aux_sym_4014 := ⟨⟨⟨G, (aux_sym_9805 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (aux_sym_9805 a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (aux_sym_9805 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (aux_sym_9805 a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : AuxNs181 M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have aux_sym_6713 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g aux_sym_6713
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine aux_sym_9157 n (x n) g aux_sym_6713 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end aux_sym_2950.T
