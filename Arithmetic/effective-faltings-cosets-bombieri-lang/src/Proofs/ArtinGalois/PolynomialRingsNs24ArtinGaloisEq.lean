import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Proofs.PolynomialRings.PolynomialRingsNs24PolynomialRingsEq

section

namespace ExplicitBounds.PolynomialRingsNs24

open Matrix

theorem artin_galois_eq_lem_4020 {A G Γ : Type} [AddCommGroup A] [AddCommGroup G] [Group Γ]
    {L : AddSubgroup A}
    (π : A →+ G) (hk : π.ker ≤ L) (α : Γ → G →+ G) (h1 : ∀ y, α 1 y = y)
    (hm : ∀ g g' y, α (g * g') y = α g (α g' y))
    (ex : ∀ g a, ∃ a', α g (π a) = π a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ Φ : Γ →* AddMonoid.End (A ⧸ L), ∀ g (a a' : A), α g (π a) = π a' → Φ g a = a' := by
  choose r r1 r2 using ex
  have k : ∀ {a a' : A}, π a = π a' → (a : A ⧸ L) = a' := fun e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (hk (by rw [AddMonoidHom.mem_ker, map_sub, e, sub_self]))
  let φ : Γ → AddMonoid.End (A ⧸ L) := fun g => QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun a => (r g a : A ⧸ L)) fun a b =>
      k (by rw [map_add, ← r1, ← r1, ← r1, map_add, map_add]))
    fun a ha => (QuotientAddGroup.eq_zero_iff _).2 (r2 g a ha)
  have e : ∀ g (a a' : A), α g (π a) = π a' → φ g a = a' :=
    fun g a a' h => k ((r1 g a).symm.trans h)
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun g g' => AddMonoidHom.ext fun y => ?_⟩, e⟩ <;>
    induction y using QuotientAddGroup.induction_on with | H a => ?_
  · exact e 1 a a (h1 _)
  · exact (e _ a _ (by rw [hm, r1, r1])).trans (e g _ _ (r1 g _)).symm

end ExplicitBounds.PolynomialRingsNs24

namespace ExplicitBounds.PolynomialRingsNs24

open Matrix MvPolynomial
section

theorem coprime_exists_lem_8 {r : ℕ} (A : ℕ) (hA : A ≠ 0) :
    ∃ k c, c.Coprime r ∧ A ∣ c * r ^ k := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h : A.Coprime r
    · exact ⟨0, A, h, by simp⟩
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_left A r
    have constantZero : B ≠ 0 := by rintro rfl; exact hA hB
    have : 1 < A.gcd r := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))
      (Ne.symm h)
    obtain ⟨k, c, h₁, h₂⟩ := ih B (by nlinarith [Nat.pos_of_ne_zero constantZero]) constantZero
    refine ⟨k + 1, c, h₁, ?_⟩
    rw [hB, pow_succ, ← mul_assoc, mul_comm (A.gcd r)]
    exact mul_dvd_mul h₂ (Nat.gcd_dvd_right A r)

end

end ExplicitBounds.PolynomialRingsNs24

end

section

section
open ExplicitBounds.AbelianVariety
namespace ExplicitBounds.PolynomialRingsNs24

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem artin_galois_eq_lem_2418 (e : artinGaloisDef_782 →+* ℂ) {K : artinGaloisDef_1604} {σ : RingAut ℂ}
    (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : primeDef_158 K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ artinGaloisDef_782 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ artinGaloisDef_782 := IsAlgClosure.isGalois ℚ artinGaloisDef_782
  let _ : Algebra artinGaloisDef_782 ℂ := e.toAlgebra
  have : IsScalarTower ℚ artinGaloisDef_782 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : artinGaloisDef_782 →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' artinGaloisDef_782 x) := fun x =>
    (ψ.restrictNormal_commutes artinGaloisDef_782 x).symm
  exact ⟨⟨(ψ.restrictNormal' artinGaloisDef_782).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem artin_galois_eq_lem_9052 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M artinGaloisDef_782)) = e.comp (algebraMap M artinGaloisDef_782) :=
  RingHom.ext fun z => hσ z z.2

end ExplicitBounds.PolynomialRingsNs24

end

namespace ExplicitBounds.PolynomialRingsNs24

open NumberField IntermediateField
section
variable (k : Type) [Field k] [NumberField k] [Algebra k artinGaloisDef_782]

theorem galois_eq_lem_6 : IsGalois k artinGaloisDef_782 := by
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k artinGaloisDef_782 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k artinGaloisDef_782

instance : SMulCommClass (artinGaloisDef_782 ≃ₐ[k] artinGaloisDef_782) (𝓞 k) (𝓞 artinGaloisDef_782) :=
  ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k artinGaloisDef_782 a * x) = algebraMap k artinGaloisDef_782 a * g x
  rw [map_mul, g.commutes])⟩

theorem artin_galois_prop_lem_2820 :
    Algebra.IsInvariant (𝓞 k) (𝓞 artinGaloisDef_782) (artinGaloisDef_782 ≃ₐ[k] artinGaloisDef_782) := ⟨fun x hx => by
  have := galois_eq_lem_6 k
  have h1 : (x : artinGaloisDef_782) ∈ (⊥ : IntermediateField k artinGaloisDef_782) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k artinGaloisDef_782).toIntAlgHom
      (algebraMap k artinGaloisDef_782).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k artinGaloisDef_782 q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem artin_galois_iff_of_ideal_prime_lem_4 (P Q : Ideal (𝓞 artinGaloisDef_782)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : artinGaloisDef_782 ≃ₐ[k] artinGaloisDef_782, ∀ x : 𝓞 artinGaloisDef_782, x ∈ Q ↔ g • x ∈ P := by
  have := galois_eq_lem_6 k
  have := artin_galois_prop_lem_2820 k
  let _ : TopologicalSpace (𝓞 artinGaloisDef_782) := ⊥
  have : DiscreteTopology (𝓞 artinGaloisDef_782) := ⟨rfl⟩
  have : ContinuousSMul (artinGaloisDef_782 ≃ₐ[k] artinGaloisDef_782) (𝓞 artinGaloisDef_782) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : artinGaloisDef_782) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := artinGaloisDef_782 ≃ₐ[k] artinGaloisDef_782) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

end

end ExplicitBounds.PolynomialRingsNs24

section
open ExplicitBounds.AbelianVariety
namespace ExplicitBounds.PolynomialRingsNs24

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {σ τ : RingAut ℂ}

theorem artin_galois_eq_lem_7670 (e : artinGaloisDef_782 →+* ℂ) (g : RingAut artinGaloisDef_782) :
    ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact polynomial_rings_eq_lem_3644 e g

theorem artin_galois_exists_lem_248 : Countable artinGaloisDef_782 :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ artinGaloisDef_782).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem artin_galois_mem_lem_878 {ι : Type} [Countable ι] (S₀ : Finset artinGaloisDef_782)
    (C : ι → Set (primeDef_158 M))
    (h₁ : ∀ g : primeDef_158 M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : primeDef_158 M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset artinGaloisDef_782,
      ∀ g' : primeDef_158 M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : primeDef_158 M) (S : Finset artinGaloisDef_782), (∀ z ∈ S₀, g₀.1 z = z) ∧
      ∀ g : primeDef_158 M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := artin_galois_exists_lem_248
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × artinGaloisDef_782)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : primeDef_158 M // ∀ z ∈ S₀, g.1 z = z} × Finset artinGaloisDef_782),
      ∃ y : {g : primeDef_158 M // ∀ z ∈ S₀, g.1 z = z} × Finset artinGaloisDef_782, x.2 ⊆ y.2 ∧
        (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : primeDef_158 M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 coreArithmeticDef_2204
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 using st
  let x : ℕ → {g : primeDef_158 M // ∀ z ∈ S₀, g.1 z = z} × Finset artinGaloisDef_782 :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (linear_recurrence_eq_lem_228 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : artinGaloisDef_782 => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have det_eq_lem_342 : ∀ a b c, ∃ g : RingAut artinGaloisDef_782, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : artinGaloisDef_782 →+* artinGaloisDef_782 :=
    ⟨⟨⟨G, (det_eq_lem_342 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (det_eq_lem_342 a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (det_eq_lem_342 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (det_eq_lem_342 a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : primeDef_158 M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have matrixLinearDef_936 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g matrixLinearDef_936
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine linear_recurrence_eq_lem_836 n (x n) g matrixLinearDef_936 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end ExplicitBounds.PolynomialRingsNs24

end

namespace ExplicitBounds.PolynomialRingsNs24

open Complex ComplexConjugate

variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
section

theorem artin_galois_exists_lem_536 (ι : artinGaloisDef_782 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ artinGaloisDef_782))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end

end ExplicitBounds.PolynomialRingsNs24

namespace ExplicitBounds.PolynomialRingsNs24

open Complex ComplexConjugate

theorem matrix_linear_exists_lem_1038 (e : artinGaloisDef_782 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, e y = x := by
  let _ : Algebra artinGaloisDef_782 ℂ := e.toAlgebra
  have : IsScalarTower ℚ artinGaloisDef_782 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral artinGaloisDef_782 x := (h.tower_top artinGaloisDef_782).isIntegral
  exact minpoly.mem_range_of_degree_eq_one artinGaloisDef_782 x
    (IsAlgClosed.degree_eq_one_of_irreducible artinGaloisDef_782 (minpoly.irreducible h1))

end ExplicitBounds.PolynomialRingsNs24

namespace ExplicitBounds.PolynomialRingsNs24

variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : artinGaloisDef_782 →+* Ω}
variable [IsAlgClosed Ω]

private theorem mvpoly_poly_eq_lem_814 [Algebra artinGaloisDef_782 Ω] {s : Set Ω}
    (hs : IsTranscendenceBasis artinGaloisDef_782 ((↑) : s → Ω))
    (τ : MvPolynomial s artinGaloisDef_782 ≃+* MvPolynomial s artinGaloisDef_782) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem artin_galois_eq_lem_8552 (e : artinGaloisDef_782 →+* Ω) (σ : RingAut artinGaloisDef_782) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis artinGaloisDef_782 Ω
  obtain ⟨ψ, h⟩ := mvpoly_poly_eq_lem_814 hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end ExplicitBounds.PolynomialRingsNs24

namespace ExplicitBounds.PolynomialRingsNs24

variable {p : ℕ} [Fact p.Prime]

theorem artin_galois_eq_lem_152 {Ω : Type} [Field Ω] [CharZero Ω]
    (e e' : artinGaloisDef_782 →+* Ω) :
    ∃ σ : RingAut artinGaloisDef_782, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ artinGaloisDef_782 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ artinGaloisDef_782 := IsAlgClosure.isGalois ℚ artinGaloisDef_782
  let _ : Algebra artinGaloisDef_782 Ω := e.toAlgebra
  have : IsScalarTower ℚ artinGaloisDef_782 Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' artinGaloisDef_782).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes artinGaloisDef_782 z⟩

end ExplicitBounds.PolynomialRingsNs24

end
