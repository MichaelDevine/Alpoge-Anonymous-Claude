import Proofs.ArtinGalois.FieldArtinGaloisIffPart3

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace MatrixLinearNs112
variable (D : MatrixLinearNs112 F K g)

def ring (ψ : K) : Subring K := (integralClosure (Algebra.adjoin D.O {ψ}) K).toSubring

theorem schemes_curves_iff_lem_180 {ψ f : K} : f ∈ D.ring ψ ↔ IsIntegral (Algebra.adjoin D.O {ψ}) f := Iff.rfl

theorem artin_galois_mem_lem_458 (ψ : K) : ψ ∈ D.ring ψ ∧ ∀ a : D.O, algebraMap F K a ∈ D.ring ψ :=
  ⟨isIntegral_algebraMap (x := (⟨ψ, Algebra.self_mem_adjoin_singleton _ _⟩ : Algebra.adjoin D.O {ψ})),
    fun a => isIntegral_algebraMap (x := algebraMap D.O (Algebra.adjoin D.O {ψ}) a)⟩

theorem artin_galois_mem_lem_880 {ψ : K} (P : ValuationSubring K) (hψ : ψ ∈ P) (hO : ∀ a : D.O, algebraMap F K a ∈ P) {f : K}
    (hf : f ∈ D.ring ψ) : f ∈ P := by
  have h : ∀ x ∈ Algebra.adjoin D.O {ψ}, x ∈ P := fun x hx => Algebra.adjoin_induction (by simpa) hO
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((D.schemes_curves_iff_lem_180.1 hf).map_of_comp_eq (T := P)
    ((Algebra.adjoin D.O {ψ}).val.toRingHom.codRestrict P fun x => h x x.2) (RingHom.id K) rfl)
  exact y.2

def IsTensorLiouvilleEqPred10 : D.ring D.φ.1 →+* D.V :=
  (D.ring D.φ.1).subtype.codRestrict D.V fun f => D.artin_galois_mem_lem_880 D.V D.φ.2 (fun a => (D.const a).2) f.2

@[simp] theorem artin_galois_eq_lem_6322 (f : D.ring D.φ.1) : (D.IsTensorLiouvilleEqPred10 f : K) = f := rfl

def zmodZmodDef : D.ring D.φ.1 →+* D.L := D.ρ.comp D.IsTensorLiouvilleEqPred10

theorem artin_galois_eq_lem_6004 (polynomial_rings_eq_lem_3886 : Regular2) : IsNoetherianRing (D.ring D.φ.1) := by
  have : Algebra.FiniteType D.O (Algebra.adjoin D.O {D.φ.1}) := .adjoin_of_finite (Set.finite_singleton _)
  have := Algebra.FiniteType.isNoetherianRing D.O (Algebra.adjoin D.O {D.φ.1})
  have := ((polynomial_rings_eq_lem_3886 F K g D).2.2.2 D.φ.1 (by simp)).1
  exact IsNoetherianRing.of_finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K)

theorem polynomial_rings_exists_of_ideal_prime_lem_8 (cl : ArtinGaloisNs8) (polynomial_rings_eq_lem_3886 : Regular2) (y : K) :
    ∃ a ∈ D.ring D.φ.1, ∃ b ∈ D.ring D.φ.1, b ≠ 0 ∧ y = a / b := by
  have clear {f : K} (hf : IsIntegral (Algebra.adjoin F {D.φ.1}) f) :
      ∃ e : D.O, algebraMap F K e ≠ 0 ∧ algebraMap F K e * f ∈ D.ring D.φ.1 := by
    obtain ⟨a, ha⟩ := (polynomial_rings_eq_lem_3886 F K g D).2.2.1 f
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := D.O) a
    have h0 : (q : F) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hq
    refine ⟨q, (map_ne_zero _).2 h0, (((polynomial_rings_eq_lem_3886 F K g D).2.2.2 D.φ.1 (by simp)).2 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
      .mul (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) q)) hf⟩⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, show q * (algebraMap D.O F p / algebraMap D.O F q) = p from
      mul_div_cancel₀ _ h0]
    exact (D.V.valuation_le_one_iff _).2 (D.const p).2
  obtain ⟨c, hc, h0, hy⟩ := (cl F K _ D.artin_galois_eq_lem_6188.1 D.artin_galois_eq_lem_6188.2).2.2.1 y
  obtain ⟨d, hd, hdc⟩ := clear (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {D.φ.1})))
  obtain ⟨e, he, h_step_hyp_43492⟩ := clear hy
  refine ⟨_, mul_mem ((D.artin_galois_mem_lem_458 _).2 d) h_step_hyp_43492, _, mul_mem ((D.artin_galois_mem_lem_458 _).2 e) hdc,
    mul_ne_zero he (mul_ne_zero hd h0), ?_⟩
  change y = _ / (_ * (_ * c))
  field_simp

theorem artin_galois_exists_lem_428 (cl : ArtinGaloisNs8) (polynomial_rings_eq_lem_3886 : Regular2) (on : CoreArithmeticEvalNs) :
    IsDedekindDomain D.zmodZmodDef.range ∧ ∀ y : D.L, ∃ a b, D.zmodZmodDef b ≠ 0 ∧ y = D.zmodZmodDef a / D.zmodZmodDef b := by
  have := (polynomial_rings_eq_lem_3886 F K g D).1
  obtain ⟨-, hD, hc, -⟩ := cl D.κ D.L _ D.artin_galois_finite_lem_16.1 D.artin_galois_finite_lem_16.2
  have h (y : D.L) : y ∈ D.zmodZmodDef.range ↔ IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y :=
    ⟨fun ⟨f, hf⟩ => (on F K g D y).2 ⟨D.IsTensorLiouvilleEqPred10 f, f.2, hf⟩, fun hy =>
      have ⟨f, hf, e⟩ := (on F K g D y).1 hy; ⟨⟨f, hf⟩, e⟩⟩
  refine ⟨?_, fun y => ?_⟩
  · rw [show D.zmodZmodDef.range = (integralClosure (Algebra.adjoin D.κ {D.ρ D.φ}) D.L).toSubring from Subring.ext h]
    exact hD
  · obtain ⟨c, hc, h0, hy⟩ := hc y
    obtain ⟨a, ha⟩ := (h _).2 hy
    obtain ⟨b, rfl⟩ := (h c).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin D.κ {D.ρ D.φ})))
    exact ⟨a, b, h0, by rw [ha, mul_div_cancel_left₀ _ h0]⟩

theorem ideal_eq_of_irred_lem_4 (polynomial_rings_eq_lem_3886 : Regular2) {π : D.O} (hπ : Irreducible π) :
    RingHom.ker D.zmodZmodDef = Ideal.span {⟨algebraMap F K π, (D.artin_galois_mem_lem_458 _).2 π⟩} := by
  have hk (a : D.O) : D.ρ (D.const a) = 0 ↔ π ∣ a := by
    rw [← D.artin_galois_eq_lem_10024, map_eq_zero, ← not_ne_iff, artin_galois_iff_of_surj_lem D.surj_eq_lem_54, ← Ideal.mem_span_singleton,
      ← hπ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine le_antisymm (fun f hf => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ((hk π).2 dvd_rfl))
  obtain ⟨-, h1, h2, h3⟩ := polynomial_rings_eq_lem_3886 F K g D
  have h3 := (h3 D.φ.1 (by simp)).2
  have hf := (h1 (D.IsTensorLiouvilleEqPred10 f)).1 hf
  obtain ⟨a, ha⟩ := h2 f
  rw [artin_galois_eq_lem_6322, ha] at hf
  have h_mem_hyp_1278 := (D.artin_galois_mem_lem_718 a).1 ((D.V.valuation_le_one_iff _).1 hf.le)
  obtain ⟨b, hb⟩ := (hk ⟨a, h_mem_hyp_1278⟩).1 ((h1 _).2 hf)
  obtain rfl : a = π * b := congrArg Subtype.val hb
  have h0 : (π : F) ≠ 0 := by simpa using hπ.ne_zero
  refine Ideal.mem_span_singleton'.2 ⟨⟨f * algebraMap F K (π : F)⁻¹, (h3 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
    .mul ((h3 _).1 f.2).2 (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) _))⟩⟩,
    Subtype.ext (by simp [h0])⟩
  rw [map_mul, ha, ← map_mul, ← map_mul, mul_comm (π : F), mul_inv_cancel_right₀ h0]
  exact (D.V.valuation_le_one_iff _).2 (D.const b).2

end MatrixLinearNs112

end Arithmetic2.MilnorWood.Field
