import Proofs.Galois.GaloisNumberFieldMvpoly13
import Proofs.Galois.GaloisNumberFieldLog

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open NumberField IsDedekindDomain

def galoisNumberFieldAlgHomDef_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : numberFieldDef_206 L) (q : ℕ),
    auxDef_100 w q → Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ, algHomSubgroupDef w γ

def galoisNumberFieldAlgHomDef_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : numberFieldDef_206 L) (P : numberFieldDef_206 F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), auxDef_100 w q →
        algHomSubgroupDef w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) →
    ∀ y : F, (γ ^ (aux_sym_5622 P (q : F)).toNat) (σ y) = σ y

def galoisNumberFieldMatrixDef_3 : Prop :=
  AuxNs2868.galoisNumberFieldDef_3 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : numberFieldDef_206 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L)
      (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
      AuxNs4317 ζ x g → auxDef_100 w q → d < q → algHomSubgroupDef w γ → aux_decl_536 ζ x γ π →
      (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
      ∃ H : Fin s → AuxNs323 d, (∀ a, (H a).perm = π ∧ (H a).auxDef_3529) ∧ aux_sym_343 ζ x g H ≠ 0 ∧
        ∑ a, (auxDef_2750 (aux_sym_4704 w q) (x (A a)) -
            if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then
              1 - 1 / (e (A a) : ℝ)
            else 1)
          ≤ aux_sym_4704 w q (Matrix.of
              fun a => g (A a)).det - aux_sym_4704 w q (aux_sym_343 ζ x g H) -
            auxDef_5966 ζ x w H

def numberFieldMatrixDetDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (aux_sym_1303 : AbsoluteValue L ℝ),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → AuxNs323 d, (∀ a, (H a).perm = 1 ∧ (H a).auxDef_3529) ∧ aux_sym_343 ζ x g H ≠ 0 ∧
      ∑ a, auxDef_2750 (fun y => -Real.log (aux_sym_1303 y)) (x (A a)) -
          s * (Real.log 2 - Real.log (aux_sym_1303 ((d.factorial : ℕ) : L)))
        ≤ -Real.log (aux_sym_1303 (Matrix.of fun a => g (A a)).det) + Real.log (aux_sym_1303 (aux_sym_343 ζ x g H))

def numberFieldRingHomAlgHomDef_2 {L : Type} [Field L] [NumberField L] (w : Nat.Primes → numberFieldDef_206 L) (τ : L →+* ℂ)
    (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (aux_sym_4704 (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def galoisNumberFieldRingHomDef_8 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → numberFieldDef_206 L)
    (τ : L →+* ℂ) (y : L), (∀ q : Nat.Primes, auxDef_100 (w q) q) → y ≠ 0 → numberFieldRingHomAlgHomDef_2 w τ id y = 0

def galoisNumberFieldFinrankDef_4 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : numberFieldDef_206 L) (q : ℕ) (P : numberFieldDef_206 F), auxDef_100 w q →
    ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (aux_sym_5622 P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def galoisNumberFieldRingHomDef_5 : Prop :=
  galoisNumberFieldFinrankDef_4 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → numberFieldDef_206 L) (τ : L →+* ℂ) (x : F),
      (∀ q : Nat.Primes, auxDef_100 (w q) q) → x ≠ 0 →
      aux_sym_4157.ht x ≤ numberFieldRingHomAlgHomDef_2 w τ (fun v => max v 0) (σ x)

def galoisNumberFieldFinrankDef : Prop :=
  galoisNumberFieldFinrankDef_4 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → numberFieldDef_206 L) (x : F)
      (P : Nat.Primes → (L ≃ₐ[ℚ] L) → numberFieldDef_206 F) (S : Finset Nat.Primes),
      (∀ q : Nat.Primes, auxDef_100 (w q) q) → x ≠ 0 → x ≠ 1 →
      (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
      (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
          (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then
            1 - 1 / (aux_sym_5622 (P q g) ((q : ℕ) : F) : ℝ)
          else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
        aux_sym_4157.finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def auxDef_9935 : Prop :=
  galoisNumberFieldAlgHomDef_5 → AuxNs2868.galoisNumberFieldDef_3 → galoisNumberFieldAlgHomDef_2 → galoisNumberFieldMatrixDef_3 → numberFieldMatrixDetDef →
    galoisNumberFieldRingHomDef_8 → galoisNumberFieldFinrankDef_4 → galoisNumberFieldRingHomDef_5 → galoisNumberFieldFinrankDef → AuxNs4039

def auxDef_12738 {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : AuxNs323 d :=
  ⟨π, u, i, k, false⟩

def galoisNumberFieldAlgHomDef_4 : Prop :=
  AuxNs2868.galoisNumberFieldDef_3 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
      (w : numberFieldDef_206 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
      (k : Fin d.factorial) (e : ℕ),
      IsPrimitiveRoot ζ d.factorial → aux_decl_536 ζ x γ π →
      ζ ^ (k : ℕ) * γ ((auxDef_12738 π u i k).aux_sym_363 ζ x) = (auxDef_12738 π u i k).aux_sym_363 ζ x ∧
      (auxDef_100 w q → d < q → algHomSubgroupDef w γ → (k : ℕ) ≠ 0 → 0 < e →
        (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
        (∀ j, w.valuation L (auxDef_3566 u (x ((π ^ j) i))) ≤ 1) →
        (auxDef_12738 π u i k).aux_sym_363 ζ x ≠ 0 →
        1 / (e : ℝ) ≤ aux_sym_4704 w q ((auxDef_12738 π u i k).aux_sym_363 ζ x))

end aux_sym_4781.aux_sym_8528
