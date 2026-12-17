import Proofs.NumberField.NumberFieldRingHomZmod4

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_8580 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (a : A.AuxStruct4) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.normLogSumDef q a U U' ∧ A.B.normLogSumDef q a U U' ≤ aux_sym_4393 a * AuxStruct315.rel U U'

def auxDef_13875 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (a : A.AuxStruct4) (U U' h_step_3945 : A.M.Sub Unit), a ≠ 0 →
    A.B.normLogSumDef q a U h_step_3945 ≤ A.B.normLogSumDef q a U U' + A.B.normLogSumDef q a U' h_step_3945

def auxDef_14207 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (a : A.AuxStruct4) (U U' V : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    A.B.normLogSumDef q a (U ⊔ U') V ≤ A.B.normLogSumDef q a U V + A.B.normLogSumDef q a U' V + A.B.logDef_89 q U U' ∧
    A.B.normLogSumDef q a V (U ⊓ U') ≤ A.B.normLogSumDef q a V U + A.B.normLogSumDef q a V U' + A.B.logDef_89 q U U' ∧
    numberFieldFinrankNormDef_9 q a * AuxStruct315.rel U U' - A.B.normLogSumDef q a U U' ≤ A.B.logDef_89 q U U'

end aux_sym_5167.aux_sym_10058.AuxNs263

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def AuxNs6508 : Prop :=
  ∀ (A : AuxStruct6) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.AuxNs1526 (z v) ∧ aux_sym_10033.AuxNs2652 (z v) R) → Nonempty (A.AuxStruct209 k R H N z)

def AuxNs4232 : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4),
      (∀ v, s ≠ N v) →
    A.AuxNs12 (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * aux_sym_2211 s + 2 * (k * R) * aux_sym_9469 A.F +
      aux_sym_10964 2000 k R H) (C.aux_sym_347 s)

def AuxNs5800 : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z),
    ∃ (f : A.aux_sym_7730 → ℝ) (g : Nat.Primes → ℝ), A.AuxNs1162 f g ∧
    aux_sym_2669 g (2 * (k * R) * (∑ v, A.D (z v) + aux_sym_10964 2000 k R H)) ∧ ∀ (P : A.aux_sym_7730) (s : A.AuxStruct4),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : AuxNs265 P.1))) → dist (A.auxDef_6224 P (C.aux_sym_347 s))
        (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v))
                 (auxDef_5373 (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def logSumDef_8 : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.aux_sym_347 u) ≤ ∑ v, A.D (z v) +
      Real.log u * (aux_sym_2804 (C.aux_sym_347 u).aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 (C.aux_sym_347 u).aux_sym_2728)) +
          (k + 1) * logDef_7 2000 k R H

def distNnrealSumDef : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    aux_sym_2669 g (∑ v, A.D (z v) + aux_sym_10964 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.aux_sym_347 0))
        ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.aux_sym_347 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def sumDef_19 : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z)
      (q : Nat.Primes) (s u : A.AuxStruct4)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.normLogSumDef q (u ^ G) ((C.aux_sym_347 0).step a) ((C.aux_sym_347 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.aux_sym_347 0) + aux_sym_10964 2000 k R H

end aux_sym_5167.aux_sym_10058.AuxNs263

end

end
