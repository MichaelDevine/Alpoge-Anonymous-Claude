module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace87

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldPlaceFinrankDef_78 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ a b : K, aux_sym_9179 ![a * b] ≤ aux_sym_9179 ![a] + aux_sym_9179 ![b]) ∧
    (∀ (a : K) (i : ℤ), a ≠ 0 → aux_sym_9179 ![a ^ i] = |(i : ℝ)| * aux_sym_9179 ![a]) ∧
    (∀ a b : K, aux_sym_9179 ![a + b] ≤ aux_sym_9179 ![a] + aux_sym_9179 ![b] + Real.log 2) ∧
    (∀ (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 → aux_sym_9179 ![x i / x j] ≤ aux_decl_372 x) ∧
    (∀ a : K, a ≠ 0 → (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * aux_sym_9179 ![a])

def finsetCardSumDef_21 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (y : Fin k → K), ∑ i, y i = 0 → y ≠ 0 →
    ∃ I : Finset (Fin k), 2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧
      ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def aux_sym_6170 {K : Type} [Field K] [NumberField K] (u v : K) : ℝ := placeFinrankIdealDef_2 ![1, u, v]

def finsetDef_100 (A : ℕ → ℕ → ℕ → ℕ) (k d : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def numberFieldFinrankLogDef_91 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (k : ℕ) (u v : K), u ≠ 0 → v ≠ 0 → ∀ (e : Fin k → ℤ × ℤ), Function.Injective e →
    ∀ c : Fin k → K, c ≠ 0 → ∑ m, c m * u ^ (e m).1 * v ^ (e m).2 = 0 →
      ∃ m m', m ≠ m' ∧
        aux_sym_9179 ![u ^ ((e m).1 - (e m').1) * v ^ ((e m).2 - (e m').2)] ≤
          ((k : ℝ) ^ 2 / 2) * aux_sym_6170 u v + ((k : ℝ) ^ 3 + 1) * aux_decl_372 c +
            finsetDef_100 A k d * (1 + Real.log |(discr K : ℝ)|)

def auxDef_7058 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, auxDef_7604 A → numberFieldFinrankLogDef_91 A

end aux_sym_5167.AuxNs191.AuxNs380
