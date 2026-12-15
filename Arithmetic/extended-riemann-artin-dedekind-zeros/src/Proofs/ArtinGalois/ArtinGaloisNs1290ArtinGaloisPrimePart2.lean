module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisEq
public import Proofs.ArtinGalois.QuantitativeFamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.QuantitativeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeCardLe910Part2
public import Proofs.ConvexMeasure.AnalyticZeroFreeReindexTensorLiouvilleEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1290

open ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_lem_72 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a b : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : ArtinGaloisNs3200 w ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) : ArtinGaloisNs3200 w ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

open Classical in
theorem artin_galois_prop_of_prime_lem_56 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : ArtinGaloisNs3200 w ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : ArtinGaloisNs3200 w ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

open Classical in
theorem artin_galois_prop_of_prime_lem_50 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : ArtinGaloisNs3200 w ω S n a q B e) (hq : ∀ α, q α = q' α) :
    ArtinGaloisNs3200 w ω S n a q' B e := by
  obtain rfl : q = q' := funext hq
  exact h

open Classical in
theorem artin_galois_eq_of_prime_lem_46 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ]
    [Fintype σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : ArtinGaloisNs3200 w ω S n a (fun α => q' (eqv α)) B e) :
    ArtinGaloisNs3200 w ω S n (fun P i => a P (eqv.symm i.1, i.2)) q' B e := by
  intro X hX
  have hX' : MatrixLinearNs1134 fun o α => X (eqv α) o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piCongrLeft (fun α => convexMeasureDef_696 w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').tensor_liouville_eq_of_matrix_lem hst (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → w.artinGaloisDef_1058 1 (X α₁) = w.artinGaloisDef_1058 1 (X α₂) := by
    rintro _ _ rfl
    rfl
  have h2 : zmodZmodDef_186 w (fun α => X (eqv α)) ∘ (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L))).symm = zmodZmodDef_186 w X := by
    funext i o
    show i.2 • w.artinGaloisDef_1058 1 (X (eqv (eqv.symm i.1))) o = i.2 • w.artinGaloisDef_1058 1 (X i.1) o
    rw [key _ _ (eqv.apply_symm_apply i.1)]
  rw [h2] at h1
  exact h1

theorem artin_galois_prop_of_prime_card_lem_16 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {ν : Type} [Fintype ν]
    {A : Nat.Primes → ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ConvexMeasureShapesNs ω S n A)
    (hcard : 2 * (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    ConvexMeasureShapesNs ω S n fun P (i : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α j μ => min (A P (α, i.2) j μ) θ) (fun α j μ => A P (α, i.2) j μ - θ) i.1 := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hA.2.2⟩
  · rintro ⟨α | α, τ⟩
    exacts [((hA.1 P hP).1 (α, τ)).convex_measure_eq_lem_94 θ, ((hA.1 P hP).1 (α, τ)).core_arithmetic_eq_lem_220 θ]
  · rintro ⟨α | α, τ⟩ m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((hA.1 P hP).2 (α, τ) m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((hA.1 P hP).2 (α, τ) m μ)
  · have : (Fintype.card ((ν ⊕ ν) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 * Fintype.card (ν × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this]
    exact hcard

def sum_exists_lem_32 (σ : Type) (r : ℕ) : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) ≃ σ × Fin (2 ^ (r + 1)) :=
  (Equiv.prodSumDistrib σ (Fin (2 ^ r)) (Fin (2 ^ r))).symm.trans
    (Equiv.prodCongr (Equiv.refl σ) (bijDef_18 r))

theorem artin_galois_eq_lem_7322 (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    sum_exists_lem_32 σ r (Sum.inl (α, j)) = (α, bijDef_18 r (Sum.inl j)) := by
  simp [sum_exists_lem_32]

theorem artin_galois_eq_lem_10590 (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    sum_exists_lem_32 σ r (Sum.inr (α, j)) = (α, bijDef_18 r (Sum.inr j)) := by
  simp [sum_exists_lem_32]

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1290
