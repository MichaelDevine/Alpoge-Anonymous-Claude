module
public import Proofs.Finset.FinsetCardSum48
public import Proofs.NumberField.NumberFieldPlaceMvpoly30

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4405
open Finset NumberField IsDedekindDomain Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

def auxDef_4412 (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → aux_sym_388 g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (aux_sym_6190 (G g) fun o : Option (Fin k) => o.elim s t) ∨
        numberFieldSumDef_6 s a t (aux_decl_469 s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)

def aux_sym_6503 (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ aux_sym_6190 e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ aux_sym_6190 e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, aux_sym_388 (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0

def mvpolyFinsetCardDef_6 (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, aux_sym_388 e f → f ∈ T

def aux_decl_646 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, aux_sym_4393 p ≤ 2 * logHeight₁ x) ∧
  ∀ (aux_sym_2528 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (numberFieldPlaceRingHomDef_6 aux_sym_2528 Q).Γ,
    logHeight₁ u ≤ (numberFieldPlaceRingHomDef_6 aux_sym_2528 Q).size u

def auxDef_6565 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2

def numberFieldFinrankFinsetDef_6 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H

def numberFieldRingHomFinsetDef : Prop := ∀ (K : Type) [Field K] [NumberField K] (aux_sym_2528 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (numberFieldPlaceRingHomDef_6 aux_sym_2528 Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (numberFieldPlaceRingHomDef_6 aux_sym_2528 Q).Γ) → numberFieldSumDef_6 s (σ * aux_sym_2528 σ) (fun j => u j / σ) E →
    ∑ j, (numberFieldPlaceRingHomDef_6 aux_sym_2528 Q).aux_sym_10171 S σ (u j) ≤
      E + ∑ p ∈ S, (numberFieldPlaceRingHomDef_6 aux_sym_2528 Q).w p + 2 * (logHeight₁ σ + logHeight₁ (aux_sym_2528 σ) + logHeight₁ s)

def numberFieldFinrankRingHomDef_24 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (aux_sym_2528 : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * aux_sym_2528 (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (aux_sym_2528 σ) ≤ 4 * q * V ∧ logHeight₁ (σ * aux_sym_2528 σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * aux_sym_2528 σ - 1) ≤ 8 * q * V

def numberFieldFinrankRingHomDef_23 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (aux_sym_2528 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (numberFieldPlaceRingHomDef_6 aux_sym_2528 Q).AuxNs1384 q (G q)

def finsetDef_403 (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0

def auxDef_5845 : Prop := ∀ S, linIndepComplexNormDef S → finsetDef_403 S

def AuxNs2275 : Prop := ∀ S, finsetDef_403 S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (aux_sym_2528 : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * aux_sym_2528 (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1

def AuxNs228 : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → AuxNs203 (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → aux_sym_1195 l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def complexNormFinsetDef_4 : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), auxDef_249 2 (complexExpFinsetDef_3 S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, auxDef_249 (2 * l) (complexExpFinsetDef_3 S a) ≤ aux_sym_1195 l S fun ξ => ‖a ξ‖

def complexContinuousFinsetDef : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, aux_sym_1582 f ξ = 0) →
    f = complexExpFinsetDef_3 S (aux_sym_1582 f)

def integralLinIndepComplexDef : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0

open Laplacian in
def linIndepComplexDef : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, linIndepComplexNormDef S ∧ ∀ ξ ∉ S, aux_sym_1582 (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0

def auxDef_9602 : Prop := AuxNs3435 → ∀ G, numberFieldPlaceMvpolyDef_14 G G → auxDef_4412 G
def auxDef_1576 : Prop := auxDef_9374 → ∀ G, aux_sym_8606 G → mvpolyFinsetCardDef_6 G^[5]
def auxDef_4429 : Prop := auxDef_9374 → AuxNs3435 → ∀ G, aux_sym_8606 G → mvpolyFinsetCardDef_6 G^[5] → aux_sym_6503 G^[9]
def auxDef_6874 : Prop := auxDef_9374 → ∀ G, aux_sym_8606 G → numberFieldFinrankFinsetDef_6 G^[9]
def auxDef_5836 : Prop := aux_decl_646 → numberFieldRingHomFinsetDef
def auxDef_989 : Prop := auxDef_9374 → AuxNs3435 → aux_decl_646 → auxDef_6565 → numberFieldRingHomFinsetDef → numberFieldFinrankRingHomDef_24 →
  ∀ G, aux_sym_8606 G → auxDef_4412 G → aux_sym_6503 G^[9] → numberFieldFinrankFinsetDef_6 G^[9] → numberFieldFinrankRingHomDef_23 G^[50]
def auxDef_7046 : Prop := auxDef_9374 → aux_decl_646 → auxDef_5845 → AuxNs2275 → AuxNs228 → AuxNs5183 →
  ∀ G, aux_sym_8606 G → numberFieldFinrankRingHomDef_23 G^[50] → finsetSumDef_121 G^[90]
def auxDef_12432 : Prop := complexNormFinsetDef_4 → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → finsetSumDef_121 K → complexNormFinsetDef_5 K'
def auxDef_8016 : Prop := integralLinIndepComplexDef → linIndepComplexDef
def auxDef_13022 : Prop := complexNormFinsetDef_4 → complexContinuousFinsetDef → linIndepComplexDef → ∀ K, complexNormFinsetDef_5 K → linIndepComplexDef_3 K

structure AuxNs5867 : Prop where
  aux_sym_6879 : aux_decl_748
  fld_631 : finsetDef_421
  square : AuxNs161
  fld_2920 : auxDef_13836
  aux_sym_1459 : auxDef_9800
  fld_17 : auxDef_10710
  cover : aux_sym_280
  aux_sym_9663 : auxDef_2632
  aux_sym_10228 : AuxNs1309
  fld_1601 : auxDef_6609
  fld_2757 : finsetCardSumDef_10
  fld_539 : auxDef_6356
  aux_sym_885 : AuxNs6576
  fld_1259 : auxDef_9281
  fld_354 : auxDef_11519
  fld_2606 : auxDef_6038
  fld_1235 : auxDef_911
  fld_602 : auxDef_12800
  aux_sym_9480 : AuxNs4519
  fld_446 : auxDef_4403
  aux_sym_5008 : auxDef_2450
  aux_sym_1881 : auxDef_9602
  fld_2302 : auxDef_1576
  fld_2591 : auxDef_4429
  aux_sym_9712 : aux_decl_646
  fld_2951 : auxDef_6565
  fld_2571 : auxDef_6874
  fld_2029 : auxDef_5836
  fld_2255 : numberFieldFinrankRingHomDef_24
  fld_2651 : auxDef_989
  fld_587 : auxDef_5845
  embed : AuxNs2275
  transfer : AuxNs228
  fld_2582 : auxDef_7046
  aux_sym_3165 : complexNormFinsetDef_4
  fld_235 : auxDef_12432
  fld_1006 : complexContinuousFinsetDef
  fld_2506 : integralLinIndepComplexDef
  fld_2637 : auxDef_8016
  fld_2640 : auxDef_13022

theorem AuxNs5867.aux_decl_17 (s : AuxNs5867) : AuxNs5183 :=
  have d := s.fld_2920 s.square
  s.aux_sym_5008 s.fld_631 (s.fld_446 s.aux_sym_6879 d (s.fld_17 s.aux_sym_1459) s.cover s.aux_sym_9663 s.aux_sym_9480
    (s.fld_602 (s.fld_1235 s.aux_sym_6879 d (s.fld_2606 (s.aux_sym_885 s.fld_2757 (s.fld_539 s.aux_sym_10228))
      (s.fld_1259 s.aux_sym_6879) (s.fld_354 s.aux_sym_6879 d (s.fld_1601 s.aux_sym_10228))))))

theorem AuxNs5867.aux_sym_1114 (s : AuxNs5867) (aux_sym_8186 : auxDef_9374) (sizes : AuxNs3435) {G : ℕ → ℕ} (h : aux_sym_8606 G)
    (frames : numberFieldPlaceMvpolyDef_14 G G) :
    finsetSumDef_121 (aux_sym_1727 G) ∧ complexNormFinsetDef_5 (aux_sym_1727 G) ∧ linIndepComplexDef_3 (aux_sym_1727 G) := by
  have aux_sym_1195 := s.fld_2582 aux_sym_8186 s.aux_sym_9712 s.fld_587 s.embed s.transfer s.aux_decl_17 G h
    (s.fld_2651 aux_sym_8186 sizes s.aux_sym_9712 s.fld_2951 (s.fld_2029 s.aux_sym_9712) s.fld_2255 G h
      (s.aux_sym_1881 sizes G frames) (s.fld_2591 aux_sym_8186 sizes G h (s.fld_2302 aux_sym_8186 G h))
      (s.fld_2571 aux_sym_8186 G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := aux_sym_8186 G h
  have hlt : ∀ l, G^[90] l < aux_sym_1727 G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ aux_sym_1727 G l := le 1 (by norm_num) l
  have moment := s.fld_235 s.aux_sym_3165 _ _ hlt aux_sym_1195
  refine ⟨fun l S hS b hb => (aux_sym_1195 l S hS b hb).trans ?_, moment,
    s.fld_2640 s.aux_sym_3165 s.fld_1006 (s.fld_2637 s.fld_2506) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)

end AuxNs3019.AuxNs4405
