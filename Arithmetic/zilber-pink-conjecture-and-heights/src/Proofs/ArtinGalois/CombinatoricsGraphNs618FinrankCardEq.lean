module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ArtinGalois.AnalyticZeroFreeIdealNormIdealPart2
public import Proofs.ArtinGalois.FieldIdealZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators NumberField
noncomputable section

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1008
open AnalyticZeroFree.Field PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L]

theorem finrank_card_eq_of_prime_lem (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) :
    Nat.card (𝓞 L →+* PrimeZmodPrimeStruct P) = Module.finrank ℚ L := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact AnalyticZeroFree.Field.finrank_card_eq_of_discr_lem (L := L) (P : ℕ) hP

theorem finrank_card_le_lem_30 (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) : Finite (𝓞 L →+* PrimeZmodPrimeStruct P) := by
  apply Nat.finite_of_card_ne_zero
  rw [finrank_card_eq_of_prime_lem P hP]
  exact (Module.finrank_pos (R := ℚ) (M := L)).ne'

theorem prime_spectrum_abs_mem_lem (S : Finset Nat.Primes) : {p : CoreArithmeticNs226 L | p.1.P ∈ S}.Finite := by
  haveI : ∀ P : {P : Nat.Primes // P ∈ S ∧ CoreArithmeticNs3170 L P}, Finite (𝓞 L →+* PrimeZmodPrimeStruct P.1) :=
    fun P => finrank_card_le_lem_30 P.1 P.2.2
  haveI : Finite {P : Nat.Primes // P ∈ S ∧ CoreArithmeticNs3170 L P} :=
    ((S.finite_toSet).subset fun P hP => hP.1).to_subtype
  refine (Set.finite_range (fun x : (Σ P : {P : Nat.Primes // P ∈ S ∧ CoreArithmeticNs3170 L P}, (𝓞 L →+* PrimeZmodPrimeStruct P.1)) =>
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : CoreArithmeticNs226 L))).subset ?_
  rintro ⟨⟨P, ι⟩, hg⟩ hP
  exact ⟨⟨⟨P, hP, hg⟩, ι⟩, rfl⟩

theorem card_eq_of_prime_lem (T : Finset (CoreArithmeticNs226 L)) (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P)
    (R : (𝓞 L →+* PrimeZmodPrimeStruct P) → Prop) (hT : ∀ ι, (⟨⟨P, ι⟩, hP⟩ : CoreArithmeticNs226 L) ∈ T ↔ R ι) :
    (T.filter (fun p => p.1.P = P)).card = Nat.card {ι // R ι} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun ι => (⟨⟨⟨P, ι.1⟩, hP⟩, Finset.mem_filter.2 ⟨(hT ι.1).2 ι.2, rfl⟩⟩ :
      (T.filter (fun p => p.1.P = P) : Set (CoreArithmeticNs226 L)))) ⟨?_, ?_⟩
  · intro a b h
    have h1 := congrArg (fun p : CoreArithmeticNs226 L => p.1) (Subtype.ext_iff.1 h)
    exact Subtype.ext (eq_of_heq (Pair.mk.inj h1).2)
  · rintro ⟨⟨⟨P', ι⟩, hg⟩, hm⟩
    obtain ⟨h_le_hyp_7224, h_eq_hyp_7050⟩ := Finset.mem_filter.1 hm
    change P' = P at h_eq_hyp_7050
    subst h_eq_hyp_7050
    exact ⟨⟨ι, (hT ι).1 h_le_hyp_7224⟩, rfl⟩

theorem card_eq_zero_of_prime_lem (T : Finset (CoreArithmeticNs226 L)) (P : Nat.Primes) (hP : ¬ CoreArithmeticNs3170 L P) :
    (T.filter (fun p => p.1.P = P)).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => hP (hp ▸ p.2))

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1008

namespace AnalyticZeroFree.Field.Quantitative
open AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1008 PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def combinatorics_graph_eq_lem_5732 (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) : Finset (CoreArithmeticNs226 L) :=
  if h : {p : CoreArithmeticNs226 L | p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)}.Finite then h.toFinset else ∅

open Classical in
def IsPrimeAbsPrimeIffPred (S : Finset Nat.Primes) : Finset (CoreArithmeticNs226 L) :=
  if h : {p : CoreArithmeticNs226 L | p.1.P ∈ S}.Finite then h.toFinset else ∅

theorem artin_galois_eq_of_prime_lem_64 (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (p : CoreArithmeticNs226 L) :
    p ∈ combinatorics_graph_eq_lem_5732 σ S ↔ p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ) := by
  unfold combinatorics_graph_eq_lem_5732
  rw [dif_pos ((prime_spectrum_abs_mem_lem S).subset fun q hq => hq.1), Set.Finite.mem_toFinset]
  rfl

theorem finrank_log_prime_iff_lem (S : Finset Nat.Primes) (p : CoreArithmeticNs226 L) : p ∈ IsPrimeAbsPrimeIffPred S ↔ p.1.P ∈ S := by
  unfold IsPrimeAbsPrimeIffPred
  rw [dif_pos (prime_spectrum_abs_mem_lem S), Set.Finite.mem_toFinset]
  rfl

theorem finrank_log_mem_of_prime_lem (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ combinatorics_graph_eq_lem_5732 σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, idealDiscrPrimeDef L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := combinatorics_graph_eq_lem_5732 σ S) (t := S) (g := fun p : CoreArithmeticNs226 L => p.1.P)
    (fun p hp => ((artin_galois_eq_of_prime_lem_64 σ S p).1 hp).1)]
  beta_reduce
  refine Finset.sum_congr rfl fun P h_step_hyp_36616 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : CoreArithmeticNs3170 L P
  · rw [card_eq_of_prime_lem (combinatorics_graph_eq_lem_5732 σ S) P hP (fun ι => ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι => by rw [artin_galois_eq_of_prime_lem_64]; exact and_iff_right h_step_hyp_36616)]
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hF : idealDiscrPrimeDef L σ (P : ℕ) =
        (Nat.card {ι : 𝓞 L →+* PrimeZmodPrimeStruct P // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ)} : ℝ) /
          Module.finrank ℚ L :=
      AnalyticZeroFree.finrank_card_eq_of_discr_prime_lem (L := L) hP σ
    rw [hF]
    field_simp
  · have h0 : idealDiscrPrimeDef L σ (P : ℕ) = 0 := by
      unfold idealDiscrPrimeDef
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hP h
    rw [card_eq_zero_of_prime_lem (combinatorics_graph_eq_lem_5732 σ S) P hP, h0]
    simp

open Classical in
theorem sum_mem_of_prime_lem (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ IsPrimeAbsPrimeIffPred (L := L) S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S.filter (fun P => CoreArithmeticNs3170 L P), Real.log (P : ℕ) * f P := by
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := IsPrimeAbsPrimeIffPred (L := L) S) (t := S) (g := fun p : CoreArithmeticNs226 L => p.1.P)
    (fun p hp => (finrank_log_prime_iff_lem S p).1 hp), Finset.sum_filter]
  beta_reduce
  refine Finset.sum_congr rfl fun P h_step_hyp_36616 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : CoreArithmeticNs3170 L P
  · rw [card_eq_of_prime_lem (IsPrimeAbsPrimeIffPred S) P hP (fun _ => True)
      (fun ι => by rw [finrank_log_prime_iff_lem]; exact iff_true_intro h_step_hyp_36616),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), finrank_card_eq_of_prime_lem P hP, if_pos hP]
    field_simp
  · rw [card_eq_zero_of_prime_lem (IsPrimeAbsPrimeIffPred S) P hP, if_neg hP]
    simp

end AnalyticZeroFree.Field.Quantitative
