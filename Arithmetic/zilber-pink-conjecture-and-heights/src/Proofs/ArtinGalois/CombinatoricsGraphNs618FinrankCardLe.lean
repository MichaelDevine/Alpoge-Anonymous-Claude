module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.FieldIdealZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA artinGaloisDef_970 : κ → ℕ} {S : κ → WittSubspaceNs8 g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} {V : ∀ α, towerBound → Θ α} {Ps : Finset (CoreArithmeticNs226 L)}
  {s : κ → CoreArithmeticNs226 L → ℝ}

theorem finrank_card_le_of_prime_lem_2 (Ps : Finset (CoreArithmeticNs226 L)) (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* PrimeZmodPrimeStruct P) = Module.finrank ℚ L :=
    finrank_card_eq_of_discr_lem (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* PrimeZmodPrimeStruct P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* PrimeZmodPrimeStruct P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* PrimeZmodPrimeStruct Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨PolynomialRingsNs244, h_step_hyp_53702⟩, g1⟩, m1⟩ ⟨⟨⟨BinaryPolynomial, ι2⟩, g2⟩, log_sum_prod_exists_lem⟩ he
    have h1 : PolynomialRingsNs244 = P := (Finset.mem_filter.1 m1).2
    have h2 : BinaryPolynomial = P := (Finset.mem_filter.1 log_sum_prod_exists_lem).2
    subst h1
    subst h2
    have hι : h_step_hyp_53702 = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* PrimeZmodPrimeStruct P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

theorem finrank_card_le_lem_14 (Ps : Finset (CoreArithmeticNs226 L)) (T : ℝ) (val_fld_2864 : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have h_step_hyp_26934 : ∀ P ∈ Ps.image (fun p : CoreArithmeticNs226 L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact finrank_card_le_of_prime_lem_2 Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : CoreArithmeticNs226 L => p.1.P) Ps (Module.finrank ℚ L) h_step_hyp_26934
  have h2 : (Ps.image fun p : CoreArithmeticNs226 L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : CoreArithmeticNs226 L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : CoreArithmeticNs226 L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : CoreArithmeticNs226 L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le val_fld_2864)
  calc (Ps.card : ℝ) ≤ ((Module.finrank ℚ L * (Ps.image fun p : CoreArithmeticNs226 L => p.1.P).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Module.finrank ℚ L * ((Ps.image fun p : CoreArithmeticNs226 L => p.1.P).card : ℝ) := by push_cast; ring
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem ArtinGaloisNs1908.artin_galois_le_lem_2970 (h : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, deriv_coeff_nat_deg_le_lem_6, -⟩ := h.IsDisjointAbsPrimeEventuallyPred p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans deriv_coeff_nat_deg_le_lem_6

theorem ArtinGaloisNs1908.finrank_card_le_lem_26 (h : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
  exact finrank_card_le_lem_14 Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.artin_galois_le_lem_2970

theorem card_eq_lem_564 (κ : Type) [Fintype κ] (Ps : Finset (CoreArithmeticNs226 L)) (n : ℕ) :
    Fintype.card (ArtinGaloisStruct538 κ Ps n) = Fintype.card κ + Ps.card * (Fintype.card κ * (2 * n + 1)) := by
  simp only [ArtinGaloisStruct538, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem ArtinGaloisNs1908.card_le_of_finrank_lem (h : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := zero_le_one.trans val_fld_5822
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_finrank_le_hyp_116 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
    have h_step_hyp_48100 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have h_step_hyp_41014 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_eq_hyp_32 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h_step_hyp_41014 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_eq_hyp_32 core_arithmetic_exists_lem_828
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  rw [card_eq_lem_564]
  push_cast
  have hk := h.card
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm' : (Ps.card : ℝ) ≤ sc.T / 100 * sc.T := h.finrank_card_le_lem_26.trans (mul_le_mul_of_nonneg_right h_finrank_le_hyp_116 val_fld_2864)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hA : (Fintype.card κ : ℝ) * (2 * sc.n + 1) ≤ sc.T * (2 * sc.T + 1) :=
    mul_le_mul hk (by linarith) (by positivity) val_fld_2864
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤
      (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) :=
    mul_le_mul hm' hA (by positivity) (by positivity)
  have val_fld_6406 : (10 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have val_fld_5644 : 10 * sc.T ^ 3 ≤ sc.T ^ 4 := by
    have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right val_fld_6406 (by positivity)
  have val_fld_1524 : 10 * sc.T ≤ sc.T ^ 4 := by
    have h_eq_hyp_9622 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
    linarith
  nlinarith

theorem ArtinGaloisNs1908.finrank_card_le_lem_24 (h : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Module.finrank ℚ L : ℝ) * Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) ≤ sc.T ^ 5 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := zero_le_one.trans val_fld_5822
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_finrank_le_hyp_116 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
    have h_step_hyp_48100 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have h_step_hyp_41014 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_eq_hyp_32 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h_step_hyp_41014 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_eq_hyp_32 core_arithmetic_exists_lem_828
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  have hN := h.card_le_of_finrank_lem hT hd hn
  have val_fld_4070 : (0 : ℝ) ≤ Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
  calc (Module.finrank ℚ L : ℝ) * Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) ≤ (sc.T / 100) * (sc.T ^ 4 / 2) :=
        mul_le_mul h_finrank_le_hyp_116 hN val_fld_4070 (by positivity)
    _ = sc.T ^ 5 / 200 := by ring
    _ ≤ sc.T ^ 5 := by linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
