module
public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2

public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Height IsDedekindDomain Module Real AbcStatement
open Corollaries.ArtinGaloisNs490 Corollaries.WittSubspaceNs402

variable {L : Type} [Field L] [NumberField L]

private lemma prime_spectrum_val_abs_ne_lem_6 {y : L} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 L) | v.valuation L y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) y).union
    (HeightOneSpectrum.Support.finite (𝓞 L) y⁻¹)).subset fun v core_arithmetic_eq_lem_15176 => ?_
  rcases lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
  · right
    change 1 < v.valuation L y⁻¹
    rwa [(v.valuation L).one_lt_val_iff (inv_ne_zero hy), inv_inv]
  · exact Or.inl h

private lemma prime_spectrum_abs_not_lem {N : ℕ} {e : Fin N → L} (he : IsPrimeSpectrumInjNeZeroPred e) :
    {v : HeightOneSpectrum (𝓞 L) | ¬ CoreArithmeticNs1506 e v}.Finite := by
  have hroots := Set.finite_iUnion fun a => prime_spectrum_val_abs_ne_lem_6 (he.2 a)
  have hdiff : (⋃ a, ⋃ b, {v : HeightOneSpectrum (𝓞 L) |
      a ≠ b ∧ v.valuation L (e a - e b) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · exact (prime_spectrum_val_abs_ne_lem_6 (sub_ne_zero.2 (he.1.ne hab))).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
  refine (hroots.union hdiff).subset fun v core_arithmetic_eq_lem_15176 => ?_
  simp only [CoreArithmeticNs1506, not_forall, not_and_or] at core_arithmetic_eq_lem_15176
  obtain ⟨a, h | ⟨b, hab, h⟩⟩ := core_arithmetic_eq_lem_15176
  · exact Or.inl (Set.mem_iUnion.2 ⟨a, h⟩)
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨a, b, hab, h⟩)

private lemma prime_spectrum_val_abs_exists_lem {N : ℕ} (e e' : Fin N → L) {x : L}
    (hx : ∀ a, x ≠ e a) :
    {v : HeightOneSpectrum (𝓞 L) | CoreArithmeticNs1506 e v ∧ CoreArithmeticNs1506 e' v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union (Set.finite_iUnion fun a =>
    prime_spectrum_val_abs_ne_lem_6 (sub_ne_zero.2 (hx a)))).subset fun v core_arithmetic_eq_lem_15176 => ?_
  rcases core_arithmetic_eq_lem_15176.2.2 with h | ⟨a, h⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.2 ⟨a, h.ne⟩)

private lemma sum_mem_lem_1928 {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (s : Finset α) (hs : ∀ a, p a → a ∈ s) :
    ∑ᶠ (a) (_ : p a), f a = ∑ a ∈ s, if p a then f a else 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun a ha => ?_]
  · exact Finset.sum_congr rfl fun a _ => finsum_eq_if
  · rw [Function.mem_support, finsum_eq_if] at ha
    by_contra h
    exact ha (ite_eq_right fun hp => h (hs a hp))

private lemma sum_le_of_abs_lem_6 {α ι : Type*} [Fintype ι] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {p q₁ q₂ : α → Prop} {r : ι → α → Prop} (h₁ : {a | q₁ a}.Finite) (h₂ : {a | q₂ a}.Finite)
    (hr : ∀ j, {a | r j a}.Finite) (h : ∀ a, p a → q₁ a ∨ q₂ a ∨ ∃ j, r j a) :
    ∑ᶠ (a) (_ : p a), f a ≤
      ∑ᶠ (a) (_ : q₁ a), f a + ∑ᶠ (a) (_ : q₂ a), f a + ∑ j, ∑ᶠ (a) (_ : r j a), f a := by
  classical
  have hW := (h₁.union h₂).union (Set.finite_iUnion hr)
  have hmem : ∀ a, (q₁ a ∨ q₂ a ∨ ∃ j, r j a) → a ∈ hW.toFinset := fun a ha => by
    simpa [or_assoc] using ha
  have hnn : ∀ a (q : Prop) [Decidable q], 0 ≤ if q then f a else 0 := fun a q _ => by
    split_ifs
    exacts [hf a, le_rfl]
  rw [sum_mem_lem_1928 p f _ fun a ha => hmem a (h a ha),
    sum_mem_lem_1928 q₁ f _ fun a ha => hmem a (Or.inl ha),
    sum_mem_lem_1928 q₂ f _ fun a ha => hmem a (Or.inr (Or.inl ha)),
    Finset.sum_congr rfl fun j _ =>
      sum_mem_lem_1928 (r j) f _ fun a ha => hmem a (Or.inr (Or.inr ⟨j, ha⟩)),
    Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : p a
  · simp only [hp, ↓reduceIte]
    have hs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn a (r j a)
    rcases h a hp with hq | hq | ⟨j, hj⟩
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₂ a)]
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₁ a)]
    · have hle := Finset.single_le_sum (f := fun j => if r j a then f a else 0)
        (fun j _ => hnn a (r j a)) (Finset.mem_univ j)
      simp only [hj, ↓reduceIte] at hle
      linarith [hnn a (q₁ a), hnn a (q₂ a)]
  · simp only [hp, ↓reduceIte]
    exact add_nonneg (add_nonneg (hnn a _) (hnn a _)) (Finset.sum_nonneg fun j _ => hnn a _)

private lemma val_sum_exists_lem_2 {N k : ℕ} {e e' : Fin N → L} {x : Fin k → L}
    (he : IsPrimeSpectrumInjNeZeroPred e) (matrix_linear_eq_zero_lem_1192 : IsPrimeSpectrumInjNeZeroPred e') (hx : ∀ i a, x i ≠ e a) :
    IsPrimeSpectrumIdealNormIdealExistsPred e x ≤ primeSpectrumIdealNormIdealDef_16 e + primeSpectrumIdealNormIdealDef_16 e' +
      ∑ i, mass_2 e e' fun v => 1 < v.valuation L (x i) ∨ ∃ a, v.valuation L (x i - e a) < 1 := by
  unfold IsPrimeSpectrumIdealNormIdealExistsPred primeSpectrumIdealNormIdealDef_16 mass_2
  rw [← Finset.sum_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right (sum_le_of_abs_lem_6 (fun v => Real.log_natCast_nonneg _)
    (prime_spectrum_abs_not_lem he) (prime_spectrum_abs_not_lem matrix_linear_eq_zero_lem_1192)
    (fun i => prime_spectrum_val_abs_exists_lem e e' (hx i)) fun v core_arithmetic_eq_lem_15176 => ?_) (Nat.cast_nonneg _)
  by_cases hg : CoreArithmeticNs1506 e v
  · by_cases hg' : CoreArithmeticNs1506 e' v
    · refine Or.inr (Or.inr ?_)
      rcases core_arithmetic_eq_lem_15176 with ⟨a, h⟩ | ⟨i, h⟩ | ⟨a, b, hab, h⟩ | ⟨i, a, h⟩
      · exact absurd (hg a).1 h
      · exact ⟨i, hg, hg', Or.inl h⟩
      · exact absurd ((hg a).2 b hab) h.ne
      · exact ⟨i, hg, hg', Or.inr ⟨a, h⟩⟩
    · exact Or.inr (Or.inl hg')
  · exact Or.inl hg

private lemma log_height_prop_lem {n : ℕ} (w : Fin n → L) :
    logHeight (Fin.cons (α := fun _ => L) 1 w) ≤ ∑ j, logHeight₁ (w j) := by
  classical
  have mvpoly_poly_tot_deg_le_lem_206 := logHeight_fun_prod_eq (K := L) (x := fun j : Fin n => ![w j, 1])
    fun j h => by simpa using congrFun h 1
  simp only [← logHeight₁_eq_logHeight] at mvpoly_poly_tot_deg_le_lem_206
  rw [← mvpoly_poly_tot_deg_le_lem_206]
  refine le_of_eq_of_le ?_ (logHeight_comp_le
    (Fin.cons (α := fun _ => Fin n → Fin 2) (fun _ => 1) fun j l => if l = j then 0 else 1) _)
  congr 1
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp
  · simp only [Function.comp_apply, Fin.cons_succ]
    rw [Finset.prod_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp

private lemma sum_le_lem_104 {N k : ℕ} (e : Fin N → L) (x : Fin k → L) :
    logHeightFinrankDef (sumDef_458 e x) ≤ sumDef_416 e + ∑ i, ht (x i) := by
  unfold logHeightFinrankDef sumDef_458 sumDef_416 ht
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ((log_height_prop_lem _).trans (le_of_eq ?_))
    (Nat.cast_nonneg _)
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem abelian_heights_eq_lem_2678 : SumStruct166 := by
  intro L _ _ N k e e' x he matrix_linear_eq_zero_lem_1192 hx
  refine ⟨?_, sum_le_lem_104 e x⟩
  simp only [matrixLinearDef_792, sub_sub_cancel]
  exact val_sum_exists_lem_2 he matrix_linear_eq_zero_lem_1192 hx

end Corollaries.AbelianHeightsNs378
