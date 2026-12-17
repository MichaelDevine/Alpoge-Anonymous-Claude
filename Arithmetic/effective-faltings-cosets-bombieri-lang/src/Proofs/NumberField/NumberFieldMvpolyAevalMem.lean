module
public import Proofs.NumberField.NumberFieldMvpolyCard6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479

variable {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}

private theorem aux_sym_8037 {L : Type} [Field L] {σ : Type} (O : ValuationSubring L) (y : σ → L)
    (hy : ∀ i, y i ∈ O) (p : MvPolynomial σ ℤ) : aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

private theorem aux_ne_zero_lem_736 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (h : O.valuation c = 1) : c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff c).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  · rw [map_inv₀, h, inv_one]

private theorem aux_eq_lem_4221 {L : Type} [Field L] (a x J J' : L) (hx : x ≠ 0) (aux_sym_5952 : J ≠ 0)
    (hJ' : J' ≠ 0) :
    a / (x ^ k * J ^ m) = a / (x ^ k * J' ^ m) * (J' / J) ^ m := by
  rw [div_pow]
  field_simp

theorem aux_le_lem_5722 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

theorem aux_eq_lem_16319 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c ∈ O) (h' : c⁻¹ ∈ O) : O.valuation c = 1 :=
  le_antisymm ((O.valuation_le_one_iff c).2 h) (aux_le_lem_5722 O hc h')

theorem aux_ne_zero_lem_705 (hF : auxDef_5547 P m k u f) :
    ∃ I : Fin P.n → Fin t, P.aux_sym_10671 (u ∘ I) ≠ 0 := by
  obtain ⟨I, hI, -⟩ :=
    hF ⊤ 0 (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
  exact ⟨I, hI⟩

theorem aux_mem_lem_1859 (hF : auxDef_5547 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O)
    (I : Fin P.n → Fin t) (hI0 : P.aux_sym_10671 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, P.aux_sym_10671 (u ∘ I') ≠ 0 →
      P.aux_sym_10671 (u ∘ I') / P.aux_sym_10671 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m) ∈ O := by
  obtain ⟨I', hI', hf, -⟩ := hF O b hQ hb
  rw [aux_eq_lem_4221 _ _ _ _ (P.x_ne b) hI0 hI']
  exact mul_mem (hf i) (pow_mem (hI I' hI') m)

theorem aux_sym_980 (hF : auxDef_5547 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (I : Fin P.n → Fin t) (hI0 : P.aux_sym_10671 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.aux_sym_10671 (u ∘ I') ≠ 0 →
      P.aux_sym_10671 (u ∘ I') / P.aux_sym_10671 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m) ∈ O ∨
      ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', hf, hu⟩ := hF O b hQ hb
  have aux_sym_6589 := hu ⟨j, aux_eq_lem_16319 O hj0 (aux_sym_8037 O _ hb _) hj⟩
  by_cases aux_sym_3246 : ∀ l, I' l ∈ U
  · left
    rw [aux_eq_lem_4221 _ _ _ _ (P.x_ne b) hI0 hI']
    exact mul_mem (hf i) (pow_mem (hI I' aux_sym_3246 hI') m)
  · push Not at aux_sym_3246
    obtain ⟨l, hl⟩ := aux_sym_3246
    exact Or.inr ⟨I' l, hl, aux_ne_zero_lem_736 O (aux_sym_6589 l)⟩

theorem ne_zero_of_aeval_lem_6 (hF : auxDef_5547 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.aux_sym_10671 (u ∘ I) = 0) :
    ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', -, hu⟩ := hF O b hQ hb
  have aux_sym_6589 := hu ⟨j, aux_eq_lem_16319 O hj0 (aux_sym_8037 O _ hb _) hj⟩
  by_cases aux_sym_3246 : ∀ l, I' l ∈ U
  · exact absurd (hU I' aux_sym_3246) hI'
  · push Not at aux_sym_3246
    obtain ⟨l, hl⟩ := aux_sym_3246
    exact ⟨I' l, hl, aux_ne_zero_lem_736 O (aux_sym_6589 l)⟩

end aux_sym_5167.AuxNs890.AuxNs1452
