import Proofs.NumberField.NumberFieldPlaceMvpoly136

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

def numberFieldPlaceDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ aux_sym_2211 x ∧ aux_sym_4393 (x * y) ≤ aux_sym_4393 x + aux_sym_4393 y

def auxDef_5949 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (aux_sym_6686 n k : ℝ) * τ l ≤ aux_sym_10288 n k τ l ∧ aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : auxDef_1121 ι Unit s, 0 ≤ auxDef_10361 (s := s) n k τ u l ∧ auxDef_10361 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () 1) = aux_sym_10288 n k τ (u j) * auxDef_709 n k

def numberFieldDef_190 : Prop := numberFieldPlaceDef_4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) →
    M ≠ 0 → aux_sym_4393 M ≤ k * J →
  (∀ j < s, g j ≤ aux_sym_1369 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ aux_decl_868 s z u M ∧ aux_sym_4393 (z (u j)) ≤ auxDef_12700 k * J / 4 ∧
    0 ≤ auxDef_6641 k γ j ∧ auxDef_6641 k γ j + 1 / (aux_sym_1369 k : ℝ) ≤ g j * (aux_sym_4393 (z (u j)) / (auxDef_12700 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  aux_decl_868 s z u M ≠ 0 ∧ aux_sym_4393 (aux_decl_868 s z u M) ≤ aux_sym_1369 k * (auxDef_12700 k * J)

def numberFieldPrimeLogDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ auxDef_6706 k * J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, auxDef_12334 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      auxDef_10361 (s := s) n k τ u (Sum.inl l) * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c (Sum.inl l)) - auxDef_12334 (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      auxDef_12700 k * J) ∧
  auxDef_12334 (s := s) n k q J τ z u aux_sym_6521 * Real.log q ≤ auxDef_10361 (s := s) n k τ u aux_sym_6521 * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c aux_sym_6521) - auxDef_12334 (s := s) n k q J τ z u aux_sym_6521 * Real.log q) ≤
        auxDef_12700 k * J

def numberFieldPrimeLogDef_6 : Prop := numberFieldPlaceDef_4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ auxDef_6706 k * J → Q' * Real.log q ≤ auxDef_12700 k * J →
        (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () a) * Real.log q ≤
        auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () a) * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () a)) - auxDef_12334 (s := s) n k q J τ z u
        (aux_sym_1981 j () a) * Real.log q) ≤
      auxDef_12700 k * J

def numberFieldPlaceRingHomDef_5 : Prop := numberFieldPlaceDef_4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ auxDef_6706 k * J → Q' * Real.log q ≤ auxDef_12700 k * J → Q' * Real.log (3 + aux_sym_91 F) ≤
        auxDef_12700 k * J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          aux_sym_91 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () a) * Real.log q ≤
        auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () a) * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () a)) - auxDef_12334 (s := s) n k q J τ z u
        (aux_sym_1981 j () a) * Real.log q) ≤
      auxDef_12700 k * J

def numberFieldMvpolyDef_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (aux_sym_10966 Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ aux_sym_10966 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, numberFieldMvpolyCoeffDef_7 k aux_sym_10966 J (ρ i)) →
  ∀ i : auxDef_12142 κ Unit s, numberFieldMvpolyCoeffDef_7 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i)

def numberFieldMvpolyPrimeDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : auxDef_12142 κ Unit s,
    aeval (fun l => (auxDef_10073 n k q J z u c l : F) / (q : F) ^ auxDef_12334 n k q J τ z u l)
        (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, auxDef_10073 n k q J z u c (auxDef_11943 (ι := ι) s j) = z (u j)

def mvpolyRingHomDef_17 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (aux_decl_569 (s := s) w E U) =
      aux_decl_569 (s := s) w E (MvPolynomial.map σ U)

def numberFieldMvpolyRingHomDef_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ auxDef_7055 n k τ ρ i) ∧
    auxDef_7055 n k τ ρ i ≤ (n + 1) * k ^ 3

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

private theorem aux_le_lem_70 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (aux_sym_5952 : 0 < J)
    (h : aux_sym_2211 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 aux_sym_5952
  linarith

theorem aux_lem_30740 (hH : numberFieldPlaceDef_4) (hW : auxDef_5949) (hP : numberFieldDef_190) : AuxNs1286 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M aux_sym_5952 hz hu hM h_step_19980
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => aux_le_lem_70 aux_sym_5952 (hz l).1
  exact ⟨h_step_31128, (hW ι n s k τ u hn hnk fun l => ⟨h_step_31128 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M aux_sym_5952 hz hu hM h_step_19980⟩

theorem aux_lem_5095 (hS : numberFieldMvpolyDef_19) (hV : numberFieldMvpolyPrimeDef) : numberFieldMvpolyPrimeDef_2 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ aux_sym_10966 Q' J z ρ u τ q c aux_sym_5952 hQ hτ hρ hq
  obtain ⟨h_step_17180, aux_sym_7039⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk aux_sym_10966 Q' J ρ u τ aux_sym_5952 hQ hτ (fun i => (hρ i).1) i, h_step_17180 i⟩, aux_sym_7039⟩

theorem aux_lem_6875 (hM : mvpolyRingHomDef_17) (hW : numberFieldMvpolyRingHomDef_18) : numberFieldMvpolyRingHomDef_8 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [auxDef_2074]

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open NumberField

namespace AuxNs1278

theorem aux_le_lem_8631 (a : ℤ) : 0 ≤ aux_sym_17 a := Real.log_nonneg (le_max_left _ _)

theorem aux_le_lem_3195 (a b : ℤ) : aux_sym_17 (a * b) ≤ aux_sym_17 a + aux_sym_17 b := by
  unfold aux_sym_17
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem finrank_norm_le_lem_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end AuxNs1278

open AuxNs1278 in
theorem aux_lem_23513 : numberFieldPlaceDef_4 := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (aux_le_lem_8631 _) hd.le
  · unfold aux_sym_4393 aux_sym_5167.aux_sym_349.aux_sym_2211 aux_sym_17
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_norm_le_lem_3 x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold aux_sym_4393
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (aux_le_lem_3195 _ _) hd.le

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open MvPolynomial
open aux_sym_5167.E.AuxNs5223 (aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 auxDef_12700 auxDef_709 aux_decl_585 aux_sym_1547)

namespace AuxNs4387

theorem aux_eq_lem_5762 (n k : ℕ) : (aux_sym_6686 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [aux_sym_6686]

theorem aux_sym_420 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold aux_sym_10288
  rw [Nat.ceil_le, aux_eq_lem_5762]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem aux_le_lem_288 (k : ℕ) (hk : 1 ≤ k) : 0 < auxDef_6706 k ∧ auxDef_6706 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_10106 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold auxDef_6706
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem aux_le_lem_6052 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (aux_sym_6686 n k : ℝ) ∧ 1 / (aux_sym_6686 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_21241 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [aux_eq_lem_5762]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_step_21241⟩

theorem aux_le_lem_7391 (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ auxDef_12700 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [auxDef_12700, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem aux_le_lem_6987 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / auxDef_12700 k ∧ a / auxDef_12700 k ≤ 1 / 4 := by
  have h4 := aux_le_lem_7391 k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem aux_le_lem_3845 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ auxDef_709 n k ∧ auxDef_709 n k ≤ 1 / 4 := by
  have := aux_le_lem_288 k hk
  have := aux_le_lem_6052 n k hk
  exact aux_le_lem_6987 k hk (by linarith) (by linarith)

theorem aux_le_lem_6374 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_2065 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold auxDef_709 auxDef_6706 auxDef_12700
    rw [aux_eq_lem_5762]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := aux_le_lem_6987 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [auxDef_12700] using this.2

theorem aux_le_lem_2564 {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ∧ (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ≤
        1 / 4 := by
  have ht := aux_le_lem_3845 n k hk
  have hκ : (aux_sym_10288 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast aux_sym_420 n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := aux_le_lem_6374 n k hk hnk

theorem mvpoly_eq_lem_103 {ι : Type} (w : ι → ℕ) (i : ι) : aux_sym_1547 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [aux_sym_1547, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end AuxNs4387

open AuxNs4387 in
theorem aux_lem_2818 : auxDef_5949 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := aux_le_lem_3845 n k hk
  have he := aux_le_lem_288 k hk
  have hr := aux_le_lem_6052 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, aux_sym_420 n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact aux_le_lem_2564 n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [auxDef_10361, aux_decl_585, mvpolyDef_244, mvpoly_eq_lem_103] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [aux_le_lem_7391 k hk])
      · simpa [one_div] using aux_le_lem_2564 n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using aux_le_lem_6987 k hk (a := 1 / 4 + auxDef_6706 k) (by linarith) (by linarith)
      · simpa [one_div] using aux_le_lem_6987 k hk (a := 1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) (by linarith)
            (by linarith)
  · simp [auxDef_10361, aux_decl_585, aux_sym_1981, mvpolyDef_244, mvpoly_eq_lem_103]

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (aux_sym_1369 auxDef_12700 auxDef_6641)

namespace AuxNs5750

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_zero_lem_1488 (hH : numberFieldPlaceDef_4) : aux_sym_4393 (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : aux_sym_2211 (0 : 𝓞 F) = 0 := by simp [aux_sym_5167.aux_sym_349.aux_sym_2211, NumberField.house]
  linarith

theorem finset_sum_le_lem_70 (hH : numberFieldPlaceDef_4) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    aux_sym_4393 (M * ∏ i ∈ Finset.range t, f i) ≤ aux_sym_4393 M + ∑ i ∈ Finset.range t, aux_sym_4393 (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end AuxNs5750

open AuxNs5750 in
theorem aux_lem_8254 : numberFieldDef_190 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M aux_sym_5952 hz hg hM h_step_19980
  have aux_sym_6142 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6142
  have h_step_17142 : (0 : ℝ) < k := by linarith
  have h_step_50454 : (k : ℝ) ≠ 0 := ne_of_gt h_step_17142
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_step_17142
  have hL : ∀ j, 0 ≤ aux_sym_4393 (z (u j)) ∧ aux_sym_4393 (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have aux_sym_8036 : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, aux_eq_zero_lem_1488 hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : aux_decl_868 s z u M ≠ 0 := by
    unfold aux_decl_868
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact aux_sym_8036 j j.isLt
  have aux_sym_9897 : ((auxDef_12700 k : ℕ) : ℝ) = 4 * k := by simp [auxDef_12700]
  have h_step_6777 : ((aux_sym_1369 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [aux_sym_1369]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_step_9107, h_step_29846, hγ'⟩ := hg j hj
    have h_step_45845 : (0 : ℝ) < 4 * k := by linarith
    have e1 : auxDef_6641 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [auxDef_6641, aux_sym_9897]
    refine ⟨?_, aux_sym_8036 j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_step_9107 (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold aux_decl_868
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [aux_sym_9897]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) h_step_45845.le
    · have e2 : (g j : ℝ) * (aux_sym_4393 (z (u j)) / ((auxDef_12700 k : ℕ) * J)) =
          (g j * (aux_sym_4393 (z (u j)) / J)) / (4 * k) := by
        rw [aux_sym_9897]; field_simp
      rw [e1, e2, h_step_6777]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have aux_sym_969 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_step_41736 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have aux_sym_2075 : (γ j + 1 / k) / (4 * k) ≤ (g j * (aux_sym_4393 (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have h_step_3617 : aux_sym_4393 (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ aux_sym_5952]; linarith [(hL j).2]
      have h_step_38235 : 0 ≤ aux_sym_4393 (z (u j)) / J := div_nonneg (hL j).1 aux_sym_5952.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_step_9107
      have := mul_le_mul hgk h_step_3617 h_step_38235 (by linarith)
      nlinarith
  · have h_step_27164 : aux_sym_4393 (aux_decl_868 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold aux_decl_868
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (finset_sum_le_lem_70 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, aux_sym_4393 (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [h_step_6777, aux_sym_9897]
    have h_step_10197 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right h_step_10197 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open MvPolynomial

theorem aux_decl_402 : mvpolyRingHomDef_17 := by
  intro ι s R R' _ _ σ w E U
  unfold aux_decl_569
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end
