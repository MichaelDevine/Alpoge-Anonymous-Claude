import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace IntermediateFieldNumberFieldNs2

def polyComplexAevalDef_3 {L : Type} [Field L] [Algebra ℂ L] (x e : L) : Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e

def mvpolyPolyComplexDef_2 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (B : ℕ) (e : L) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def polyComplexAevalDef (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y e : L) : Prop :=
  mvpolyPolyComplexDef_2 n f x y (aux_sym_4206 n) e ∧ ∃ r : Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ aux_sym_4206 n) ∧
    e ^ n + ∑ j, Polynomial.aeval x (r j) * e ^ (j : ℕ) = 0

def polyComplexAevalDef_5 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L)
    (ε : Fin 4 → Fin 7 → L) : Prop :=
  ∃ (γ η : L) (E : Fin 4 → Fin 7 → Fin 4 → L), polyComplexAevalDef n f x y γ ∧ polyComplexAevalDef n f x y η ∧
    (∀ i a j, polyComplexAevalDef n f x y (E i a j)) ∧ ϖ ^ n = Polynomial.aeval x f * γ ∧
    ∑ i, ∑ a, ε i a = 1 + Polynomial.aeval x f * η ∧
    ∀ i a, a ≠ 0 → ε i a * aux_sym_378 c 1 x y i = ϖ * E i a 0 + Polynomial.aeval x f * E i a 1 ∧
      ε i a * ϖ ^ (a : ℕ) = aux_sym_378 c 1 x y i * E i a 2 + Polynomial.aeval x f ^ 7 * E i a 3

def mvpolyPolyComplexDef_19 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L) (ε : Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ) (E : Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, polyComplexAevalDef n f x y (E i a j)) ∧ A.totalDegree ≤ aux_sym_4206 n ∧ U.totalDegree ≤ aux_sym_4206 n ∧
    A.totalDegree + 2 * aux_decl_113 n < aux_decl_113 n * f.natDegree ∧ r.Monic ∧ r.natDegree ≤ aux_sym_4206 n ∧
    aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a * aeval ![x, y] A = ϖ ^ (aux_decl_113 n / aux_sym_199 a) * E i a 0 + Polynomial.aeval x f ^ aux_decl_113 n * E i a 1

def polyComplexDef_20 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) :
    Prop :=
  ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), polyComplexAevalDef n f x y ϖ ∧ (∀ i a, polyComplexAevalDef n f x y (ε i a)) ∧
    polyComplexAevalDef_5 n c f x y ϖ ε ∧ mvpolyPolyComplexDef_19 n f x y ϖ ε

def aux_sym_10506 (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P

def mvpolyPolyComplexDef_37 (n : ℕ) (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L]
    (x y : L) : Prop :=
  ∀ e, polyComplexAevalDef_3 x e → ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def AuxNs428 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, polyComplexAevalDef_3 x e → ∀ m : ℕ, ∃ e' w, polyComplexAevalDef_3 x e' ∧ polyComplexAevalDef_3 x w ∧ e = e' + Polynomial.aeval x f ^ m * w ∧
    mvpolyPolyComplexDef_2 n f x y ((m + 2 * n ^ 2) * f.natDegree + n) e'

def mvpolyPolyComplexDef_44 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, polyComplexAevalDef_3 x e → ∀ (G : Polynomial ℂ) (Q : MvPolynomial (Fin 2) ℂ) (B : ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G * (Polynomial.aeval x f ^ (2 * n ^ 2) * e) → mvpolyPolyComplexDef_2 n f x y B e

def auxDef_12021 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e (D : ℕ), polyComplexAevalDef_3 x e → mvpolyPolyComplexDef_2 n f x y D e → n * (D + n) ≤ aux_sym_4206 n → polyComplexAevalDef n f x y e

def AuxNs2840 (n : ℕ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ A : MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2 * n * (A.totalDegree + n) ∧ r.natDegree ≤ n * (A.totalDegree + n)

def aux_sym_6772 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∀ v, v ∈ T ↔ aux_sym_9762 ℂ v ∧ (∃ t, aux_sym_9748 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1

def finsetDef_255 (c : Fin 4 → Fin 3 → ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ aux_sym_9748 (v (aux_sym_378 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1

def valuationPolyComplexDef_3 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, polyComplexAevalDef_3 x u → polyComplexAevalDef_3 x w → ∀ m : ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ aux_sym_9748 (v w) ≤ aux_sym_9748 (v u)) ∨
    (m : ℤ) * aux_sym_9748 (v (Polynomial.aeval x f)) ≤ aux_sym_9748 (v u)) →
    ∃ b c, polyComplexAevalDef_3 x b ∧ polyComplexAevalDef_3 x c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def valuationMvpolyPolyDef_3 (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (T : Finset (Valuation L Γ)) : Prop :=
  (∀ v ∈ T, ∀ e, polyComplexAevalDef_3 x e → v e ≤ 1) ∧ (∀ v ∈ T, aux_sym_9748 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, polyComplexAevalDef_3 x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ aux_sym_9748 (v (e - τ v))

def finsetDef_24 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∃ A : MvPolynomial (Fin 2) ℂ, A.totalDegree + 2 * aux_decl_113 n < aux_decl_113 n * f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((aux_decl_113 n / aux_sym_199 (cl v).2 : ℕ) : ℤ) ≤ aux_sym_9748 (v (aeval ![x, y] A))

def valuationPolyComplexDef (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, polyComplexAevalDef_3 x u → polyComplexAevalDef_3 x w → ∀ m aux_sym_5777 aux_sym_7921 : ℕ, mvpolyPolyComplexDef_2 n f x y aux_sym_5777 u → mvpolyPolyComplexDef_2 n f x y aux_sym_7921 w → m ≤ aux_decl_113 n →
    aux_sym_5777 + aux_sym_7921 ≤ 10 ^ 5 * n ^ 6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ aux_sym_9748 (v w) ≤ aux_sym_9748 (v u)) ∨
      (m : ℤ) * aux_sym_9748 (v (Polynomial.aeval x f)) ≤ aux_sym_9748 (v u)) →
    ∃ b c, polyComplexAevalDef n f x y b ∧ polyComplexAevalDef n f x y c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def valuationPolyComplexDef_2 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (T : Finset (Valuation L Γ)) (cl : Valuation L Γ → Fin 4 × Fin 7) (ϖ : L) (ε : Fin 4 → Fin 7 → L) : Prop :=
  polyComplexAevalDef_3 x ϖ ∧ mvpolyPolyComplexDef_2 n f x y (30 * n ^ 4) ϖ ∧ polyComplexAevalDef n f x y ϖ ∧
  (∀ i a, polyComplexAevalDef_3 x (ε i a) ∧ mvpolyPolyComplexDef_2 n f x y (1600 * n ^ 4) (ε i a) ∧ polyComplexAevalDef n f x y (ε i a)) ∧
  ∀ v ∈ T, aux_sym_9748 (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (aux_decl_113 n : ℤ) ≤ aux_sym_9748 (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (aux_decl_113 n : ℤ) ≤ aux_sym_9748 (v (ε i a)))

theorem sum_eq_lem_925 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem alg_hom_coeff_eq_of_mvpoly_lem_8 {R L : Type} [CommRing R] [Field L] [Algebra R L] (x y : L)
    (Q : MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s) * (x ^ (s 0) * y ^ (s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem mvpoly_le_lem_34 {R : Type} [CommSemiring R] (Q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem eq_of_ideal_lem_54 {R : Type} [CommRing R] [IsDedekindDomain R] {u w g : R} (hu : u ≠ 0)
    (hg : g ≠ 0) (h : ∀ P : IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w * b + g * c := by
  have hgs : Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus : Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI : Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd : Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK : K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr : Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have h_step_3813 : K ≠ ⊥ := hpr.ne_zero
      let P : IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, h_step_3813⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have h_step_49714 := P.multiplicity_le_of_ideal_ge
        (le_sup_right : Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases h_step_12339 : g ∈ P.asIdeal
      · rcases h P h_step_12339 with ⟨hw, hwu⟩ | hgu
        · have hws : Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left : Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact h_step_49714.trans hgu
      · have h0 : multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact h_step_12339
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem : u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩

def auxDef_11094 : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

def auxDef_5071 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative auxDef_11094)

theorem exp_lem_62 (k : ℤ) :
    auxDef_5071 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem exp_eq_zero_lem_3 (k : ℤ) : aux_sym_9748 (auxDef_5071 (WithZero.exp k)) = -k ∧
    aux_sym_6360 (auxDef_5071 (WithZero.exp k)) = 0 := by
  rw [exp_lem_62]
  constructor
  · simp only [aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl

theorem aux_mono_lem_25 : Monotone auxDef_5071 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [exp_lem_62, exp_lem_62, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩

theorem aux_lt_lem_485 {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : auxDef_5071 a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one auxDef_5071, ← WithZero.exp_zero, exp_lem_62, exp_lem_62,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩

def valuationDef_9 {R : Type} (L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) : Valuation L Γ :=
  (P.valuation L).map auxDef_5071 aux_mono_lem_25

theorem ideal_alg_hom_ne_zero_lem_2 {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, aux_sym_6360 (valuationDef_9 L P g) = 0) ∧ (∃ t, aux_sym_9748 (valuationDef_9 L P t) = 1) ∧
    (∀ r : R, r ≠ 0 →
      aux_sym_9748 (valuationDef_9 L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r : R, r ∈ P.asIdeal → valuationDef_9 L P (algebraMap R L r) < 1) ∧
    (∀ r : R, valuationDef_9 L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [valuationDef_9, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [aux_sym_6360]
    · rw [← WithZero.exp_log h]
      exact (exp_eq_zero_lem_3 _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [valuationDef_9, Valuation.map_apply, hπ, (exp_eq_zero_lem_3 _).1]
    rfl
  · rw [valuationDef_9, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr, (exp_eq_zero_lem_3 _).1, neg_neg]
  · rw [valuationDef_9, Valuation.map_apply]
    exact aux_lt_lem_485 ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [valuationDef_9, Valuation.map_apply, ← map_one auxDef_5071]
    exact aux_mono_lem_25 (P.valuation_le_one (K := L) r)

theorem aux_eq_lem_7899 (r : ℝ) (k : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  unfold aux_sym_9748
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp

theorem aux_iff_lem_268 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem aux_iff_lem_1998 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem aux_lem_22081 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), a + b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp

theorem aux_eq_lem_642 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_one]
  rfl

theorem aux_eq_lem_10683 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q : ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr : r = 0 := by
    unfold aux_sym_6360 at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [aux_eq_lem_7899]
  simp

theorem eq_of_valuation_lem_81 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (g : L)
    (hg : g ≠ 0) : ∃ k : ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧ aux_sym_9748 (v g) = k :=
  ⟨aux_sym_9748 (v g), aux_eq_lem_10683 (v g) ((Valuation.ne_zero_iff v).mpr hg) (aux_sym_6589 g), rfl⟩

theorem iff_of_valuation_lem_27 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (g : L)
    (M : ℤ) : (g = 0 ∨ M ≤ aux_sym_9748 (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0 : ℝ), -M)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g hg
    rw [hk', hk, aux_iff_lem_268]
    simp only [hg, false_or]
    omega

theorem finset_sum_iff_of_valuation_lem {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) :
    (∀ g : L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -aux_sym_9748 (v g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → aux_sym_9748 (v (g * h)) = aux_sym_9748 (v g) + aux_sym_9748 (v h)) ∧
    (∀ g : L, g ≠ 0 → aux_sym_9748 (v g⁻¹) = -aux_sym_9748 (v g)) ∧
    (∀ g : L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ aux_sym_9748 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g < 1 ↔ 0 < aux_sym_9748 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g = 1 ↔ aux_sym_9748 (v g) = 0)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ aux_sym_9748 (v h) ≤ aux_sym_9748 (v g))) ∧
    (∀ (M : ℤ) (g h : L), (g = 0 ∨ M ≤ aux_sym_9748 (v g)) → (h = 0 ∨ M ≤ aux_sym_9748 (v h)) →
      g + h = 0 ∨ M ≤ aux_sym_9748 (v (g + h))) ∧
    ∀ {ι : Type} (S : Finset ι) (g : ι → L) (M : ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ aux_sym_9748 (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ aux_sym_9748 (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => aux_eq_lem_10683 (v g) ((Valuation.ne_zero_iff v).mpr hg) (aux_sym_6589 g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g hg
    obtain ⟨l, hl, hl'⟩ := eq_of_valuation_lem_81 aux_sym_6589 h hh
    rw [hk', hl', map_mul, hk, hl, aux_lem_22081, aux_eq_lem_7899]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g hg
    obtain ⟨l, hl, hl'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g⁻¹ (inv_ne_zero hg)
    have h1 : v (g⁻¹ * g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, aux_lem_22081, aux_eq_lem_642, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g hg
    rw [hk', hk, aux_eq_lem_642, aux_iff_lem_268]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g hg
    rw [hk', hk, aux_eq_lem_642, aux_iff_lem_1998]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g hg
    rw [hk', hk, aux_eq_lem_642, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := eq_of_valuation_lem_81 aux_sym_6589 g hg
    obtain ⟨l, hl, hl'⟩ := eq_of_valuation_lem_81 aux_sym_6589 h hh
    rw [hk', hl', hk, hl, aux_iff_lem_268]
    omega
  · intro M g h hg hh
    exact (iff_of_valuation_lem_27 aux_sym_6589 _ M).2
      (v.map_add_le ((iff_of_valuation_lem_27 aux_sym_6589 g M).1 hg) ((iff_of_valuation_lem_27 aux_sym_6589 h M).1 hh))
  · intro ι S g M hS
    exact (iff_of_valuation_lem_27 aux_sym_6589 _ M).2
      (v.map_sum_le fun i hi => (iff_of_valuation_lem_27 aux_sym_6589 (g i) M).1 (hS i hi))

theorem poly_eval_eq_of_valuation_lem {L : Type} [Field L] (v : Valuation L Γ) (g : Polynomial L) (z : L)
    (hc : ∀ i, v (g.coeff i) ≤ 1) (hl : v g.leadingCoeff = 1) (hz : 1 < v z) :
    v (g.eval z) = v z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (g.coeff g.natDegree * z ^ g.natDegree) = v z ^ g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i) * v z ^ i ≤ v z ^ i := mul_le_of_le_one_left' (hc i)
    _ < v z ^ g.natDegree := pow_lt_pow_right₀ hz hi

theorem aux_eq_zero_lem_1444 : aux_sym_9748 (0 : Γ) = 0 := by
  simp [aux_sym_9748]

theorem eq_of_valuation_lem_117 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    {t : L} (aux_sym_9449 : t ≠ 0) (j : ℕ) : aux_sym_9748 (v (t ^ j)) = (j : ℤ) * aux_sym_9748 (v t) := by
  obtain ⟨-, hA2, -⟩ := finset_sum_iff_of_valuation_lem aux_sym_6589
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ aux_sym_9449) aux_sym_9449, ih]
    push_cast
    ring

theorem poly_coeff_le_of_mvpoly_lem_15 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (u : R)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m : R) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm aux_sym_8036
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply aux_sym_8036
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem poly_alg_hom_of_mvpoly_lem_4 {K E : Type} [Field K] [Field E] [Algebra K E] (x' : K) (y : E)
    (P : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem eq_of_valuation_lem_239 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    (g : L) (hg : g ≠ 0) (n : ℕ) : aux_sym_9748 (v (g ^ n)) = n * aux_sym_9748 (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((finset_sum_iff_of_valuation_lem aux_sym_6589).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (finset_sum_iff_of_valuation_lem aux_sym_6589).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem le_of_valuation_lem_371 {L : Type} [Field L] {v v' : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    (hv' : ∀ g, aux_sym_6360 (v' g) = 0) (h : ∀ g, v g ≤ 1 → v' g ≤ 1) (g k : L) (hg : g ≠ 0) (hk : k ≠ 0)
    (hle : aux_sym_9748 (v k) ≤ aux_sym_9748 (v g)) : aux_sym_9748 (v' k) ≤ aux_sym_9748 (v' g) := by
  obtain ⟨-, m1, aux_sym_7635, l1, -⟩ := finset_sum_iff_of_valuation_lem aux_sym_6589
  obtain ⟨-, aux_sym_1112, aux_sym_4725, aux_sym_1247, -⟩ := finset_sum_iff_of_valuation_lem hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk : g * k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1 : v (g * k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', aux_sym_7635 _ hk]
    omega
  have h2 := (aux_sym_1247 _ hgk).1 (h _ h1)
  rw [aux_sym_1112 _ _ hg hk', aux_sym_4725 _ hk] at h2
  omega

theorem le_of_valuation_lem_8 {L : Type} [Field L] {v v' : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    (hv' : ∀ g, aux_sym_6360 (v' g) = 0) (ht : ∃ t, aux_sym_9748 (v t) = 1) (ht' : ∃ t, aux_sym_9748 (v' t) = 1) (aux_sym_8036 : v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    simp [aux_sym_9748] at ht
  have h_step_47576 : t' ≠ 0 := by
    rintro rfl
    simp [aux_sym_9748] at ht'
  obtain ⟨e1, -, aux_sym_7635, l1, -⟩ := finset_sum_iff_of_valuation_lem aux_sym_6589
  obtain ⟨e2, -, aux_sym_4725, aux_sym_1247, -⟩ := finset_sum_iff_of_valuation_lem hv'
  have hk : 0 ≤ aux_sym_9748 (v' t) := (aux_sym_1247 t aux_sym_9449).1 (hcon t ((l1 t aux_sym_9449).2 (by omega)))
  have pos : ∀ g : L, g ≠ 0 → ∀ n : ℕ, aux_sym_9748 (v g) = n → aux_sym_9748 (v' g) = n * aux_sym_9748 (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n aux_sym_9449
    have q : aux_sym_9748 (v (t ^ n)) = n := by rw [eq_of_valuation_lem_239 aux_sym_6589 t aux_sym_9449, ht, mul_one]
    have a1 := le_of_valuation_lem_371 aux_sym_6589 hv' hcon g (t ^ n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := le_of_valuation_lem_371 aux_sym_6589 hv' hcon (t ^ n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [eq_of_valuation_lem_239 hv' t aux_sym_9449] at a1 a2
    exact le_antisymm a2 a1
  have key : ∀ g : L, g ≠ 0 → aux_sym_9748 (v' g) = aux_sym_9748 (v' t) * aux_sym_9748 (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (aux_sym_9748 (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [aux_sym_7635 g hg, hn, neg_neg])
      rw [aux_sym_4725 g hg] at hi
      rw [hn]
      linear_combination (-1 : ℤ) * hi
  have aux_sym_6640 : aux_sym_9748 (v' t) = 1 := by
    have := key t' h_step_47576
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply aux_sym_8036
  apply Valuation.ext
  intro g
  by_cases hg : g = 0
  · simp [hg]
  · have e : aux_sym_9748 (v' g) = aux_sym_9748 (v g) := by rw [key g hg, aux_sym_6640, one_mul]
    rw [e1 g hg, e2 g hg, e]

theorem eq_of_valuation_lem_314 {L : Type} [Field L] {u : Valuation L Γ} (hu : ∀ g, aux_sym_6360 (u g) = 0)
    {z : L} (hz : z ≠ 0) (m : ℕ) : aux_sym_9748 (u (z ^ m)) = m * aux_sym_9748 (u z) := by
  induction m with
  | zero =>
    simpa using ((finset_sum_iff_of_valuation_lem hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (finset_sum_iff_of_valuation_lem hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring

theorem eq_of_valuation_lem_389 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : aux_sym_9748 (v (g ^ k)) = k * aux_sym_9748 (v g) := by
  have aux_sym_2902 := finset_sum_iff_of_valuation_lem aux_sym_6589
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (aux_sym_2902.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, aux_sym_2902.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem eq_of_valuation_lem_68 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : aux_sym_9748 (v (g ^ k)) = k * aux_sym_9748 (v g) := by
  obtain ⟨-, hmul, -⟩ := finset_sum_iff_of_valuation_lem aux_sym_6589
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem eq_of_valuation_lem_178 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_9748 (v (g / h)) = aux_sym_9748 (v g) - aux_sym_9748 (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := finset_sum_iff_of_valuation_lem aux_sym_6589
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring

def auxDef_2134 (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_iff_lem_741 {a b : ℤ} : auxDef_2134 a ≤ auxDef_2134 b ↔ a ≤ b := by
  simp [auxDef_2134, Prod.Lex.toLex_le_toLex]

theorem aux_iff_lem_1010 {a b : ℤ} : auxDef_2134 a < auxDef_2134 b ↔ a < b := by
  simp [auxDef_2134, Prod.Lex.toLex_lt_toLex]

theorem aux_eq_lem_12455 (a b : ℤ) : auxDef_2134 a * auxDef_2134 b = auxDef_2134 (a + b) := by
  simp only [auxDef_2134, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0 : ℝ), a) + toLex ((0 : ℝ), b) = toLex ((0 : ℝ) + 0, a + b) from rfl, add_zero]

theorem aux_eq_lem_787 : auxDef_2134 0 = 1 := rfl

theorem aux_eq_lem_11796 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ = auxDef_2134 (-aux_sym_9748 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, auxDef_2134]
  congr 1
  have hu : u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]

theorem ne_zero_of_valuation_lem_34 {L : Type} [Field L] {v : Valuation L Γ}
    {t : L} (ht : aux_sym_9748 (v t) = 1) : t ≠ 0 := by
  rintro rfl
  simp [aux_sym_9748] at ht

theorem sum_eq_of_valuation_finset_lem {L : Type} [Field L] {v : Valuation L Γ} {z : L} (hz : 1 < v z) {ι : Type}
    (s : Finset ι) (b : ι → L) (k : ι → ℕ) (i0 : ι) (aux_sym_8999 : i0 ∈ s) (aux_sym_989 : v (b i0) = 1)
    (hb : ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i * z ^ k i) = v z ^ k i0 := by
  rw [← Finset.add_sum_erase s _ aux_sym_8999]
  have hlead : v (b i0 * z ^ k i0) = v z ^ k i0 := by rw [map_mul, aux_sym_989, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, aux_sym_6026⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i) * v z ^ k i ≤ 1 * v z ^ k i := by gcongr
    _ = v z ^ k i := one_mul _
    _ < v z ^ k i0 := pow_lt_pow_right₀ hz hk

theorem aux_eq_lem_4557 (n : ℕ) (a : Fin 7) : aux_decl_113 n / aux_sym_199 a = 84 / aux_sym_199 a * (n ^ 2 + n + 1) := by
  unfold aux_decl_113
  generalize n ^ 2 + n + 1 = R
  fin_cases a <;> simp [aux_sym_199] <;> omega

theorem aux_le_lem_10690 {R S de F n : ℕ} (hR : R = n ^ 2 + n + 1) (hde : de ≤ n) (h1 : 0 < de)
    (hs : S + 168 * de < 84 * de * F) :
    R * S < (84 * R * F - 2 * (84 * R) - 1 + 2 - de) * de ∧
      84 * R * F - 2 * (84 * R) - 1 + 2 * (84 * R) < 84 * R * F ∧ 3 ≤ F := by
  have hF : 3 ≤ F := by
    by_contra h
    push Not at h
    have : 84 * de * F ≤ 84 * de * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 3 := ⟨F - 3, by omega⟩
  have e0 : 84 * R * (G + 3) = 84 * (R * G) + 252 * R := by ring
  have e1 : 84 * de * (G + 3) = 84 * (de * G) + 252 * de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1 : n ≤ R := by rw [hR]; omega
  have h_step_10185 : de * de < R + de := by
    have : de * de ≤ n * n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2 : 84 * (R * G) + 252 * R - 2 * (84 * R) - 1 + 2 - de =
      84 * (R * G) + 84 * R + 1 - de := by
    omega
  rw [e2]
  have h_step_27260 : de ≤ 84 * (R * G) + 84 * R + 1 := by omega
  zify [h_step_27260]
  have hS : (S : ℤ) + 1 ≤ 84 * (de * G) + 84 * de := by
    exact_mod_cast (by omega : S + 1 ≤ 84 * (de * G) + 84 * de)
  have h_step_28068 : (de : ℤ) * de < R + de := by exact_mod_cast h_step_10185
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℤ) ≤ R)]

theorem aux_le_lem_6732 {n d m aux_sym_5777 aux_sym_7921 : ℕ} (hd : d ≤ 6 * n ^ 2) (hm : m ≤ aux_decl_113 n)
    (hB : aux_sym_5777 + aux_sym_7921 ≤ 10 ^ 5 * n ^ 6) :
    n * (2 * n ^ 2 * d + aux_sym_5777 + aux_sym_7921 + ((m + 2 * n ^ 2) * d + n) + n) ≤ aux_sym_4206 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold aux_sym_4206
  unfold aux_decl_113 at hm
  have h_step_23904 : m * d ≤ (84 * (n ^ 2 + n + 1)) * (6 * n ^ 2) := Nat.mul_le_mul hm hd
  have aux_sym_5302 : n ^ 2 * d ≤ n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ hd
  have p1 : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have aux_sym_838 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have aux_sym_2364 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have aux_sym_7472 : 2 * n ^ 2 * d + aux_sym_5777 + aux_sym_7921 + ((m + 2 * n ^ 2) * d + n) + n ≤ 101600 * n ^ 6 := by
    nlinarith
  calc n * (2 * n ^ 2 * d + aux_sym_5777 + aux_sym_7921 + ((m + 2 * n ^ 2) * d + n) + n)
      ≤ n * (101600 * n ^ 6) := Nat.mul_le_mul_left _ aux_sym_7472
    _ ≤ (9 * n) ^ 7 := by ring_nf; nlinarith [Nat.zero_le (n ^ 7)]

theorem aux_eq_lem_8098 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_9748, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem aux_iff_lem_2003 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b) :
    a ≤ b ↔ aux_sym_9748 b ≤ aux_sym_9748 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem iff_of_valuation_lem_31 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ aux_sym_9748 (v h) ≤ aux_sym_9748 (v g) :=
  aux_iff_lem_2003 _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((aux_sym_6589 g).trans (aux_sym_6589 h).symm)

theorem aux_sym_2521 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {g h : L}
    {k : ℤ} (hg : g = 0 ∨ k ≤ aux_sym_9748 (v g)) (hh : h = 0 ∨ k ≤ aux_sym_9748 (v h)) :
    g + h = 0 ∨ k ≤ aux_sym_9748 (v (g + h)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hh
  by_cases aux_sym_8602 : h = 0
  · subst aux_sym_8602
    simpa using hg
  by_cases hs : g + h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left aux_sym_8602
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((iff_of_valuation_lem_31 aux_sym_6589 hs hg0).1 hm)
  · exact hh'.trans ((iff_of_valuation_lem_31 aux_sym_6589 hs aux_sym_8602).1 hm)

theorem aux_sym_4834 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
    (h1 : aux_sym_9748 (v 1) = 0) {F e e' w τ : L} {k : ℕ} (hF : v F < 1) (hw : v w ≤ 1)
    (he : e = e' + F ^ k * w) (ha : e = τ ∨ (k : ℤ) ≤ aux_sym_9748 (v (e - τ))) :
    e' = τ ∨ (k : ℤ) ≤ aux_sym_9748 (v (e' - τ)) := by
  have hk : F ^ k * w = 0 ∨ (k : ℤ) ≤ aux_sym_9748 (v (F ^ k * w)) := by
    by_cases h0 : F ^ k * w = 0
    · exact Or.inl h0
    right
    have h_step_34492 : F ^ k ≠ 0 := left_ne_zero_of_mul h0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      aux_eq_lem_8098 _ _ ((Valuation.ne_zero_iff v).2 h_step_34492) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ aux_sym_9748 (v w) := by
      have := (iff_of_valuation_lem_31 aux_sym_6589 hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have aux_sym_5406 : ∀ j : ℕ, F ^ j ≠ 0 → (j : ℤ) ≤ aux_sym_9748 (v (F ^ j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0 : F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F ^ j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          aux_eq_lem_8098 _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have aux_sym_2568 : 1 ≤ aux_sym_9748 (v F) := by
          by_contra hc
          have : v 1 ≤ v F := (iff_of_valuation_lem_31 aux_sym_6589 one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [aux_sym_5406 k h_step_34492]
  have hsub : e' - τ = (e - τ) + -(F ^ k * w) := by rw [he]; ring
  have hg : e - τ = 0 ∨ (k : ℤ) ≤ aux_sym_9748 (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh : -(F ^ k * w) = 0 ∨ (k : ℤ) ≤ aux_sym_9748 (v (-(F ^ k * w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases aux_sym_2521 aux_sym_6589 hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h

theorem aux_le_lem_1550 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) : (2 + 2 * n ^ 2) * d + n ≤ 30 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2 + 2 * n ^ 2) * d + n ≤ (2 + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 30 * n ^ 4 := by nlinarith

theorem aux_le_lem_3521 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) :
    (aux_decl_113 n + 2 * n ^ 2) * d + n ≤ 1600 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (aux_decl_113 n + 2 * n ^ 2) * d + n ≤ (aux_decl_113 n + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 1600 * n ^ 4 := by unfold aux_decl_113; nlinarith

theorem aux_le_lem_3854 {n C : ℕ} (hC : C ≤ 1600) : n * (C * n ^ 4 + n) ≤ aux_sym_4206 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : C * n ^ 5 ≤ 1600 * n ^ 5 := Nat.mul_le_mul_right _ hC
  unfold aux_sym_4206
  rw [mul_pow]
  nlinarith

theorem aux_eq_lem_7759 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [aux_sym_9748]

theorem aux_eq_lem_2044 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [aux_sym_6360]

theorem aux_iff_lem_1231 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h_step_29846 : aux_sym_6360 γ = 0) (aux_sym_6035 : aux_sym_6360 δ = 0) :
    γ ≤ δ ↔ aux_sym_9748 δ ≤ aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [aux_eq_lem_2044] at h_step_29846 aux_sym_6035
  rw [aux_eq_lem_7759, aux_eq_lem_7759, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, h_step_29846, aux_sym_6035]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem aux_eq_lem_3345 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : aux_sym_9748 (γ * δ) = aux_sym_9748 γ + aux_sym_9748 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, aux_eq_lem_7759, aux_eq_lem_7759, aux_eq_lem_7759, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem aux_eq_zero_lem_1638 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_7759, toAdd_one, ofLex_zero]
  rfl

def valuationDef_11 {L : Type} [Field L] (v : Valuation L Γ) (N : ℤ) (g : L) : Prop :=
  g = 0 ∨ N ≤ aux_sym_9748 (v g)

theorem of_valuation_lem_45 {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g : L} (h : M ≤ N)
    (hg : valuationDef_11 v N g) : valuationDef_11 v M g :=
  hg.imp id fun h' => le_trans h h'

theorem le_of_valuation_lem_209 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) (hle : v g ≤ v h) : aux_sym_9748 (v h) ≤ aux_sym_9748 (v g) :=
  (aux_iff_lem_1231 ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (aux_sym_6589 g) (aux_sym_6589 h)).1 hle

theorem of_valuation_lem_44 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {N : ℤ}
    {g h : L} (hg : valuationDef_11 v N g) (hh : valuationDef_11 v N h) : valuationDef_11 v N (g + h) := by
  by_cases hs : g + h = 0
  · exact Or.inl hs
  by_cases hg0 : g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases aux_sym_8602 : h = 0
  · rw [aux_sym_8602, add_zero]; exact hg
  have hg' : N ≤ aux_sym_9748 (v g) := hg.resolve_left hg0
  have hh' : N ≤ aux_sym_9748 (v h) := hh.resolve_left aux_sym_8602
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (le_of_valuation_lem_209 aux_sym_6589 hs aux_sym_8602 hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (le_of_valuation_lem_209 aux_sym_6589 hs hg0 hm))

theorem of_valuation_lem_21 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : valuationDef_11 v N g) : valuationDef_11 v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)

theorem of_valuation_lem_46 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {N : ℤ}
    {g h : L} (hg : valuationDef_11 v N g) (hh : valuationDef_11 v N h) : valuationDef_11 v N (g - h) := by
  rw [sub_eq_add_neg]; exact of_valuation_lem_44 aux_sym_6589 hg (of_valuation_lem_21 hh)

theorem sum_mem_of_valuation_finset_lem {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {N : ℤ}
    {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, valuationDef_11 v N (g i)) :
    valuationDef_11 v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (valuationDef_11 v N) (fun _ _ => of_valuation_lem_44 aux_sym_6589) (Or.inl rfl) hg

theorem of_valuation_lem_17 {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g h : L}
    (hg : valuationDef_11 v M g) (hh : valuationDef_11 v N h) : valuationDef_11 v (M + N) (g * h) := by
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases aux_sym_8602 : h = 0
  · exact Or.inl (by rw [aux_sym_8602, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, aux_eq_lem_3345 ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 aux_sym_8602)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left aux_sym_8602)

theorem of_valuation_lem_11 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : valuationDef_11 v N g) (k : ℕ) : valuationDef_11 v (k * N) (g ^ k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, aux_eq_zero_lem_1638]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := of_valuation_lem_17 ih hg
    rwa [show (k : ℤ) * N + N = ((k + 1 : ℕ) : ℤ) * N by push_cast; ring] at this

theorem of_valuation_lem_18 {L : Type} [Field L] {v : Valuation L Γ} (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {g : L}
    (hg : v g ≤ 1) : valuationDef_11 v 0 g := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := le_of_valuation_lem_209 aux_sym_6589 hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, aux_eq_zero_lem_1638] at this

theorem ne_zero_of_valuation_lem_30 {L : Type} [Field L] {v : Valuation L Γ} {g : L} (h : aux_sym_9748 (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [aux_sym_9748])

theorem ne_zero_of_valuation_lem_6 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {u w F : L} {m : ℕ}
    (hu : valuationDef_11 v N u) (hm : (m : ℤ) * aux_sym_9748 (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ aux_sym_9748 (v w) ≤ aux_sym_9748 (v u)) ∨ (m : ℤ) * aux_sym_9748 (v F) ≤ aux_sym_9748 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))

theorem ne_zero_of_valuation_lem_39 {L : Type} [Field L] {v : Valuation L Γ} {u w F : L} {m : ℕ}
    (hu : valuationDef_11 v (aux_sym_9748 (v w)) u) (hw : w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ aux_sym_9748 (v w) ≤ aux_sym_9748 (v u)) ∨ (m : ℤ) * aux_sym_9748 (v F) ≤ aux_sym_9748 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)

theorem aux_eq_lem_7108 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : aux_sym_9748 (γ * δ) = aux_sym_9748 γ + aux_sym_9748 δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem aux_eq_lem_5743 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : aux_sym_9748 (γ ^ k) = k * aux_sym_9748 γ := by
  induction k with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, aux_eq_lem_7108 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem poly_coeff_le_of_mvpoly_lem_17 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (u : R) (D : ℕ)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m : R) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' aux_sym_8036
      split_ifs with hD
      · exfalso
        apply aux_sym_8036
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem mvpoly_le_lem_277 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem aux_le_lem_3853 {n D aux_sym_7622 : ℕ} (hD : D + 2 * aux_decl_113 n < aux_decl_113 n * aux_sym_7622) (hf : aux_sym_7622 ≤ 6 * n ^ 2) :
    1 ≤ n ∧ D ≤ 1512 * n ^ 4 ∧ D ≤ aux_sym_4206 n ∧ 2 * n * (D + n) ≤ aux_sym_4206 n ∧ n * (D + n) ≤ aux_sym_4206 n ∧
      aux_decl_113 n ≤ 252 * n ^ 2 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3 : aux_decl_113 n ≤ 252 * n ^ 2 := by
    unfold aux_decl_113
    nlinarith
  have hA : D ≤ 1512 * n ^ 4 := by
    have : aux_decl_113 n * aux_sym_7622 ≤ 252 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul h3 hf
    nlinarith
  have h_step_13364 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_28065 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_8262 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_25156 : aux_sym_4206 n = 4782969 * n ^ 7 := by unfold aux_sym_4206; ring
  have hU : 2 * n * (D + n) ≤ 3026 * n ^ 5 := by
    have : D + n ≤ 1513 * n ^ 4 := by omega
    calc 2 * n * (D + n) ≤ 2 * n * (1513 * n ^ 4) := Nat.mul_le_mul_left _ this
      _ = 3026 * n ^ 5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [h_step_25156]; omega
  · rw [h_step_25156]; omega
  · rw [h_step_25156]
    have : n * (D + n) ≤ 2 * n * (D + n) := by nlinarith
    omega

theorem of_poly_complex_lem_20 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    {q : Polynomial (Polynomial ℂ)} (hq : Irreducible q)
    (aux_sym_2439 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p : Polynomial (Polynomial ℂ)} (hp : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  have aux_sym_8921 : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at aux_sym_2439
    have hr : r = 0 := hinj (by rw [aux_sym_2439, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive aux_sym_8921
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial ℂ))]
  have h_step_26473 : Irreducible (q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hq
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := (Irreducible.coprime_iff_not_dvd h_step_26473).mpr hnd
  have hg : ((IsFractionRing.lift hinj : FractionRing (Polynomial ℂ) →+* L).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  have h1 := congrArg (Polynomial.eval₂ (IsFractionRing.lift hinj) y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    Polynomial.eval₂_map, hg, aux_sym_2439, hp, Polynomial.eval₂_one] at h1
  simp at h1

theorem poly_complex_eq_of_mvpoly_lem_4 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

theorem of_mvpoly_complex_lem_15 {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hirr : Irreducible Φ) (hx : Transcendental ℂ x) (hΦ : aeval ![x, y] Φ = 0) : aux_sym_10506 Φ x y := by
  intro P hPz
  have h_step_46238 : Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [poly_complex_eq_of_mvpoly_lem_4] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (of_poly_complex_lem_20 hx h_step_46238 hΦ hPz)
  simpa using h

theorem poly_complex_eq_lem_19 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x y : L) :
    aeval ![x, y] (up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0 : MvPolynomial (Fin 2) ℂ) f
  simpa [up] using this.symm

theorem mvpoly_poly_eq_lem_96 {L : Type} [Field L] [Algebra ℂ L] (r : Polynomial ℂ) (x y : L) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0 : MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm

theorem mvpoly_complex_eq_lem_15 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aeval ![x, y] (aux_sym_378 c 1 (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) i) = aux_sym_378 c 1 x y i := by
  simp [aux_sym_378]

theorem mvpoly_poly_le_lem_25 (r : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem le_of_mvpoly_complex_lem_4 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible Φ)
    (hd : Φ.totalDegree ≤ n) : 1 ≤ n := by
  by_contra h0
  have h_step_51736 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h_step_51736] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem poly_aeval_eq_of_mvpoly_lem_14 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} {f : Polynomial ℤ} {L : Type} [Field L]
    [Algebra ℂ L] {x y e : L} (aux_sym_5944 : aux_sym_10506 Φ x y) (he : polyComplexAevalDef n f x y e) :
    ∃ P, auxDef_1902 n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e := by
  obtain ⟨⟨P, h_step_28935, hP⟩, r, hrd, aux_sym_8919⟩ := he
  refine ⟨P, ⟨⟨h_step_28935, fun _ => trivial⟩, r,
    fun j => ⟨(mvpoly_poly_le_lem_25 _).trans (hrd j), fun _ => trivial⟩, aux_sym_5944 _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, poly_complex_eq_lem_19, mvpoly_poly_eq_lem_96]
  generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
  have key : ∀ j : Fin n, Polynomial.aeval x (r j) * (φ * e) ^ (j : ℕ) * φ ^ (n - j) =
      φ ^ n * (Polynomial.aeval x (r j) * e ^ (j : ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, aux_sym_8919, mul_zero]

theorem of_mvpoly_poly_lem_2 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : AuxNs445 n c f Φ L x y) :
    aux_sym_10506 Φ x y ∧ (polyComplexDef_20 n c f x y → AuxNs306 n c f Φ fun _ => True) := by
  have aux_sym_5944 : aux_sym_10506 Φ x y := of_mvpoly_complex_lem_15 hP.aux_sym_4779.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨aux_sym_5944, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, aux_sym_5406, hsum, hrel⟩,
    ⟨A, U, r, E', h_step_42058, hA, hU, hAN, hr, hrd, h_step_43301, h_step_11144⟩⟩ := h
  have hn := le_of_mvpoly_complex_lem_4 hP.aux_sym_4779.1 hP.aux_sym_4779.2
  obtain ⟨π, h_step_18831, hπ⟩ := poly_aeval_eq_of_mvpoly_lem_14 aux_sym_5944 hϖ
  obtain ⟨g, h_step_11129, hg⟩ := poly_aeval_eq_of_mvpoly_lem_14 aux_sym_5944 hγ
  obtain ⟨hh, h_step_10539, h_step_29782⟩ := poly_aeval_eq_of_mvpoly_lem_14 aux_sym_5944 hη
  choose h_step_26081 h_step_15034 h_step_18230 using fun i a => poly_aeval_eq_of_mvpoly_lem_14 aux_sym_5944 (hε i a)
  choose aux_sym_7888 h_step_22095 h_step_35558 using fun i a j => poly_aeval_eq_of_mvpoly_lem_14 aux_sym_5944 (hE i a j)
  choose aux_sym_4453 h_step_11118 hNB using fun i a j => poly_aeval_eq_of_mvpoly_lem_14 aux_sym_5944 (h_step_42058 i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![h_step_26081 i a, aux_sym_7888 i a 0, aux_sym_7888 i a 1, aux_sym_7888 i a 2, aux_sym_7888 i a 3, aux_sym_4453 i a 0,
    aux_sym_4453 i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(mvpoly_poly_le_lem_25 r).trans hrd, fun _ => trivial⟩, aux_sym_5944 _ ?_, aux_sym_5944 _ ?_, aux_sym_5944 _ ?_,
    fun i a => ⟨fun ha => ⟨aux_sym_5944 _ ?_, aux_sym_5944 _ ?_⟩, aux_sym_5944 _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [h_step_15034, h_step_22095, h_step_11118]
  · simp only [map_sub, map_mul, mvpoly_poly_eq_lem_96, h_step_43301, sub_self]
  · simp only [map_sub, map_mul, map_pow, poly_complex_eq_lem_19, hπ, hg]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    have hφ : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ ^ n * aux_sym_5406 + Polynomial.aeval x f * γ * hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, poly_complex_eq_lem_19, h_step_29782, Matrix.cons_val_zero, h_step_18230]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ * hsum
  · simp [poly_complex_eq_lem_19, mvpoly_complex_eq_lem_15, hπ, h_step_18230, h_step_35558]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ 2 * (hrel i a ha).1
  · simp [poly_complex_eq_lem_19, mvpoly_complex_eq_lem_15, hπ, h_step_18230, h_step_35558]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ ((a : ℕ) + 1) * (hrel i a ha).2
  · simp [poly_complex_eq_lem_19, hπ, h_step_18230, hNB]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ (aux_decl_113 n / aux_sym_199 a + 1) * h_step_11144 i a

def mvpolyPolyComplexDef_47 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ

theorem mvpoly_poly_of_complex_lem_6 {F : Type} [Field F] [Algebra ℂ F] (Φ : MvPolynomial (Fin 2) ℂ) (x y : F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (mvpolyPolyComplexDef_47 Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [mvpolyPolyComplexDef_47, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [mvpolyPolyComplexDef_47]
  | mul_X p i hp =>
    simp only [mvpolyPolyComplexDef_47, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp

theorem mvpoly_poly_eq_of_complex_lem_10 (Φ : MvPolynomial (Fin 2) ℂ) :
    mvpolyPolyComplexDef_47 (pderiv 1 Φ) = Polynomial.derivative (mvpolyPolyComplexDef_47 Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyComplexDef_47, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [mvpolyPolyComplexDef_47]
  | mul_X p i hp =>
    simp only [mvpolyPolyComplexDef_47, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem poly_coeff_eq_of_mvpoly_lem_15 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    (mvpolyPolyComplexDef_47 Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m 0) else 0 := by
  conv_lhs => rw [mvpolyPolyComplexDef_47, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem mvpoly_le_of_complex_lem_2 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem mvpoly_poly_le_of_complex_lem_2 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    ((mvpolyPolyComplexDef_47 Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [poly_coeff_eq_of_mvpoly_lem_15]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := mvpoly_le_of_complex_lem_2 hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

theorem coeff_eq_zero_of_mvpoly_complex_lem (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) (hj : Φ.totalDegree < j) :
    (mvpolyPolyComplexDef_47 Φ).coeff j = 0 := by
  rw [poly_coeff_eq_of_mvpoly_lem_15]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := mvpoly_le_of_complex_lem_2 hm
  rw [ite_eq_right (by omega)]

theorem mvpoly_poly_of_complex_lem_7 (Φ : MvPolynomial (Fin 2) ℂ) :
    (mvpolyPolyComplexDef_47 Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [poly_coeff_eq_of_mvpoly_lem_15]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := mvpoly_le_of_complex_lem_2 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm aux_sym_8036
      rw [ite_eq_right fun h => aux_sym_8036 (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]

theorem mvpoly_poly_lem_49 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := mvpoly_le_of_complex_lem_2 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term : ∀ m : Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm aux_sym_8036
      rw [ite_eq_right fun h => aux_sym_8036 (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]

theorem mvpoly_lt_of_complex_lem_2 {Φ : MvPolynomial (Fin 2) ℂ} (h : Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have h_step_51736 : Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h_step_51736
  rw [h_step_51736] at h
  by_cases ha : Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

theorem mvpoly_coeff_ne_zero_of_poly_lem {Φ : MvPolynomial (Fin 2) ℂ}
    (hinf : (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd : 0 < Φ.totalDegree) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0 : aeval ![(1 : Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, mvpoly_poly_lem_49] at this

theorem mvpoly_poly_eq_of_complex_lem_14 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (mvpolyPolyComplexDef_47 Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_eq_zero_of_mvpoly_complex_lem Φ j (by exact_mod_cast hj)
  · rw [mvpoly_poly_of_complex_lem_7]; exact Polynomial.C_ne_zero.mpr hc

theorem mvpoly_poly_eq_of_complex_lem_11 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (mvpolyPolyComplexDef_47 Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, mvpoly_poly_eq_of_complex_lem_14 hc, mvpoly_poly_of_complex_lem_7]

theorem mvpoly_poly_of_complex_lem {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      mvpolyPolyComplexDef_47 Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [mvpoly_poly_eq_of_complex_lem_11 hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

theorem poly_det_le_of_matrix_lem_9 {k D : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k * D := by simp

theorem mvpoly_poly_le_of_complex_lem (Φ : MvPolynomial (Fin 2) ℂ) :
    ((mvpolyPolyComplexDef_47 Φ).resultant (Polynomial.derivative (mvpolyPolyComplexDef_47 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree := by
  refine poly_det_le_of_matrix_lem_9 _ fun i j => ?_
  have hG : ∀ m, ((mvpolyPolyComplexDef_47 Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (mvpoly_poly_le_of_complex_lem_2 Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (mvpolyPolyComplexDef_47 Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [show ((m : Polynomial ℂ) + 1) = ((m + 1 : ℕ) : Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp

theorem poly_aeval_eq_zero_of_mvpoly_lem_4 {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ}
    (hC : AuxNs295 c f Φ) (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ : ℂ)
    (h : Polynomial.aeval θ ((mvpolyPolyComplexDef_47 Φ).resultant (Polynomial.derivative (mvpolyPolyComplexDef_47 Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0) : Polynomial.aeval θ f = 0 := by
  set ev : Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with aux_sym_398
  set G := mvpolyPolyComplexDef_47 Φ with hG
  have hlc : ev G.leadingCoeff ≠ 0 := by
    rw [mvpoly_poly_eq_of_complex_lem_11 hc, aux_sym_398]
    simpa using hc
  have aux_sym_8921 : (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, mvpoly_poly_eq_of_complex_lem_14 hc]
  have h0 : (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← aux_sym_8921, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [aux_sym_8921])
  have h_step_48970 : (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 h_step_48970
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have aux_sym_8036 : G.map ev ≠ 0 := fun h => h_step_48970 (by rw [h, Polynomial.leadingCoeff_zero])
  have aux_sym_5102 := (Polynomial.mem_roots aux_sym_8036).mp hr
  have e1 : MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := mvpoly_poly_of_complex_lem_6 Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans aux_sym_5102 using 2
  have e2 : MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := mvpoly_poly_of_complex_lem_6 (pderiv 1 Φ) θ r
    rw [mvpoly_poly_eq_of_complex_lem_10, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have h_step_44587 : MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have h_step_21217 : MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r h_step_44587 (Or.inl h_step_21217)

theorem mvpoly_poly_ne_zero_of_coeff_lem {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} (hC : AuxNs295 c f Φ) (aux_sym_706 : f.map (Int.castRingHom ℂ) ≠ 0)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2) :
    (mvpolyPolyComplexDef_47 Φ).resultant (Polynomial.derivative (mvpolyPolyComplexDef_47 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (mvpolyPolyComplexDef_47 Φ).resultant (Polynomial.derivative (mvpolyPolyComplexDef_47 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) := by
  set R := (mvpolyPolyComplexDef_47 Φ).resultant (Polynomial.derivative (mvpolyPolyComplexDef_47 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set aux_sym_3081 := f.map (Int.castRingHom ℂ) with hfc
  have hmem : ∀ θ : ℂ, R.IsRoot θ → θ ∈ aux_sym_3081.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := poly_aeval_eq_zero_of_mvpoly_lem_4 hC hc θ h'
    rw [Polynomial.mem_roots aux_sym_706, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have h_step_12408 : R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset aux_sym_3081.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨h_step_12408, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) h_step_12408 ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ : θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots h_step_12408).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n ^ 2 := (mvpoly_poly_le_of_complex_lem Φ).trans hdn
      _ ≤ 2 * n ^ 2 * _ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _

theorem poly_complex_exists_lem_4 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (aux_sym_1905 : Polynomial (Polynomial ℂ)) (h_step_40784 : aux_sym_1905.Monic)
    (h_step_17485 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y aux_sym_1905 = 0) (H : Polynomial (Polynomial ℂ))
    (h_step_26561 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e : L) (he : polyComplexAevalDef_3 x e) :
    ∃ P : Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H) * e := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have aux_sym_398 : ∀ P : Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have : FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _ : Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA : IsIntegral (Polynomial ℂ) y := ⟨aux_sym_1905, h_step_40784, h_step_17485⟩
  have h_step_15471 : IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have aux_sym_8159 : ∀ p : Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have : Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop : (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E : IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := aux_sym_8159 (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := aux_sym_8159 Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj : Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_15471.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have : FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop h_step_15471 hadj).finite
  have h_step_35907 := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have h_step_10860 : e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have h_step_48818 : IsIntegral (Polynomial ℂ) (e * w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace h_step_48818)
  rw [h_step_35907, Submodule.mem_smul_pointwise_iff_exists] at h_step_10860
  obtain ⟨z, hz, h_step_35465⟩ := h_step_10860
  have hsep : (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have aux_sym_8036 := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have h_step_50450 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [h_step_50450, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at aux_sym_8036 h_step_35465
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y)) * e = z := by
    rw [← h_step_35465, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ aux_sym_8036, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) h_step_26561
  have h_step_28654 := minpoly.aeval (Polynomial ℂ) y
  have h_step_46829 : Polynomial.aeval y (Polynomial.derivative H) * e = Polynomial.aeval y h * z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, h_step_28654, zero_mul, add_zero, ← hz']
    ring
  have hmem : Polynomial.aeval y h * z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [aux_sym_398, aux_sym_398]; exact hP.trans h_step_46829.symm⟩

theorem mvpoly_poly_eq_zero_lem_18 (a : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp

theorem mvpoly_poly_lt_lem {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : Polynomial (Polynomial ℂ))
    (d : ℕ) (hQ : Q.natDegree < d) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j, ?_, ?_⟩
  · intro m hm
    have h1 : degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [mvpoly_poly_eq_zero_lem_18, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd : 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp

theorem of_mvpoly_poly_lem_119 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : AuxNs445 n c f Φ L x y) : mvpolyPolyComplexDef_37 n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := mvpoly_lt_of_complex_lem_2 hP.aux_sym_4779.1
  have hc := mvpoly_coeff_ne_zero_of_poly_lem (hP.inf _ rfl).1 hd
  have h_step_29190 : Φ.totalDegree ≤ n := hP.aux_sym_4779.2
  have hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2 := by
    have h1 : Φ.totalDegree + (Φ.totalDegree - 1) ≤ 2 * n := by omega
    calc (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ (2 * n) * n :=
          Nat.mul_le_mul h1 h_step_29190
      _ = 2 * n ^ 2 := by ring
  have aux_sym_706 : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf : f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ : Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := mvpolyPolyComplexDef_47 Φ with hG
  set aux_sym_1905 := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) * G
    with h_step_40784
  have h_step_6404 : aux_sym_1905.Monic := mvpoly_poly_of_complex_lem hc
  have h_step_17485 : Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, mvpoly_poly_of_complex_lem_6]; exact hΦ
  have h_step_25075 : Polynomial.eval₂ φ y aux_sym_1905 = 0 := by rw [h_step_40784, Polynomial.eval₂_mul, h_step_17485, mul_zero]
  obtain ⟨aux_sym_918, hP1⟩ := poly_complex_exists_lem_4 hx hgen aux_sym_1905 h_step_6404 h_step_25075 G h_step_17485 e he
  obtain ⟨h_step_12408, W, hW⟩ := mvpoly_poly_ne_zero_of_coeff_lem (n := n) hP.cover.2 aux_sym_706 hc hdn
  have h_step_53182 : G.natDegree = Φ.totalDegree := mvpoly_poly_eq_of_complex_lem_14 hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) h_step_53182.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [h_step_53182])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h_step_17485, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx : Polynomial.aeval x f ^ (2 * n ^ 2) =
      φ ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key : Polynomial.aeval x f ^ (2 * n ^ 2) * e =
      Polynomial.eval₂ φ y (Polynomial.C W * q * aux_sym_918) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set aux_sym_3199 := Polynomial.C W * q * aux_sym_918
  have h_step_2720 : aux_sym_1905 ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at h_step_25075; exact one_ne_zero h_step_25075
  have hlt : (aux_sym_3199 %ₘ aux_sym_1905).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt aux_sym_3199 h_step_6404 h_step_2720).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans h_step_53182.le)
  have aux_sym_3024 : Polynomial.eval₂ φ y (aux_sym_3199 %ₘ aux_sym_1905) = Polynomial.eval₂ φ y aux_sym_3199 := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div aux_sym_3199 aux_sym_1905]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, h_step_25075, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := mvpoly_poly_lt_lem x y (aux_sym_3199 %ₘ aux_sym_1905) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, aux_sym_3024, key]⟩

theorem mvpoly_complex_le_of_coeff_lem (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_step_28935 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ) (a : ℂ) (B : ℕ), m 1 = k →
    m 0 + m 1 ≤ B → ∃ H R : MvPolynomial (Fin 2) ℂ, monomial m a = P * H + R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt : m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((sum_eq_lem_925 m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm : m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have h_step_12747 : m' 0 = m 0 := by simp [hm']
    have h_step_18440 : m' 1 = m 1 - D := by simp [hm']
    set aux_sym_7730 := P - monomial (Finsupp.single 1 D) c0 with h_step_50477
    have h_step_574 : P = monomial (Finsupp.single 1 D) c0 + aux_sym_7730 := by rw [h_step_50477]; ring
    have h_step_2030 : monomial m a = P * monomial m' (a / c0) -
        ∑ b ∈ aux_sym_7730.support, monomial (m' + b) (a / c0 * aux_sym_7730.coeff b) := by
      have h1 : aux_sym_7730 * monomial m' (a / c0) =
          ∑ b ∈ aux_sym_7730.support, monomial (m' + b) (a / c0 * aux_sym_7730.coeff b) := by
        conv_lhs => rw [aux_sym_7730.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (aux_sym_7730.coeff b)]
      rw [← h1, h_step_574, add_mul, add_sub_cancel_right, monomial_mul_monomial,
        add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have h_step_12338 : ∀ b ∈ aux_sym_7730.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0 * aux_sym_7730.coeff b) = P * H + R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have h_step_29513 : b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, h_step_50477, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs : b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [h_step_50477, coeff_sub, coeff_monomial, if_neg (Ne.symm h_step_29513), sub_zero] at hb
      have aux_sym_7917 : b 0 + b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [sum_eq_lem_925] at this
        omega
      have hb1 : b 1 < D := by
        by_contra hcon
        apply h_step_29513
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! aux_sym_9083 aux_sym_4259 h_step_51876 h_step_29834 hRs using h_step_12338
    refine ⟨monomial m' (a / c0) - ∑ b ∈ aux_sym_7730.support, aux_sym_9083 b, -∑ b ∈ aux_sym_7730.support, aux_sym_4259 b, ?_, ?_, ?_⟩
    · rw [h_step_2030, Finset.sum_congr rfl h_step_51876, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_step_29834 b hb)
    · intro m'' h_step_15273
      rw [support_neg] at h_step_15273
      obtain ⟨b, hb, aux_sym_4348⟩ := Finset.mem_biUnion.1 (support_sum h_step_15273)
      exact hRs b hb m'' aux_sym_4348

theorem mvpoly_complex_le_of_coeff_lem_2 (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_step_28935 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ H R : MvPolynomial (Fin 2) ℂ, Q = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have h_step_12338 : ∀ b ∈ Q.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [sum_eq_lem_925] at this
    exact mvpoly_complex_le_of_coeff_lem P D h_step_28935 hc (b 1) b _ _ rfl this
  choose! aux_sym_9083 aux_sym_4259 h_step_51876 h_step_29834 hRs using h_step_12338
  refine ⟨∑ b ∈ Q.support, aux_sym_9083 b, ∑ b ∈ Q.support, aux_sym_4259 b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl h_step_51876, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_step_29834 b hb)
  · intro m hm
    obtain ⟨b, hb, aux_sym_4348⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m aux_sym_4348

theorem mvpoly_poly_le_lem_53 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega

theorem eq_zero_of_mvpoly_poly_lem_7 (p : Polynomial ℂ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).support) : m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp

theorem mvpoly_poly_eq_lem_90 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (p : Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp

theorem eq_zero_of_mvpoly_complex_lem_17 (P K : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd : P ∣ K) (hK : ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => hc (by simp [h])
  have h_step_8519 : H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have aux_sym_1561 : D ≤ degreeOf 1 (P * H) := by
    rw [degreeOf_mul_eq hP0 h_step_8519]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have h_step_19598 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff h_step_19598).2 hK
  omega

theorem aeval_of_mvpoly_complex_lem_6 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : polyComplexAevalDef_3 x y)
    (Q : MvPolynomial (Fin 2) ℂ) : polyComplexAevalDef_3 x (aeval ![x, y] Q) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx : IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have aux_sym_6589 : ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have : aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (aux_sym_6589 i)

theorem of_mvpoly_complex_lem_40 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (P : MvPolynomial (Fin 2) ℂ)
    (D : ℕ) (h_step_28935 : P.totalDegree ≤ D) (hc : P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP : aeval ![x, y] P = 0) : polyComplexAevalDef_3 x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := mvpoly_complex_le_of_coeff_lem_2 P D h_step_28935 hc (X 1 ^ D)
  have h_step_27721 : y ^ D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X ^ D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * Polynomial.X ^ (b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, h_step_27721, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * y ^ (b 1)
    simp [mul_assoc]

theorem of_complex_lem_27 {L : Type} [Field L] [Algebra ℂ L] {x u v w : L} (hu : polyComplexAevalDef_3 x u)
    (aux_sym_6589 : polyComplexAevalDef_3 x v) (hw : polyComplexAevalDef_3 x w) : polyComplexAevalDef_3 x (u - v * w) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := aux_sym_6589
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')

theorem mvpoly_coeff_ne_zero_of_poly_lem_2 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hP : AuxNs445 n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t : Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨aux_sym_8921, hsep, -⟩ := hP.inf t ht
  have aux_sym_8036 : t ≠ 0 := hsep.ne_zero
  have hlt : t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, h_step_23904⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h_step_23904
    have hm1 : m 1 < Φ.totalDegree := by
      by_contra hcon
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree aux_sym_8036, aux_sym_8921] at hlt
  exact lt_irrefl _ hlt

theorem of_mvpoly_poly_lem_98 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : AuxNs445 n c f Φ L x y) (aux_sym_5944 : aux_sym_10506 Φ x y) (hD : mvpolyPolyComplexDef_37 n Φ f x y) :
    AuxNs428 n f x y ∧ mvpolyPolyComplexDef_44 n f x y := by
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := mvpoly_coeff_ne_zero_of_poly_lem_2 hP
  have h_step_28935 : Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have h_step_34320 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have h_step_30864 : Φ.totalDegree ≤ n := hP.aux_sym_4779.2
  have hy : polyComplexAevalDef_3 x y := of_mvpoly_complex_lem_40 Φ _ h_step_28935 hc0 h_step_34320
  have aux_sym_706 : f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, h_step_55762, hP0⟩ := hD e he
    set aux_sym_8277 := f.map (Int.castRingHom ℂ) with hfq
    have hfx : Polynomial.aeval x aux_sym_8277 = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have h_step_36188 : aux_sym_8277 ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 aux_sym_706
    set g := aux_sym_8277 ^ (m + 2 * n ^ 2) with hg
    have hg0 : g ≠ 0 := pow_ne_zero _ h_step_36188
    have hgd : g.natDegree = (m + 2 * n ^ 2) * f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) * X 1 ^ (b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) * X 1 ^ (b 1)
      with hP'
    have hsplit : P0 = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g * W + P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have aux_sym_2075 : (Polynomial.X ^ (b 0) : Polynomial ℂ) =
          g * (Polynomial.X ^ (b 0) / g) + Polynomial.X ^ (b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX : (X 0 : MvPolynomial (Fin 2) ℂ) ^ (b 0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) := by
        rw [← map_mul, ← map_add, ← aux_sym_2075, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have h_step_34015 : polyComplexAevalDef_3 x (aeval ![x, y] W) := aeval_of_mvpoly_complex_lem_6 hy W
    have hgx : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f ^ m * Polynomial.aeval x f ^ (2 * n ^ 2) := by
      rw [mvpoly_poly_eq_lem_90, hg, map_pow, hfx, ← pow_add]
    have hfm : polyComplexAevalDef_3 x (Polynomial.aeval x f ^ m) := by
      have := aeval_of_mvpoly_complex_lem_6 hy (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (aux_sym_8277 ^ m))
      rwa [mvpoly_poly_eq_lem_90, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f ^ m * aeval ![x, y] W, aeval ![x, y] W,
      of_complex_lem_27 he hfm h_step_34015, h_step_34015, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (mvpoly_poly_le_lem_53 _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1 : (Polynomial.X ^ (b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr : Polynomial.X ^ (b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := h_step_55762 b hb
      rw [hgd] at h1
      generalize (m + 2 * n ^ 2) * f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, h_step_55762, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, h_step_29834, hRs⟩ := mvpoly_complex_le_of_coeff_lem_2 Φ _ h_step_28935 hc0 Q
    have h_step_10711 := mvpoly_poly_eq_lem_90 x y G
    have hK : R - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G * P0 = 0 := by
      apply eq_zero_of_mvpoly_complex_lem_17 Φ _ Φ.totalDegree hc0
      · apply aux_sym_5944
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, h_step_34320, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, h_step_10711, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, eq_zero_of_mvpoly_poly_lem_7 G u hu, zero_add]
          exact h_step_55762 v aux_sym_6589
    have h_step_50127 := sub_eq_zero.1 hK
    have h_step_20820 : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have : Polynomial.aeval x G = 0 := by rw [← h_step_10711, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases h_step_22275 : P0 = 0
    · rw [h_step_22275, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain h_step_20820 h_step_22275
      rw [← h_step_50127] at this
      omega

def polyRingHomComplexDef_7 (t : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X * Polynomial.X ^ t)

theorem coeff_le_of_poly_complex_lem (t : ℕ) (g : Polynomial (Polynomial ℂ)) (N j : ℕ) :
    ((polyRingHomComplexDef_7 t g).coeff N).coeff j =
      if j * t ≤ N then (g.coeff j).coeff (N - j * t) else 0 := by
  have h2 : polyRingHomComplexDef_7 t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X ^ k) *
      (Polynomial.X ^ (k * t) * (g.coeff k).map Polynomial.C) := by
    rw [polyRingHomComplexDef_7, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3 : ∀ k, ((Polynomial.C (Polynomial.X ^ k) * (Polynomial.X ^ (k * t) *
      (g.coeff k).map Polynomial.C) : Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k * t ≤ N then (g.coeff k).coeff (N - k * t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5 : k = j
    · subst h5
      by_cases h4 : k * t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h : k = j ∧ k * t ≤ N => h5 h.1)]
      split_ifs with aux_sym_10106 h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = j ∧ k * t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp

theorem poly_le_of_complex_coeff_lem (t W : ℕ) (g : Polynomial (Polynomial ℂ))
    (h : ∀ j, (g.coeff j).natDegree + j * t ≤ W ∨ g.coeff j = 0) :
    (polyRingHomComplexDef_7 t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [coeff_le_of_poly_complex_lem, Polynomial.coeff_zero]
  split_ifs with h_step_15035
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl

theorem poly_coeff_le_of_complex_lem_3 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (j : ℕ) (hj : g.coeff j ≠ 0) :
    (g.coeff j).natDegree + j * t ≤ (polyRingHomComplexDef_7 t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := coeff_le_of_poly_complex_lem t g ((g.coeff j).natDegree + j * t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)

theorem ne_zero_of_poly_complex_lem_5 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (hg : g ≠ 0) :
    polyRingHomComplexDef_7 t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := coeff_le_of_poly_complex_lem t g (k + j * t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm

theorem poly_det_le_of_matrix_lem_7 {m : ℕ} (N : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W : ℕ) (h : ∀ i j, (N i j).natDegree ≤ W) : N.det.natDegree ≤ m * W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m * W := by simp

theorem poly_aeval_eq_zero_of_matrix_lem_2 {L : Type} [Field L] [Algebra ℂ L] (x y z : L) {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM : ∀ j : Fin m, z * y ^ (j : ℕ) = ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v : Fin m → L := fun i => y ^ (i : ℕ) with hv'
  have aux_sym_6589 : M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i) * y ^ (i : ℕ) = z * y ^ (j : ℕ)
    exact (hM j).symm
  have aux_sym_5406 : ∀ k : ℕ, (M' ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, aux_sym_6589, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key : ∀ p : Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, aux_sym_5406, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm

def polyComplexAevalDef_8 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) (z : L) : Prop :=
  ∃ g : Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i) * y ^ (i : ℕ)

theorem of_complex_lem_791 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) :
    polyComplexAevalDef_8 x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩

theorem of_complex_lem_950 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z w : L}
    (hz : polyComplexAevalDef_8 x y m N z) (hw : polyComplexAevalDef_8 x y m N w) :
    polyComplexAevalDef_8 x y m N (z + w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g + g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem alg_hom_complex_lem_25 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z : L} (q : ℂ)
    (hz : polyComplexAevalDef_8 x y m N z) : polyComplexAevalDef_8 x y m N (algebraMap ℂ L q * z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q * g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem sum_mem_of_complex_finset_lem_8 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → L) (h : ∀ i ∈ s, polyComplexAevalDef_8 x y m N (F i)) :
    polyComplexAevalDef_8 x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => of_complex_lem_950) (of_complex_lem_791 x y m N) h

theorem le_of_alg_hom_complex_lem {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    ∀ b a N, a + b ≤ N → polyComplexAevalDef_8 x y m N (x ^ a * y ^ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb : b < m
  · refine ⟨fun i => if (i : ℕ) = b then Polynomial.X ^ a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb : m ≤ b := Nat.le_of_not_lt hb
    have : x ^ a * y ^ b =
        ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (a + s 0) * y ^ (b - m + s 1)) := by
      have hb' : y ^ b = y ^ (b - m) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine sum_mem_of_complex_finset_lem_8 _ _ fun s hs => alg_hom_complex_lem_25 _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega

theorem aeval_of_mvpoly_alg_hom_lem_3 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (Q : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hQ : Q.totalDegree ≤ N) :
    polyComplexAevalDef_8 x y m N (aeval ![x, y] Q) := by
  rw [alg_hom_coeff_eq_of_mvpoly_lem_8]
  exact sum_mem_of_complex_finset_lem_8 _ _ fun s hs => alg_hom_complex_lem_25 _
    (le_of_alg_hom_complex_lem x y m S cf hS hy _ _ _ ((mvpoly_le_lem_34 Q s hs).trans hQ))

theorem mvpoly_poly_eq_lem_83 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have h_step_12338 : ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have aux_sym_8921 : s 0 + s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have h_step_54194 : ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) i ^ s i).coeff e =
      (Polynomial.C (H.coeff s) * (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl h_step_54194, Finset.sum_congr rfl h_step_12338, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have : H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]

theorem mvpoly_alg_hom_le_of_poly_lem_3 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : AuxNs445 n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0 + t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y ^ Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t) * (x ^ (t 0) * y ^ (t 1)) := by
  have hde : 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.aux_sym_4779.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc : Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.aux_sym_4779.2, ?_⟩
  have aux_sym_6910 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← mvpoly_poly_eq_lem_83]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0 : Fin 2 →₀ ℕ := Finsupp.single 1 e with aux_sym_9449
  have hmem : t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr aux_sym_6910
  have hrel := hP.field.2.2.2.1
  rw [alg_hom_coeff_eq_of_mvpoly_lem_8, ← Finset.add_sum_erase _ _ hmem] at hrel
  have h_step_44196 : t0 0 = 0 := by simp [t0]
  have aux_sym_3145 : t0 1 = e := by simp [t0]
  rw [h_step_44196, aux_sym_3145, pow_zero, one_mul] at hrel
  have hl : algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr aux_sym_6910
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := mvpoly_le_lem_34 Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key : y ^ e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u) * (x ^ (u 0) * y ^ (u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring

theorem mvpoly_poly_le_of_alg_hom_lem_3 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree + m) ∧
      ∀ j : Fin m, aeval ![x, y] P * y ^ (j : ℕ) =
        ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ) := by
  have h : ∀ j : Fin m,
      polyComplexAevalDef_8 x y m (P.totalDegree + m) (aeval ![x, y] P * y ^ (j : ℕ)) := by
    intro j
    have h1 : aeval ![x, y] P * y ^ (j : ℕ) = aeval ![x, y] (P * MvPolynomial.X 1 ^ (j : ℕ)) := by
      simp
    rw [h1]
    refine aeval_of_mvpoly_alg_hom_lem_3 x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩

theorem poly_le_of_matrix_complex_lem {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ t) (φ : Polynomial ℂ) :
    (polyRingHomComplexDef_7 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X))).natDegree ≤
      m * (φ.natDegree + t) := by
  set ψ : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ * Polynomial.X) with hψ
  have h1 : polyRingHomComplexDef_7 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X)) =
      ((polyRingHomComplexDef_7 t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply poly_det_le_of_matrix_lem_7
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX : ((polyRingHomComplexDef_7 t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, polyRingHomComplexDef_7, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC : ((polyRingHomComplexDef_7 t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, polyRingHomComplexDef_7, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem mvpoly_poly_le_lem_52 (g : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem of_alg_hom_complex_lem {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) : AuxNs2840 n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := mvpoly_poly_le_of_alg_hom_lem_3 x y m S cf hS hy A
  set t := A.totalDegree + m with ht
  set aux_sym_3033 := aeval ![x, y] A with h_step_42221
  have hχ := poly_aeval_eq_zero_of_matrix_lem_2 x y aux_sym_3033 hm M hM2
  have h_step_16576 : M.charpoly.Monic := Matrix.charpoly_monic M
  have aux_sym_8921 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := poly_le_of_matrix_complex_lem M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have aux_sym_8282 : ∀ k, (M.charpoly.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := poly_coeff_le_of_complex_lem_3 t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0 : M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr h_step_16576.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X ^ j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch : ∀ k, h.coeff k = M.charpoly.coeff (k + j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have aux_sym_398 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom aux_sym_3033 h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at aux_sym_398
  set h0 := h.coeff 0 with aux_sym_8602
  have h_step_26379 : h0 ≠ 0 := by rw [aux_sym_8602, hch, zero_add]; exact hj0
  have hlc : h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_step_26379
  set ι : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp : (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹) * (h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹ * h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1 : aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom aux_sym_3033 h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom aux_sym_3033 h.divX * aux_sym_3033 =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left aux_sym_398
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1 : (h.divX).coeff i = M.charpoly.coeff (i + 1 + j) := by
      rw [Polynomial.coeff_divX, hch]
    have aux_sym_3241 : i + 1 + j ≤ m := by
      rw [← aux_sym_8921]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have h_step_49003 : (ι ((h.divX).coeff i)).totalDegree ≤ m * t :=
      (mvpoly_poly_le_lem_52 _).trans (hi1 ▸ aux_sym_8282 _)
    have h_step_28542 : (A ^ i).totalDegree ≤ m * t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have h_step_17874 : m * t ≤ n * (A.totalDegree + n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3 : h0.natDegree ≤ m * t := by
      rw [aux_sym_8602, hch, zero_add]
      exact aux_sym_8282 j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))

theorem of_poly_alg_hom_lem_20 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hx : Transcendental ℂ x)
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    auxDef_12021 n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn : 1 ≤ n := by omega
  have h_step_30864 : D ≤ aux_sym_4206 n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans h_step_30864, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := mvpoly_poly_le_of_alg_hom_lem_3 x y m S cf hS hy P
  set t := P.totalDegree + m with ht
  set φ : Polynomial ℂ := (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) with hφ
  have h_step_1004 : φ ≠ 0 := pow_ne_zero _ hf
  have h_step_46656 : Polynomial.aeval x φ = Polynomial.aeval x f ^ (2 * n ^ 2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have h_step_16576 : M.charpoly.Monic := Matrix.charpoly_monic M
  have aux_sym_8921 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ * Polynomial.X) with hg
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have aux_sym_1561 : Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval e (Polynomial.C φ * Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ * e = _
      rw [h_step_46656]
    rw [h1, Polynomial.aeval_def]
    exact poly_aeval_eq_zero_of_matrix_lem_2 x y _ hm M hM2
  have hgm : g.coeff m = φ ^ m := by
    have h1 : M.charpoly.coeff m = 1 := by
      have := h_step_16576.coeff_natDegree
      rwa [aux_sym_8921] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ h_step_1004 hgm.symm
  have h_step_10762 : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N h_step_10881
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ h_step_1004
  have aux_sym_2099 : minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he aux_sym_1561
  have h_step_2717 : (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := aux_sym_2099
  have aux_sym_2439 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have h_step_2851 : g.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul h_step_2717.ne_zero aux_sym_2439]
  have h_step_33910 : q.leadingCoeff = φ ^ m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, h_step_2717.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, h_step_10762, hgm]
  have aux_sym_10764 := poly_le_of_matrix_complex_lem M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (ne_zero_of_poly_complex_lem_5 t _ h_step_2717.ne_zero)
    (ne_zero_of_poly_complex_lem_5 t _ aux_sym_2439)] at aux_sym_10764
  have h_step_21971 := poly_coeff_le_of_complex_lem_3 t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr aux_sym_2439)
  rw [← Polynomial.leadingCoeff, h_step_33910, Polynomial.natDegree_pow] at h_step_21971
  have h_step_27702 : m = μ.natDegree + q.natDegree := by rw [← h_step_10762, h_step_2851]
  have h_step_50007 : (polyRingHomComplexDef_7 t μ).natDegree ≤ μ.natDegree * t := by
    have e1 : m * (φ.natDegree + t) = m * φ.natDegree + μ.natDegree * t + q.natDegree * t := by
      rw [h_step_27702]; ring
    nlinarith
  have h_step_45604 : ∀ k, (μ.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := poly_coeff_le_of_complex_lem_3 t μ k hk
      have : μ.natDegree * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
      omega
  have h_step_24898 : μ.natDegree ≤ n := by omega
  set p := Polynomial.X ^ (n - μ.natDegree) * μ with hp
  have hpmon : p.Monic := (Polynomial.monic_X_pow _).mul h_step_2717
  have hpdeg : p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul h_step_2717, Polynomial.natDegree_X_pow]
    omega
  have hpe : Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ aux_sym_4206 n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt : m * t ≤ aux_sym_4206 n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (h_step_45604 _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn : p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2 : ∀ k ∈ Finset.range n,
        p.coeff k • e ^ k = Polynomial.aeval x (p.coeff k) * e ^ k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k) * e ^ k) n, add_comm]
    exact hpe

theorem of_mvpoly_poly_lem_102 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : AuxNs445 n c f Φ L x y) : auxDef_12021 n f x y ∧ AuxNs2840 n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := mvpoly_alg_hom_le_of_poly_lem_3 hP
  have aux_sym_706 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr aux_sym_706
  exact ⟨of_poly_alg_hom_lem_20 x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    of_alg_hom_complex_lem x y _ hde hdn S cf hS hy⟩

theorem poly_complex_of_alg_hom_lem {L : Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y : L}
    (halg : ∀ g : (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (hy : IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have : IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) : ℂ⟮x⟯) : L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have : FiniteDimensional ℂ⟮x⟯ L := by
    have h1 : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2 : ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle : ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩

theorem complex_of_mvpoly_aeval_lem {L : Type} [Field L] [Algebra ℂ L] {x y : L} {P : MvPolynomial (Fin 2) ℂ}
    (hx : Transcendental ℂ x) (hP : P ≠ 0) (h0 : MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let aux_sym_4435 : ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ : MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C aux_sym_4435, Polynomial.X]
  have key : ∀ (t : L) (Q : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C aux_sym_4435, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [aux_sym_4435]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr : (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1 : Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1 : Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2 : pr = 0 := by
      by_contra aux_sym_8036
      exact hx ⟨pr, aux_sym_8036, h1⟩
    have e2 : Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0


theorem of_valuation_mvpoly_lem_7 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : AuxNs445 n c f Φ L x y) (hT : aux_sym_6772 f x T) : valuationPolyComplexDef_3 f x T := by
  intro u w hu hw m h_step_28198
  let alg : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : Transcendental ℂ x := hP.field.2.1
  obtain ⟨h_step_21187, h_step_14418⟩ :=
    poly_complex_of_alg_hom_lem (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (complex_of_mvpoly_aeval_lem hx hP.aux_sym_4779.1.ne_zero hP.field.2.2.2.1)
  have hfx : Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint : polyComplexAevalDef_3 x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0 : u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U : integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W : integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G : integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have h_step_23455 : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have h_step_41509 : G ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have aux_sym_706 : f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr aux_sym_706
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := eq_of_ideal_lem_54 h_step_23455 (pow_ne_zero m h_step_41509) (w := W) (fun P h_step_15831 => by
    have h_step_21589 : G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m h_step_15831
    obtain ⟨hlg, ⟨t, ht⟩, aux_sym_1338, hlt, -⟩ := ideal_alg_hom_ne_zero_lem_2 (L := L) P
    have h_step_37996 : valuationDef_9 L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G h_step_21589⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [aux_sym_9748]
      have h_step_52754 : polyComplexAevalDef_3 x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have h_step_37604 : polyComplexAevalDef_3 x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q : integralClosure (Polynomial ℂ) L := ⟨_, h_step_52754⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, h_step_37604⟩
      have h_step_2166 : Q * Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q * algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have h_step_17208 : Q ≠ 0 := fun h => by
        rw [h, zero_mul] at h_step_2166
        exact zero_ne_one h_step_2166
      have h1 := aux_sym_1338 Q h_step_17208
      change aux_sym_9748 (valuationDef_9 L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ h_step_2166))
    rcases h_step_28198 _ h_step_37996 with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have h_step_30850 : W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨h_step_30850, ?_⟩
      have e1 := aux_sym_1338 W h_step_30850
      have e2 := aux_sym_1338 U h_step_23455
      change aux_sym_9748 (valuationDef_9 L P w) = _ at e1
      change aux_sym_9748 (valuationDef_9 L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := aux_sym_1338 G h_step_41509
      have e2 := aux_sym_1338 U h_step_23455
      change aux_sym_9748 (valuationDef_9 L P (Polynomial.aeval x f)) = _ at e1
      change aux_sym_9748 (valuationDef_9 L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using h_step_41509))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h

theorem alg_hom_complex_eq_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (q : ℂ) (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 :=
  ((finset_sum_iff_of_valuation_lem aux_sym_6589.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (aux_sym_6589.2 q)

theorem alg_hom_complex_le_of_valuation_lem_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (alg_hom_complex_eq_of_valuation_lem aux_sym_6589 q hq).le

theorem poly_alg_hom_eq_lem_12 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

theorem poly_complex_eq_lem {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem complex_of_poly_lem_4 {f : Polynomial ℤ} (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h

theorem le_of_valuation_poly_lem_11 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (e : L) (he : polyComplexAevalDef_3 x e) : v e ≤ 1 := by
  classical
  have hq := alg_hom_complex_le_of_valuation_lem_7 aux_sym_6589
  have hx : v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := poly_eval_eq_of_valuation_lem v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact alg_hom_complex_eq_of_valuation_lem aux_sym_6589 _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← poly_alg_hom_eq_lem_12] at key
    have h1 : (1 : Γ) ≤ v x ^ ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP : ∀ P : Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, aux_sym_6094, hpe⟩ := he
  have h_step_18909 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := poly_eval_eq_of_valuation_lem v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(aux_sym_6094.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, h_step_18909, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm

theorem poly_aeval_ne_zero_of_complex_lem {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    {c : Polynomial ℂ} (hc : c ≠ 0) : Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)

theorem poly_aeval_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hx : Transcendental ℂ x) (aux_sym_6589 : aux_sym_9762 ℂ v) {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_9748 (v (Polynomial.aeval x (a * b))) =
      aux_sym_9748 (v (Polynomial.aeval x a)) + aux_sym_9748 (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (finset_sum_iff_of_valuation_lem aux_sym_6589.1).2.1 _ _ (poly_aeval_ne_zero_of_complex_lem hx ha) (poly_aeval_ne_zero_of_complex_lem hx hb)

theorem poly_aeval_eq_zero_of_valuation_lem_3 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {c : Polynomial ℂ} (hc : IsUnit c) : aux_sym_9748 (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact aux_sym_6589.2 r

theorem poly_aeval_le_of_valuation_lem_4 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (q : Polynomial ℂ) : v (Polynomial.aeval x q) ≤ 1 :=
  le_of_valuation_poly_lem_11 hf aux_sym_6589 hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)

theorem poly_aeval_le_of_valuation_lem_13 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) {a b : Polynomial ℂ} (hab : IsCoprime a b)
    (ha : 0 < aux_sym_9748 (v (Polynomial.aeval x a))) : aux_sym_9748 (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := finset_sum_iff_of_valuation_lem aux_sym_6589.1
  have aux_sym_8036 : ∀ q : Polynomial ℂ, 0 < aux_sym_9748 (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, aux_eq_zero_lem_1444] at hq
    exact lt_irrefl 0 hq
  have key : ∀ q r : Polynomial ℂ, 0 < aux_sym_9748 (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r * q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_aeval_le_of_valuation_lem_4 hf aux_sym_6589 hfx r))
      ((hA.2.2.2.2.1 _ (aux_sym_8036 q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2 : Polynomial.aeval x (u * a) + Polynomial.aeval x (w * b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem poly_aeval_of_valuation_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hx : Transcendental ℂ x)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (hfx : v (Polynomial.aeval x f) < 1) (c : Polynomial ℂ) :
    aux_sym_9748 (v (Polynomial.aeval x f)) ∣ aux_sym_9748 (v (Polynomial.aeval x c)) := by
  have hA := finset_sum_iff_of_valuation_lem aux_sym_6589.1
  have h_step_36299 := poly_complex_eq_lem f x
  have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos : 0 < aux_sym_9748 (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [h_step_36299]
    exact (hA.2.2.2.2.1 _ (by rw [← h_step_36299]; exact poly_aeval_ne_zero_of_complex_lem hx hF0)).mp hfx
  have hex : ∀ g : Polynomial ℂ, 0 < aux_sym_9748 (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < aux_sym_9748 (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g : Polynomial ℂ =>
      0 < aux_sym_9748 (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < aux_sym_9748 (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, aux_eq_zero_lem_1444] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [poly_aeval_eq_zero_of_valuation_lem_3 aux_sym_6589 hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [poly_aeval_of_valuation_lem_2 hx aux_sym_6589 hq.ne_zero ha] at h
      by_cases hq' : 0 < aux_sym_9748 (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg : ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := poly_aeval_le_of_valuation_lem_13 hf aux_sym_6589 hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (poly_aeval_ne_zero_of_complex_lem hx hg0)).mp (poly_aeval_le_of_valuation_lem_4 hf aux_sym_6589 hfx g)
  rw [← h_step_36299, hg, poly_aeval_of_valuation_lem_2 hx aux_sym_6589 hp.ne_zero hg0,
    show aux_sym_9748 (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c : Polynomial ℂ =>
    aux_sym_9748 (v (Polynomial.aeval x p)) ∣ aux_sym_9748 (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show aux_sym_9748 (v (Polynomial.aeval x p)) ∣ aux_sym_9748 (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, aux_eq_zero_lem_1444]
    exact dvd_zero _
  · intro u hu
    show aux_sym_9748 (v (Polynomial.aeval x p)) ∣ aux_sym_9748 (v (Polynomial.aeval x u))
    rw [poly_aeval_eq_zero_of_valuation_lem_3 aux_sym_6589 hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show aux_sym_9748 (v (Polynomial.aeval x p)) ∣ aux_sym_9748 (v (Polynomial.aeval x (q * a)))
    rw [poly_aeval_of_valuation_lem_2 hx aux_sym_6589 hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq : p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr : IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [poly_aeval_of_valuation_lem_2 hx aux_sym_6589 hp.ne_zero hr.ne_zero, poly_aeval_eq_zero_of_valuation_lem_3 aux_sym_6589 hr, add_zero]
    · have h1 := poly_aeval_le_of_valuation_lem_13 hf aux_sym_6589 hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (poly_aeval_ne_zero_of_complex_lem hx hq.ne_zero)).mp (poly_aeval_le_of_valuation_lem_4 hf aux_sym_6589 hfx q)
      rw [show aux_sym_9748 (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _

theorem of_valuation_poly_lem {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ aux_sym_9748 (v (Polynomial.aeval x c))) (q : ℂ⟮x⟯) (hq : q ≠ 0) :
    (k : ℤ) ∣ aux_sym_9748 (v (q : L)) := by
  obtain ⟨-, hA2, aux_sym_5044, -⟩ := finset_sum_iff_of_valuation_lem aux_sym_6589
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q : L)).1 q.2
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have hs : Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr : Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), aux_sym_5044 _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))

theorem finrank_complex_le_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (hfin : FiniteDimensional ℂ⟮x⟯ L) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ aux_sym_9748 (v (Polynomial.aeval x c))) (t : L) (ht : aux_sym_9748 (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, h_step_109⟩ := finset_sum_iff_of_valuation_lem aux_sym_6589
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [aux_sym_9748] at ht
  have hli : LinearIndependent ℂ⟮x⟯ (fun j : Fin k => t ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o : Fin k → ℤ := fun j => aux_sym_9748 (v ((g j : L) * t ^ (j : ℕ)))
    have h_step_50788 : (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := aux_sym_8036
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, h_step_40924, aux_sym_8999⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o h_step_50788
    have h_step_52608 : g i0 ≠ 0 := by simpa using h_step_40924
    have h_step_12409 : (g i0 : L) ≠ 0 := by simpa using h_step_52608
    have h_step_26621 : ∀ j, g j ≠ 0 → ∃ m : ℤ, o j = k * m + ((j : ℕ) : ℤ) := by
      intro j hj
      have hj' : (g j : L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := of_valuation_poly_lem aux_sym_6589 k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ aux_sym_9449), hm, eq_of_valuation_lem_117 aux_sym_6589 aux_sym_9449, ht, mul_one]
    have hgt : ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0 + 1 ≤ o j := by
      intro j hj
      by_cases h_step_9107 : g j = 0
      · exact Or.inl h_step_9107
      right
      have hle := aux_sym_8999 j (by simp [h_step_9107])
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := h_step_26621 i0 h_step_52608
        obtain ⟨m1, hm1⟩ := h_step_26621 j h_step_9107
        rw [hm0, hm1] at h
        have h0 : ((i0 : ℕ) : ℤ) < k := by exact_mod_cast i0.2
        have h1 : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have h_step_51736 : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := Int.natCast_nonneg _
        have h_step_48525 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hd : m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have : (k : ℤ) * (m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have : (k : ℤ) ≤ k * (m0 - m1) := by nlinarith
            nlinarith
        have h_step_51421 : m0 = m1 := by linarith
        rw [h_step_51421] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j : L) * t ^ (j : ℕ))
      (Finset.mem_univ i0)
    have h_step_12352 := h_step_109 (Finset.univ.erase i0) (fun j => (g j : L) * t ^ (j : ℕ)) (o i0 + 1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases h_step_12352 with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero h_step_12409 (pow_ne_zero _ aux_sym_9449) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho : o i0 = aux_sym_9748 (v (∑ j ∈ Finset.univ.erase i0, (g j : L) * t ^ (j : ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank

theorem poly_alg_hom_le_of_mvpoly_lem_5 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (u : R) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm aux_sym_8036
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply aux_sym_8036
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem poly_alg_hom_of_mvpoly_lem_7 {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y : E) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem mvpoly_finrank_le_of_poly_lem {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : AuxNs445 n c f Φ L x y) : FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have h_step_16576 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have h_step_19598 : 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc : Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have : Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.aux_sym_4779.1.ne_zero this
    · exact h0
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with aux_sym_8921
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at aux_sym_8921; omega
      · exact absurd rfl hm
    obtain ⟨-, aux_sym_8282⟩ := poly_alg_hom_le_of_mvpoly_lem_5 (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1 : ℂ) hhom
    have htop : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1 : ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have aux_sym_8036 : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr aux_sym_8036
    rw [Polynomial.leadingCoeff, hnd, htop, aux_sym_8282, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨h_step_21559, h_step_30209⟩ := poly_alg_hom_le_of_mvpoly_lem_5 Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) h_step_16576
  have h_step_17208 : aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at h_step_30209
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp h_step_30209.symm)
  have h_step_49566 :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [poly_alg_hom_of_mvpoly_lem_7, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint : IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, h_step_17208, h_step_49566⟩
  have aux_sym_8921 : (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y h_step_17208 h_step_49566)).trans h_step_21559
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ aux_sym_8921⟩

theorem poly_complex_lem_3 {L : Type} [Field L] [Algebra ℂ L] {x : L}
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI aux_sym_6936 : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have aux_sym_8282 : ∀ p : Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p : ℂ⟮x⟯) : L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (aux_sym_8282 p).symm
  have : Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k : L)).1 k.2
    by_cases hs : Polynomial.aeval x s = 0
    · have aux_sym_6142 : k = 0 := Subtype.ext (by simp [hk, hs])
      rw [aux_sym_6142]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => Polynomial.coeff q 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, aux_sym_8282, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg : IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)

theorem ne_zero_of_complex_lem_99 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    ∃ a s : L, polyComplexAevalDef_3 x a ∧ polyComplexAevalDef_3 x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (poly_complex_lem_3 hfin g).exists_integral_multiple
  have hyx : Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y * g / Polynomial.aeval x y
    field_simp


theorem mvpoly_poly_ne_zero_of_valuation_lem {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : AuxNs445 n c f Φ L x y) (hT : aux_sym_6772 f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, polyComplexAevalDef_3 x e → v e ≤ 1) ∧
      (∀ v ∈ T, aux_sym_9748 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g : L, ∃ a s : L, polyComplexAevalDef_3 x a ∧ polyComplexAevalDef_3 x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx : Transcendental ℂ x := hP.field.2.1
  have hsep := complex_of_poly_lem_4 hP.cover.1.1
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [poly_complex_eq_lem]
    exact h0
  obtain ⟨hfin, hrank⟩ := mvpoly_finrank_le_of_poly_lem hP
  refine ⟨hfx, fun v aux_sym_6589 e he => le_of_valuation_poly_lem_11 hsep ((hT v).1 aux_sym_6589).1 ((hT v).1 aux_sym_6589).2.2 e he, ?_,
    ne_zero_of_complex_lem_99 hx hfin⟩
  intro v aux_sym_6589
  obtain ⟨aux_sym_7039, ⟨t, ht⟩, hlt⟩ := (hT v).1 aux_sym_6589
  have hA := finset_sum_iff_of_valuation_lem aux_sym_7039.1
  have hpos : 0 < aux_sym_9748 (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := finrank_complex_le_of_valuation_lem aux_sym_7039.1 hfin (aux_sym_9748 (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact poly_aeval_of_valuation_lem hsep hx aux_sym_7039 hlt c) t ht
  omega

theorem alg_hom_complex_eq_of_valuation_lem_4 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : aux_sym_6772 f x T) {u : Valuation L Γ} (hu : u ∈ T) (c : ℂ)
    (hc : c ≠ 0) : u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, aux_sym_1338⟩, -, -⟩ := (hT u).1 hu
  exact ((finset_sum_iff_of_valuation_lem hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (aux_sym_1338 c)

theorem le_of_valuation_poly_lem_7 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : aux_sym_6772 f x T) {u : Valuation L Γ} (hu : u ∈ T) (q : ℕ) :
    u (q : L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q : L) = algebraMap ℂ L (q : ℂ) by simp]
    exact (alg_hom_complex_eq_of_valuation_lem_4 hT hu _ (by exact_mod_cast h)).le

theorem of_complex_lem_618 {L : Type} [Field L] [Algebra ℂ L] {x a s : L} (ha : polyComplexAevalDef_3 x a)
    (hs : polyComplexAevalDef_3 x s) (q : ℕ) : polyComplexAevalDef_3 x (a + (q : L) * s) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold polyComplexAevalDef_3 at ha hs ⊢
  have hq : IsIntegral (Polynomial ℂ) (q : L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q : Polynomial ℂ))
    have e : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) = (q : L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)


theorem lt_of_valuation_poly_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : aux_sym_6772 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : valuationPolyComplexDef_3 f x T) (hI : ∀ v ∈ T, ∀ e, polyComplexAevalDef_3 x e → v e ≤ 1)
    (h_step_43002 : ∀ g : L, ∃ a s : L, polyComplexAevalDef_3 x a ∧ polyComplexAevalDef_3 x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (aux_sym_6589 : v ∈ T) (hv' : v' ∈ T) (aux_sym_8036 : v ≠ v') :
    ∃ β, polyComplexAevalDef_3 x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 aux_sym_6589
  obtain ⟨⟨h_step_46886, -⟩, h_step_54630, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := le_of_valuation_lem_8 hlv h_step_46886 htv h_step_54630 aux_sym_8036
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := h_step_43002 g
  let aux_sym_8494 : Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card + 1)).filter (fun q => u (a / s + (q : L)) < 1)
  have h_step_21078 : ∀ u ∈ T, (aux_sym_8494 u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [aux_sym_8494, Finset.mem_filter] at hq hq'
    by_contra h_step_55426
    have h1 : u ((q : L) - q') < 1 := by
      have e : (q : L) - q' = (a / s + q) - (a / s + q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2 : u ((q : L) - q') = 1 := by
      have e : (q : L) - q' = algebraMap ℂ L ((q : ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact alg_hom_complex_eq_of_valuation_lem_4 hT hu _ (sub_ne_zero.2 (by exact_mod_cast h_step_55426))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion aux_sym_8494)
    (t := Finset.range (T.card + 1)) (by
      calc (T.biUnion aux_sym_8494).card ≤ T.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ h_step_21078
        _ < _ := by simp)
  have aux_sym_1386 : ∀ u ∈ T, ¬ u (a / s + q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z : L := a / s + q with hz
  have h_step_18726 : z ≠ 0 := by
    intro h; apply aux_sym_1386 v aux_sym_6589; rw [h, map_zero]; exact zero_lt_one
  have aux_sym_6080 : v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (le_of_valuation_poly_lem_7 hT aux_sym_6589 q)))
      (not_lt.1 (aux_sym_1386 v aux_sym_6589))
  have h_step_38393 : 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (le_of_valuation_poly_lem_7 hT hv' q) hg')]
    exact hg'
  set w : L := a + (q : L) * s with hw
  have hwz : w = s * z := by rw [hw, hz]; field_simp
  have hw0 : w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 h_step_18726
  have hwI : polyComplexAevalDef_3 x w := of_complex_lem_618 ha hs q
  set m : ℕ := 1 + (aux_sym_9748 (v s)).toNat + (aux_sym_9748 (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, aux_sym_8090⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have aux_sym_2902 := finset_sum_iff_of_valuation_lem hlu
    rw [hwz, aux_sym_2902.2.1 _ _ hs0 h_step_18726]
    have : ¬ 0 < aux_sym_9748 (u z) := fun h => aux_sym_1386 u hu ((aux_sym_2902.2.2.2.2.1 _ h_step_18726).2 h)
    omega)
  have hfm : ∀ u ∈ T, aux_sym_9748 (u s) < m → u (Polynomial.aeval x f ^ m * c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have aux_sym_2902 := finset_sum_iff_of_valuation_lem hlu
    have hf1 : 0 < aux_sym_9748 (u (Polynomial.aeval x f)) := (aux_sym_2902.2.2.2.2.1 _ hfx).1 hfu
    have aux_sym_5406 := eq_of_valuation_lem_314 hlu hfx m
    have h_step_30578 : (m : ℤ) ≤ m * aux_sym_9748 (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f ^ m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (aux_sym_2902.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f ^ m * c) = u (Polynomial.aeval x f ^ m) * u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f ^ m) * 1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f ^ m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1 : v (w * b) = v s := by
      have e : w * b = s + -(Polynomial.aeval x f ^ m * c) := by rw [aux_sym_8090]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v aux_sym_6589 (by omega))]
    rw [map_mul, hwz, map_mul, aux_sym_6080, mul_one] at h1
    have hvs : v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with aux_sym_989 | aux_sym_989
    · rw [aux_sym_989, map_zero]; exact zero_lt_one
    have aux_sym_2902 := finset_sum_iff_of_valuation_lem h_step_46886
    have h1 : v' (w * b) ≤ v' s := by
      have e : w * b = s - Polynomial.aeval x f ^ m * c := by rw [aux_sym_8090]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (aux_sym_2902.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 aux_sym_989) hs0).1 h1
    rw [aux_sym_2902.2.1 _ _ hw0 aux_sym_989, hwz, aux_sym_2902.2.1 _ _ hs0 h_step_18726] at h2
    have h3 : aux_sym_9748 (v' z) < 0 := by
      have : ¬ 0 ≤ aux_sym_9748 (v' z) := fun h => absurd ((aux_sym_2902.2.2.2.1 _ h_step_18726).2 h) (not_le.2 h_step_38393)
      omega
    exact (aux_sym_2902.2.2.2.2.1 _ aux_sym_989).2 (by omega)

theorem of_complex_lem_228 {L : Type} [Field L] [Algebra ℂ L] {x a b : L} (ha : polyComplexAevalDef_3 x a)
    (hb : polyComplexAevalDef_3 x b) : polyComplexAevalDef_3 x (a * b) := by
  unfold polyComplexAevalDef_3 at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb

theorem of_complex_lem_471 {L : Type} [Field L] [Algebra ℂ L] {x a : L} (ha : polyComplexAevalDef_3 x a) (k : ℕ) :
    polyComplexAevalDef_3 x (a ^ k) := by
  unfold polyComplexAevalDef_3 at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k

theorem prod_mem_of_complex_finset_lem_8 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} {S : Finset ι}
    {g : ι → L} (h : ∀ i ∈ S, polyComplexAevalDef_3 x (g i)) : polyComplexAevalDef_3 x (∏ i ∈ S, g i) := by
  unfold polyComplexAevalDef_3 at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h

theorem eq_zero_of_valuation_poly_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : aux_sym_6772 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : valuationPolyComplexDef_3 f x T) (hI : ∀ v ∈ T, ∀ e, polyComplexAevalDef_3 x e → v e ≤ 1)
    (hD : ∀ v ∈ T, aux_sym_9748 (v (Polynomial.aeval x f)) ≤ D)
    (hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, polyComplexAevalDef_3 x β ∧ v β = 1 ∧ v' β < 1)
    {v : Valuation L Γ} (aux_sym_6589 : v ∈ T) (M : ℕ) :
    ∃ ε, polyComplexAevalDef_3 x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ aux_sym_9748 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ aux_sym_9748 (v' ε) := by
  classical
  obtain ⟨aux_sym_10432, -, hvf⟩ := (hT v).1 aux_sym_6589
  have h_step_756 : ∀ g, aux_sym_6360 (v g) = 0 := aux_sym_10432.1
  have hlg : ∀ v' ∈ T, ∀ g, aux_sym_6360 (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β : L,
      v' ∈ T → v' ≠ v → polyComplexAevalDef_3 x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h : v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v aux_sym_6589 v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe : ∀ v' ∈ T.erase v, polyComplexAevalDef_3 x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0 : ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M * D + M := ⟨_, rfl⟩
  obtain ⟨P, h_step_45036⟩ : ∃ P : L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have h_step_27069 : polyComplexAevalDef_3 x P := h_step_45036 ▸ prod_mem_of_complex_finset_lem_8 (fun v' h => (hBe v' h).1)
  have h_step_42365 : v P = 1 := by
    rw [h_step_45036, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_42365
    exact zero_ne_one h_step_42365
  have h_step_24241 : ∀ v' ∈ T, v' ≠ v → 1 ≤ aux_sym_9748 (v' P) := by
    intro v' h_step_29539 aux_sym_8036
    have hmem : v' ∈ T.erase v := Finset.mem_erase.2 ⟨aux_sym_8036, h_step_29539⟩
    have h_step_12408 : ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have h_step_31068 : v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' h_step_29539 _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have aux_sym_2902 := finset_sum_iff_of_valuation_lem (hlg v' h_step_29539)
    rw [h_step_45036, ← Finset.mul_prod_erase _ _ hmem, aux_sym_2902.2.1 _ _ (hB0 v' hmem) h_step_12408]
    have h1 := (aux_sym_2902.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (aux_sym_2902.2.2.2.1 _ h_step_12408).1 h_step_31068
    omega
  obtain ⟨w, hw⟩ : ∃ w : L, w = P ^ K := ⟨_, rfl⟩
  have h_step_31652 : polyComplexAevalDef_3 x w := hw ▸ of_complex_lem_471 h_step_27069 K
  have hw0 : w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw : v w = 1 := by rw [hw, map_pow, h_step_42365, one_pow]
  have h_step_10448 := finset_sum_iff_of_valuation_lem h_step_756
  have h_step_10720 : aux_sym_9748 (v w) = 0 := (h_step_10448.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo : ∀ v' ∈ T, v' ≠ v → (K : ℤ) ≤ aux_sym_9748 (v' w) := by
    intro v' h_step_29539 aux_sym_8036
    rw [hw, eq_of_valuation_lem_389 (hlg v' h_step_29539) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (h_step_24241 v' h_step_29539 aux_sym_8036)
  have hKM : (M : ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w ^ 2) h_step_31652 (of_complex_lem_471 h_step_31652 2) M (by
    intro v' h_step_29539
    rcases eq_or_ne v' v with rfl | aux_sym_8036
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' h_step_29539 aux_sym_8036
      have hd := hD v' h_step_29539
      have h2 : (M : ℤ) * aux_sym_9748 (v' (Polynomial.aeval x f)) ≤ M * D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w * b, of_complex_lem_228 h_step_31652 hb, ?_, ?_⟩
  · have key : (w * b - 1) * w = -(Polynomial.aeval x f ^ M * c) := by
      linear_combination (-1 : L) * heq
    by_cases hc0 : Polynomial.aeval x f ^ M * c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0 : w * b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have aux_sym_706 : Polynomial.aeval x f ^ M ≠ 0 := left_ne_zero_of_mul hc0
      have h_step_39290 : c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => aux_sym_9748 (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [h_step_10448.2.1 _ _ hε0 hw0, h_step_10448.2.1 _ _ aux_sym_706 h_step_39290, h_step_10720,
        eq_of_valuation_lem_389 h_step_756 hfx M] at hk
      have h_step_34814 : 0 < aux_sym_9748 (v (Polynomial.aeval x f)) := (h_step_10448.2.2.2.2.1 _ hfx).1 hvf
      have h_step_26051 : 0 ≤ aux_sym_9748 (v c) := (h_step_10448.2.2.2.1 _ h_step_39290).1 (hI v aux_sym_6589 c hc)
      have : (M : ℤ) ≤ M * aux_sym_9748 (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) h_step_34814
      omega
  · intro v' h_step_29539 aux_sym_8036
    by_cases aux_sym_989 : b = 0
    · left
      rw [aux_sym_989, mul_zero]
    · right
      have aux_sym_2902 := finset_sum_iff_of_valuation_lem (hlg v' h_step_29539)
      rw [aux_sym_2902.2.1 _ _ hw0 aux_sym_989]
      have h1 := hwo v' h_step_29539 aux_sym_8036
      have h2 := (aux_sym_2902.2.2.2.1 _ aux_sym_989).1 (hI v' h_step_29539 b hb)
      omega

theorem eq_zero_of_valuation_poly_lem_2 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : aux_sym_6772 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : valuationPolyComplexDef_3 f x T) (hI : ∀ v ∈ T, ∀ e, polyComplexAevalDef_3 x e → v e ≤ 1)
    (hD : ∀ v ∈ T, aux_sym_9748 (v (Polynomial.aeval x f)) ≤ D)
    (h_step_43002 : ∀ g : L, ∃ a s : L, polyComplexAevalDef_3 x a ∧ polyComplexAevalDef_3 x s ∧ s ≠ 0 ∧ g = a / s)
    (hε : ∀ v ∈ T, ∀ M : ℕ, ∃ ε, polyComplexAevalDef_3 x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ aux_sym_9748 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ aux_sym_9748 (v' ε))
    {v : Valuation L Γ} (aux_sym_6589 : v ∈ T) (τ : L) (hτ : v τ ≤ 1) (M : ℕ) :
    ∃ b, polyComplexAevalDef_3 x b ∧ (b = τ ∨ (M : ℤ) ≤ aux_sym_9748 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ aux_sym_9748 (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, h_step_52148⟩ := h_step_43002 τ
  by_cases ha0 : a = 0
  · refine ⟨0, (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [h_step_52148, ha0, zero_div]
  have aux_sym_7039 : ∀ w ∈ T, ∀ g, aux_sym_6360 (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint : ∀ w ∈ T, ∀ e, polyComplexAevalDef_3 x e → e ≠ 0 → 0 ≤ aux_sym_9748 (w e) := fun w hw e he he0 =>
    ((finset_sum_iff_of_valuation_lem (aux_sym_7039 w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1 : ∀ w ∈ T, 1 ≤ aux_sym_9748 (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((finset_sum_iff_of_valuation_lem (aux_sym_7039 w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = ∑ w ∈ T, (aux_sym_9748 (w s)).toNat := ⟨_, rfl⟩
  have hsS : ∀ w ∈ T, aux_sym_9748 (w s) ≤ S0 := by
    intro w hw
    have h1 : (aux_sym_9748 (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (aux_sym_9748 (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (aux_sym_9748 (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M + S0 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, h_step_20299, aux_sym_3785, hε0⟩ := hε v aux_sym_6589 (m * D + M + S0 + 1)
  obtain ⟨-, h_step_12293, -, h_step_20028, h_step_9655, -, -, h_step_25406, -⟩ := finset_sum_iff_of_valuation_lem (aux_sym_7039 v aux_sym_6589)
  have h_step_31128 : τ ≠ 0 := by rw [h_step_52148]; exact div_ne_zero ha0 hs0
  have h_step_3484 : 0 ≤ aux_sym_9748 (v τ) := (h_step_20028 τ h_step_31128).1 hτ
  have aux_sym_10975 : aux_sym_9748 (v s) ≤ aux_sym_9748 (v a) := by
    have := eq_of_valuation_lem_178 (aux_sym_7039 v aux_sym_6589) ha0 hs0
    rw [← h_step_52148] at this
    omega
  have h_step_16518 : v ε = 1 := by
    rcases aux_sym_3785 with h | h
    · rw [h, map_one]
    · by_cases h0 : ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt : v (ε - 1) < 1 := (h_step_9655 _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have h_step_28198 : ∀ w ∈ T, a * ε = 0 ∨ (s ≠ 0 ∧ aux_sym_9748 (w s) ≤ aux_sym_9748 (w (a * ε))) ∨
      (m : ℤ) * aux_sym_9748 (w (Polynomial.aeval x f)) ≤ aux_sym_9748 (w (a * ε)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, h_step_16518, mul_one]
      exact aux_sym_10975
    · rcases hε0 w hw hwv with h0 | aux_sym_1561
      · left
        rw [h0, mul_zero]
      · by_cases h_step_20740 : ε = 0
        · left
          rw [h_step_20740, mul_zero]
        right; right
        rw [(finset_sum_iff_of_valuation_lem (aux_sym_7039 w hw)).2.1 a ε ha0 h_step_20740]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at aux_sym_1561
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a * ε) s
    (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha h_step_20299) hs m h_step_28198
  have hbe : b = (a * ε - Polynomial.aeval x f ^ m * c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail : ∀ w ∈ T, -(Polynomial.aeval x f ^ m * c / s) = 0 ∨
      (M : ℤ) ≤ aux_sym_9748 (w (-(Polynomial.aeval x f ^ m * c / s))) := by
    intro w hw
    by_cases hc0 : c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0 : Polynomial.aeval x f ^ m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, eq_of_valuation_lem_178 (aux_sym_7039 w hw) (mul_ne_zero hF0 hc0) hs0,
      (finset_sum_iff_of_valuation_lem (aux_sym_7039 w hw)).2.1 _ _ hF0 hc0, eq_of_valuation_lem_68 (aux_sym_7039 w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4 : (m : ℤ) = M + S0 + 1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit : b - τ = τ * (ε - 1) + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe, h_step_52148]
      ring
    have h_step_35130 : τ * (ε - 1) = 0 ∨ (M : ℤ) ≤ aux_sym_9748 (v (τ * (ε - 1))) := by
      by_cases h0 : ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases aux_sym_3785 with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [h_step_12293 _ _ h_step_31128 h0]
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      have h5 : (0 : ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases h_step_25406 M _ _ h_step_35130 (htail v aux_sym_6589) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, h_step_35861, -, -, -, -, -, h_step_525, -⟩ := finset_sum_iff_of_valuation_lem (aux_sym_7039 w hw)
    have hsplit : b = a * ε / s + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe]
      ring
    have h_step_35130 : a * ε / s = 0 ∨ (M : ℤ) ≤ aux_sym_9748 (w (a * ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases h_step_20740 : ε = 0
      · left
        rw [h_step_20740, mul_zero, zero_div]
      right
      rw [eq_of_valuation_lem_178 (aux_sym_7039 w hw) (mul_ne_zero ha0 h_step_20740) hs0, h_step_35861 _ _ ha0 h_step_20740]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact h_step_525 M _ _ h_step_35130 (htail w hw)

theorem valuation_le_of_poly_complex_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : aux_sym_6772 f x T)
    (hb : ∀ v ∈ T, ∀ τ : L, v τ ≤ 1 → ∀ M : ℕ, ∃ b, polyComplexAevalDef_3 x b ∧ (b = τ ∨ (M : ℤ) ≤ aux_sym_9748 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ aux_sym_9748 (v' b)) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, polyComplexAevalDef_3 x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ aux_sym_9748 (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, polyComplexAevalDef_3 x b ∧ (b = τ v ∨ (m : ℤ) ≤ aux_sym_9748 (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m : ℤ) ≤ aux_sym_9748 (v' b) := fun v aux_sym_6589 => hb v aux_sym_6589 (τ v) (hτ v aux_sym_6589) m
  choose! aux_sym_3597 h_step_32617 h_step_30054 hbo using hb'
  refine ⟨∑ v ∈ T, aux_sym_3597 v, ?_, ?_⟩
  · letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v aux_sym_6589 => h_step_32617 v aux_sym_6589
  · intro v aux_sym_6589
    have hlg : ∀ g, aux_sym_6360 (v g) = 0 := ((hT v).mp aux_sym_6589).1.1
    have hA := finset_sum_iff_of_valuation_lem hlg
    have hsplit : ∑ v' ∈ T, aux_sym_3597 v' - τ v = (aux_sym_3597 v - τ v) + ∑ v' ∈ T.erase v, aux_sym_3597 v' := by
      rw [← Finset.add_sum_erase T aux_sym_3597 aux_sym_6589]; ring
    have h_step_12352 : ∑ v' ∈ T.erase v, aux_sym_3597 v' = 0 ∨ (m : ℤ) ≤ aux_sym_9748 (v (∑ v' ∈ T.erase v, aux_sym_3597 v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v aux_sym_6589 (Finset.ne_of_mem_erase hv').symm
    have h_step_35130 : aux_sym_3597 v - τ v = 0 ∨ (m : ℤ) ≤ aux_sym_9748 (v (aux_sym_3597 v - τ v)) := by
      rcases h_step_30054 v aux_sym_6589 with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m : ℤ) _ _ h_step_35130 h_step_12352 with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)

theorem valuation_le_of_poly_complex_lem_2 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Finset (Valuation L Γ)}
    {D : ℕ} (hT : aux_sym_6772 f x T) (hfx : Polynomial.aeval x f ≠ 0) (hM : valuationPolyComplexDef_3 f x T)
    (hI : ∀ v ∈ T, ∀ e, polyComplexAevalDef_3 x e → v e ≤ 1) (hD : ∀ v ∈ T, aux_sym_9748 (v (Polynomial.aeval x f)) ≤ D)
    (h_step_43002 : ∀ g : L, ∃ a s : L, polyComplexAevalDef_3 x a ∧ polyComplexAevalDef_3 x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, polyComplexAevalDef_3 x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ aux_sym_9748 (v (e - τ v)) := by
  have hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, polyComplexAevalDef_3 x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v aux_sym_6589 v' hv' aux_sym_8036 => lt_of_valuation_poly_lem hT hfx hM hI h_step_43002 aux_sym_6589 hv' aux_sym_8036
  have hε := fun v (aux_sym_6589 : v ∈ T) (M : ℕ) => eq_zero_of_valuation_poly_lem hT hfx hM hI hD hβ aux_sym_6589 M
  exact valuation_le_of_poly_complex_lem hT fun v aux_sym_6589 τ hτ M => eq_zero_of_valuation_poly_lem_2 hT hfx hM hI hD h_step_43002 hε aux_sym_6589 τ hτ M

theorem aux_lt_lem_813 {γ : Γ} (hl : aux_sym_6360 γ = 0) (ho : 1 ≤ aux_sym_9748 γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [aux_eq_lem_11796 h0 hl, ← aux_eq_lem_787, aux_iff_lem_1010]; omega

theorem alg_hom_complex_eq_of_valuation_lem_6 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  have h0 : v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [aux_eq_lem_11796 h0 (aux_sym_6589.1 _), aux_sym_6589.2 c, neg_zero, aux_eq_lem_787]

theorem alg_hom_complex_le_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (alg_hom_complex_eq_of_valuation_lem_6 aux_sym_6589 hc)

theorem poly_aeval_le_of_valuation_lem_8 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {x : L} (hx : v x ≤ 1) (h : Polynomial ℂ) : v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (alg_hom_complex_le_of_valuation_lem aux_sym_6589 _) (pow_le_one' hx i)

theorem alg_hom_complex_lt_of_valuation_lem_3 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (z : L)
    (s : Multiset ℂ) (h : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha : v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, aux_sym_6589⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, aux_sym_6589⟩

theorem alg_hom_complex_lt_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {f : Polynomial ℤ} (hf : f ≠ 0) {x : L} (hfx : v (Polynomial.aeval x f) < 1) :
    ∃ α : ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have aux_sym_8200 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx : Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← aux_sym_8200]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, alg_hom_complex_eq_of_valuation_lem_6 aux_sym_6589 (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := alg_hom_complex_lt_of_valuation_lem_3 v x _ hfx
  exact ⟨α, hα⟩

theorem alg_hom_complex_lt_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {x e : L} {α : ℂ} (hx : v x ≤ 1) (he1 : v e ≤ 1) (hxa : v (x - algebraMap ℂ L α) < 1)
    (he : polyComplexAevalDef_3 x e) : ∃ β : ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, aux_sym_6094, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm : q.Monic := aux_sym_6094.map _
  have h_step_12338 : ∀ c : Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr : (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree + 1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α)) * e ^ i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, h_step_12338, mul_assoc]
  have h_step_41736 : v (Polynomial.aeval e q) < 1 := by
    have hle : v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (poly_aeval_le_of_valuation_lem_8 aux_sym_6589 hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have aux_sym_8200 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have aux_sym_398 : Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← aux_sym_8200]
    simp [map_multiset_prod, Multiset.map_map]
  rw [aux_sym_398] at h_step_41736
  obtain ⟨β, _, hβ⟩ := alg_hom_complex_lt_of_valuation_lem_3 v e _ h_step_41736
  exact ⟨β, hβ⟩

theorem complex_sum_ne_zero_of_valuation_lem {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : AuxNs445 n c f Φ L x y) (hT : aux_sym_6772 f x T) (hI : valuationMvpolyPolyDef_3 Φ f x T) :
    ∀ v ∈ T, ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v aux_sym_6589 g hg
  have h_step_37996 := (hT v).mp aux_sym_6589
  have aux_sym_7039 := h_step_37996.1
  have hxI : polyComplexAevalDef_3 x x := by
    unfold polyComplexAevalDef_3
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx : v x ≤ 1 := hI.1 v aux_sym_6589 x hxI
  have hf : f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := alg_hom_complex_lt_of_valuation_lem_2 aux_sym_7039 hf h_step_37996.2.2
  have res : ∀ h : L, v h ≤ 1 → ∃ β : ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1 : v (e - h) < 1 := by
      rcases hE v aux_sym_6589 with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact aux_lt_lem_813 (aux_sym_7039.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := alg_hom_complex_lt_of_valuation_lem aux_sym_7039 hx (hI.1 v aux_sym_6589 e he) hα he
    refine ⟨β, ?_⟩
    have hs : h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz : c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs : ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1 * (g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0 * (g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (alg_hom_complex_le_of_valuation_lem aux_sym_7039 c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (alg_hom_complex_le_of_valuation_lem aux_sym_7039 c0)) hc1

theorem eq_of_valuation_complex_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {g : L} (hg : g ≠ 0) : v g = auxDef_2134 (-aux_sym_9748 (v g)) :=
  aux_eq_lem_11796 ((Valuation.ne_zero_iff v).mpr hg) (aux_sym_6589.1 g)

theorem alg_hom_complex_eq_of_valuation_lem_10 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [eq_of_valuation_complex_lem_5 aux_sym_6589 ((map_ne_zero _).mpr hq), aux_sym_6589.2 q, neg_zero, aux_eq_lem_787]

theorem alg_hom_complex_le_of_valuation_lem_4 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (alg_hom_complex_eq_of_valuation_lem_10 aux_sym_6589 hq).le

theorem eq_of_valuation_complex_lem_6 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L} (ht : aux_sym_9748 (v t) = 1) (k : ℕ) :
    v t ^ k = auxDef_2134 (-k) := by
  induction k with
  | zero => simp [aux_eq_lem_787]
  | succ k ih =>
    rw [pow_succ, ih, eq_of_valuation_complex_lem_5 aux_sym_6589 (ne_zero_of_valuation_lem_34 ht), ht, aux_eq_lem_12455]
    congr 1
    push_cast
    ring

theorem le_of_valuation_complex_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L} (ht : aux_sym_9748 (v t) = 1) {z : L} (hz : v z < 1) :
    v z ≤ v t := by
  by_cases z0 : z = 0
  · simp [z0]
  have h := eq_of_valuation_complex_lem_6 aux_sym_6589 ht 1
  rw [pow_one] at h
  rw [eq_of_valuation_complex_lem_5 aux_sym_6589 z0, ← aux_eq_lem_787, aux_iff_lem_1010] at hz
  rw [h, eq_of_valuation_complex_lem_5 aux_sym_6589 z0, aux_iff_lem_741]
  push_cast
  omega

theorem le_of_valuation_complex_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L} (ht : aux_sym_9748 (v t) = 1) {z : L} (z0 : z ≠ 0) {k : ℕ}
    (h : v z ≤ v t ^ k) : (k : ℤ) ≤ aux_sym_9748 (v z) := by
  rw [eq_of_valuation_complex_lem_6 aux_sym_6589 ht, eq_of_valuation_complex_lem_5 aux_sym_6589 z0, aux_iff_lem_741] at h
  omega

def valuationSubmoduleComplexDef {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v) (t : L)
    (k : ℕ) : Submodule ℂ L where
  carrier := {z | v z ≤ v t ^ k}
  add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun q z hz => by
    show v (q • z) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (alg_hom_complex_le_of_valuation_lem_4 aux_sym_6589 q)).trans hz

theorem finrank_complex_le_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L}
    (ht : aux_sym_9748 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L) (m : ℕ) :
    finrank ℂ ((valuationSubmoduleComplexDef v aux_sym_6589 t m).comap e) ≤
      finrank ℂ ((valuationSubmoduleComplexDef v aux_sym_6589 t (m + 1)).comap e) + 1 := by
  set U := (valuationSubmoduleComplexDef v aux_sym_6589 t m).comap e
  set U' := (valuationSubmoduleComplexDef v aux_sym_6589 t (m + 1)).comap e
  have hut := ne_zero_of_valuation_lem_34 ht
  let W : Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w : Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw : LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g : Fin 2 → L := fun j => e (u j) / t ^ m
  have hg : ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem : v (e (u j)) ≤ v t ^ m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, aux_sym_2439, hqv⟩ := hm g hg
  have hsum : ((∑ j, q j • u j : U) : D) ∈ U' := by
    show v (e _) ≤ v t ^ (m + 1)
    have he : e ((∑ j, q j • u j : U) : D) = t ^ m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact le_of_valuation_complex_lem aux_sym_6589 ht hqv
  have hz : ∑ j, q j • w j = 0 := by
    have hW : (∑ j, q j • u j : U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j : U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact aux_sym_2439 (funext (Fintype.linearIndependent_iff.mp hw q hz))

theorem finrank_complex_le_of_valuation_lem_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L}
    (ht : aux_sym_9748 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L)
    (hint : ∀ d, v (e d) ≤ 1) (k : ℕ) :
    finrank ℂ D ≤ finrank ℂ ((valuationSubmoduleComplexDef v aux_sym_6589 t k).comap e) + k := by
  induction k with
  | zero =>
    have h0 : (valuationSubmoduleComplexDef v aux_sym_6589 t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t ^ 0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := finrank_complex_le_of_valuation_lem_2 aux_sym_6589 ht hm e k
    omega

theorem finrank_complex_le_of_submodule_lem_3 {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι : Type}
    (T : Finset ι) (P : ι → Submodule ℂ D) (c : ι → ℕ)
    (h : ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i) + c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega

theorem le_of_valuation_poly_lem_20 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {f : Polynomial ℤ} (hf : 0 < f.natDegree) {x : L} (h : v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have aux_sym_706 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := sum_eq_of_valuation_finset_lem hx (Finset.range (f.natDegree + 1)) (fun i => (f.coeff i : L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree : ℤ) : L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine alg_hom_complex_eq_of_valuation_lem_10 aux_sym_6589 ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr aux_sym_706
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i : ℤ) : L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact alg_hom_complex_le_of_valuation_lem_4 aux_sym_6589 _

theorem alg_hom_complex_eq_of_mvpoly_lem_8 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (x y : L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m) * x ^ m 0) * y ^ m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem le_of_valuation_mvpoly_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {Φ : MvPolynomial (Fin 2) ℂ} {x y : L} (hx : v x ≤ 1) (h0 : aeval ![x, y] Φ = 0)
    (hm : Finsupp.single 1 Φ.totalDegree ∈ Φ.support) : v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := sum_eq_of_valuation_finset_lem hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m) * x ^ m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos : 0 < v y ^ Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← alg_hom_complex_eq_of_mvpoly_lem_8, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have h_step_44196 : (Finsupp.single (1 : Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [h_step_44196, pow_zero, mul_one]
    exact alg_hom_complex_eq_of_valuation_lem_10 aux_sym_6589 (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' aux_sym_8036
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply aux_sym_8036
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (alg_hom_complex_le_of_valuation_lem_4 aux_sym_6589 _) (pow_le_one' hx _)

theorem mvpoly_finsupp_mem_of_poly_lem {Φ : MvPolynomial (Fin 2) ℂ}
    (h : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde : 0 < Φ.totalDegree) : Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have aux_sym_3246 : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with aux_sym_8921
    · have h_step_42817 : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree h_step_42817
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert h_step_42817
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := aux_sym_3246 m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X ^ m 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem le_of_mvpoly_complex_lem_12 (Φ Q : MvPolynomial (Fin 2) ℂ) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ * Q) := by
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have aux_sym_8036 : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ * Q), map_mul, map_mul, Polynomial.natDegree_mul (aux_sym_8036 Φ hΦ) (aux_sym_8036 Q hQ)]
  omega

theorem eq_zero_of_mvpoly_complex_lem_21 {L : Type} [Field L] [Algebra ℂ L] {Φ : MvPolynomial (Fin 2) ℂ} {x y : L}
    (aux_sym_5944 : aux_sym_10506 Φ x y) {de : ℕ} (hde : 0 < de) (aux_sym_8921 : Finsupp.single 1 de ∈ Φ.support)
    (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.2 < de) (g : I → ℂ)
    (hg : ∑ p, g p • (x ^ p.1.1 * y ^ p.1.2) = 0) : g = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    ∑ p : I, monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (g p) with h_step_45036
  have h_step_36023 : ∀ p : I, P.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [h_step_45036, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval : aeval ![x, y] P = 0 := by
    rw [← hg, h_step_45036, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra aux_sym_8036
  have hP : P ≠ 0 := by
    intro h
    apply aux_sym_8036
    funext p
    rw [← h_step_36023 p, h]
    simp
  obtain ⟨Q, hQ⟩ := aux_sym_5944 P heval
  have h_step_17208 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have h_step_6692 : Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := le_of_mvpoly_complex_lem_12 _ _ h_step_6692 h_step_17208
  rw [← hQ] at h1
  have h2 : de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 aux_sym_8921
  have h3 : degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega

theorem of_valuation_mvpoly_lem_6 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7}
    (hP : AuxNs445 n c f Φ L x y) (hT : aux_sym_6772 f x T) (hm : finsetDef_255 c x y T cl)
    (hs : ∑ v ∈ T, 84 / aux_sym_199 (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree) :
    finsetDef_24 n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n ^ 2 + n + 1 := ⟨_, rfl⟩
  have h_step_27393 : 0 < Φ.totalDegree := by
    by_contra h
    have h0 : Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden : Φ.totalDegree ≤ n := hP.aux_sym_4779.2
  have hN : aux_decl_113 n = 84 * R := by rw [hR]; rfl
  obtain ⟨h_step_21562, h_step_6369, aux_sym_9959⟩ := aux_le_lem_10690 hR hden h_step_27393 hs
  have hsupp := mvpoly_finsupp_mem_of_poly_lem (hP.inf _ rfl).1 h_step_27393
  have aux_sym_5944 := (of_mvpoly_poly_lem_2 hP).1
  have h0 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with h_step_1193
  set M := 84 * R * f.natDegree - 2 * (84 * R) - 1 with h_step_20107
  let I : Finset (ℕ × ℕ) := Finset.range (M + 2 - de) ×ˢ Finset.range de
  let e : (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p : I => x ^ p.1.1 * y ^ p.1.2)
  have hinj : ∀ g, e g = 0 → g = 0 := fun g hg =>
    eq_zero_of_mvpoly_complex_lem_21 aux_sym_5944 h_step_27393 hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have aux_sym_7039 : ∀ v ∈ T, aux_sym_9762 ℂ v ∧ (∃ t, aux_sym_9748 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v aux_sym_6589 => (hT v).mp aux_sym_6589
  let tt : Valuation L Γ → L := fun v => if h : ∃ t, aux_sym_9748 (v t) = 1 then h.choose else 0
  have h_step_36891 : ∀ v ∈ T, aux_sym_9748 (v (tt v)) = 1 := fun v aux_sym_6589 => by
    simp only [tt, dif_pos (aux_sym_7039 v aux_sym_6589).2.1]
    exact (aux_sym_7039 v aux_sym_6589).2.1.choose_spec
  have hint : ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v aux_sym_6589 g
    have hvx := le_of_valuation_poly_lem_20 (aux_sym_7039 v aux_sym_6589).1 (by omega : 0 < f.natDegree) (aux_sym_7039 v aux_sym_6589).2.2
    have hvy := le_of_valuation_mvpoly_lem_5 (aux_sym_7039 v aux_sym_6589).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (alg_hom_complex_le_of_valuation_lem_4 (aux_sym_7039 v aux_sym_6589).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K : Valuation L Γ → ℕ := fun v => aux_decl_113 n / aux_sym_199 (cl v).2
  let P : T → Submodule ℂ (I → ℂ) := fun v =>
    (valuationSubmoduleComplexDef v.1 (aux_sym_7039 v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have h_step_49337 := finrank_complex_le_of_submodule_lem_3 T.attach P (fun v => K v.1) (fun v _ =>
    finrank_complex_le_of_valuation_lem_3 (aux_sym_7039 v.1 v.2).1 (h_step_36891 v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have h_step_1697 : ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / aux_sym_199 (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, aux_eq_lem_4557, ← hR]
    ring
  have hfr : finrank ℂ (I → ℂ) = (M + 2 - de) * de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have aux_sym_8036 : T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h_step_49337
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  set A : MvPolynomial (Fin 2) ℂ := ∑ p : I, C (g p) * X 0 ^ p.1.1 * X 1 ^ p.1.2 with h_step_53407
  have aux_sym_398 : aeval ![x, y] A = e g := by
    simp [h_step_53407, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA : A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p) * X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p) : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1 + p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [aux_sym_398]
    exact fun h => hg0 (hinj g h)
  · intro v aux_sym_6589
    have hmem : g ∈ P ⟨v, aux_sym_6589⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, aux_sym_6589⟩)) hgmem
    have hle : v (e g) ≤ v (tt v) ^ K v := hmem
    rw [aux_sym_398]
    exact le_of_valuation_complex_lem_5 (aux_sym_7039 v aux_sym_6589).1 (h_step_36891 v aux_sym_6589) (fun h => hg0 (hinj g h)) hle

theorem mvpoly_poly_le_lem_50 (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem poly_of_complex_aeval_lem {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y u w b e : L} {m aux_sym_5777 aux_sym_7921 aux_sym_9057 : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hN : mvpolyPolyComplexDef_44 n f x y) (he : polyComplexAevalDef_3 x e)
    (hu : mvpolyPolyComplexDef_2 n f x y aux_sym_5777 u) (hw : mvpolyPolyComplexDef_2 n f x y aux_sym_7921 w) (hb : mvpolyPolyComplexDef_2 n f x y aux_sym_9057 b)
    (heq : u = w * b + Polynomial.aeval x f ^ m * e) :
    mvpolyPolyComplexDef_2 n f x y (2 * n ^ 2 * f.natDegree + aux_sym_5777 + aux_sym_7921 + aux_sym_9057) e := by
  obtain ⟨aux_sym_2591, h_step_32599, hu⟩ := hu
  obtain ⟨aux_sym_4191, h_step_5868, hw⟩ := hw
  obtain ⟨aux_sym_5800, hPb, hb⟩ := hb
  have aux_sym_10764 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0 : MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ)) ^ (m + 2 * n ^ 2))
    ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) ^ (2 * n ^ 2) * aux_sym_2591 - aux_sym_4191 * aux_sym_5800) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)
        (2 * n ^ 2)).trans (Nat.mul_le_mul_left (2 * n ^ 2) (mvpoly_poly_le_lem_50 f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add h_step_5868 hPb).trans ?_)
      generalize 2 * n ^ 2 * f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, aux_sym_10764, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring

theorem of_valuation_poly_lem_2 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {T : Finset (Valuation L Γ)} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (aux_sym_8921 : f.natDegree ≤ 6 * n ^ 2) (hM : valuationPolyComplexDef_3 f x T) (hR : AuxNs428 n f x y)
    (hN : mvpolyPolyComplexDef_44 n f x y) (hW : auxDef_12021 n f x y) : valuationPolyComplexDef n f x y T := by
  intro u w hu hw m aux_sym_5777 aux_sym_7921 h_step_3933 h_step_12667 hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, h_step_16038⟩ := hR b₀ hb₀ m
  have hc : polyComplexAevalDef_3 x (c₀ + w * w') := by
    let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq : u = w * b + Polynomial.aeval x f ^ m * (c₀ + w * w') := by
    rw [huw, hbw]; ring
  have h_step_16341 := poly_of_complex_aeval_lem hf hN hc h_step_3933 h_step_12667 h_step_16038 heq
  have hc' := aux_le_lem_6732 aux_sym_8921 hm hB
  refine ⟨b, c₀ + w * w', hW _ _ hb h_step_16038 ?_, hW _ _ hc h_step_16341 hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega

theorem of_poly_complex_lem_9 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y e : L}
    {B B' : ℕ} (h : mvpolyPolyComplexDef_2 n f x y B e) (hB : B ≤ B') : mvpolyPolyComplexDef_2 n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩


theorem exists_of_valuation_mvpoly_lem {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : AuxNs445 n c f Φ L x y) (hT : aux_sym_6772 f x T) (hM : valuationPolyComplexDef_3 f x T)
    (hI : valuationMvpolyPolyDef_3 Φ f x T) (hR : AuxNs428 n f x y) (hN : mvpolyPolyComplexDef_44 n f x y) (hW : auxDef_12021 n f x y)
    (cl : Valuation L Γ → Fin 4 × Fin 7) :
    valuationPolyComplexDef n f x y T ∧ ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), valuationPolyComplexDef_2 n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have aux_sym_8921 : f.natDegree ≤ 6 * n ^ 2 := hP.cover.1.2.1
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq : f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have aux_sym_706 : f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 aux_sym_706
  refine ⟨of_valuation_poly_lem_2 hf aux_sym_8921 hM hR hN hW, ?_⟩
  have aux_sym_7039 : ∀ v ∈ T, (∀ g, aux_sym_6360 (v g) = 0) ∧ aux_sym_9748 (v 1) = 0 := fun v aux_sym_6589 => by
    obtain ⟨hp, -, -⟩ := (hT v).1 aux_sym_6589
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv : ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v aux_sym_6589 => ((hT v).1 aux_sym_6589).2.2
  let τ : Valuation L Γ → L := fun v => if h : ∃ t, aux_sym_9748 (v t) = 1 then h.choose else 0
  have hτ : ∀ v ∈ T, aux_sym_9748 (v (τ v)) = 1 := fun v aux_sym_6589 => by
    have h := ((hT v).1 aux_sym_6589).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have h_step_31128 : ∀ v ∈ T, τ v ≠ 0 := fun v aux_sym_6589 h => by
    have := hτ v aux_sym_6589
    rw [h, map_zero] at this
    simp [aux_sym_9748] at this
  have hτ1 : ∀ v ∈ T, v (τ v) ≤ 1 := fun v aux_sym_6589 =>
    ((iff_of_valuation_lem_31 (aux_sym_7039 v aux_sym_6589).1 (h_step_31128 v aux_sym_6589) one_ne_zero).2
      (by rw [(aux_sym_7039 v aux_sym_6589).2, hτ v aux_sym_6589]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, h_step_15935⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have h_step_25484 : ∀ v ∈ T, aux_sym_9748 (v ϖ) = 1 := by
    intro v aux_sym_6589
    rcases aux_sym_4834 (aux_sym_7039 v aux_sym_6589).1 (aux_sym_7039 v aux_sym_6589).2 (hfv v aux_sym_6589) (hI.1 v aux_sym_6589 w hw) hee (h_step_15935 v aux_sym_6589)
      with h | h
    · rw [h]
      exact hτ v aux_sym_6589
    · have aux_sym_8036 : ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [aux_sym_9748] at h
      have hlt : v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, iff_of_valuation_lem_31 (aux_sym_7039 v aux_sym_6589).1 (h_step_31128 v aux_sym_6589) aux_sym_8036, hτ v aux_sym_6589]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v aux_sym_6589
  let σ : Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1 : ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE : ∀ i a, ∃ e', polyComplexAevalDef_3 x e' ∧ mvpolyPolyComplexDef_2 n f x y ((aux_decl_113 n + 2 * n ^ 2) * f.natDegree + n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (aux_decl_113 n : ℤ) ≤ aux_sym_9748 (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, h_step_15935⟩ := hI.2.2 (σ i a) (aux_decl_113 n) (hσ1 i a)
    obtain ⟨e', w, aux_sym_7719, hw, hee, hnum⟩ := hR e he (aux_decl_113 n)
    exact ⟨e', aux_sym_7719, hnum, fun v aux_sym_6589 =>
      aux_sym_4834 (aux_sym_7039 v aux_sym_6589).1 (aux_sym_7039 v aux_sym_6589).2 (hfv v aux_sym_6589) (hI.1 v aux_sym_6589 w hw) hee (h_step_15935 v aux_sym_6589)⟩
  choose ε aux_sym_3785 hε2 h_step_11661 using hE
  have h_step_45698 : mvpolyPolyComplexDef_2 n f x y (30 * n ^ 4) ϖ := of_poly_complex_lem_9 hnum (aux_le_lem_1550 aux_sym_8921)
  have h_step_7112 : ∀ i a, mvpolyPolyComplexDef_2 n f x y (1600 * n ^ 4) (ε i a) :=
    fun i a => of_poly_complex_lem_9 (hε2 i a) (aux_le_lem_3521 aux_sym_8921)
  refine ⟨ϖ, ε, hϖ, h_step_45698, hW ϖ _ hϖ h_step_45698 (aux_le_lem_3854 (by norm_num)),
    fun i a => ⟨aux_sym_3785 i a, h_step_7112 i a, hW _ _ (aux_sym_3785 i a) (h_step_7112 i a) (aux_le_lem_3854 (by norm_num))⟩,
    fun v aux_sym_6589 => ⟨h_step_25484 v aux_sym_6589, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := h_step_11661 i a v aux_sym_6589
    simpa only [σ, h, ↓reduceIte] using this
  · have := h_step_11661 i a v aux_sym_6589
    simpa only [σ, h, ↓reduceIte, sub_zero] using this

theorem of_complex_lem_905 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : polyComplexAevalDef_3 x g)
    (hh : polyComplexAevalDef_3 x h) : polyComplexAevalDef_3 x (g + h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh

theorem of_complex_lem_804 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : polyComplexAevalDef_3 x g)
    (hh : polyComplexAevalDef_3 x h) : polyComplexAevalDef_3 x (g * h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh

theorem of_complex_lem_877 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : polyComplexAevalDef_3 x g)
    (hh : polyComplexAevalDef_3 x h) : polyComplexAevalDef_3 x (g - h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh

theorem of_complex_lem_124 {L : Type} [Field L] [Algebra ℂ L] {x g : L} (hg : polyComplexAevalDef_3 x g) (k : ℕ) :
    polyComplexAevalDef_3 x (g ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k

theorem poly_aeval_of_complex_lem {L : Type} [Field L] [Algebra ℂ L] (x : L) (p : Polynomial ℂ) :
    polyComplexAevalDef_3 x (Polynomial.aeval x p) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)

theorem of_complex_lem_44 {L : Type} [Field L] [Algebra ℂ L] (x : L) (k : ℤ) : polyComplexAevalDef_3 x (k : L) := by
  have := poly_aeval_of_complex_lem x (k : Polynomial ℂ)
  rwa [map_intCast] at this

theorem sum_mem_of_complex_finset_lem_23 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} (s : Finset ι)
    (g : ι → L) (hg : ∀ i ∈ s, polyComplexAevalDef_3 x (g i)) : polyComplexAevalDef_3 x (∑ i ∈ s, g i) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg

theorem of_complex_lem_129 {L : Type} [Field L] [Algebra ℂ L] (x : L) : polyComplexAevalDef_3 x 0 := by
  have := poly_aeval_of_complex_lem x 0
  rwa [map_zero] at this

theorem mvpoly_le_of_complex_lem_3 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)

theorem mvpoly_poly_le_lem_39 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem mvpoly_poly_lem_3 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (f : Polynomial ℤ) (k : ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^ k) =
      Polynomial.aeval x f ^ k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp

theorem poly_complex_eq_lem_9 {L : Type} [Field L] [Algebra ℂ L] (x : L) (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ) ^ k) = Polynomial.aeval x f ^ k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem of_poly_complex_lem_23 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y e : L} {B B' : ℕ} (hB : B ≤ B') (h : mvpolyPolyComplexDef_2 n f x y B e) : mvpolyPolyComplexDef_2 n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩

theorem of_poly_complex_lem_18 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : mvpolyPolyComplexDef_2 n f x y B g) (hh : mvpolyPolyComplexDef_2 n f x y B h) :
    mvpolyPolyComplexDef_2 n f x y B (g + h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩

theorem of_poly_complex_lem_2 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : mvpolyPolyComplexDef_2 n f x y B g) (hh : mvpolyPolyComplexDef_2 n f x y B h) :
    mvpolyPolyComplexDef_2 n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩

theorem of_poly_complex_lem_3 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (B : ℕ) : mvpolyPolyComplexDef_2 n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩

theorem sum_mem_of_poly_complex_lem {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {B : ℕ} {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, mvpolyPolyComplexDef_2 n f x y B (g i)) :
    mvpolyPolyComplexDef_2 n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (mvpolyPolyComplexDef_2 n f x y B) (fun _ _ => of_poly_complex_lem_18)
    (of_poly_complex_lem_3 x y B) hg

theorem mvpoly_poly_of_complex_lem_4 {n : ℕ} (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    mvpolyPolyComplexDef_2 n f x y (Q.totalDegree + 2 * n ^ 2 * f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2 * n ^ 2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (mvpoly_poly_le_lem_39 _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, mvpoly_poly_lem_3, mul_comm]

theorem of_poly_complex_lem_17 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B B' : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : mvpolyPolyComplexDef_44 n f x y)
    (hgh : polyComplexAevalDef_3 x (g * h)) (hg : mvpolyPolyComplexDef_2 n f x y B g) (hh : mvpolyPolyComplexDef_2 n f x y B' h) :
    mvpolyPolyComplexDef_2 n f x y (B + B') (g * h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ) ^ (2 * n ^ 2)) (P * Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, poly_complex_eq_lem_9]
  ring

theorem of_poly_complex_lem_28 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g : L} {B : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : mvpolyPolyComplexDef_44 n f x y) (h_step_13974 : polyComplexAevalDef_3 x g)
    (hg : mvpolyPolyComplexDef_2 n f x y B g) (k : ℕ) : mvpolyPolyComplexDef_2 n f x y ((k + 1) * B) (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := of_poly_complex_lem_17 hf hN
      (by rw [← pow_succ]; exact of_complex_lem_124 h_step_13974 _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring

theorem of_poly_complex_lem_14 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hn : 1 ≤ n) : polyComplexAevalDef n f x y 0 := by
  refine ⟨of_poly_complex_lem_3 x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega : n ≠ 0)]

theorem mvpoly_le_of_complex_lem_7 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem mvpoly_coeff_ne_zero_of_poly_lem_3 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ)
    (ht : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := mvpoly_le_of_complex_lem_3 hi
  have h_step_36023 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := mvpoly_le_of_complex_lem_7 (Finset.mem_filter.1 hm).1
    by_cases h1 : m 1 = Φ.totalDegree
    · have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, h_step_36023]
  rw [this, Polynomial.natDegree_zero] at ht
  omega

theorem of_mvpoly_complex_lem_84 {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0 : aeval ![x, y] Φ = 0) : polyComplexAevalDef_3 x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ * Φ.coeff m) * Polynomial.X ^ (m 0)) *
    Polynomial.X ^ (m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mvpoly_le_of_complex_lem_7 hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm aux_sym_8036
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := mvpoly_le_of_complex_lem_7 hm
        exact aux_sym_8036 (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs : aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]

theorem mvpoly_complex_eq_lem_17 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aux_sym_378 c 1 x y i = aeval ![x, y] (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [aux_sym_378]

theorem mvpoly_complex_le_lem_2 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1 : ∀ (q : ℂ) (j : Fin 2), (C q * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _

theorem of_complex_lem_180 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) {x y : L}
    (hy : polyComplexAevalDef_3 x y) (i : Fin 4) : polyComplexAevalDef_3 x (aux_sym_378 c 1 x y i) := by
  have hx : polyComplexAevalDef_3 x x := by
    have := poly_aeval_of_complex_lem x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1 : polyComplexAevalDef_3 x 1 := by
    have := poly_aeval_of_complex_lem x 1
    rwa [map_one] at this
  unfold aux_sym_378
  exact of_complex_lem_905 (of_complex_lem_905 (of_complex_lem_804 (of_complex_lem_44 x _) h1)
    (of_complex_lem_804 (of_complex_lem_44 x _) hx))
    (of_complex_lem_804 (of_complex_lem_44 x _) hy)

theorem of_valuation_mvpoly_lem {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : AuxNs445 n c f Φ L x y) (hT : aux_sym_6772 f x T) (hm : finsetDef_255 c x y T cl)
    (hI : valuationMvpolyPolyDef_3 Φ f x T) (h_step_17727 : valuationPolyComplexDef n f x y T) (hN : mvpolyPolyComplexDef_44 n f x y) (hp : valuationPolyComplexDef_2 n f x y T cl ϖ ε) :
    polyComplexAevalDef_5 n c f x y ϖ ε := by
  have hn : 1 ≤ n := (mvpoly_le_of_complex_lem_3 hP.aux_sym_4779.1).trans hP.aux_sym_4779.2
  have hφ : 2 * n ^ 2 * f.natDegree ≤ 12 * n ^ 4 := by
    have := Nat.mul_le_mul_left (2 * n ^ 2) hP.cover.1.2.1
    nlinarith
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have aux_sym_706 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 aux_sym_706
  have h_step_29335 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h_step_55541 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_46841 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN : 7 * n ≤ aux_decl_113 n := by unfold aux_decl_113; nlinarith
  obtain ⟨h_step_55320, h_step_45698, -, h_step_20657, h_step_52567⟩ := hp
  have hy : polyComplexAevalDef_3 x y := of_mvpoly_complex_lem_84 (mvpoly_coeff_ne_zero_of_poly_lem_3 hP.aux_sym_4779.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have h_step_27430 : ∀ i, polyComplexAevalDef_3 x (aux_sym_378 c 1 x y i) := of_complex_lem_180 c hy
  have h_step_28069 : ∀ i, mvpolyPolyComplexDef_2 n f x y (1 + 12 * n ^ 4) (aux_sym_378 c 1 x y i) := fun i => by
    rw [mvpoly_complex_eq_lem_17]
    exact of_poly_complex_lem_23 (Nat.add_le_add (mvpoly_complex_le_lem_2 c i) hφ)
      (mvpoly_poly_of_complex_lem_4 f x y _)
  have h_step_29873 : polyComplexAevalDef_3 x 1 := by
    have := poly_aeval_of_complex_lem x 1
    rwa [map_one] at this
  have h_step_23923 : mvpolyPolyComplexDef_2 n f x y (1600 * n ^ 4) 1 := by
    have := mvpoly_poly_of_complex_lem_4 (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact of_poly_complex_lem_23 (by omega) this
  have aux_sym_7039 : ∀ v ∈ T, ∀ g, aux_sym_6360 (v g) = 0 := fun v aux_sym_6589 => ((hT v).1 aux_sym_6589).1.1
  have hfo : ∀ v ∈ T, aux_sym_9748 (v (Polynomial.aeval x f)) ≤ n := fun v aux_sym_6589 =>
    (hI.2.1 v aux_sym_6589).trans (by exact_mod_cast hP.aux_sym_4779.2)
  have h_step_44170 : ∀ v ∈ T, valuationDef_11 v 1 ϖ := fun v aux_sym_6589 => Or.inr (h_step_52567 v aux_sym_6589).1.ge
  have hz : ∀ v ∈ T, ∀ e, polyComplexAevalDef_3 x e → valuationDef_11 v 0 e := fun v aux_sym_6589 e he =>
    of_valuation_lem_18 (aux_sym_7039 v aux_sym_6589) (hI.1 v aux_sym_6589 e he)
  obtain ⟨_b, γ, _hb, hγ, h_step_34342⟩ := h_step_17727 (ϖ ^ n) 0 (of_complex_lem_124 h_step_55320 n)
    (of_complex_lem_129 x) 1 (n * (30 * n ^ 4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact of_poly_complex_lem_28 hf hN h_step_55320 h_step_45698 k)
    (of_poly_complex_lem_3 x y 0) (by unfold aux_decl_113; nlinarith) (by nlinarith)
    (fun v aux_sym_6589 => ne_zero_of_valuation_lem_6 (of_valuation_lem_11 (h_step_44170 v aux_sym_6589) n)
      (by have := hfo v aux_sym_6589; push_cast; linarith))
  have hsum : ∀ v ∈ T, valuationDef_11 v (aux_decl_113 n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v aux_sym_6589
    have h1 : ∑ i : Fin 4, ∑ a : Fin 7, (if (i, a) = cl v then (1 : L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1 : L) else 0)]
      simp
    have h2 : (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1 : L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine sum_mem_of_valuation_finset_lem (aux_sym_7039 v aux_sym_6589) _ _ fun i _ => sum_mem_of_valuation_finset_lem (aux_sym_7039 v aux_sym_6589) _ _ fun a _ => ?_
    by_cases h : (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((h_step_52567 v aux_sym_6589).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((h_step_52567 v aux_sym_6589).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, h_step_11846, hη, h_step_19185⟩ := h_step_17727 ((∑ i, ∑ a, ε i a) - 1) 0
    (of_complex_lem_877
      (sum_mem_of_complex_finset_lem_23 _ _ fun i _ => sum_mem_of_complex_finset_lem_23 _ _ fun a _ => (h_step_20657 i a).1) h_step_29873)
    (of_complex_lem_129 x) 1 (1600 * n ^ 4) 0
    (of_poly_complex_lem_2 (sum_mem_of_poly_complex_lem _ _ fun i _ => sum_mem_of_poly_complex_lem _ _ fun a _ =>
      (h_step_20657 i a).2.1) h_step_23923)
    (of_poly_complex_lem_3 x y 0) (by unfold aux_decl_113; nlinarith) (by nlinarith)
    (fun v aux_sym_6589 => ne_zero_of_valuation_lem_6 (hsum v aux_sym_6589) (by have := hfo v aux_sym_6589; push_cast; linarith))
  have hE : ∀ i a, ∃ e : Fin 4 → L, (∀ j, polyComplexAevalDef n f x y (e j)) ∧ (a ≠ 0 →
      ε i a * aux_sym_378 c 1 x y i = ϖ * e 0 + Polynomial.aeval x f * e 1 ∧
      ε i a * ϖ ^ (a : ℕ) = aux_sym_378 c 1 x y i * e 2 + Polynomial.aeval x f ^ 7 * e 3) := by
    intro i a
    by_cases ha : a = 0
    · exact ⟨0, fun _ => of_poly_complex_lem_14 x y hn, fun h => absurd ha h⟩
    have aux_sym_4153 : (1 : ℤ) ≤ ((a : ℕ) : ℤ) := by
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have h_step_33918 : (a : ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have h_step_42945 : mvpolyPolyComplexDef_2 n f x y (180 * n ^ 4) (ϖ ^ (a : ℕ)) := by
      rw [hk]
      exact of_poly_complex_lem_23 (by nlinarith) (of_poly_complex_lem_28 hf hN h_step_55320 h_step_45698 k)
    have aux_sym_446 : ∀ v ∈ T, cl v = (i, a) → aux_sym_9748 (v (aux_sym_378 c 1 x y i)) = ((a : ℕ) : ℤ) := by
      intro v aux_sym_6589 h
      have hl := (hm v aux_sym_6589).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨aux_sym_8407, c1, hb1, hc1, h1⟩ := h_step_17727 (ε i a * aux_sym_378 c 1 x y i) ϖ
      (of_complex_lem_804 (h_step_20657 i a).1 (h_step_27430 i)) h_step_55320 1 (1600 * n ^ 4 + (1 + 12 * n ^ 4)) (30 * n ^ 4)
      (of_poly_complex_lem_17 hf hN (of_complex_lem_804 (h_step_20657 i a).1 (h_step_27430 i)) (h_step_20657 i a).2.1 (h_step_28069 i))
      h_step_45698 (by unfold aux_decl_113; nlinarith) (by nlinarith) (fun v aux_sym_6589 => by
        refine ne_zero_of_valuation_lem_39 ?_ (ne_zero_of_valuation_lem_30 (v := v) (by rw [(h_step_52567 v aux_sym_6589).1]; norm_num))
        rw [(h_step_52567 v aux_sym_6589).1]
        by_cases h : cl v = (i, a)
        · refine of_valuation_lem_45 (by linarith) (of_valuation_lem_17 (hz v aux_sym_6589 _ (h_step_20657 i a).1)
            (Or.inr (aux_sym_446 v aux_sym_6589 h).ge : valuationDef_11 v ((a : ℕ) : ℤ) (aux_sym_378 c 1 x y i)))
        · refine of_valuation_lem_45 ?_
            (of_valuation_lem_17 (((h_step_52567 v aux_sym_6589).2 i a).2 h) (hz v aux_sym_6589 _ (h_step_27430 i)))
          have : 7 * (n : ℤ) ≤ aux_decl_113 n := by exact_mod_cast hnN
          linarith)
    obtain ⟨aux_sym_6691, c2, hb2, aux_sym_514, h2⟩ := h_step_17727 (ε i a * ϖ ^ (a : ℕ)) (aux_sym_378 c 1 x y i)
      (of_complex_lem_804 (h_step_20657 i a).1 (of_complex_lem_124 h_step_55320 _)) (h_step_27430 i) 7
      (1600 * n ^ 4 + 180 * n ^ 4) (1 + 12 * n ^ 4)
      (of_poly_complex_lem_17 hf hN (of_complex_lem_804 (h_step_20657 i a).1 (of_complex_lem_124 h_step_55320 _))
        (h_step_20657 i a).2.1 h_step_42945) (h_step_28069 i)
      (by unfold aux_decl_113; nlinarith) (by nlinarith) (fun v aux_sym_6589 => by
        by_cases h : cl v = (i, a)
        · refine ne_zero_of_valuation_lem_39 ?_ (ne_zero_of_valuation_lem_30 (v := v) (by rw [aux_sym_446 v aux_sym_6589 h]; omega))
          rw [aux_sym_446 v aux_sym_6589 h]
          refine of_valuation_lem_45 (by linarith) (of_valuation_lem_17 (hz v aux_sym_6589 _ (h_step_20657 i a).1)
            (of_valuation_lem_11 (h_step_44170 v aux_sym_6589) (a : ℕ)))
        · refine ne_zero_of_valuation_lem_6 (of_valuation_lem_45 ?_ (of_valuation_lem_17 (((h_step_52567 v aux_sym_6589).2 i a).2 h)
            (of_valuation_lem_11 (h_step_44170 v aux_sym_6589) (a : ℕ)))) (le_refl _)
          have := hfo v aux_sym_6589
          have : 7 * (n : ℤ) ≤ aux_decl_113 n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![aux_sym_8407, c1, aux_sym_6691, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact aux_sym_514
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination h_step_34342
  · linear_combination h_step_19185

theorem le_of_valuation_complex_lem_9 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {g : L} (hg : v g ≤ 1) : 0 ≤ aux_sym_9748 (v g) := by
  by_cases h0 : v g = 0
  · simp [aux_sym_9748, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := aux_sym_6589.1 g
  rw [← ht] at hg hl ⊢
  have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega

theorem poly_alg_hom_le_of_mvpoly_lem_4 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ)
    (u : R) (D : ℕ) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' aux_sym_8036
      split_ifs with hD
      · exfalso
        apply aux_sym_8036
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem of_mvpoly_poly_lem_34 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : AuxNs445 n c f Φ L x y) : polyComplexAevalDef_3 x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold polyComplexAevalDef_3
  set D := Φ.totalDegree with hD
  have hc0 : Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have aux_sym_8921 : Finsupp.degree (Finsupp.single (1 : Fin 2) D) = D := by simp
    have htop := poly_alg_hom_le_of_mvpoly_lem_4 (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd aux_sym_8921 h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι : Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh : (Polynomial.aeval y : Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, aux_sym_8282⟩ := poly_alg_hom_le_of_mvpoly_lem_4 (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => mvpoly_le_lem_277 hm)
  have aux_sym_8036 : (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [aux_sym_8282, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have aux_sym_1276 : (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle aux_sym_8036
  have hlc : (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, aux_sym_1276]
    simp only [ι]
    rw [aux_sym_8282, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this

theorem aeval_of_mvpoly_complex_lem_2 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : polyComplexAevalDef_3 x y)
    (A : MvPolynomial (Fin 2) ℂ) : polyComplexAevalDef_3 x (aeval ![x, y] A) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold polyComplexAevalDef_3 at hy ⊢
  have hx : IsIntegral (Polynomial ℂ) x := by
    have : algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have : algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q : MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa

theorem of_complex_lem_415 {L : Type} [Field L] [Algebra ℂ L] {x e e' : L} (h : polyComplexAevalDef_3 x e)
    (h' : polyComplexAevalDef_3 x e') : polyComplexAevalDef_3 x (e * e') := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold polyComplexAevalDef_3 at h h' ⊢
  exact h.mul h'

theorem of_complex_lem_252 {L : Type} [Field L] [Algebra ℂ L] {x e : L} (h : polyComplexAevalDef_3 x e) (k : ℕ) :
    polyComplexAevalDef_3 x (e ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold polyComplexAevalDef_3 at h ⊢
  exact h.pow k

theorem of_valuation_mvpoly_lem_4 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : AuxNs445 n c f Φ L x y) (hT : aux_sym_6772 f x T) (hI : valuationMvpolyPolyDef_3 Φ f x T)
    (h_step_17727 : valuationPolyComplexDef n f x y T) (hN : mvpolyPolyComplexDef_44 n f x y) (hA : finsetDef_24 n f x y T cl) (h_step_10895 : AuxNs2840 n x y)
    (hp : valuationPolyComplexDef_2 n f x y T cl ϖ ε) : mvpolyPolyComplexDef_19 n f x y ϖ ε := by
  obtain ⟨A, h_step_29732, h_step_37854, hAv⟩ := hA
  obtain ⟨U, r, hr, h_step_43301, h_step_20643, h_step_30840⟩ := h_step_10895 A h_step_37854
  obtain ⟨h_step_55320, ⟨h_step_42918, h_step_9776, h_step_6326⟩, -, hε, aux_sym_6589⟩ := hp
  obtain ⟨hn, hDA, h_step_9516, h_step_45185, h_step_11116, h_step_45970⟩ := aux_le_lem_3853 h_step_29732 hP.cover.1.2.1
  have hAI : polyComplexAevalDef_3 x (aeval ![x, y] A) := aeval_of_mvpoly_complex_lem_2 (of_mvpoly_poly_lem_34 hP) A
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at h_step_29732
  have hfm : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 aux_sym_706
  have h_step_10934 : Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key : ∀ i a, ∃ e0 e1 : L, polyComplexAevalDef n f x y e0 ∧ polyComplexAevalDef n f x y e1 ∧
      ε i a * aeval ![x, y] A = ϖ ^ (aux_decl_113 n / aux_sym_199 a) * e0 + Polynomial.aeval x f ^ aux_decl_113 n * e1 := by
    intro i a
    obtain ⟨h_step_20299, ⟨h_step_47036, hPε, h_step_6381⟩, -⟩ := hε i a
    have hm1 : 1 ≤ aux_sym_199 a := by fin_cases a <;> simp [aux_sym_199]
    have h_step_18030 : aux_sym_199 a ≤ 7 := by fin_cases a <;> simp [aux_sym_199]
    have h_step_48472 : 84 ≤ aux_decl_113 n := by unfold aux_decl_113; omega
    generalize hk : aux_decl_113 n / aux_sym_199 a = k
    have aux_sym_6640 : 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have h_step_47642 : k ≤ aux_decl_113 n := hk ▸ Nat.div_le_self _ _
    have h_step_35341 : mvpolyPolyComplexDef_2 n f x y (k * (30 * n ^ 4)) (ϖ ^ k) := by
      refine hN (ϖ ^ k) (of_complex_lem_252 h_step_55320 k)
        ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2 * (k - 1))) (h_step_42918 ^ k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_step_9776)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [map_pow, h_step_6326, map_pow, h_step_10934, Nat.add_sub_cancel]
      ring
    have h_step_28530 : mvpolyPolyComplexDef_2 n f x y (1600 * n ^ 4 + A.totalDegree) (ε i a * aeval ![x, y] A) :=
      ⟨h_step_47036 * A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, h_step_6381]; ring⟩
    have hsum : 1600 * n ^ 4 + A.totalDegree + k * (30 * n ^ 4) ≤ 10 ^ 5 * n ^ 6 := by
      have aux_sym_464 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
      have h_step_30106 : k * (30 * n ^ 4) ≤ 7560 * n ^ 6 := by
        calc k * (30 * n ^ 4) ≤ (252 * n ^ 2) * (30 * n ^ 4) :=
              Nat.mul_le_mul_right _ (h_step_47642.trans h_step_45970)
          _ = 7560 * n ^ 6 := by ring
      omega
    have aux_sym_1515 : ∀ v ∈ T, ε i a * aeval ![x, y] A = 0 ∨
        (ϖ ^ k ≠ 0 ∧ aux_sym_9748 (v (ϖ ^ k)) ≤ aux_sym_9748 (v (ε i a * aeval ![x, y] A))) ∨
        ((aux_decl_113 n : ℕ) : ℤ) * aux_sym_9748 (v (Polynomial.aeval x f)) ≤ aux_sym_9748 (v (ε i a * aeval ![x, y] A)) := by
      intro v h_step_37996
      by_cases hu : ε i a * aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have h_step_40214 : ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨h_step_44170, aux_sym_446⟩ := aux_sym_6589 v h_step_37996
      have h_step_28900 : v ϖ ≠ 0 := by
        intro h
        rw [h] at h_step_44170
        simp [aux_sym_9748] at h_step_44170
      have h_step_11275 : ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 h_step_28900
      refine ⟨pow_ne_zero _ h_step_11275, ?_⟩
      have h_step_12597 : aux_sym_9762 ℂ v := ((hT v).1 h_step_37996).1
      rw [map_pow, aux_eq_lem_5743 h_step_28900, h_step_44170, map_mul,
        aux_eq_lem_7108 ((Valuation.ne_zero_iff v).2 h_step_40214) ((Valuation.ne_zero_iff v).2 h_step_37854)]
      have hε0 : 0 ≤ aux_sym_9748 (v (ε i a)) := le_of_valuation_complex_lem_9 h_step_12597 (hI.1 v h_step_37996 _ h_step_20299)
      have h_step_5159 := hAv v h_step_37996
      by_cases hc : cl v = (i, a)
      · rw [hc] at h_step_5159
        simp only at h_step_5159
        rw [hk] at h_step_5159
        push_cast
        linarith
      · rcases (aux_sym_446 i a).2 hc with h | h
        · exact absurd h h_step_40214
        · have hk' : (k : ℤ) ≤ aux_decl_113 n := by exact_mod_cast h_step_47642
          have : (0 : ℤ) ≤ ((aux_decl_113 n / aux_sym_199 (cl v).2 : ℕ) : ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := h_step_17727 _ _ (of_complex_lem_415 h_step_20299 hAI)
      (of_complex_lem_252 h_step_55320 k) (aux_decl_113 n) _ _ h_step_28530 h_step_35341 le_rfl hsum aux_sym_1515
    exact ⟨e0, e1, he0, he1, he⟩
  choose aux_sym_5432 aux_sym_10280 h_step_4308 aux_sym_4735 hE using key
  refine ⟨A, U, r, fun i a j => ![aux_sym_5432 i a, aux_sym_10280 i a] j, ?_, h_step_9516, h_step_20643.trans h_step_45185, h_step_29732, hr,
    h_step_30840.trans h_step_11116, h_step_43301, ?_⟩
  · intro i a j
    fin_cases j
    · exact h_step_4308 i a
    · exact aux_sym_4735 i a
  · intro i a
    simpa using hE i a

end IntermediateFieldNumberFieldNs2

theorem aux_lem_4142 : AuxNs5669 := by
  intro n c f Φ L _ _ x y hP h_step_34634
  obtain ⟨T, cl, hT, aux_sym_446, hs⟩ := h_step_34634
  have hA := IntermediateFieldNumberFieldNs2.of_mvpoly_poly_lem_2 hP
  have hD := IntermediateFieldNumberFieldNs2.of_mvpoly_poly_lem_119 hP
  obtain ⟨hR, hN⟩ := IntermediateFieldNumberFieldNs2.of_mvpoly_poly_lem_98 hP hA.1 hD
  obtain ⟨hW, h_step_10895⟩ := IntermediateFieldNumberFieldNs2.of_mvpoly_poly_lem_102 hP
  have hM := IntermediateFieldNumberFieldNs2.of_valuation_mvpoly_lem_7 hP hT
  obtain ⟨hfx, hI0, h_step_12408, h_step_43002⟩ := IntermediateFieldNumberFieldNs2.mvpoly_poly_ne_zero_of_valuation_lem hP hT
  have hI : IntermediateFieldNumberFieldNs2.valuationMvpolyPolyDef_3 Φ f x T := ⟨hI0, h_step_12408, IntermediateFieldNumberFieldNs2.valuation_le_of_poly_complex_lem_2 hT hfx hM hI0 h_step_12408 h_step_43002⟩
  have hres := IntermediateFieldNumberFieldNs2.complex_sum_ne_zero_of_valuation_lem hP hT hI
  have hm : IntermediateFieldNumberFieldNs2.finsetDef_255 c x y T cl := fun v aux_sym_6589 => ⟨aux_sym_446 v aux_sym_6589, hres v aux_sym_6589⟩
  have hC := IntermediateFieldNumberFieldNs2.of_valuation_mvpoly_lem_6 hP hT hm hs
  obtain ⟨h_step_17727, ϖ, ε, hp⟩ := IntermediateFieldNumberFieldNs2.exists_of_valuation_mvpoly_lem hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    IntermediateFieldNumberFieldNs2.of_valuation_mvpoly_lem hP hT hm hI h_step_17727 hN hp, IntermediateFieldNumberFieldNs2.of_valuation_mvpoly_lem_4 hP hT hI h_step_17727 hN hC h_step_10895 hp⟩

end aux_sym_5167.aux_sym_6426.Field
