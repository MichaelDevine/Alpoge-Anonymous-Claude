module
public import Proofs.PolynomialRings.CurvesMatrixDetProd
import Proofs.ArtinGalois.ArtinGaloisNs958DetNeZero

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Corollaries.Curves.ArtinGaloisNs958

private abbrev PolynomialRingsStruct342 (g : ℕ) (φ S : Type) : Type :=
  (Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1)) ⊕ S

private abbrev MvpolyPolyAbsStruct38 (M φ U : Type) : Type := Option (M ⊕ (M × φ) ⊕ U)

private def mvpolyPolyDef_1052 {M φ U : Type} : MvpolyPolyAbsStruct38 M φ U → ℕ
  | none => 0
  | some (.inl _) => 0
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

open MvPolynomial in
private def absSumMvpolyDef (g : ℕ) {M φ S U : Type} (artin_galois_le_lem_2152 sumProdDef_16 : U → MvPolynomial (M × φ) ℤ) :
    MvpolyPolyAbsStruct38 M φ U → MvPolynomial (PolynomialRingsStruct342 g φ S ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ U) ℤ
  | none => X (.inr (.inr none))
  | some (.inl i) => ∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1),
      X (.inl (.inl matrixLinearDef_184)) * X (.inr (.inl i)) ^ (matrixLinearDef_184.2 : ℕ) *
        X (.inr (.inr (some (.inl i)))) ^ (matrixLinearDef_184.1 : ℕ)
  | some (.inr (.inl (i, f))) => (∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) *
      X (.inr (.inl i)) ^ (b : ℕ)) * X (.inr (.inr (some (.inr (.inl (i, f)))))) -
      ∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1), X (.inl (.inr (.inl (f, matrixLinearDef_184.1, matrixLinearDef_184.2)))) *
        X (.inr (.inl i)) ^ (matrixLinearDef_184.2 : ℕ) * X (.inr (.inr (some (.inl i)))) ^ (matrixLinearDef_184.1 : ℕ)
  | some (.inr (.inr u)) => rename (fun p => .inr (.inr (some (.inr (.inl p))))) (sumProdDef_16 u) *
      X (.inr (.inr (some (.inr (.inr u))))) -
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (artin_galois_le_lem_2152 u)

open MvPolynomial in
private theorem deriv_eq_zero_of_mvpoly_poly_lem_52 {σ τ : Type} (f : σ → τ) (j : τ) (hf : ∀ a, f a ≠ j)
    (p : MvPolynomial σ ℤ) : MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, hf a]

open MvPolynomial in
private theorem deriv_prop_of_mvpoly_poly_lem_28 (g : ℕ) {M φ S U : Type}
    (artin_galois_le_lem_2152 sumProdDef_16 : U → MvPolynomial (M × φ) ℤ) (r j : MvpolyPolyAbsStruct38 M φ U) (h_le_hyp_10940 : j ≠ r)
    (hrk : mvpolyPolyDef_1052 r ≤ mvpolyPolyDef_1052 j) :
    pderiv (.inr (.inr j)) (absSumMvpolyDef (S := S) g artin_galois_le_lem_2152 sumProdDef_16 r) = 0 := by
  classical
  rcases r with _ | (i | ⟨i, f⟩ | u) <;> rcases j with _ | (j | ⟨j, f'⟩ | u') <;>
    simp_all [absSumMvpolyDef, mvpolyPolyDef_1052, map_sum, Derivation.leibniz, Derivation.leibniz_pow,
      deriv_eq_zero_of_mvpoly_poly_lem_52]

open MvPolynomial in
private theorem deriv_prop_of_mvpoly_poly_lem_26 (g : ℕ) {M φ S U : Type}
    (artin_galois_le_lem_2152 sumProdDef_16 : U → MvPolynomial (M × φ) ℤ) :
    pderiv (.inr (.inr none)) (absSumMvpolyDef (S := S) g artin_galois_le_lem_2152 sumProdDef_16 none) = 1 ∧
    (∀ i, pderiv (.inr (.inr (some (.inl i)))) (absSumMvpolyDef (S := S) g artin_galois_le_lem_2152 sumProdDef_16 (some (.inl i))) =
      ∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1), X (.inl (.inl matrixLinearDef_184)) * X (.inr (.inl i)) ^ (matrixLinearDef_184.2 : ℕ) *
        (((matrixLinearDef_184.1 : ℕ) : MvPolynomial (PolynomialRingsStruct342 g φ S ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ U) ℤ) *
          X (.inr (.inr (some (.inl i)))) ^ ((matrixLinearDef_184.1 : ℕ) - 1))) ∧
    (∀ i f, pderiv (.inr (.inr (some (.inr (.inl (i, f))))))
        (absSumMvpolyDef (S := S) g artin_galois_le_lem_2152 sumProdDef_16 (some (.inr (.inl (i, f))))) =
      ∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) * X (.inr (.inl i)) ^ (b : ℕ)) ∧
    ∀ u, pderiv (.inr (.inr (some (.inr (.inr u)))))
        (absSumMvpolyDef (S := S) g artin_galois_le_lem_2152 sumProdDef_16 (some (.inr (.inr u)))) =
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (sumProdDef_16 u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [absSumMvpolyDef]
  · intro i
    simp [absSumMvpolyDef, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro i f
    simp [absSumMvpolyDef, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro u
    have h0 : ∀ w : MvPolynomial (M × φ) ℤ,
        pderiv (Sum.inr (Sum.inr (some (Sum.inr (Sum.inr u)))) :
            PolynomialRingsStruct342 g φ S ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ U)
          (rename (fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
            PolynomialRingsStruct342 g φ S ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ U)) w) = 0 :=
      fun w => deriv_eq_zero_of_mvpoly_poly_lem_52 _ _ (fun p => by simp) w
    simp [absSumMvpolyDef, Derivation.leibniz, h0]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_968 (h_step_hyp_16512 : CombinatoricsGraphNs518) (g : ℕ) {M φ S U : Type}
    (artin_galois_le_lem_2152 sumProdDef_16 : U → MvPolynomial (M × φ) ℤ) (ha : ∀ u, Bounded2 g (artin_galois_le_lem_2152 u)) (hb : ∀ u, Bounded2 g (sumProdDef_16 u))
    (r : MvpolyPolyAbsStruct38 M φ U) : Bounded2 (3 * (g + 2) ^ 2) (absSumMvpolyDef (S := S) g artin_galois_le_lem_2152 sumProdDef_16 r) := by
  classical
  set V := PolynomialRingsStruct342 g φ S ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ U
  have mono : ∀ {a b : ℕ} {P : MvPolynomial V ℤ}, a ≤ b → Bounded2 a P → Bounded2 b P :=
    fun {a b P} h hP => (h_step_hyp_16512 V V a b P P).1 h hP
  have hX : ∀ v : V, Bounded2 1 (MvPolynomial.X v : MvPolynomial V ℤ) :=
    fun v => (h_step_hyp_16512 V V 0 0 0 0).2.2.1 v
  have hneg : ∀ {a : ℕ} {P : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 a (-P) :=
    fun {a P} hP => (h_step_hyp_16512 V V a 0 P P).2.2.2.2.1 hP
  have matrix_linear_le_lem_250 : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 a Q →
      Bounded2 (a + 1) (P + Q) :=
    fun {a P Q} hP hQ => (h_step_hyp_16512 V V a 0 P Q).2.2.2.2.2.1 hP hQ
  have hmul : ∀ {a b : ℕ} {P Q : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 b Q →
      Bounded2 (a + b) (P * Q) :=
    fun {a b P Q} hP hQ => (h_step_hyp_16512 V V a b P Q).2.2.2.2.2.2.1 hP hQ
  have deriv_coeff_nat_deg_le_lem_6 : ∀ {a : ℕ} {P : MvPolynomial V ℤ} (k : ℕ), Bounded2 a P → Bounded2 (k * a) (P ^ k) :=
    fun {a P} k hP => (h_step_hyp_16512 V V a 0 P P).2.2.2.2.2.2.2.1 hP k
  have h_eq_hyp_9790 : ∀ {a : ℕ} {P : MvPolynomial (M × φ) ℤ} (f : M × φ → V), Bounded2 a P →
      Bounded2 a (MvPolynomial.rename f P) :=
    fun {a P} f hP => (h_step_hyp_16512 (M × φ) V a 0 P P).2.2.2.2.2.2.2.2.2.1 hP f
  have hsum : ∀ {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial V ℤ),
      (∀ i ∈ s, Bounded2 a (f i)) → Bounded2 (a + s.card) (∑ i ∈ s, f i) :=
    fun {ι a} s f hf => ((h_step_hyp_16512 V ι a 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
  have hsub : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded2 a P → Bounded2 a Q →
      Bounded2 (a + 1) (P - Q) :=
    fun hP hQ => by rw [sub_eq_add_neg]; exact matrix_linear_le_lem_250 hP (hneg hQ)
  have h_abs_hyp_36 : ∀ (c t y : V) (a b : ℕ), a ≤ g → b ≤ g →
      Bounded2 (2 * g + 1)
        (MvPolynomial.X c * MvPolynomial.X t ^ b * MvPolynomial.X y ^ a : MvPolynomial V ℤ) := by
    intro c t y a b ha hb
    exact mono (by nlinarith) (hmul (hmul (hX c) (deriv_coeff_nat_deg_le_lem_6 b (hX t))) (deriv_coeff_nat_deg_le_lem_6 a (hX y)))
  have hP : ∀ (c : Fin (g + 1) × Fin (g + 1) → V) (t y : V),
      Bounded2 (2 * g + 1 + (g + 1) ^ 2) (∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (c matrixLinearDef_184) *
        MvPolynomial.X t ^ (matrixLinearDef_184.2 : ℕ) * MvPolynomial.X y ^ (matrixLinearDef_184.1 : ℕ) : MvPolynomial V ℤ) := by
    intro c t y
    have h := hsum (Finset.univ : Finset (Fin (g + 1) × Fin (g + 1))) _
      (fun matrixLinearDef_184 _ => h_abs_hyp_36 (c matrixLinearDef_184) t y matrixLinearDef_184.1 matrixLinearDef_184.2 (Nat.lt_succ_iff.mp matrixLinearDef_184.1.2)
        (Nat.lt_succ_iff.mp matrixLinearDef_184.2.2))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  have hB : ∀ (c : Fin (g + 1) → V) (t : V),
      Bounded2 (2 * g + 2) (∑ b : Fin (g + 1), MvPolynomial.X (c b) * MvPolynomial.X t ^ (b : ℕ) :
        MvPolynomial V ℤ) := by
    intro c t
    have h := hsum (Finset.univ : Finset (Fin (g + 1))) _
      (fun b _ => mono (a := 1 + (b : ℕ) * 1) (b := g + 1) (by have := b.2; omega)
        (hmul (hX (c b)) (deriv_coeff_nat_deg_le_lem_6 b (hX t))))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mono (by omega) h
  rcases r with _ | i | ⟨i, f⟩ | u
  · exact mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hX _)
  · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := 2 * g + 3 + (g + 1) ^ 2 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact mono (by nlinarith) (hmul (hB _ _) (hX _))
    · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := g + 1 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact hmul (h_eq_hyp_9790 _ (hb u)) (hX _)
    · exact mono (by omega) (h_eq_hyp_9790 _ (ha u))

private def absAbsDef_8 {L M φ U : Type} [Zero L] (coreArithmeticDef_1672 idealDef_14 : M → L) (h_step_hyp_3826 : M × φ → L) (contDef_48 : U → L) :
    M ⊕ MvpolyPolyAbsStruct38 M φ U → L
  | .inl i => coreArithmeticDef_1672 i
  | .inr none => 0
  | .inr (some (.inl i)) => idealDef_14 i
  | .inr (some (.inr (.inl p))) => h_step_hyp_3826 p
  | .inr (some (.inr (.inr u))) => contDef_48 u

private def mvpolyPolyDef_644 {F : Type} (g : ℕ) {φ S : Type} (c₀ : Fin (g + 1) × Fin (g + 1) → F)
    (coreArithmeticDef_2748 : φ × Fin (g + 1) × Fin (g + 1) → F) (artinGaloisDef_92 : φ × Fin (g + 1) → F) (cS : S → F) :
    PolynomialRingsStruct342 g φ S → F
  | .inl matrixLinearDef_184 => c₀ matrixLinearDef_184
  | .inr (.inl p) => coreArithmeticDef_2748 p
  | .inr (.inr (.inl p)) => artinGaloisDef_92 p
  | .inr (.inr (.inr s)) => cS s

open MvPolynomial in
theorem polynomial_rings_eq_lem_3522 : IsPolynomialRingsEqPred1144 := by
  intro hV h_step_hyp_30772 h_step_hyp_16512 hE G hG hR F K _ _ _ _ P₀ t y D g H A M φ _ _ _ _ _ P q Φ 𝒰 S absDef_164 h_step_hyp_24056 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622
    hcard hrep h𝒰 hS
  classical
  obtain ⟨hVr, -⟩ := hV F K
  obtain ⟨h_step_hyp_23802, h_step_hyp_21180⟩ := hR F K P₀ t y D g H absDef_164 h_step_hyp_24056 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622
  have hH : 0 ≤ H := (artin_galois_le_lem_326 P₀).trans h_eq_hyp_7622
  obtain ⟨h_eq_hyp_538, h_step_hyp_14776, h_le_hyp_1528, h_lt_hyp_1052⟩ := artin_galois_le_lem_1830 h_step_hyp_30772 hG g
  obtain ⟨hN1, hN2, prop_fld_854, val_fld_5996, val_fld_3076, h_le_hyp_9180, val_fld_5110⟩ := artin_galois_le_lem_2052 g (G g) (G^[3] g) (Fintype.card M)
    (Fintype.card φ) 𝒰.card S.card (G^[40] g) hcard h_eq_hyp_538 h_step_hyp_14776 h_le_hyp_1528 h_lt_hyp_1052
  have abs_sum_le_lem_246 : ∀ O : points_2 F K, value_2 O 0 = 0 := fun O => by
    obtain ⟨ψ, hψ, -⟩ := hVr O
    simpa using (hψ 0).symm
  have h_eq_hyp_5202 := hrep
  choose Af ArtinGaloisNs1484 h_exists_hyp_30 h_mem_hyp_2284 h_step_hyp_20692 h_step_hyp_50856 h_step_hyp_24202 h_step_hyp_20308 using hrep
  have hq : ∀ u : {u // u ∈ 𝒰}, ∃ a b : MvPolynomial (M × φ) ℤ, Bounded2 g a ∧ Bounded2 g b ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b ≠ 0 ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b * (u : P.L) =
        aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) a :=
    fun u => (h𝒰 u u.2).2
  choose artin_galois_le_lem_2152 sumProdDef_16 h_step_hyp_15194 h_le_hyp_3448 h_step_hyp_9938 hab using hq
  have hane : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (artin_galois_le_lem_2152 u) ≠ 0 := by
    intro u h
    rw [← hab u] at h
    exact (h𝒰 u u.2).1 ((mul_eq_zero.mp h).resolve_left (h_step_hyp_9938 u))
  set CoreArithmeticStruct98 : K := (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y with h_step_hyp_49020
  have h_ne_zero_hyp_1446 : CoreArithmeticStruct98 ≠ 0 := deriv_ne_zero_lem_46 absDef_164
  obtain ⟨h_tot_deg_le_hyp_62, h_step_hyp_23096⟩ := deriv_coeff_eq_lem_10 P₀ g IsPolyCoeffNatDegLePred6
  have h_step_hyp_31172 : CoreArithmeticNs42 F t y g (H + g + 1) CoreArithmeticStruct98 := by
    refine ⟨derivative P₀, 1, one_ne_zero, h_tot_deg_le_hyp_62, by simp, fun i j => ?_, fun j => ?_,
      by simp [h_step_hyp_49020]⟩
    · rw [h_step_hyp_23096]
      by_cases hi : i + 1 ≤ g
      · rw [mul_comm]
        refine (artin_galois_le_lem_1370 _ _).trans ?_
        have := coeff_le_lem_48 P₀ (i + 1) j
        have : ((i + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
        linarith
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₀) (by have := IsPolyCoeffNatDegLePred6.1; omega),
          Polynomial.coeff_zero, zero_mul, (log_height_eq_zero_lem_6).1]
        positivity
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp only [(log_height_eq_zero_lem_6).1, (log_height_eq_zero_lem_6).2] <;> positivity
  obtain ⟨-, h_eq_hyp_6034⟩ := hR F K P₀ t y D g (H + g + 1) absDef_164 h_step_hyp_24056 IsPolyCoeffNatDegLePred6 (by linarith)
  have h_le_hyp_10226 : ∀ f, aeval t (ArtinGaloisNs1484 f) ≠ 0 := fun f h => absDef_164.transcendental ⟨ArtinGaloisNs1484 f, h_exists_hyp_30 f, h⟩
  have h_step_hyp_43718 : ∀ f, CoreArithmeticNs42 F t y g H (aeval t (ArtinGaloisNs1484 f)) := by
    intro f
    refine ⟨Polynomial.C (ArtinGaloisNs1484 f), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
      fun j => ?_, by simp⟩
    · rw [Polynomial.coeff_C]; split_ifs
      · exact h_step_hyp_20692 f
      · simp
    · rw [Polynomial.coeff_C]; split_ifs
      · exact h_step_hyp_24202 f j
      · simp [(log_height_eq_zero_lem_6).1, hH]
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [(log_height_eq_zero_lem_6).1, (log_height_eq_zero_lem_6).2, hH]
  let h_step_hyp_7922 : K → Set (points_2 F K) := fun a =>
    {O | (G g : ℝ) * (1 + H + ht (value_2 O t) + ht (value_2 O y)) < ht (value_2 O a)}
  let B : Set (points_2 F K) := {O | ¬(t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ∪
    {O | value_2 O CoreArithmeticStruct98 = 0} ∪ ⋃ f, ({O | value_2 O (aeval t (ArtinGaloisNs1484 f)) = 0} ∪ h_step_hyp_7922 (Φ f))
  have h_step_hyp_41356 : ∀ f, (h_step_hyp_7922 (Φ f)).encard ≤ G g := by
    intro f
    by_cases hf : Φ f = 0
    · have : h_step_hyp_7922 (Φ f) = ∅ := by
        ext O
        simp only [h_step_hyp_7922, hf, abs_sum_le_lem_246, (log_height_eq_zero_lem_6).1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have := log_height_le_lem_50 (value_2 O t); have := log_height_le_lem_50 (value_2 O y)
        positivity
      rw [this, Set.encard_empty]; simp
    · exact (Set.encard_le_encard fun O hO => Or.inr hO).trans
        ((h_step_hyp_21180 _ _ (h_eq_hyp_5202 f) (h_eq_hyp_5202 f)).2.1 hf)
  have h_card_le_hyp_118 : B.encard ≤ (G^[40] g : ℕ) := by
    have h1 : ({O : points_2 F K | value_2 O CoreArithmeticStruct98 = 0}).encard ≤ G g :=
      (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_eq_hyp_6034 _ _ h_step_hyp_31172 h_step_hyp_31172).2.1 h_ne_zero_hyp_1446)
    have h2 : ∀ f, ({O : points_2 F K | value_2 O (aeval t (ArtinGaloisNs1484 f)) = 0} ∪ h_step_hyp_7922 (Φ f)).encard ≤
        (G g + G g : ℕ) :=
      fun f => (Set.encard_union_le _ _).trans (by
        push_cast
        exact add_le_add ((Set.encard_le_encard fun O hO => Or.inl hO).trans
          ((h_step_hyp_21180 _ _ (h_step_hyp_43718 f) (h_step_hyp_43718 f)).2.1 (h_le_hyp_10226 f))) (h_step_hyp_41356 f))
    refine (Set.encard_union_le _ _).trans ((add_le_add
      ((Set.encard_union_le _ _).trans (add_le_add h_step_hyp_23802 h1)) (ncard_le_of_card_lem_10 _ _ h2)).trans ?_)
    exact_mod_cast prop_fld_854
  have h_step_hyp_39434 : ∀ O : points_2 F K, t ∈ O.1 → y ∈ O.1 → ∀ Q : F[X][X], DegreeLe Q g →
      Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
    intro O ht hy Q hQ
    rw [← coeff_eq_of_sum_lem_22 Q g hQ t y]
    exact sum_mem fun matrixLinearDef_184 _ => mul_mem (mul_mem (O.2.1 _) (pow_mem ht _)) (pow_mem hy _)
  have h_step_hyp_52488 : ∀ O : points_2 F K, t ∈ O.1 → ∀ Q : F[X], Q.natDegree ≤ g → aeval t Q ∈ O.1 := by
    intro O ht Q hQ
    rw [← coeff_eq_of_nat_deg_sum_lem_4 Q g hQ t]
    exact sum_mem fun b _ => mul_mem (O.2.1 _) (pow_mem ht _)
  have h_step_hyp_58940 : ∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f ∈ O.1, D f ∈ O.1) ∧ value_2 O CoreArithmeticStruct98 ≠ 0 ∧
      (∀ f, value_2 O (aeval t (ArtinGaloisNs1484 f)) ≠ 0) ∧
      (∀ f, ht (value_2 O (Φ f)) ≤ G g * (1 + H + ht (value_2 O t) + ht (value_2 O y))) := by
    intro O hO
    simp only [B, h_step_hyp_7922, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hO
    exact ⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2, hO.1.2, fun f => (hO.2 f).1, fun f => (hO.2 f).2⟩
  have h_step_hyp_23034 : ∀ O, O ∉ B → ∀ f, Φ f ∈ O.1 := by
    intro O hO f
    obtain ⟨ht, hy, -, -, h_step_hyp_31994, -⟩ := h_step_hyp_58940 O hO
    obtain ⟨ψ, -, -, hinv⟩ := hVr O
    have : Φ f = (aeval t (ArtinGaloisNs1484 f))⁻¹ * (Af f).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← h_step_hyp_20308 f, inv_mul_cancel_left₀ (h_le_hyp_10226 f)]
    rw [this]
    exact mul_mem (hinv _ (h_step_hyp_31994 f)) (h_step_hyp_39434 O ht hy _ (h_mem_hyp_2284 f))
  let c : PolynomialRingsStruct342 g φ {c // c ∈ S} → F := mvpolyPolyDef_644 g (fun matrixLinearDef_184 => (P₀.coeff matrixLinearDef_184.1).coeff matrixLinearDef_184.2)
    (fun p => ((Af p.1).coeff p.2.1).coeff p.2.2) (fun p => (ArtinGaloisNs1484 p.1).coeff p.2) fun s => s.1
  let co : P.L → MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰} := fun u =>
    if h : u ∈ 𝒰 then some (.inr (.inr ⟨u, h⟩)) else none
  let 𝒲 : Finset (MvPolynomial (M × φ) F) :=
    Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (artin_galois_le_lem_2152 u)) ∪
      Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (sumProdDef_16 u))
  have h_step_hyp_21562 : ∀ (w : M × φ → P.L) (Q : MvPolynomial (M × φ) ℤ),
      aeval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have h_step_hyp_7566 : ∀ (w : M × φ → F) (Q : MvPolynomial (M × φ) ℤ),
      eval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  refine ⟨PolynomialRingsStruct342 g φ {c // c ∈ S}, MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰}, inferInstance, inferInstance,
    inferInstance, absSumMvpolyDef (S := {c // c ∈ S}) g artin_galois_le_lem_2152 sumProdDef_16, c, co, 𝒲, B, ?_, fun r => ?_, ?_, ?_,
    ?_, ?_, h_card_le_hyp_118, ?_, ?_⟩
  · calc Fintype.card (PolynomialRingsStruct342 g φ {c // c ∈ S} ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰})
        = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
          S.card + Fintype.card M +
            (Fintype.card M + Fintype.card M * Fintype.card φ + 𝒰.card + 1) := by
          simp [PolynomialRingsStruct342, MvpolyPolyAbsStruct38, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
          ring
      _ ≤ _ := hN1
  · exact (h_step_hyp_16512 _ Unit (3 * (g + 2) ^ 2) (G^[40] g) _ 0).1 hN2
      (polynomial_rings_prop_of_mvpoly_poly_lem_968 h_step_hyp_16512 g artin_galois_le_lem_2152 sumProdDef_16 h_step_hyp_15194 h_le_hyp_3448 r)
  · intro b hb
    exact ⟨.inr (.inr (.inr ⟨b, hb⟩)), rfl⟩
  · have hcj : ∀ j, ht (c j) ≤ H := by
      rintro (matrixLinearDef_184 | p | p | s)
      · exact (coeff_le_lem_48 P₀ _ _).trans h_eq_hyp_7622
      · exact h_step_hyp_50856 _ _ _
      · exact h_step_hyp_24202 _ _
      · exact (hS s.1 s.2).2
    have IsConvexMeasureExistsPred82 : Fintype.card (PolynomialRingsStruct342 g φ {c // c ∈ S}) ≤ G^[40] g := by
      calc Fintype.card (PolynomialRingsStruct342 g φ {c // c ∈ S})
          = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
            S.card := by
            simp [PolynomialRingsStruct342, Fintype.card_sum, Fintype.card_prod]
            ring
        _ ≤ _ := val_fld_5110
    calc ∑ j, ht (c j) ≤ ∑ _j : PolynomialRingsStruct342 g φ {c // c ∈ S}, (1 + H) :=
          Finset.sum_le_sum fun j _ => by linarith [hcj j]
      _ = (Fintype.card (PolynomialRingsStruct342 g φ {c // c ∈ S}) : ℝ) * (1 + H) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (G^[40] g : ℝ) * (1 + H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast IsConvexMeasureExistsPred82) (by linarith)
  · refine (Finset.card_union_le _ _).trans (le_trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
      val_fld_5996)
  · intro h hh
    simp only [𝒲, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨((tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans (h_step_hyp_15194 u).1).trans val_fld_3076,
        by rw [h_step_hyp_21562]; exact hane u⟩
    · exact ⟨((tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans (h_le_hyp_3448 u).1).trans val_fld_3076,
        by rw [h_step_hyp_21562]; exact h_step_hyp_9938 u⟩
  · intro O hO
    obtain ⟨ht, hy, hD, -⟩ := h_step_hyp_58940 O hO
    exact ⟨ht, hy, h_step_hyp_23034 O hO, hD⟩
  · intro x z hx hz h_step_hyp_14136
    have hxg := fun i => h_step_hyp_58940 (x i) (hx i)
    have hmem : ∀ i, ∀ f ∈ (x i).1,
        P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = value_2 (x i) f :=
      fun i f hf => by simpa using hz.mem (.inr i) f hf
    have h_step_hyp_29028 : ∀ p : M × φ, P.x (.inr p.1) (Φ p.2) ∈ z.A :=
      fun p => (hmem p.1 (Φ p.2) (h_step_hyp_23034 _ (hx p.1) p.2)).1
    have h_sum_hyp_40 : (fun p : M × φ => z.val (P.x (.inr p.1) (Φ p.2))) =
        fun p : M × φ => value_2 (x p.1) (Φ p.2) :=
      funext fun p => (hmem p.1 (Φ p.2) (h_step_hyp_23034 _ (hx p.1) p.2)).2
    have h_not_hyp_8 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (artin_galois_le_lem_2152 u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (artin_galois_le_lem_2152 u)) =
          aeval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (artin_galois_le_lem_2152 u) := by
      intro u; rw [← h_sum_hyp_40]; exact mvpoly_poly_mem_lem_304 z _ h_step_hyp_29028 (artin_galois_le_lem_2152 u)
    have h_ne_zero_hyp_2002 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (sumProdDef_16 u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (sumProdDef_16 u)) =
          aeval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (sumProdDef_16 u) := by
      intro u; rw [← h_sum_hyp_40]; exact mvpoly_poly_mem_lem_304 z _ h_step_hyp_29028 (sumProdDef_16 u)
    have h_analytic_hyp_30 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (artin_galois_le_lem_2152 u) ≠ 0 := by
      intro u
      have := h_step_hyp_14136 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_step_hyp_7566] at this
    have h_step_hyp_44912 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (sumProdDef_16 u) ≠ 0 := by
      intro u
      have := h_step_hyp_14136 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_step_hyp_7566] at this
    have h_abs_le_hyp_170 : ∀ u : {u // u ∈ 𝒰}, (u : P.L) ∈ z.A ∧
        z.val (u : P.L) * z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (sumProdDef_16 u)) =
          z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (artin_galois_le_lem_2152 u)) := by
      intro u
      have polynomial_rings_eq_lem_496 : z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (sumProdDef_16 u)) ≠ 0 := by
        rw [(h_ne_zero_hyp_2002 u).2]; exact h_step_hyp_44912 u
      have hinv := hz.inv _ (h_ne_zero_hyp_2002 u).1 polynomial_rings_eq_lem_496
      have hu : (u : P.L) = (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (sumProdDef_16 u))⁻¹ *
          aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (artin_galois_le_lem_2152 u) := by
        rw [← hab u, inv_mul_cancel_left₀ (h_step_hyp_9938 u)]
      have h_abs_le_hyp_170 : (u : P.L) ∈ z.A := by rw [hu]; exact z.A.mul_mem hinv (h_not_hyp_8 u).1
      refine ⟨h_abs_le_hyp_170, ?_⟩
      rw [← matrix_linear_eq_lem_4102 z h_abs_le_hyp_170 (h_ne_zero_hyp_2002 u).1, mul_comm, hab u]
    let W : M ⊕ MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰} → P.L := absAbsDef_8 (fun i => P.x (.inr i) t)
      (fun i => P.x (.inr i) y) (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) fun u => (u : P.L)
    have h_step_hyp_45492 : ∀ l, W l ∈ z.A := by
      rintro (i | _ | i | p | u)
      · exact (hmem i t (hxg i).1).1
      · exact z.A.zero_mem
      · exact (hmem i y (hxg i).2.1).1
      · exact h_step_hyp_29028 p
      · exact (h_abs_le_hyp_170 u).1
    have h_supp_mem_hyp_54 : ∀ s t', P.pd (.inr s) (W (.inl t')) = if s = t' then 1 else 0 := by
      intro s t'
      simp only [W, absAbsDef_8, P.prop_fld_2364, h_step_hyp_24056, map_one, Sum.inr.injEq]
    have heq : ∀ r, aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
        (absSumMvpolyDef (S := {c // c ∈ S}) g artin_galois_le_lem_2152 sumProdDef_16 r) = 0 := by
      rintro (_ | i | ⟨i, f⟩ | u)
      · simp [absSumMvpolyDef, W, absAbsDef_8]
      · refine (?_ : _ = P.x (.inr i) (P₀.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)).trans
          (by rw [absDef_164.root, map_zero])
        rw [← coeff_eq_of_sum_lem_22 P₀ g IsPolyCoeffNatDegLePred6 t y]
        simp [absSumMvpolyDef, W, absAbsDef_8, c, mvpolyPolyDef_644, map_sum, map_mul, map_pow, AlgHom.commutes]
      · have hK : (∑ b : Fin (g + 1), algebraMap F K ((ArtinGaloisNs1484 f).coeff b) * t ^ (b : ℕ)) * Φ f -
            ∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1), algebraMap F K (((Af f).coeff matrixLinearDef_184.1).coeff matrixLinearDef_184.2) *
              t ^ (matrixLinearDef_184.2 : ℕ) * y ^ (matrixLinearDef_184.1 : ℕ) = 0 := by
          rw [coeff_eq_of_nat_deg_sum_lem_4 (ArtinGaloisNs1484 f) g (h_step_hyp_20692 f) t, coeff_eq_of_sum_lem_22 (Af f) g (h_mem_hyp_2284 f) t y, h_step_hyp_20308 f,
            sub_self]
        have := congrArg (P.x (.inr i)) hK
        simp only [map_sub, map_mul, map_sum, map_pow, AlgHom.commutes, map_zero] at this
        rw [← this]
        simp [absSumMvpolyDef, W, absAbsDef_8, c, mvpolyPolyDef_644]
      · have := hab u
        simp [absSumMvpolyDef, W, absAbsDef_8, MvPolynomial.aeval_rename, Function.comp_def, this]
    have h_step_hyp_3576 : ∀ k, Sum.elim (fun j => algebraMap F P.L (c j)) W k ∈ z.A := by
      rintro (j | l)
      · exact (hz.const _).1
      · exact h_step_hyp_45492 l
    have hwv : (fun k => z.val (Sum.elim (fun j => algebraMap F P.L (c j)) W k)) =
        Sum.elim c fun l => z.val (W l) := by
      funext k; rcases k with j | l
      · exact (hz.const _).2
      · rfl
    have h_not_hyp_46 : ∀ Q : MvPolynomial
        (PolynomialRingsStruct342 g φ {c // c ∈ S} ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰}) ℤ,
        aeval (Sum.elim c fun l => z.val (W l)) Q =
          z.val (aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W) Q) := by
      intro Q; rw [← hwv]; exact (mvpoly_poly_mem_lem_304 z _ h_step_hyp_3576 Q).2.symm
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => aeval (Sum.elim c fun l => z.val (W l))
        (pderiv (.inr (.inr j)) (absSumMvpolyDef (S := {c // c ∈ S}) g artin_galois_le_lem_2152 sumProdDef_16 i))).det ≠ 0 := by
      obtain ⟨d0, matrix_exists_lem_224, det_deriv_ne_zero_lem, du⟩ := deriv_prop_of_mvpoly_poly_lem_26 (S := {c // c ∈ S}) g artin_galois_le_lem_2152 sumProdDef_16
      refine det_ne_zero_of_matrix_lem_34 _ mvpolyPolyDef_1052 (fun r j h_le_hyp_10940 hrk => ?_) (fun r => ?_)
      · simp only [Matrix.of_apply, deriv_prop_of_mvpoly_poly_lem_28 g artin_galois_le_lem_2152 sumProdDef_16 r j h_le_hyp_10940 hrk, map_zero]
      · rcases r with _ | i | ⟨i, f⟩ | u
        · simp [Matrix.of_apply, d0]
        · rw [Matrix.of_apply, matrix_exists_lem_224, h_not_hyp_46]
          have hK := congrArg (P.x (.inr i)) (deriv_coeff_eq_of_sum_lem_4 P₀ g IsPolyCoeffNatDegLePred6 t y)
          rw [← h_step_hyp_49020] at hK
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (.inl (.inl matrixLinearDef_184)) *
                MvPolynomial.X (.inr (.inl i)) ^ (matrixLinearDef_184.2 : ℕ) *
                (((matrixLinearDef_184.1 : ℕ) : MvPolynomial
                  (PolynomialRingsStruct342 g φ {c // c ∈ S} ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰}) ℤ) *
                  MvPolynomial.X (.inr (.inr (some (.inl i)))) ^ ((matrixLinearDef_184.1 : ℕ) - 1))) =
                P.x (.inr i) CoreArithmeticStruct98 := by
            rw [← hK]
            simp [W, absAbsDef_8, c, mvpolyPolyDef_644, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i CoreArithmeticStruct98 (h_step_hyp_39434 _ (hxg i).1 (hxg i).2.1 _ h_tot_deg_le_hyp_62)).2]
          exact (hxg i).2.2.2.1
        · rw [Matrix.of_apply, det_deriv_ne_zero_lem, h_not_hyp_46]
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ b : Fin (g + 1), MvPolynomial.X (.inl (.inr (.inr (.inl (f, b))))) *
                MvPolynomial.X (.inr (.inl i)) ^ (b : ℕ) :
                MvPolynomial (PolynomialRingsStruct342 g φ {c // c ∈ S} ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰}) ℤ) =
                P.x (.inr i) (Polynomial.aeval t (ArtinGaloisNs1484 f)) := by
            rw [← coeff_eq_of_nat_deg_sum_lem_4 (ArtinGaloisNs1484 f) g (h_step_hyp_20692 f) t]
            simp [W, absAbsDef_8, c, mvpolyPolyDef_644, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i _ (h_step_hyp_52488 _ (hxg i).1 _ (h_step_hyp_20692 f))).2]
          exact (hxg i).2.2.2.2.1 f
        · rw [Matrix.of_apply, du, h_not_hyp_46, MvPolynomial.aeval_rename]
          have e : (Sum.elim (fun j => algebraMap F P.L (c j)) W ∘
              fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
                PolynomialRingsStruct342 g φ {c // c ∈ S} ⊕ M ⊕ MvpolyPolyAbsStruct38 M φ {u // u ∈ 𝒰})) =
              fun p : M × φ => P.x (.inr p.1) (Φ p.2) := rfl
          rw [e, (h_ne_zero_hyp_2002 u).2]
          exact h_step_hyp_44912 u
    have h_step_hyp_23160 := artin_galois_prop_of_mvpoly_poly_lem_90 z (absSumMvpolyDef (S := {c // c ∈ S}) g artin_galois_le_lem_2152 sumProdDef_16) c W
      (fun s => P.pd (.inr s)) (fun j => hz.const _) h_step_hyp_45492 (fun s l => hz.schemes_curves_eq_lem_248 _ _ (h_step_hyp_45492 l)) h_supp_mem_hyp_54
      heq diff_det_eq_of_matrix_lem_6
    refine ⟨fun u hu => ⟨(h_abs_le_hyp_170 ⟨u, hu⟩).1, fun h0 => ?_⟩, fun l => z.val (W l),
      fun s l => z.val (P.pd (.inr s) (W l)), h_step_hyp_23160, fun i => (hmem i t (hxg i).1).2,
      fun u hu => ?_, ?_⟩
    · have := (h_abs_le_hyp_170 ⟨u, hu⟩).2
      rw [h0, zero_mul, (h_not_hyp_8 ⟨u, hu⟩).2] at this
      exact h_analytic_hyp_30 ⟨u, hu⟩ this.symm
    · simp only [co, hu, ↓reduceDIte]
      exact ⟨rfl, fun s => rfl⟩
    · have ht' : ∀ i, z.val (P.x (.inr i) t) = value_2 (x i) t := fun i => (hmem i t (hxg i).1).2
      have hy' : ∀ i, z.val (P.x (.inr i) y) = value_2 (x i) y := fun i => (hmem i y (hxg i).2.1).2
      have h_step_hyp_48670 : ∀ p : M × φ, z.val (P.x (.inr p.1) (Φ p.2)) = value_2 (x p.1) (Φ p.2) :=
        fun p => congrFun h_sum_hyp_40 p
      have hsum : ∑ l, ht (z.val (W l)) = ∑ i, ht (value_2 (x i) t) + (0 + (∑ i, ht (value_2 (x i) y) +
          (∑ p : M × φ, ht (value_2 (x p.1) (Φ p.2)) +
            ∑ u : {u // u ∈ 𝒰}, ht (z.val (u : P.L))))) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_option, W, absAbsDef_8, ht', hy', h_step_hyp_48670,
          (artin_galois_eq_zero_lem_70 z).1, (log_height_eq_zero_lem_6).1]
      rw [hsum]
      have hM : Fintype.card M ≤ g := by omega
      have hφ : Fintype.card φ ≤ g := by omega
      have hU : Fintype.card {u // u ∈ 𝒰} ≤ g := by simp; omega
      refine (sum_prop_of_card_lem_2 g (G g) H hM hφ hU hH (fun i => ht (value_2 (x i) t))
        (fun i => ht (value_2 (x i) y)) (fun p => ht (value_2 (x p.1) (Φ p.2)))
        (fun u => ht (z.val (u : P.L))) (fun _ => log_height_le_lem_50 _) (fun _ => log_height_le_lem_50 _)
        (fun p => ?_) (fun u => ?_)).trans ?_
      · have := (hxg p.1).2.2.2.2.2 p.2
        have e : (1 + H + ht (value_2 (x p.1) t) + ht (value_2 (x p.1) y)) =
            1 + H + (ht (value_2 (x p.1) t) + ht (value_2 (x p.1) y)) := by ring
        rw [e] at this; exact this
      · have polynomial_rings_eq_lem_496 := h_step_hyp_44912 u
        have hq : z.val (u : P.L) = aeval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (artin_galois_le_lem_2152 u) *
            (aeval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (sumProdDef_16 u))⁻¹ := by
          rw [← (h_not_hyp_8 u).2, ← (h_abs_le_hyp_170 u).2, (h_ne_zero_hyp_2002 u).2, mul_inv_cancel_right₀ polynomial_rings_eq_lem_496]
        rw [hq]
        refine (log_height_le_lem_132 _ _).trans ?_
        rw [log_height_eq_lem_34]
        have h1 := hE F (M × φ) g (artin_galois_le_lem_2152 u) (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (h_step_hyp_15194 u)
        have h2 := hE F (M × φ) g (sumProdDef_16 u) (fun p : M × φ => value_2 (x p.1) (Φ p.2)) (h_le_hyp_3448 u)
        linarith
      · refine mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_9180) ?_
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          add_nonneg (log_height_le_lem_50 (value_2 (x i) t)) (log_height_le_lem_50 (value_2 (x i) y))
        linarith

end Corollaries.Curves
