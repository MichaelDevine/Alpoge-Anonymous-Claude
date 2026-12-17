module
public import Proofs.NumberField.NumberFieldDerivationMvpoly49
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationNeZero4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255.IntermediateFieldNumberFieldNs9

private abbrev auxDef_10485 (g : ℕ) (φ S : Type) : Type :=
  (Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1)) ⊕ S

private abbrev optionDef_114 (M φ U : Type) : Type := Option (M ⊕ (M × φ) ⊕ U)

private def auxDef_10254 {M φ U : Type} : optionDef_114 M φ U → ℕ
  | none => 0
  | some (.inl _) => 0
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

open MvPolynomial in
private def mvpolySumDef_11 (g : ℕ) {M φ S U : Type} (aux_sym_6480 aux_sym_9084 : U → MvPolynomial (M × φ) ℤ) :
    optionDef_114 M φ U → MvPolynomial (auxDef_10485 g φ S ⊕ M ⊕ optionDef_114 M φ U) ℤ
  | none => X (.inr (.inr none))
  | some (.inl i) => ∑ aux_sym_1303 : Fin (g + 1) × Fin (g + 1),
      X (.inl (.inl aux_sym_1303)) * X (.inr (.inl i)) ^ (aux_sym_1303.2 : ℕ) *
        X (.inr (.inr (some (.inl i)))) ^ (aux_sym_1303.1 : ℕ)
  | some (.inr (.inl (i, f))) => (∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) *
      X (.inr (.inl i)) ^ (b : ℕ)) * X (.inr (.inr (some (.inr (.inl (i, f)))))) -
      ∑ aux_sym_1303 : Fin (g + 1) × Fin (g + 1), X (.inl (.inr (.inl (f, aux_sym_1303.1, aux_sym_1303.2)))) *
        X (.inr (.inl i)) ^ (aux_sym_1303.2 : ℕ) * X (.inr (.inr (some (.inl i)))) ^ (aux_sym_1303.1 : ℕ)
  | some (.inr (.inr u)) => rename (fun p => .inr (.inr (some (.inr (.inl p))))) (aux_sym_9084 u) *
      X (.inr (.inr (some (.inr (.inr u))))) -
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (aux_sym_6480 u)

open MvPolynomial in
private theorem mvpoly_eq_zero_lem_64 {σ τ : Type} (f : σ → τ) (j : τ) (hf : ∀ a, f a ≠ j)
    (p : MvPolynomial σ ℤ) : MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, hf a]

open MvPolynomial in
private theorem mvpoly_eq_zero_lem_73 (g : ℕ) {M φ S U : Type}
    (aux_sym_6480 aux_sym_9084 : U → MvPolynomial (M × φ) ℤ) (r j : optionDef_114 M φ U) (h_step_39101 : j ≠ r)
    (hrk : auxDef_10254 r ≤ auxDef_10254 j) :
    pderiv (.inr (.inr j)) (mvpolySumDef_11 (S := S) g aux_sym_6480 aux_sym_9084 r) = 0 := by
  classical
  rcases r with _ | (i | ⟨i, f⟩ | u) <;> rcases j with _ | (j | ⟨j, f'⟩ | u') <;>
    simp_all [mvpolySumDef_11, auxDef_10254, map_sum, Derivation.leibniz, Derivation.leibniz_pow,
      mvpoly_eq_zero_lem_64]

open MvPolynomial in
private theorem mvpoly_sum_eq_lem_21 (g : ℕ) {M φ S U : Type}
    (aux_sym_6480 aux_sym_9084 : U → MvPolynomial (M × φ) ℤ) :
    pderiv (.inr (.inr none)) (mvpolySumDef_11 (S := S) g aux_sym_6480 aux_sym_9084 none) = 1 ∧
    (∀ i, pderiv (.inr (.inr (some (.inl i)))) (mvpolySumDef_11 (S := S) g aux_sym_6480 aux_sym_9084 (some (.inl i))) =
      ∑ aux_sym_1303 : Fin (g + 1) × Fin (g + 1), X (.inl (.inl aux_sym_1303)) * X (.inr (.inl i)) ^ (aux_sym_1303.2 : ℕ) *
        (((aux_sym_1303.1 : ℕ) : MvPolynomial (auxDef_10485 g φ S ⊕ M ⊕ optionDef_114 M φ U) ℤ) *
          X (.inr (.inr (some (.inl i)))) ^ ((aux_sym_1303.1 : ℕ) - 1))) ∧
    (∀ i f, pderiv (.inr (.inr (some (.inr (.inl (i, f))))))
        (mvpolySumDef_11 (S := S) g aux_sym_6480 aux_sym_9084 (some (.inr (.inl (i, f))))) =
      ∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) * X (.inr (.inl i)) ^ (b : ℕ)) ∧
    ∀ u, pderiv (.inr (.inr (some (.inr (.inr u)))))
        (mvpolySumDef_11 (S := S) g aux_sym_6480 aux_sym_9084 (some (.inr (.inr u)))) =
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (aux_sym_9084 u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mvpolySumDef_11]
  · intro i
    simp [mvpolySumDef_11, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro i f
    simp [mvpolySumDef_11, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro u
    have h0 : ∀ w : MvPolynomial (M × φ) ℤ,
        pderiv (Sum.inr (Sum.inr (some (Sum.inr (Sum.inr u)))) :
            auxDef_10485 g φ S ⊕ M ⊕ optionDef_114 M φ U)
          (rename (fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
            auxDef_10485 g φ S ⊕ M ⊕ optionDef_114 M φ U)) w) = 0 :=
      fun w => mvpoly_eq_zero_lem_64 _ _ (fun p => by simp) w
    simp [mvpolySumDef_11, Derivation.leibniz, h0]

private theorem of_mvpoly_lem_386 (h_step_14542 : AuxNs3435) (g : ℕ) {M φ S U : Type}
    (aux_sym_6480 aux_sym_9084 : U → MvPolynomial (M × φ) ℤ) (ha : ∀ u, aux_sym_388 g (aux_sym_6480 u)) (hb : ∀ u, aux_sym_388 g (aux_sym_9084 u))
    (r : optionDef_114 M φ U) : aux_sym_388 (3 * (g + 2) ^ 2) (mvpolySumDef_11 (S := S) g aux_sym_6480 aux_sym_9084 r) := by
  classical
  set V := auxDef_10485 g φ S ⊕ M ⊕ optionDef_114 M φ U
  have mono : ∀ {a b : ℕ} {P : MvPolynomial V ℤ}, a ≤ b → aux_sym_388 a P → aux_sym_388 b P :=
    fun {a b P} h hP => (h_step_14542 V V a b P P).1 h hP
  have hX : ∀ v : V, aux_sym_388 1 (MvPolynomial.X v : MvPolynomial V ℤ) :=
    fun v => (h_step_14542 V V 0 0 0 0).2.2.1 v
  have hneg : ∀ {a : ℕ} {P : MvPolynomial V ℤ}, aux_sym_388 a P → aux_sym_388 a (-P) :=
    fun {a P} hP => (h_step_14542 V V a 0 P P).2.2.2.2.1 hP
  have aux_sym_1264 : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, aux_sym_388 a P → aux_sym_388 a Q →
      aux_sym_388 (a + 1) (P + Q) :=
    fun {a P Q} hP hQ => (h_step_14542 V V a 0 P Q).2.2.2.2.2.1 hP hQ
  have hmul : ∀ {a b : ℕ} {P Q : MvPolynomial V ℤ}, aux_sym_388 a P → aux_sym_388 b Q →
      aux_sym_388 (a + b) (P * Q) :=
    fun {a b P Q} hP hQ => (h_step_14542 V V a b P Q).2.2.2.2.2.2.1 hP hQ
  have aux_sym_5406 : ∀ {a : ℕ} {P : MvPolynomial V ℤ} (k : ℕ), aux_sym_388 a P → aux_sym_388 (k * a) (P ^ k) :=
    fun {a P} k hP => (h_step_14542 V V a 0 P P).2.2.2.2.2.2.2.1 hP k
  have h_step_55918 : ∀ {a : ℕ} {P : MvPolynomial (M × φ) ℤ} (f : M × φ → V), aux_sym_388 a P →
      aux_sym_388 a (MvPolynomial.rename f P) :=
    fun {a P} f hP => (h_step_14542 (M × φ) V a 0 P P).2.2.2.2.2.2.2.2.2.1 hP f
  have hsum : ∀ {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial V ℤ),
      (∀ i ∈ s, aux_sym_388 a (f i)) → aux_sym_388 (a + s.card) (∑ i ∈ s, f i) :=
    fun {ι a} s f hf => ((h_step_14542 V ι a 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
  have hsub : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, aux_sym_388 a P → aux_sym_388 a Q →
      aux_sym_388 (a + 1) (P - Q) :=
    fun hP hQ => by rw [sub_eq_add_neg]; exact aux_sym_1264 hP (hneg hQ)
  have h_step_12338 : ∀ (c t y : V) (a b : ℕ), a ≤ g → b ≤ g →
      aux_sym_388 (2 * g + 1)
        (MvPolynomial.X c * MvPolynomial.X t ^ b * MvPolynomial.X y ^ a : MvPolynomial V ℤ) := by
    intro c t y a b ha hb
    exact mono (by nlinarith) (hmul (hmul (hX c) (aux_sym_5406 b (hX t))) (aux_sym_5406 a (hX y)))
  have hP : ∀ (c : Fin (g + 1) × Fin (g + 1) → V) (t y : V),
      aux_sym_388 (2 * g + 1 + (g + 1) ^ 2) (∑ aux_sym_1303 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (c aux_sym_1303) *
        MvPolynomial.X t ^ (aux_sym_1303.2 : ℕ) * MvPolynomial.X y ^ (aux_sym_1303.1 : ℕ) : MvPolynomial V ℤ) := by
    intro c t y
    have h := hsum (Finset.univ : Finset (Fin (g + 1) × Fin (g + 1))) _
      (fun aux_sym_1303 _ => h_step_12338 (c aux_sym_1303) t y aux_sym_1303.1 aux_sym_1303.2 (Nat.lt_succ_iff.mp aux_sym_1303.1.2)
        (Nat.lt_succ_iff.mp aux_sym_1303.2.2))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  have hB : ∀ (c : Fin (g + 1) → V) (t : V),
      aux_sym_388 (2 * g + 2) (∑ b : Fin (g + 1), MvPolynomial.X (c b) * MvPolynomial.X t ^ (b : ℕ) :
        MvPolynomial V ℤ) := by
    intro c t
    have h := hsum (Finset.univ : Finset (Fin (g + 1))) _
      (fun b _ => mono (a := 1 + (b : ℕ) * 1) (b := g + 1) (by have := b.2; omega)
        (hmul (hX (c b)) (aux_sym_5406 b (hX t))))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mono (by omega) h
  rcases r with _ | i | ⟨i, f⟩ | u
  · exact mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hX _)
  · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := 2 * g + 3 + (g + 1) ^ 2 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact mono (by nlinarith) (hmul (hB _ _) (hX _))
    · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := g + 1 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact hmul (h_step_55918 _ (hb u)) (hX _)
    · exact mono (by omega) (h_step_55918 _ (ha u))

private def auxDef_6384 {L M φ U : Type} [Zero L] (aux_sym_6249 aux_sym_797 : M → L) (h_step_3368 : M × φ → L) (aux_sym_8594 : U → L) :
    M ⊕ optionDef_114 M φ U → L
  | .inl i => aux_sym_6249 i
  | .inr none => 0
  | .inr (some (.inl i)) => aux_sym_797 i
  | .inr (some (.inr (.inl p))) => h_step_3368 p
  | .inr (some (.inr (.inr u))) => aux_sym_8594 u

private def auxDef_5964 {F : Type} (g : ℕ) {φ S : Type} (c₀ : Fin (g + 1) × Fin (g + 1) → F)
    (aux_sym_10311 : φ × Fin (g + 1) × Fin (g + 1) → F) (aux_sym_519 : φ × Fin (g + 1) → F) (cS : S → F) :
    auxDef_10485 g φ S → F
  | .inl aux_sym_1303 => c₀ aux_sym_1303
  | .inr (.inl p) => aux_sym_10311 p
  | .inr (.inr (.inl p)) => aux_sym_519 p
  | .inr (.inr (.inr s)) => cS s

open MvPolynomial in
theorem aux_lem_15922 : auxDef_9721 := by
  intro hV h_step_27164 h_step_14542 hE G hG hR F K _ _ _ _ P₀ t y D g H A M φ _ _ _ _ _ P q Φ 𝒰 S aux_sym_3024 h_step_21322 aux_sym_8921 h_step_43670
    hcard hrep h𝒰 hS
  classical
  obtain ⟨hVr, -⟩ := hV F K
  obtain ⟨h_step_21078, h_step_18731⟩ := hR F K P₀ t y D g H aux_sym_3024 h_step_21322 aux_sym_8921 h_step_43670
  have hH : 0 ≤ H := (aux_le_lem_986 P₀).trans h_step_43670
  obtain ⟨h_step_3337, h_step_13020, h_step_5649, h_step_26069⟩ := aux_le_lem_5257 h_step_27164 hG g
  obtain ⟨hN1, hN2, aux_sym_4271, aux_sym_9796, aux_sym_5204, h_step_32709, aux_sym_8366⟩ := aux_le_lem_5836 g (G g) (G^[3] g) (Fintype.card M)
    (Fintype.card φ) 𝒰.card S.card (G^[40] g) hcard h_step_3337 h_step_13020 h_step_5649 h_step_26069
  have aux_sym_10642 : ∀ O : aux_decl_252 F K, aux_sym_42 O 0 = 0 := fun O => by
    obtain ⟨ψ, hψ, -⟩ := hVr O
    simpa using (hψ 0).symm
  have h_step_30158 := hrep
  choose Af aux_sym_5171 h_step_3820 h_step_29732 h_step_18310 h_step_45033 h_step_21441 h_step_17964 using hrep
  have hq : ∀ u : {u // u ∈ 𝒰}, ∃ a b : MvPolynomial (M × φ) ℤ, aux_sym_388 g a ∧ aux_sym_388 g b ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b ≠ 0 ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b * (u : P.L) =
        aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) a :=
    fun u => (h𝒰 u u.2).2
  choose aux_sym_6480 aux_sym_9084 h_step_13424 h_step_12549 h_step_8747 hab using hq
  have hane : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_6480 u) ≠ 0 := by
    intro u h
    rw [← hab u] at h
    exact (h𝒰 u u.2).1 ((mul_eq_zero.mp h).resolve_left (h_step_8747 u))
  set aux_sym_2618 : K := (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y with h_step_43370
  have h_step_40094 : aux_sym_2618 ≠ 0 := eval_ne_zero_lem_25 aux_sym_3024
  obtain ⟨h_step_39227, h_step_20449⟩ := of_poly_lem_44 P₀ g aux_sym_8921
  have h_step_27510 : aux_sym_96 F t y g (H + g + 1) aux_sym_2618 := by
    refine ⟨derivative P₀, 1, one_ne_zero, h_step_39227, by simp, fun i j => ?_, fun j => ?_,
      by simp [h_step_43370]⟩
    · rw [h_step_20449]
      by_cases hi : i + 1 ≤ g
      · rw [mul_comm]
        refine (le_of_number_field_lem_48 _ _).trans ?_
        have := coeff_le_of_poly_lem_8 P₀ (i + 1) j
        have : ((i + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
        linarith
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₀) (by have := aux_sym_8921.1; omega),
          Polynomial.coeff_zero, zero_mul, (eq_zero_of_number_field_lem_3).1]
        positivity
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp only [(eq_zero_of_number_field_lem_3).1, (eq_zero_of_number_field_lem_3).2] <;> positivity
  obtain ⟨-, h_step_34673⟩ := hR F K P₀ t y D g (H + g + 1) aux_sym_3024 h_step_21322 aux_sym_8921 (by linarith)
  have h_step_36441 : ∀ f, aeval t (aux_sym_5171 f) ≠ 0 := fun f h => aux_sym_3024.transcendental ⟨aux_sym_5171 f, h_step_3820 f, h⟩
  have h_step_38623 : ∀ f, aux_sym_96 F t y g H (aeval t (aux_sym_5171 f)) := by
    intro f
    refine ⟨Polynomial.C (aux_sym_5171 f), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
      fun j => ?_, by simp⟩
    · rw [Polynomial.coeff_C]; split_ifs
      · exact h_step_18310 f
      · simp
    · rw [Polynomial.coeff_C]; split_ifs
      · exact h_step_21441 f j
      · simp [(eq_zero_of_number_field_lem_3).1, hH]
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [(eq_zero_of_number_field_lem_3).1, (eq_zero_of_number_field_lem_3).2, hH]
  let h_step_6968 : K → Set (aux_decl_252 F K) := fun a =>
    {O | (G g : ℝ) * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O a)}
  let B : Set (aux_decl_252 F K) := {O | ¬(t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ∪
    {O | aux_sym_42 O aux_sym_2618 = 0} ∪ ⋃ f, ({O | aux_sym_42 O (aeval t (aux_sym_5171 f)) = 0} ∪ h_step_6968 (Φ f))
  have h_step_36500 : ∀ f, (h_step_6968 (Φ f)).encard ≤ G g := by
    intro f
    by_cases hf : Φ f = 0
    · have : h_step_6968 (Φ f) = ∅ := by
        ext O
        simp only [h_step_6968, hf, aux_sym_10642, (eq_zero_of_number_field_lem_3).1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have := aux_le_lem_3525 (aux_sym_42 O t); have := aux_le_lem_3525 (aux_sym_42 O y)
        positivity
      rw [this, Set.encard_empty]; simp
    · exact (Set.encard_le_encard fun O hO => Or.inr hO).trans
        ((h_step_18731 _ _ (h_step_30158 f) (h_step_30158 f)).2.1 hf)
  have h_step_17621 : B.encard ≤ (G^[40] g : ℕ) := by
    have h1 : ({O : aux_decl_252 F K | aux_sym_42 O aux_sym_2618 = 0}).encard ≤ G g :=
      (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_step_34673 _ _ h_step_27510 h_step_27510).2.1 h_step_40094)
    have h2 : ∀ f, ({O : aux_decl_252 F K | aux_sym_42 O (aeval t (aux_sym_5171 f)) = 0} ∪ h_step_6968 (Φ f)).encard ≤
        (G g + G g : ℕ) :=
      fun f => (Set.encard_union_le _ _).trans (by
        push_cast
        exact add_le_add ((Set.encard_le_encard fun O hO => Or.inl hO).trans
          ((h_step_18731 _ _ (h_step_38623 f) (h_step_38623 f)).2.1 (h_step_36441 f))) (h_step_36500 f))
    refine (Set.encard_union_le _ _).trans ((add_le_add
      ((Set.encard_union_le _ _).trans (add_le_add h_step_21078 h1)) (i_union_le_lem_6 _ _ h2)).trans ?_)
    exact_mod_cast aux_sym_4271
  have h_step_34845 : ∀ O : aux_decl_252 F K, t ∈ O.1 → y ∈ O.1 → ∀ Q : F[X][X], auxDef_682 Q g →
      Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
    intro O ht hy Q hQ
    rw [← poly_alg_hom_lem_27 Q g hQ t y]
    exact sum_mem fun aux_sym_1303 _ => mul_mem (mul_mem (O.2.1 _) (pow_mem ht _)) (pow_mem hy _)
  have h_step_46464 : ∀ O : aux_decl_252 F K, t ∈ O.1 → ∀ Q : F[X], Q.natDegree ≤ g → aeval t Q ∈ O.1 := by
    intro O ht Q hQ
    rw [← alg_hom_coeff_eq_of_poly_lem_6 Q g hQ t]
    exact sum_mem fun b _ => mul_mem (O.2.1 _) (pow_mem ht _)
  have h_step_52168 : ∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f ∈ O.1, D f ∈ O.1) ∧ aux_sym_42 O aux_sym_2618 ≠ 0 ∧
      (∀ f, aux_sym_42 O (aeval t (aux_sym_5171 f)) ≠ 0) ∧
      (∀ f, ht (aux_sym_42 O (Φ f)) ≤ G g * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y))) := by
    intro O hO
    simp only [B, h_step_6968, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hO
    exact ⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2, hO.1.2, fun f => (hO.2 f).1, fun f => (hO.2 f).2⟩
  have h_step_20402 : ∀ O, O ∉ B → ∀ f, Φ f ∈ O.1 := by
    intro O hO f
    obtain ⟨ht, hy, -, -, h_step_28211, -⟩ := h_step_52168 O hO
    obtain ⟨ψ, -, -, hinv⟩ := hVr O
    have : Φ f = (aeval t (aux_sym_5171 f))⁻¹ * (Af f).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← h_step_17964 f, inv_mul_cancel_left₀ (h_step_36441 f)]
    rw [this]
    exact mul_mem (hinv _ (h_step_28211 f)) (h_step_34845 O ht hy _ (h_step_29732 f))
  let c : auxDef_10485 g φ {c // c ∈ S} → F := auxDef_5964 g (fun aux_sym_1303 => (P₀.coeff aux_sym_1303.1).coeff aux_sym_1303.2)
    (fun p => ((Af p.1).coeff p.2.1).coeff p.2.2) (fun p => (aux_sym_5171 p.1).coeff p.2) fun s => s.1
  let co : P.L → optionDef_114 M φ {u // u ∈ 𝒰} := fun u =>
    if h : u ∈ 𝒰 then some (.inr (.inr ⟨u, h⟩)) else none
  let 𝒲 : Finset (MvPolynomial (M × φ) F) :=
    Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (aux_sym_6480 u)) ∪
      Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (aux_sym_9084 u))
  have h_step_19069 : ∀ (w : M × φ → P.L) (Q : MvPolynomial (M × φ) ℤ),
      aeval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have h_step_6632 : ∀ (w : M × φ → F) (Q : MvPolynomial (M × φ) ℤ),
      eval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  refine ⟨auxDef_10485 g φ {c // c ∈ S}, optionDef_114 M φ {u // u ∈ 𝒰}, inferInstance, inferInstance,
    inferInstance, mvpolySumDef_11 (S := {c // c ∈ S}) g aux_sym_6480 aux_sym_9084, c, co, 𝒲, B, ?_, fun r => ?_, ?_, ?_,
    ?_, ?_, h_step_17621, ?_, ?_⟩
  · calc Fintype.card (auxDef_10485 g φ {c // c ∈ S} ⊕ M ⊕ optionDef_114 M φ {u // u ∈ 𝒰})
        = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
          S.card + Fintype.card M +
            (Fintype.card M + Fintype.card M * Fintype.card φ + 𝒰.card + 1) := by
          simp [auxDef_10485, optionDef_114, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
          ring
      _ ≤ _ := hN1
  · exact (h_step_14542 _ Unit (3 * (g + 2) ^ 2) (G^[40] g) _ 0).1 hN2
      (of_mvpoly_lem_386 h_step_14542 g aux_sym_6480 aux_sym_9084 h_step_13424 h_step_12549 r)
  · intro b hb
    exact ⟨.inr (.inr (.inr ⟨b, hb⟩)), rfl⟩
  · have hcj : ∀ j, ht (c j) ≤ H := by
      rintro (aux_sym_1303 | p | p | s)
      · exact (coeff_le_of_poly_lem_8 P₀ _ _).trans h_step_43670
      · exact h_step_45033 _ _ _
      · exact h_step_21441 _ _
      · exact (hS s.1 s.2).2
    have aux_sym_5944 : Fintype.card (auxDef_10485 g φ {c // c ∈ S}) ≤ G^[40] g := by
      calc Fintype.card (auxDef_10485 g φ {c // c ∈ S})
          = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
            S.card := by
            simp [auxDef_10485, Fintype.card_sum, Fintype.card_prod]
            ring
        _ ≤ _ := aux_sym_8366
    calc ∑ j, ht (c j) ≤ ∑ _j : auxDef_10485 g φ {c // c ∈ S}, (1 + H) :=
          Finset.sum_le_sum fun j _ => by linarith [hcj j]
      _ = (Fintype.card (auxDef_10485 g φ {c // c ∈ S}) : ℝ) * (1 + H) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (G^[40] g : ℝ) * (1 + H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_5944) (by linarith)
  · refine (Finset.card_union_le _ _).trans (le_trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
      aux_sym_9796)
  · intro h hh
    simp only [𝒲, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨((mvpoly_le_lem_341 _ _).trans (h_step_13424 u).1).trans aux_sym_5204,
        by rw [h_step_19069]; exact hane u⟩
    · exact ⟨((mvpoly_le_lem_341 _ _).trans (h_step_12549 u).1).trans aux_sym_5204,
        by rw [h_step_19069]; exact h_step_8747 u⟩
  · intro O hO
    obtain ⟨ht, hy, hD, -⟩ := h_step_52168 O hO
    exact ⟨ht, hy, h_step_20402 O hO, hD⟩
  · intro x z hx hz h_step_12458
    have hxg := fun i => h_step_52168 (x i) (hx i)
    have hmem : ∀ i, ∀ f ∈ (x i).1,
        P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = aux_sym_42 (x i) f :=
      fun i f hf => by simpa using hz.mem (.inr i) f hf
    have h_step_25662 : ∀ p : M × φ, P.x (.inr p.1) (Φ p.2) ∈ z.A :=
      fun p => (hmem p.1 (Φ p.2) (h_step_20402 _ (hx p.1) p.2)).1
    have h_step_6565 : (fun p : M × φ => z.val (P.x (.inr p.1) (Φ p.2))) =
        fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2) :=
      funext fun p => (hmem p.1 (Φ p.2) (h_step_20402 _ (hx p.1) p.2)).2
    have h_step_1139 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_6480 u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_6480 u)) =
          aeval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (aux_sym_6480 u) := by
      intro u; rw [← h_step_6565]; exact aux_sym_10227 z _ h_step_25662 (aux_sym_6480 u)
    have h_step_53770 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_9084 u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_9084 u)) =
          aeval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (aux_sym_9084 u) := by
      intro u; rw [← h_step_6565]; exact aux_sym_10227 z _ h_step_25662 (aux_sym_9084 u)
    have h_step_42474 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (aux_sym_6480 u) ≠ 0 := by
      intro u
      have := h_step_12458 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_step_6632] at this
    have h_step_39649 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (aux_sym_9084 u) ≠ 0 := by
      intro u
      have := h_step_12458 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_step_6632] at this
    have h_step_33724 : ∀ u : {u // u ∈ 𝒰}, (u : P.L) ∈ z.A ∧
        z.val (u : P.L) * z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_9084 u)) =
          z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_6480 u)) := by
      intro u
      have aux_sym_989 : z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_9084 u)) ≠ 0 := by
        rw [(h_step_53770 u).2]; exact h_step_39649 u
      have hinv := hz.inv _ (h_step_53770 u).1 aux_sym_989
      have hu : (u : P.L) = (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_9084 u))⁻¹ *
          aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aux_sym_6480 u) := by
        rw [← hab u, inv_mul_cancel_left₀ (h_step_8747 u)]
      have h_step_33724 : (u : P.L) ∈ z.A := by rw [hu]; exact z.A.mul_mem hinv (h_step_1139 u).1
      refine ⟨h_step_33724, ?_⟩
      rw [← aux_eq_lem_4885 z h_step_33724 (h_step_53770 u).1, mul_comm, hab u]
    let W : M ⊕ optionDef_114 M φ {u // u ∈ 𝒰} → P.L := auxDef_6384 (fun i => P.x (.inr i) t)
      (fun i => P.x (.inr i) y) (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) fun u => (u : P.L)
    have h_step_40153 : ∀ l, W l ∈ z.A := by
      rintro (i | _ | i | p | u)
      · exact (hmem i t (hxg i).1).1
      · exact z.A.zero_mem
      · exact (hmem i y (hxg i).2.1).1
      · exact h_step_25662 p
      · exact (h_step_33724 u).1
    have h_step_31574 : ∀ s t', P.pd (.inr s) (W (.inl t')) = if s = t' then 1 else 0 := by
      intro s t'
      simp only [W, auxDef_6384, P.fld_2950, h_step_21322, map_one, Sum.inr.injEq]
    have heq : ∀ r, aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
        (mvpolySumDef_11 (S := {c // c ∈ S}) g aux_sym_6480 aux_sym_9084 r) = 0 := by
      rintro (_ | i | ⟨i, f⟩ | u)
      · simp [mvpolySumDef_11, W, auxDef_6384]
      · refine (?_ : _ = P.x (.inr i) (P₀.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)).trans
          (by rw [aux_sym_3024.root, map_zero])
        rw [← poly_alg_hom_lem_27 P₀ g aux_sym_8921 t y]
        simp [mvpolySumDef_11, W, auxDef_6384, c, auxDef_5964, map_sum, map_mul, map_pow, AlgHom.commutes]
      · have hK : (∑ b : Fin (g + 1), algebraMap F K ((aux_sym_5171 f).coeff b) * t ^ (b : ℕ)) * Φ f -
            ∑ aux_sym_1303 : Fin (g + 1) × Fin (g + 1), algebraMap F K (((Af f).coeff aux_sym_1303.1).coeff aux_sym_1303.2) *
              t ^ (aux_sym_1303.2 : ℕ) * y ^ (aux_sym_1303.1 : ℕ) = 0 := by
          rw [alg_hom_coeff_eq_of_poly_lem_6 (aux_sym_5171 f) g (h_step_18310 f) t, poly_alg_hom_lem_27 (Af f) g (h_step_29732 f) t y, h_step_17964 f,
            sub_self]
        have := congrArg (P.x (.inr i)) hK
        simp only [map_sub, map_mul, map_sum, map_pow, AlgHom.commutes, map_zero] at this
        rw [← this]
        simp [mvpolySumDef_11, W, auxDef_6384, c, auxDef_5964]
      · have := hab u
        simp [mvpolySumDef_11, W, auxDef_6384, MvPolynomial.aeval_rename, Function.comp_def, this]
    have h_step_3140 : ∀ k, Sum.elim (fun j => algebraMap F P.L (c j)) W k ∈ z.A := by
      rintro (j | l)
      · exact (hz.const _).1
      · exact h_step_40153 l
    have hwv : (fun k => z.val (Sum.elim (fun j => algebraMap F P.L (c j)) W k)) =
        Sum.elim c fun l => z.val (W l) := by
      funext k; rcases k with j | l
      · exact (hz.const _).2
      · rfl
    have h_step_11660 : ∀ Q : MvPolynomial
        (auxDef_10485 g φ {c // c ∈ S} ⊕ M ⊕ optionDef_114 M φ {u // u ∈ 𝒰}) ℤ,
        aeval (Sum.elim c fun l => z.val (W l)) Q =
          z.val (aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W) Q) := by
      intro Q; rw [← hwv]; exact (aux_sym_10227 z _ h_step_3140 Q).2.symm
    have aux_sym_6395 : (Matrix.of fun i j => aeval (Sum.elim c fun l => z.val (W l))
        (pderiv (.inr (.inr j)) (mvpolySumDef_11 (S := {c // c ∈ S}) g aux_sym_6480 aux_sym_9084 i))).det ≠ 0 := by
      obtain ⟨d0, aux_sym_8322, aux_sym_10781, du⟩ := mvpoly_sum_eq_lem_21 (S := {c // c ∈ S}) g aux_sym_6480 aux_sym_9084
      refine det_ne_zero_of_matrix_lem_17 _ auxDef_10254 (fun r j h_step_39101 hrk => ?_) (fun r => ?_)
      · simp only [Matrix.of_apply, mvpoly_eq_zero_lem_73 g aux_sym_6480 aux_sym_9084 r j h_step_39101 hrk, map_zero]
      · rcases r with _ | i | ⟨i, f⟩ | u
        · simp [Matrix.of_apply, d0]
        · rw [Matrix.of_apply, aux_sym_8322, h_step_11660]
          have hK := congrArg (P.x (.inr i)) (poly_alg_hom_lem_25 P₀ g aux_sym_8921 t y)
          rw [← h_step_43370] at hK
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ aux_sym_1303 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (.inl (.inl aux_sym_1303)) *
                MvPolynomial.X (.inr (.inl i)) ^ (aux_sym_1303.2 : ℕ) *
                (((aux_sym_1303.1 : ℕ) : MvPolynomial
                  (auxDef_10485 g φ {c // c ∈ S} ⊕ M ⊕ optionDef_114 M φ {u // u ∈ 𝒰}) ℤ) *
                  MvPolynomial.X (.inr (.inr (some (.inl i)))) ^ ((aux_sym_1303.1 : ℕ) - 1))) =
                P.x (.inr i) aux_sym_2618 := by
            rw [← hK]
            simp [W, auxDef_6384, c, auxDef_5964, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i aux_sym_2618 (h_step_34845 _ (hxg i).1 (hxg i).2.1 _ h_step_39227)).2]
          exact (hxg i).2.2.2.1
        · rw [Matrix.of_apply, aux_sym_10781, h_step_11660]
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ b : Fin (g + 1), MvPolynomial.X (.inl (.inr (.inr (.inl (f, b))))) *
                MvPolynomial.X (.inr (.inl i)) ^ (b : ℕ) :
                MvPolynomial (auxDef_10485 g φ {c // c ∈ S} ⊕ M ⊕ optionDef_114 M φ {u // u ∈ 𝒰}) ℤ) =
                P.x (.inr i) (Polynomial.aeval t (aux_sym_5171 f)) := by
            rw [← alg_hom_coeff_eq_of_poly_lem_6 (aux_sym_5171 f) g (h_step_18310 f) t]
            simp [W, auxDef_6384, c, auxDef_5964, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i _ (h_step_46464 _ (hxg i).1 _ (h_step_18310 f))).2]
          exact (hxg i).2.2.2.2.1 f
        · rw [Matrix.of_apply, du, h_step_11660, MvPolynomial.aeval_rename]
          have e : (Sum.elim (fun j => algebraMap F P.L (c j)) W ∘
              fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
                auxDef_10485 g φ {c // c ∈ S} ⊕ M ⊕ optionDef_114 M φ {u // u ∈ 𝒰})) =
              fun p : M × φ => P.x (.inr p.1) (Φ p.2) := rfl
          rw [e, (h_step_53770 u).2]
          exact h_step_39649 u
    have h_step_20501 := of_derivation_mvpoly_lem_5 z (mvpolySumDef_11 (S := {c // c ∈ S}) g aux_sym_6480 aux_sym_9084) c W
      (fun s => P.pd (.inr s)) (fun j => hz.const _) h_step_40153 (fun s l => hz.aux_sym_940 _ _ (h_step_40153 l)) h_step_31574
      heq aux_sym_6395
    refine ⟨fun u hu => ⟨(h_step_33724 ⟨u, hu⟩).1, fun h0 => ?_⟩, fun l => z.val (W l),
      fun s l => z.val (P.pd (.inr s) (W l)), h_step_20501, fun i => (hmem i t (hxg i).1).2,
      fun u hu => ?_, ?_⟩
    · have := (h_step_33724 ⟨u, hu⟩).2
      rw [h0, zero_mul, (h_step_1139 ⟨u, hu⟩).2] at this
      exact h_step_42474 ⟨u, hu⟩ this.symm
    · simp only [co, hu, ↓reduceDIte]
      exact ⟨rfl, fun s => rfl⟩
    · have ht' : ∀ i, z.val (P.x (.inr i) t) = aux_sym_42 (x i) t := fun i => (hmem i t (hxg i).1).2
      have hy' : ∀ i, z.val (P.x (.inr i) y) = aux_sym_42 (x i) y := fun i => (hmem i y (hxg i).2.1).2
      have h_step_43071 : ∀ p : M × φ, z.val (P.x (.inr p.1) (Φ p.2)) = aux_sym_42 (x p.1) (Φ p.2) :=
        fun p => congrFun h_step_6565 p
      have hsum : ∑ l, ht (z.val (W l)) = ∑ i, ht (aux_sym_42 (x i) t) + (0 + (∑ i, ht (aux_sym_42 (x i) y) +
          (∑ p : M × φ, ht (aux_sym_42 (x p.1) (Φ p.2)) +
            ∑ u : {u // u ∈ 𝒰}, ht (z.val (u : P.L))))) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_option, W, auxDef_6384, ht', hy', h_step_43071,
          (aux_eq_zero_lem_242 z).1, (eq_zero_of_number_field_lem_3).1]
      rw [hsum]
      have hM : Fintype.card M ≤ g := by omega
      have hφ : Fintype.card φ ≤ g := by omega
      have hU : Fintype.card {u // u ∈ 𝒰} ≤ g := by simp; omega
      refine (sum_le_of_card_lem_7 g (G g) H hM hφ hU hH (fun i => ht (aux_sym_42 (x i) t))
        (fun i => ht (aux_sym_42 (x i) y)) (fun p => ht (aux_sym_42 (x p.1) (Φ p.2)))
        (fun u => ht (z.val (u : P.L))) (fun _ => aux_le_lem_3525 _) (fun _ => aux_le_lem_3525 _)
        (fun p => ?_) (fun u => ?_)).trans ?_
      · have := (hxg p.1).2.2.2.2.2 p.2
        have e : (1 + H + ht (aux_sym_42 (x p.1) t) + ht (aux_sym_42 (x p.1) y)) =
            1 + H + (ht (aux_sym_42 (x p.1) t) + ht (aux_sym_42 (x p.1) y)) := by ring
        rw [e] at this; exact this
      · have aux_sym_989 := h_step_39649 u
        have hq : z.val (u : P.L) = aeval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (aux_sym_6480 u) *
            (aeval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (aux_sym_9084 u))⁻¹ := by
          rw [← (h_step_1139 u).2, ← (h_step_33724 u).2, (h_step_53770 u).2, mul_inv_cancel_right₀ aux_sym_989]
        rw [hq]
        refine (aux_sym_8418 _ _).trans ?_
        rw [aux_eq_lem_10371]
        have h1 := hE F (M × φ) g (aux_sym_6480 u) (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (h_step_13424 u)
        have h2 := hE F (M × φ) g (aux_sym_9084 u) (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) (h_step_12549 u)
        linarith
      · refine mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_32709) ?_
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          add_nonneg (aux_le_lem_3525 (aux_sym_42 (x i) t)) (aux_le_lem_3525 (aux_sym_42 (x i) y))
        linarith

end AuxNs3019.AuxNs6255
