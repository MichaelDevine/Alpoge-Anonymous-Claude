module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.NumberField.NumberFieldDerivationMvpoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2660

private theorem aux_lem_8610 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem of_subalgebra_lem_53 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Bounded
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem aux_lem_6966 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P := (aux_lem_31905 σ σ g g' P 0).1 h hP

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

private theorem aux_lem_16499 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) := (aux_lem_31905 σ σ g g P 0).2.2.2.2.1 hP

private theorem aux_lem_33424 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) :=
  (aux_lem_31905 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_sym_10023 (f : σ → τ) (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem of_mvpoly_option_lem_19 {R : MvPolynomial (Option σ) ℤ} (hR : aux_sym_388 g R) :
    AuxNs4315 g (optionEquivLeft ℤ σ R) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

end Bounded

section Size
variable {σ K : Type} [Field K]

private theorem aeval_of_mvpoly_lem_77 (y : σ → K) {g : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) :
    aux_sym_9536 (g + 2) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (aeval y p + 1) y) h0
    rw [map_sub, aeval_X, aeval_rename, map_zero] at e
    change aeval y p + 1 - aeval y p = 0 at e
    rw [add_sub_cancel_left] at e
    exact one_ne_zero e
  · rw [sub_eq_add_neg]
    exact aux_lem_33424 (aux_lem_6966 (by omega) (mvpoly_lem_226 none))
      (aux_lem_16499 (aux_lem_6966 (by omega) (aux_sym_10023 some hp)))
  · rw [map_sub, aeval_X, aeval_rename]
    change aeval y p - aeval y p = 0
    exact sub_self _

private theorem aux_lem_13479 {w : σ → K} {g : ℕ} {x : K} (hx : AuxNs6360 g w x) :
    aux_sym_9536 (g + 2) w x := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  refine ⟨X none * rename some b - rename some a, fun h0 => aux_sym_989 ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (x + 1) w) h0
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, map_zero] at e
    change (x + 1) * aeval w b - aeval w a = 0 at e
    linear_combination e - hab
  · rw [sub_eq_add_neg]
    exact aux_lem_6966 (by omega) (aux_lem_33424 (aux_lem_8754 (mvpoly_lem_226 none) (aux_sym_10023 some hb))
      (aux_lem_16499 (aux_lem_6966 (by omega) (aux_sym_10023 some ha))))
  · rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]
    change x * aeval w b - aeval w a = 0
    rw [← hab]
    ring

private theorem aeval_eval_eq_of_mvpoly_lem_17 {γ : Type} (w : Option γ → K) (p : MvPolynomial (Option γ) ℤ) :
    aeval w p = ((optionEquivLeft ℤ γ p).map (aeval (w ∘ some)).toRingHom).eval (w none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_ne_zero_lem_27 [CharZero K] {w : σ → K} (hw : AlgebraicIndependent ℚ w) {p : MvPolynomial σ ℤ}
    (hp : p ≠ 0) : aeval w p ≠ 0 := by
  intro h
  have h' : aeval w (map (algebraMap ℤ ℚ) p) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h0 := (injective_iff_map_eq_zero (aeval w : MvPolynomial σ ℚ →ₐ[ℚ] K)).1 hw _ h'
  exact hp (map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero]))

end Size

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem aux_eq_lem_265 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem aux_eq_lem_203 {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem aux_eq_lem_188 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [aux_eq_lem_203 D hy, mul_div_cancel_left₀ _ (div_ne_zero hx hy)]

private theorem sum_prod_ne_zero_lem (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ D s.prod / s.prod = (s.map fun x => D x / x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    obtain ⟨h0, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hx h0, ?_⟩
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, aux_eq_lem_265 D hx h0, h]

private theorem aux_eq_lem_7274 {t a b : K} {q : ℚ} (hD : D (t - a) = q • (t - a)) (hb : t - b ≠ 0) :
    D (t - b) / (t - b) = q * ((t - a) / (t - b)) + D (a - b) / (a - b) * (1 - (t - a) / (t - b)) := by
  have hsum : D (t - b) = q * (t - a) + D (a - b) := by
    rw [← Rat.smul_def, ← hD, ← map_add]
    congr 1
    ring
  by_cases hab : a - b = 0
  · have e : a = b := sub_eq_zero.mp hab
    subst e
    rw [hsum, sub_self, map_zero, add_zero, zero_div, zero_mul, add_zero]
    field_simp
  · rw [hsum]
    field_simp
    ring

end Deriv

theorem aux_lem_25406 : AuxNs5494.auxDef_4330 := by
  classical
  intro aux_sym_9085 a G G' aux_sym_5024 M γ ι _ _ _ _ O g c ξ R hc hR
  obtain ⟨hT, hG⟩ := aux_sym_5024
  have h_step_28050 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hT.aux_le_lem_5421 hi le_rfl).trans (hG g)
  have hg1 : g + 1 ≤ G' g := (hT.aux_le_lem_9459 1 g).trans (h_step_28050 1 (by omega))
  have hg2 : g + 2 ≤ G' g := (hT.aux_le_lem_9459 2 g).trans (h_step_28050 2 (by omega))
  have hg3 : G (G (g + 1)) ≤ G' g :=
    (hT.aux_le_lem_6 (hT.aux_le_lem_6 (hT.aux_le_lem_9459 1 g))).trans (h_step_28050 3 (by omega))
  set τ := c none
  set y : γ → M := c ∘ some
  have hy : AlgebraicIndependent ℚ y := hc.comp some (Option.some_injective γ)
  have aux_sym_8036 : ∀ {k : ℕ} {b : M}, aux_sym_9536 k y b → τ - b ≠ 0 := by
    intro k b hb h
    obtain ⟨H, h_step_8519, -, h_step_53716⟩ := hb
    have e : (fun o : Option γ => o.elim b y) = c := by
      funext o
      cases o with
      | none => exact (sub_eq_zero.mp h).symm
      | some j => rfl
    rw [e] at h_step_53716
    exact aeval_ne_zero_lem_27 hc h_step_8519 h_step_53716
  set B : Set M := {b | aux_sym_9536 (g + 1) y b}
  have h_step_19817 : B.Finite := (aux_sym_9085 M γ (g + 1) y hy).1
  have h_step_15414 : (0 : M) ∈ B :=
    ⟨X none, X_ne_zero _, aux_lem_6966 (by omega) (mvpoly_lem_226 none), by simp⟩
  obtain ⟨α, h_step_54163, h_step_760⟩ := Set.exists_min_image B (fun b => O.valuation (τ - b)) h_step_19817 ⟨0, h_step_15414⟩
  have hα0 : τ - α ≠ 0 := aux_sym_8036 h_step_54163
  have h_step_11422 : ∀ b ∈ B, (τ - α) / (τ - b) ∈ O := fun b hb => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (h_step_760 b hb) zero_le'
  have hsub : ∀ b ∈ B, aux_sym_9536 (G' g) y (α - b) := by
    intro b hb
    have am := hT.aux_sym_5779 ⟨M, γ, y, hy⟩
    have hα' : aux_sym_9536 (G (g + 1)) y α := aux_lem_8610 (by have := hT.aux_sym_266 (g + 1); omega) h_step_54163
    have hnb : aux_sym_9536 (G (g + 1)) y (-b) := (am (g + 1) b b hb hb).2.2.1
    rw [sub_eq_add_neg]
    exact aux_lem_8610 hg3 (am (G (g + 1)) α (-b) hα' hnb).1
  set Q : Set M := {s | AuxNs6360 g c s ∧ s ∈ O}
  have h_step_2767 : Q.Finite :=
    (aux_sym_9085 M (Option γ) (g + 2) c hc).1.subset fun s hs => aux_lem_13479 hs.1
  set T : Set M := (fun b => (τ - α) / (τ - b)) '' B ∪ Q
  have hTfin : T.Finite := (h_step_19817.image _).union h_step_2767
  have h_step_21574 : ∀ s ∈ T, s ∈ O := by
    rintro s (⟨b, hb, rfl⟩ | hs)
    · exact h_step_11422 b hb
    · exact hs.2
  obtain ⟨h_step_40488, h_step_16706, -, h_step_30612⟩ := hR
  set R' : Subalgebra ℚ M := R ⊔ Algebra.adjoin ℚ T
  have hle : R ≤ R' := le_sup_left
  have hTR : ∀ s ∈ T, s ∈ R' := fun s hs => (le_sup_right : Algebra.adjoin ℚ T ≤ R') (Algebra.subset_adjoin hs)
  refine ⟨α, R', aux_lem_8610 hg1 h_step_54163, h_step_40488.sup (by simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hTfin.toFinset),
    ?_, fun s hs h_step_16278 => hTR s (Or.inr ⟨hs, h_step_16278⟩), fun D hD => ?_⟩
  · let A : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := fun q => h_step_16706 _ (R.algebraMap_mem q) }
    have hRA : R' ≤ A := sup_le (fun r hr => h_step_16706 r hr) (Algebra.adjoin_le h_step_21574)
    exact fun r hr => hRA hr
  obtain ⟨q, hq⟩ := hD none
  simp only [Option.elim] at hq
  obtain ⟨h_step_44974, h_step_40940⟩ := h_step_30612 D fun j => hD (some j)
  have h_step_8600 : ∀ r : ℚ, IsIntegral R' (r : M) := fun r =>
    of_subalgebra_lem_53 (R := R') (x := (r : M)) (by rw [← eq_ratCast (algebraMap ℚ M) r]; exact R'.algebraMap_mem r)
  have aux_sym_5417 : ∀ b ∈ B, IsIntegral R' (D (τ - b) / (τ - b)) := by
    intro b hb
    rw [aux_eq_lem_7274 D hq (aux_sym_8036 hb)]
    have hu := of_subalgebra_lem_53 (hTR _ (Or.inl ⟨b, hb, rfl⟩))
    exact ((h_step_8600 q).mul hu).add
      ((of_subalgebra_lem_6 hle (h_step_40940 _ (hsub b hb))).mul (isIntegral_one.sub hu))
  have h_step_32482 : ∀ b ∈ B, IsIntegral R' (D ((τ - α) / (τ - b))) := by
    intro b hb
    rw [aux_eq_lem_203 D (aux_sym_8036 hb), hq, Rat.smul_def, mul_div_cancel_right₀ _ hα0]
    exact (of_subalgebra_lem_53 (hTR _ (Or.inl ⟨b, hb, rfl⟩))).mul ((h_step_8600 q).sub (aux_sym_5417 b hb))
  have aux_sym_8159 : ∀ p : MvPolynomial (Option γ) ℤ, aux_sym_388 g p → aeval c p ≠ 0 →
      IsIntegral R' (D (aeval c p) / aeval c p) := by
    intro p hp hp0
    set P : Polynomial M := (optionEquivLeft ℤ γ p).map (aeval y).toRingHom with hP
    have aux_sym_398 : aeval c p = P.eval τ := aeval_eval_eq_of_mvpoly_lem_17 c p
    have hP0 : P ≠ 0 := fun h => hp0 (by rw [aux_sym_398, h, Polynomial.eval_zero])
    have aux_sym_5102 : ∀ β ∈ P.roots, β ∈ B := fun β hβ =>
      aux_lem_8610 (Nat.le_succ g) ⟨p, fun h => hp0 (by rw [h, map_zero]), hp, by
        rw [aeval_eval_eq_of_mvpoly_lem_17]; exact (Polynomial.mem_roots hP0).1 hβ⟩
    have hfac : aeval c p = P.leadingCoeff * (P.roots.map fun β => τ - β).prod := by
      rw [aux_sym_398]
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have h_step_41003 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlead : aux_sym_9536 (G' g) y P.leadingCoeff := by
      have e : P.leadingCoeff = aeval y ((optionEquivLeft ℤ γ p).coeff P.natDegree) := by
        rw [Polynomial.leadingCoeff, hP, Polynomial.coeff_map]
        rfl
      rw [e]
      exact aux_lem_8610 hg2 (aeval_of_mvpoly_lem_77 y ((of_mvpoly_option_lem_19 hp).2 _))
    obtain ⟨h_step_1915, aux_sym_8200⟩ := sum_prod_ne_zero_lem D (P.roots.map fun β => τ - β) (by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact aux_sym_8036 (aux_sym_5102 β hβ))
    rw [hfac, aux_eq_lem_265 D h_step_41003 h_step_1915, aux_sym_8200, Multiset.map_map]
    refine (of_subalgebra_lem_6 hle (h_step_40940 _ hlead)).add
      (Multiset.sum_induction _ _ (fun _ _ => IsIntegral.add) isIntegral_zero ?_)
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact aux_sym_5417 β (aux_sym_5102 β hβ)
  have hquot : ∀ s, AuxNs6360 g c s → IsIntegral R' (D s / s) := by
    rintro s ⟨p, p', hp, hp', h_step_30657, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isIntegral_zero
    have hp0 : aeval c p ≠ 0 := by rw [← hs]; exact mul_ne_zero h_step_30657 hs0
    have e : s = aeval c p / aeval c p' := by rw [← hs]; field_simp
    rw [e, aux_eq_lem_188 D hp0 h_step_30657]
    exact (aux_sym_8159 p hp hp0).sub (aux_sym_8159 p' hp' h_step_30657)
  refine ⟨fun r hr => ?_, fun s hs => hquot s hs⟩
  have hr' : r ∈ Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (mem_of_derivation_subalgebra_lem_4 R' D _ ?_ r hr').2
  rintro s (hs | hs)
  · exact ⟨of_subalgebra_lem_53 (hle hs), of_subalgebra_lem_6 hle (h_step_44974 s hs)⟩
  refine ⟨of_subalgebra_lem_53 (hTR s hs), ?_⟩
  rcases hs with ⟨b, hb, rfl⟩ | ⟨hsq, h_step_16278⟩
  · exact h_step_32482 b hb
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (of_subalgebra_lem_53 (hTR s (Or.inr ⟨hsq, h_step_16278⟩))).mul (hquot s hsq)

end aux_sym_5167.AuxNs5494
