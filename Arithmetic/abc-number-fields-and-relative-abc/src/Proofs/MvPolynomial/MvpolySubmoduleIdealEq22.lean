import Proofs.MvPolynomial.MvpolyDetLinearMap4
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2
import Proofs.MvPolynomial.MvpolySubalgebraPrimeIff

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem aux_eq_lem_2204 {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem aux_eq_lem_8657 {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem aux_eq_lem_12504 {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : aux_sym_87 (auxDef_2553 r (m + 1))) :
    ((weight (fun v : aux_sym_384 (auxDef_2553 r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * aux_sym_377 p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, aux_lem_25787, mul_add]
  | single v k =>
    have aux_sym_6589 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, aux_sym_9444.finsupp_eq_lem_38, aux_sym_3308, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at aux_sym_6589 ⊢
    rw [← Nat.add_sub_cancel' aux_sym_6589, pow_add]
    field_simp

theorem aux_lem_24186 : auxDef_1003 := by
  intro aux_sym_6395 hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ h_step_36383 he h_step_31735
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have aux_sym_6094 : 0 < p ^ m := pow_pos hp0 m
  have h_step_14950 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast aux_sym_6094
  set w : aux_sym_384 (auxDef_2553 r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ aux_sym_384 (auxDef_2553 r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (AuxStruct4 K (auxDef_2553 r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : aux_sym_87 (auxDef_2553 r (m + 1)) | aux_sym_377 p 1 I ≤ c})
  have h_step_13410 : ∀ Q' ∈ U, Q' ∈ aux_sym_7393 p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (aux_sym_7393 p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact aux_sym_9444.aux_sym_6734 hI Q) hQ'
  have h_step_20643 : ∀ Q' ∈ U, Q' ∈ submoduleDef_45 p (auxDef_2553 r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := submoduleDef_45 p (auxDef_2553 r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : aux_sym_377 p 1 a ≤ γ - aux_sym_377 p 1 I := aux_mem_lem_2196 I hQ ha
      show aux_sym_377 p 1 a ≤ γ
      linarith [aux_sym_9444.aux_le_lem_1892 (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : MvpolySubmoduleIdealStruct w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((aux_le_lem_6122 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
        fun v => ?_, ?_⟩
    · have h1 : aux_sym_377 p 1 a ≤ γ := h_step_20643 Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [aux_eq_lem_12504, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h_step_14950.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) aux_sym_6094
    · have aux_sym_6589 : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel aux_sym_6589]
    · obtain ⟨R, hR, h_step_12408, hRS⟩ := h_step_31735
      refine ⟨R, ?_, h_step_12408, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h_step_36383) aux_sym_6094
  have aux_sym_5952 : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ aux_sym_7393 p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine aux_sym_9444.aux_le_lem_5763 ?_ Q (aux_mem_lem_2559 (h_step_13410 Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (aux_eq_lem_8657 w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, aux_eq_lem_12504, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 h_step_14950]
  obtain ⟨R, h_step_12408, hRS, h_step_45480, h_step_38055⟩ :=
    aux_sym_6395 (aux_sym_384 (auxDef_2553 r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
        (aux_sym_7393 p (c + δ) Q) hfd hlt aux_sym_5952
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have h_step_22472 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with h_step_53689
  have hT : 0 < T := by
    rw [h_step_53689]
    exact_mod_cast Nat.mul_pos hδ aux_sym_6094
  have h_step_25880 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, h_step_53689, hwr, ← aux_eq_lem_2204, Nat.cast_le]
  have hfin : A.Finite := h_step_25880 ▸ finsupp_le_lem_16 h_step_22472 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A :=
      fun β hβ => h_step_25880 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have h_step_40890 := aux_le_lem_6238 h_step_22472 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => h_step_22472 v
  have aux_sym_903 : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have aux_sym_1561 : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [h_step_53689]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at h_step_40890
    exact h_step_40890.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have h_step_7688 : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [aux_sym_903]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) aux_sym_1561 k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, h_step_12408, by rwa [hrange] at hRS,
      h_step_45480, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_step_38055 a ha
  rw [aux_eq_lem_12504, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show aux_sym_377 p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_step_14950
  calc (p : ℝ) ^ m * aux_sym_377 p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) :=
        mul_le_mul_of_nonneg_left h_step_7688 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (AuxStruct4 K (auxDef_2553 r n))}

private theorem aux_lem_21502 {θ : ℝ} {A B : AuxStruct4 K (auxDef_2553 r n)} (hA : idealPrimeDef_5 p q θ A)
    (hB : idealPrimeDef_5 p q θ B) :
    idealPrimeDef_5 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem aux_lem_24786 {s t : ℝ} {A B : AuxStruct4 K (auxDef_2553 r n)} (hA : idealPrimeDef_5 p q s A)
    (hB : idealPrimeDef_5 p q t B) :
    idealPrimeDef_5 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [aux_lem_3213]
  refine Ideal.sum_mem _ fun x hx => ?_
  have aux_sym_8921 : aux_sym_377 p 1 x.1 + aux_sym_377 p 1 x.2 = aux_sym_377 p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, aux_lem_25787]
  by_cases h₁ : aux_sym_377 p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem aux_lem_18735 : idealPrimeDef_3 := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ aux_sym_7393 p c Q, idealPrimeDef_5 p q δ A := fun A hA I hI =>
    hq (aux_sym_9444.aux_le_lem_5763 (by linarith) Q (aux_sym_9444.aux_mem_lem_2395 hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : idealPrimeDef_5 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          aux_lem_24786 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => aux_lem_21502 hx hy
    convert h using 2
    push_cast
    ring

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

variable {σ A : Type} [CommRing A]

private theorem coeff_eq_of_mvpoly_lem_55 (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun aux_sym_797 hxy => ?_
  have hsum : weight w aux_sym_797.1 + weight w aux_sym_797.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff aux_sym_797.1 = 0
  · simp [hx]
  by_cases hy : G.coeff aux_sym_797.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w aux_sym_797.1 = m by linarith, show weight w aux_sym_797.2 = n by linarith]

private theorem le_of_mvpoly_lem_24 [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, aux_sym_2099⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, h_step_20677⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_eq_of_mvpoly_lem_55 w F G _ _ aux_sym_2099 h_step_20677 c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (aux_sym_2099 a ha) (h_step_20677 b hb)

private theorem aux_eq_lem_13123 (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem aux_lem_4071 : mvpolyDef_54 := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨le_of_mvpoly_lem_24 w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := le_of_mvpoly_lem_24 (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [aux_eq_lem_13123] at hle
  linarith

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mvpolyIdealRingHomDef_34 (q : Ideal (AuxStruct4 K (auxDef_2553 r n))) :
    AuxStruct4 K (auxDef_2553 r n) →+* MvPolynomial (aux_sym_384 (auxDef_2553 r n)) (AuxStruct4 K (auxDef_2553 r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (aux_sym_1175 p (auxDef_2553 r n) K).toRingHom

private theorem iff_of_ideal_lem_27 (q : Ideal (AuxStruct4 K (auxDef_2553 r n))) (F : AuxStruct4 K (auxDef_2553 r n))
    (I : aux_sym_87 (auxDef_2553 r n)) :
    I ∈ (mvpolyIdealRingHomDef_34 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def idealDef_10 (q : Ideal (AuxStruct4 K (auxDef_2553 r n))) (F : AuxStruct4 K (auxDef_2553 r n)) : Prop :=
  ∃ I ∈ (mvpolyIdealRingHomDef_34 p K q F).support, ∃ a ∈ F.support, aux_sym_377 p 1 I ≤ aux_sym_377 p 1 a / p

theorem aux_lem_26009 : auxDef_6645 := by
  intro ext p _ K _ r n q R θ hq hR aux_sym_8921 hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : aux_sym_384 (auxDef_2553 r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * aux_sym_3308 p v
  have hw : ∀ a : aux_sym_87 (auxDef_2553 r n), aux_sym_377 p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : AuxStruct4 K (auxDef_2553 r n), x ≠ 0 → x ∣ R → idealDef_10 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have h_step_4739 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (iff_of_ideal_lem_27 q _ 0).2 ?_, 0, ?_, by simp [aux_sym_377]⟩
      · have hcop : aux_sym_1175 p (auxDef_2553 r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (aux_sym_1175 p (auxDef_2553 r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih aux_sym_8343 aux_sym_2075
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans aux_sym_2075)
      obtain ⟨a₁, ha₁, h_step_21078⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans aux_sym_2075)
      unfold idealPrimeDef_5 at h_step_21078
      push Not at h_step_21078
      obtain ⟨I₁, hle₁, hI₁⟩ := h_step_21078
      rw [← iff_of_ideal_lem_27] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_step_42225⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : aux_sym_377 p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 aux_sym_8921) ha
  have hθ : aux_sym_377 p 1 I ≤ θ := by
    calc aux_sym_377 p 1 I ≤ aux_sym_377 p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (iff_of_ideal_lem_27 q R I).1 hI (hind I hθ)

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem mvpoly_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem aux_lem_11737 : primeDef_47 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : aux_sym_384 (auxDef_2553 r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < auxDef_2553 r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : aux_sym_384 (auxDef_2553 r n)) 1) F = 0 := h _ rfl
    rw [← aux_sym_9444.finsupp_lem_12 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    aux_sym_9444.of_mvpoly_lem_396 (mvpoly_eq_zero_of_finsupp_lem (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := mvpoly_eq_of_prime_lem_3 F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end aux_sym_5167.aux_sym_9444

end

end
