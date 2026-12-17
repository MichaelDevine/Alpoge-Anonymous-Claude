module
public import Proofs.MvPolynomial.MvpolyPolyLocalizationEq3
public import Proofs.MvPolynomial.MvpolyPolyFinset18
public import Proofs.NumberField.NumberFieldMvpolyPolyMem4
public import Proofs.NumberField.NumberFieldMvpolyPolyEq33
public import Proofs.WittVector.WittMvpolySubmoduleEq4
public import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq
public import Proofs.WittVector.WittPrimeCoeffIff
public import Proofs.MvPolynomial.MvpolySubmodulePrime4
public import Proofs.WittVector.WittMvpolySubmodule13
public import Proofs.WittVector.WittMvpolySubmodule15
public import Proofs.MvPolynomial.MvpolyFinrankSubmodule2
public import Proofs.Galois.GaloisIntermediateFieldNumberField36
public import Proofs.NumberField.NumberFieldValuationIdeal3
public import Proofs.NumberField.NumberFieldValuationIdealEq3
public import Proofs.General.AuxLemmas1144
public import Proofs.Finset.LogFinsetFinsupp2
public import Proofs.Prime.PrimeLogFinsetLe10
public import Proofs.Norm.RingHomComplexNorm
public import Proofs.Galois.GaloisNumberFieldPrimeEqZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs239.AuxNs1796
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs5246 aux_sym_5167.aux_sym_10678.AuxNs5246.NumberFieldMvpolyNs9

theorem aux_le_lem_7976 {J X h_step_13110 : ℝ} {k k' l D₀ c s C₁ W A dg : ℕ} (hk : 0 < k)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (hk' : 1 ≤ k') (h_step_35628 : 0 ≤ J)
    (h_step_34892 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * h_step_13110 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (h_step_13110 + (dg : ℝ) ^ 2) := by
  have aux_sym_5421 := aux_sym_2026 J X h_step_13110 k k' _ D₀ c s C₁ W A dg hk rfl hk' h_step_35628 h_step_34892 hE hX
  have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hl)
    ((div_nonneg h_step_35628 (Nat.cast_nonneg k)).trans hX)
  linarith

theorem of_number_field_ring_hom_lem_8 (h_step_27643 : AuxNs6374) (hM : logFinsetSumDef_21) {γ Φ B : Type} [Fintype B] {s : ℕ} (𝓜 : AuxNs400 γ s Φ B)
    {k c D₀ C₁ l W dg C A k' κ m J₀ J₁ : ℕ} (hs : 0 < s) (hk : 0 < k) (h_step_30850 : 0 < W)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (aux_sym_4448 : k ≤ dg) (hA : W + C * (4 * W + 1) ≤ A)
    (hk' : k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W ≤ k') (hJ₁ : J₀ + (D₀ + W + A * dg ^ 2 + A + 1) ≤ J₁)
    (h_step_55733 : ∀ (J : ℝ) (cp : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), 1 ≤ J →
      (∀ g, aux_sym_17 (cp g) ≤ J) → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → aux_sym_3563 cp t 𝓜.dl ≠ 0 →
      aux_sym_7206 cp (fun i => (t i : L)) ϑ 𝓜.W = 0 →
      ∃ v : ℤ, v ≠ 0 ∧ aux_sym_17 v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val cp t ϑ a) ∧
        ∀ τ : L →+* ℂ, ‖τ (𝓜.val cp t ϑ a)‖ ≤ Real.exp (C₁ * J))
    (𝒜 : AuxNs2085 B s A → optionDef_135 γ Φ B s A) (h_step_56063 : ∀ aux_sym_4494, (𝒜 aux_sym_4494).inf = aux_sym_4494)
    (h𝒜 : ∀ aux_sym_4494, mvpolyPolyAlgHomDef_33 𝓜 l c W D₀ (𝒜 aux_sym_4494))
    (h_step_5138 : ∀ aux_sym_4494 cp, 𝓜.AuxNs1608 cp → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => 2 ^ l + 1)
        (R : AuxNs2085 B s A → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ submoduleDef_45 p _ _ 1 (4 * W : ℕ) ∧ ∀ f, R f ∈ submoduleDef_45 p _ _ 1 (D₀ + 4 * W : ℕ) ∧
          R f ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) (4 * W : ℕ) ∧ (𝒜 aux_sym_4494).AuxNs781 cp p (2 ^ l + 1) f Q₀ (R f))
    (h_step_23533 : ∀ aux_sym_4494, galoisNumberFieldRingHomDef_7 (𝒜 aux_sym_4494) dg (2 ^ l + 1) C (4 * W) k' κ m J₀ J₀) : galoisNumberFieldRingHomDef_4 𝓜 k κ m J₁ J₁ := by
  intro J cp t E aux_sym_5952 hQ h_step_752 ht hdl hsep hE h_step_4984 L _ _ _ ϑ w β τ βi hcard h_step_22876 h_step_53728 h_step_4185 hw h_step_9445
  have aux_sym_2101 : ∀ x : ℤ, 0 ≤ aux_sym_17 x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_step_34892 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J :=
    le_trans (by exact_mod_cast (show D₀ + W + A * dg ^ 2 ≤ J₁ by omega)) aux_sym_5952
  have h_step_8187 : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by omega)
  have h_step_43385 : (A : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show A ≤ J₁ by omega)
  have hJ₀ : (J₀ : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show J₀ ≤ J₁ by omega)
  have hJ1 : (1 : ℝ) ≤ J := h_step_8187.trans aux_sym_5952
  have h_step_35628 : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have h_step_10857 : ∀ g, aux_sym_17 (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_step_8187 (aux_sym_2101 (cp g))) (hQ g)
  have h_step_6701 : (A : ℝ) * aux_sym_17 E ≤ J := (mul_le_mul_of_nonneg_right h_step_43385 (aux_sym_2101 E)).trans h_step_4984
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have h_step_45326 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have h_step_22126 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have h_step_44546 : aux_sym_3563 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [eq_of_mvpoly_lem_251]
    exact_mod_cast hdl
  obtain ⟨-, hinv, aux_sym_5102, -, -⟩ := h_step_752 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr h_step_44546) h_step_4185 (fun f => by rw [AuxNs400.val]; field_simp)
  have h_step_3760 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, aux_sym_10642, h_step_4865, h_step_38622⟩ := h_step_55733 J cp t L ϑ hJ1 h_step_10857 ht hdl h_step_4185
  obtain ⟨a, Ps, cls, aux_sym_4494, ha, hPs, h_step_22216, hfi, hineq⟩ := h_step_27643 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.aux_sym_4184 w β τ βi v E ((C₁ : ℝ) * J) hs h_step_30850 hA aux_sym_10642 hE h_step_4865
    (fun y => ⟨(hinv y).1, (h_step_38622 y).1, (h_step_38622 y).2 τ⟩) hw
  beta_reduce at h_step_22216 hfi hineq
  obtain ⟨h_step_36781, h_step_34266, hnone, hsome, -⟩ := h𝒜 aux_sym_4494
  have h_step_27226 := fun f => eq_zero_of_number_field_lem_10 (h𝒜 aux_sym_4494) cp t a ϑ h_step_44546 (fun n => (ha n).1) f
  have hif : ∀ f : AuxNs2085 B s A, (if (𝒜 aux_sym_4494).aux_sym_6848 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 aux_sym_4494).aux_sym_6848 f
    · simp [(h_step_36781 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_step_36781 f).mpr h0] at hb
      simp [this]
  refine h_step_23533 aux_sym_4494 J cp (Sum.elim t a) 1 ?_ ?_ (aux_lem_15594 (h𝒜 aux_sym_4494) h_step_752) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans aux_sym_4448) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hJ₀.trans aux_sym_5952
  · exact fun g => (mul_le_mul_of_nonneg_right hJ₀ (aux_sym_2101 _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' h_step_35628)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right h_step_22126 h_step_35628
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, aux_sym_398⟩ := h𝒜 aux_sym_4494
    obtain ⟨hD, -⟩ := aux_sym_398 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, mvpoly_alg_hom_eq_of_poly_lem_2]
      exact hsep _
  · exact (le_of_eq (by simp [aux_sym_17] : aux_sym_17 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) h_step_35628)
  · rw [h_step_34266, mvpoly_alg_hom_eq_of_poly_lem_2]
    exact h_step_22876
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, mvpoly_alg_hom_eq_of_poly_lem_2]
      exact h_step_53728 _
  · rw [h_step_34266, NumberFieldMvpolyNs9.mvpoly_alg_hom_of_poly_lem_4]
    exact h_step_4185
  · intro f
    rw [(h_step_27226 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_step_3760 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_step_38622 (𝓜.fr 𝓜.root i)).1
      rw [aux_sym_5102 i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact le_of_prime_lem_80 aux_sym_10642 (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (log_sum_le_of_finset_lem_33 hM aux_sym_10642 hPs).trans (h_step_4865.trans (mul_le_mul_of_nonneg_right h_step_45326 h_step_35628))
  · intro q hq
    obtain ⟨hβ, aux_sym_6767, h_step_20624⟩ := h_step_22216 q hq
    have hyz := (h_step_27226 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) aux_sym_6767
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, h_step_42058⟩ := h_step_20624 ((h_step_36781 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_step_27226 (cls q)).2.2.1, map_zero]
    · rw [(h_step_27226 (cls q)).2.2.2 j, hβ, eq_of_mvpoly_lem_251, map_mul, map_ratCast, (hw q).2 h_step_42058 j g hg]
  · rw [h_step_56063 aux_sym_4494]
    intro i
    have hn := ((h_step_27226 aux_sym_4494).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_step_35628
  · rw [h_step_56063 aux_sym_4494]
    intro i
    have hn := ((h_step_27226 aux_sym_4494).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_step_35628
  · rw [h_step_56063 aux_sym_4494]
    simp only [fun f => (h_step_27226 f).2.1, hif]
    refine le_trans ?_ hineq
    exact aux_le_lem_7976 hk hl (by omega) h_step_35628 h_step_34892 h_step_6701 h_step_9445
  · intro p _ hp _
    obtain ⟨Q₀, R, h_step_17208, h_step_21559, hR⟩ := h_step_5138 aux_sym_4494 cp h_step_752 p (by omega) (by omega)
    refine ⟨Q₀, R, h_step_17208, aux_sym_3449 h_step_21559 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨aux_sym_3449 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

def auxDef_2498 (b : ℕ) : ℕ := logDef_106 b (auxDef_10994 b) b b

def auxDef_2525 (b : ℕ) : ℕ := 27 * auxDef_10994 b * b ^ 2 * (4 * auxDef_2498 b)

def auxDef_12641 (b : ℕ) : ℕ := b * ((2 * auxDef_2525 b + 4 * auxDef_2498 b + b + 3) * auxDef_4138 b + 3)

def auxDef_1566 (b : ℕ) : ℕ := 2 ^ auxDef_12641 b * b * (auxDef_12641 b + 4 * auxDef_2498 b) + 4 * auxDef_2498 b

def auxDef_3932 (aux_sym_7170 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  auxDef_1566 b + aux_sym_7170 b (2 ^ auxDef_12641 b + 1) * (4 * auxDef_1566 b + 1)

def aux_sym_2476 (aux_sym_7170 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + 2 * auxDef_4138 b + 1 + 2 * 2 ^ auxDef_12641 b + auxDef_3932 aux_sym_7170 b + auxDef_2525 b + 4 * auxDef_1566 b

def auxDef_3643 (aux_sym_7170 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := b * (3 * (2 * auxDef_3932 aux_sym_7170 b + 1) ^ b)

end aux_sym_5167.aux_sym_10678.AuxNs239.AuxNs1796

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_4249 aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs5246 AuxNs1796

def auxDef_3999 (aux_sym_7170 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  auxDef_8890 b (auxDef_3643 aux_sym_7170 b) (auxDef_12641 b) (auxDef_3932 aux_sym_7170 b + auxDef_1566 b + auxDef_2525 b + 1) +
    (5 * b + 2 ^ auxDef_12641 b + 4 * auxDef_1566 b + aux_sym_2476 aux_sym_7170 b + 3 * auxDef_3643 aux_sym_7170 b + 3) +
    (auxDef_2525 b + auxDef_1566 b + auxDef_3932 aux_sym_7170 b * b ^ 2 + auxDef_3932 aux_sym_7170 b + 1)

theorem of_prime_lem_108 (h_step_32164 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxNs27.AuxNs2379 p K)
    (aux_sym_7170 : ℕ → ℕ → ℕ) : auxDef_6075 aux_sym_7170 (auxDef_3999 aux_sym_7170) := by
  intro aux_sym_10288 aux_sym_7575 h_step_39131 γ Φ B _ _ _ s 𝓜 k b m hs hk hb h_step_55611
  have h_step_51169 : ∀ (p : ℕ) [Fact p.Prime], auxDef_12423 p (aux_sym_1256.aux_sym_7932 p) := fun p _ =>
    prime_lem_4 p _ (h_step_32164 p _) (prime_lem_18 p _ aux_decl_911) (prime_lem_25 p _ (aux_decl_661 p) aux_decl_911)
      (prime_lem_12 p _ (aux_decl_661 p) aux_decl_911) (aux_lem_23954 _)
  have aux_sym_8090 : s ≤ b := by omega
  have aux_sym_8713 : k ≤ b := by omega
  have hB : Fintype.card B ≤ b := by omega
  have hg : 1 ≤ auxDef_10994 b := by
    rw [auxDef_10994]
    omega
  have hc : 1 ≤ auxDef_2498 b := Nat.le_add_left 1 _
  have h_step_40890 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * auxDef_10994 b ^ s) *
      (2000 * auxDef_10994 b * s ^ 3) ^ s < 2 ^ auxDef_2498 b := by
    refine lt_of_le_of_lt ?_ (aux_lt_lem_103 b (auxDef_10994 b) b b)
    have aux_sym_989 : 0 < b := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB)
      (Nat.mul_le_mul (Nat.succ_le_succ h_step_55611.2.1.1) (Nat.pow_le_pow_right hg aux_sym_8090)))
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_8090 3)) s).trans
        (Nat.pow_le_pow_right (by positivity) aux_sym_8090))
  obtain ⟨D₀, h_step_19176⟩ : ∃ D₀, D₀ = 27 * auxDef_10994 b * s ^ 2 * (4 * auxDef_2498 b) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ auxDef_12641 b * s * (auxDef_12641 b + 4 * auxDef_2498 b) + 4 * auxDef_2498 b :=
    ⟨_, rfl⟩
  have h_step_19628 : D₀ ≤ auxDef_2525 b := by
    rw [h_step_19176, auxDef_2525]
    gcongr
  have h_step_32225 : W ≤ auxDef_1566 b := by
    rw [hW, auxDef_1566]
    gcongr
  have hn := card_le_lem_191 (B := B) (s := s) hB aux_sym_8090 (le_refl (auxDef_3932 aux_sym_7170 b))
  rw [← auxDef_3643] at hn
  have hsize : auxDef_3999 aux_sym_7170 b = _ := auxDef_3999.eq_1 aux_sym_7170 b
  have h_step_30186 : 0 < 2 ^ auxDef_12641 b := Nat.two_pow_pos _
  have h_step_41955 : 0 ≤ auxDef_3932 aux_sym_7170 b * b ^ 2 := Nat.zero_le _
  refine of_number_field_ring_hom_lem_8 (aux_lem_12472 aux_lem_20314 aux_sym_7097 aux_lem_15077 aux_lem_29537 aux_decl_480 aux_lem_31988 (aux_lem_31863 aux_lem_29537))
    aux_decl_480 𝓜 (c := 4 * auxDef_2498 b) (D₀ := D₀) (C₁ := auxDef_4138 b) (l := auxDef_12641 b) (W := W) (dg := b)
    (C := aux_sym_7170 b (2 ^ auxDef_12641 b + 1)) (A := auxDef_3932 aux_sym_7170 b) (k' := aux_sym_2476 aux_sym_7170 b)
    (J₀ := aux_sym_7575 (auxDef_3999 aux_sym_7170 b) m) hs hk (by omega) ?_ aux_sym_8713 ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ aux_sym_5952 hκ ht hdl aux_sym_4395 => ring_hom_complex_ne_zero_of_number_field_lem 𝓜 hk aux_sym_8713 aux_sym_8090 h_step_55611.1 h_step_55611.2.1 h_step_55611.2.2.1 aux_sym_5952 hκ ht hdl aux_sym_4395)
    (polyDef_76 𝓜 _ (auxDef_12641 b) (4 * auxDef_2498 b) W D₀) (fun _ => rfl) (aux_lem_12384 𝓜 _ _ _ _) ?_
    fun aux_sym_4494 => h_step_39131 b _ γ (Fin s) _ _ _ _ _ (4 * W) _ (auxDef_3999 aux_sym_7170 b) m (Nat.succ_pos _) ?_
      (Polynomial.natDegree_map_le.trans h_step_55611.2.1.1) ?_ ?_
      (of_card_lem_50 h_step_55611 hn (E := auxDef_3932 aux_sym_7170 b + auxDef_1566 b + auxDef_2525 b + 1) (by omega)
        (by omega) aux_sym_4494)
  · rw [auxDef_12641]
    gcongr
  · rw [auxDef_3932]
    gcongr
  · rw [aux_sym_2476]
    omega
  · have hpos : 0 < auxDef_3999 aux_sym_7170 b := by omega
    have hmul := Nat.le_mul_of_pos_right (aux_sym_7575 (auxDef_3999 aux_sym_7170 b) m) hpos
    rw [auxDef_7485, add_one_mul]
    omega
  · intro aux_sym_4494 cp hcp p _ hp hA
    subst h_step_19176 hW
    exact option_ne_zero_of_poly_prime_lem h_step_51169 𝓜 hs (aux_le_lem_6584 h_step_55611) hc h_step_40890 _ (aux_lem_12384 𝓜 _ _ _ _ aux_sym_4494) cp hcp p hp hA
  · rw [aux_sym_2476]
    omega
  · rintro f (_ | i)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · exact Polynomial.natDegree_map_le.trans (h_step_55611.2.2.2.1 _).1
  · rw [Fintype.card_prod (AuxNs2085 B s (auxDef_3932 aux_sym_7170 b)) Bool, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]
    omega

end aux_sym_5167.aux_sym_10678.AuxNs239
