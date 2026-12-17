module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq21
public import Proofs.MvPolynomial.MvpolyLocalizationRingHomEq2
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero3
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe39

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial

namespace AuxNs3691
variable {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

theorem aeval_ne_zero_lem_5 (ω : AuxNs3590 ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} {ι' : Type} {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hno : ω.derivationMvpolyAlgHomDef_4 o ξ σ)
    (h_step_52872 : ξ o = 1) : ∃ i, aeval ξ (σ i) ≠ 0 := by
  obtain ⟨i, w, -, hw⟩ := hno ⊤ o (fun _ => ValuationSubring.mem_top _) (by rw [h_step_52872]; exact one_ne_zero)
    (fun _ => ValuationSubring.mem_top _)
  refine ⟨i, fun h0 => ?_⟩
  have hx : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [h_step_52872, div_one]
  have h_step_23863 : ∀ w : List (Derivation k K K), w.foldr (fun D f => D f) (0 : K) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons D w ih => simp [List.foldr, ih]
  rw [hx, h0, h_step_23863, Valuation.map_zero] at hw
  exact absurd hw (not_le.2 zero_lt_one)

end AuxNs3691

open AuxNs3691 in
theorem aux_lem_6738 : AuxNs3691 := by
  intro h_step_20385 h_step_5189 hInt h_step_16236 k _ _ r ι _ ρ hρ ω G aux_sym_2720 aux_sym_446 K _ _ o ξ hg ι' _ σ e hσ h_step_49337 hno ε hε
  classical
  obtain ⟨Φ⟩ := h_step_20385 k r ι ρ hρ ω G aux_sym_2720 aux_sym_446 K o ξ hg
  obtain ⟨N, hPs⟩ := h_step_5189 k r ι ρ hρ ω K o ξ Φ ι' σ e hσ hno
  let aux_sym_2485 : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ aux_sym_2485, ω.aux_sym_270 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (σ i)))) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    exact hInt k r ι ρ hρ ω K o ξ Φ aux_sym_2720 b hb1 hb2 ι' σ (intermediate_field_le_of_mvpoly_aeval_lem ω hρ hg.1 Φ h_step_49337 hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (AuxNs3590.aux_sym_270.aux_sym_39 aux_sym_2485 hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose AuxStruct245 hC using h𝒢
  obtain ⟨i₀, hi₀⟩ := aeval_ne_zero_lem_5 ω hno hg.1.2.1
  choose aux_sym_3956 aux_sym_6279 aux_sym_5355 h_step_17269 h_step_40415 h_step_28935 using fun g : K => aux_lem_29426 (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ aux_sym_2485, X b) * σ i₀ * ∏ g ∈ 𝒢, aux_sym_3956 g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ aux_sym_2485, 1 + e + ∑ g ∈ 𝒢, aux_sym_5355 g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul (hσ i₀)).mul
      (IsHomogeneous.prod _ _ _ fun g _ => h_step_17269 g)
  have h_step_22643 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hi₀)
      (Finset.prod_ne_zero_iff.2 fun g _ => h_step_40415 g)
  obtain ⟨aux_sym_8442, aux_sym_7990, hc⟩ := h_step_16236 k r ι Unit ρ hρ ω G aux_sym_2720 aux_sym_446 (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |aux_sym_8442|, fun d => |AuxStruct245 d| + e * |aux_sym_7990 d|, hqhom, h_step_22643, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.le_of_number_field_lem_72 z
  have hD := AuxNs3590.log_le_lem_414 F
  have hh := logHeight_nonneg z
  have h_step_11618 := logHeight_nonneg fun i => aeval z (σ i)
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_step_43191 : A₀ * ω.aux_sym_2182 z ≤ |A₀| * ω.aux_sym_2182 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : AuxStruct245 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |AuxStruct245 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h_step_55403 : 0 ≤ (e : ℝ) * |aux_sym_8442| * ω.aux_sym_2182 z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have h_step_45533 : 0 ≤ (e : ℝ) * |aux_sym_7990 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have h_step_50210 : 0 ≤ |A₀| * ω.aux_sym_2182 z := mul_nonneg (abs_nonneg _) hbc
  have aux_sym_6804 : 0 ≤ (N : ℝ) * ω.aux_sym_2182 z := mul_nonneg (Nat.cast_nonneg _) hbc
  have aux_sym_9176 : 0 ≤ |AuxStruct245 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_16847 : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.aux_sym_7508 fun _ : Unit => q := (AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : aux_sym_8442 * ω.aux_sym_2182 z ≤ |aux_sym_8442| * ω.aux_sym_2182 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : aux_sym_7990 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |aux_sym_7990 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|aux_sym_8442| * ω.aux_sym_2182 z + |aux_sym_7990 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have h_step_49849 : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_step_49849
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact aeval_eq_zero_of_mvpoly_lem_15 ω hρ hg z hzρ h_step_49849
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, aeval_eq_of_mvpoly_lem_114 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_step_49849)) hqz
    obtain ⟨aux_sym_9791, h_step_290, h_step_47421⟩ := mvpoly_aeval_eq_lem_42 ξ x hspec q hxq
    have h_step_36152 : ∀ l, ξ l ∈ aux_sym_9791.A ∧ aux_sym_9791.val (ξ l) = x l := fun l => by simpa using h_step_47421 (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ aux_sym_9791.A ∧ aux_sym_9791.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using h_step_47421 (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ aux_sym_9791.A := fun p => (h_step_47421 p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ aux_sym_9791.A := fun a ha => aeval_mem_of_mvpoly_lem_58 aux_sym_9791 ξ hA h_step_290 ha h_step_22643
    have h_step_206 : ∀ b ∈ aux_sym_2485, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ aux_sym_9791.A ∧
        aux_sym_9791.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have h_step_29888 := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ aux_sym_9791.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right (σ i₀)).mul_right _)
        simpa using this
      have h_step_37256 : aux_sym_9791.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [aux_sym_63 aux_sym_9791 (h_step_36152 b).1 hinv h_step_29888, (h_step_36152 b).2]
      have hy : ∀ l, ξ l / ξ b ∈ aux_sym_9791.A ∧ aux_sym_9791.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact aux_sym_9791.A.mul_mem (h_step_36152 l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, aux_lem_585 aux_sym_9791 (h_step_36152 l).1 hinv, (h_step_36152 l).2, h_step_37256, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := aux_sym_10227 aux_sym_9791 hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have h_step_2847 : ∀ g ∈ 𝒢, g ∈ aux_sym_9791.A := fun g hg' => by
      have hinv := hdvd (aux_sym_3956 g) ((Finset.dvd_prod_of_mem aux_sym_3956 hg').mul_left _)
      have : g = aeval ξ (aux_sym_6279 g) * (aeval ξ (aux_sym_3956 g))⁻¹ := by rw [← h_step_28935 g, mul_inv_cancel_right₀ (h_step_40415 g)]
      rw [this]
      exact aux_sym_9791.A.mul_mem (hA _) hinv
    have h_step_25704 : aeval x (σ i₀) ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := aux_lem_15662 ω σ hσ x hxo i₀ h_step_25704
    have h_step_30259 : ∀ w ∈ S, c w ∈ aux_sym_2485 := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have h_step_44532 : ∀ b ∈ aux_sym_2485, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (aux_sym_9791.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨h_step_53232, h_step_19795⟩ := Finset.mem_filter.1 hw
      have := (h_step_206 b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← h_step_19795]
      exact (hS w h_step_53232).2.2.1 l
    have h_step_10900 : ∀ l, aux_sym_9791.val (ξ l) = x l := fun l => (h_step_36152 l).2
    have h_step_33003 : ∀ i, aux_sym_9791.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => (h_step_47421 (σ i)).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (aux_sym_9791.val (ξ l))) ^ e / ⨆ i, v (aux_sym_9791.val (aeval ξ (σ i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (aux_sym_9791.val (ξ l))) ^ e / ⨆ i, w (aux_sym_9791.val (aeval ξ (σ i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [h_step_10900, h_step_33003, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let aux_sym_10569 : Fin (r + 1) → ℝ := fun b =>
      ∑ w ∈ S.filter (fun w => c w = b), -Real.log (⨆ i, w (aux_sym_9791.val (aeval (fun l => ξ l / ξ b) (σ i))))
    have ht₂ : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) = ∑ b ∈ aux_sym_2485, aux_sym_10569 b := by
      rw [← Finset.sum_fiberwise_of_maps_to h_step_30259]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have h_step_19795 := (Finset.mem_filter.1 hw).2
      have hcb := fun p => (h_step_206 b hb p).2
      rw [h_step_19795]
      simp only [hcb]
    have h_step_7688 := hC (finrank ℚ F) F rfl aux_sym_9791 h_step_2847 (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨aux_sym_10569, fun b hb => ⟨_, h_step_44532 b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have h_step_32638 : (fun l => aux_sym_9791.val (ξ l)) = x := funext h_step_10900
    rw [h_step_32638] at h_step_7688
    have h_step_9040 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.aux_sym_2182 x := by
      have h := AuxNs5524.place_ideal_le_of_number_field_lem_5 ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_step_49849)
    have h_step_11653 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, aeval_eq_of_mvpoly_lem_114 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_step_49849))
    have h_step_26270 : ω.aux_sym_2182 x = ω.aux_sym_2182 z := by
      rw [hxs]
      exact eq_of_number_field_lem_22 ω z (inv_ne_zero h_step_49849)
    rw [hhx, h_step_26270] at h_step_7688
    rw [hhx, h_step_11653] at hsplit
    rw [h_step_26270] at h_step_9040
    have h_step_16038 : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.aux_sym_2182 z :=
      mul_le_mul_of_nonneg_left h_step_9040 (Nat.cast_nonneg _)
    nlinarith

end AuxNs3019.AuxNs3294
