module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.General.AuxLemmas1051
public import Proofs.Valuation.ValuationMvpolyPolyLe12
import all Proofs.NumberField.NumberFieldValuationPoly4

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019


open UpperHalfPlane
open scoped MatrixGroups NNReal

theorem zmod_complex_ne_zero_of_valuation_lem {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ aux_sym_540 p, x ∈ K) (h_step_14477 : v' ((6 * p : ℕ) : K) = 1)
    (τ₀ : ℍ) (hj : aux_sym_10519 τ₀ ∈ K) (h_step_47659 : v' ⟨_, hj⟩ = 1) (h_step_32715 : v' (⟨_, hj⟩ - 1728) = 1)
    (hξ : ∀ k a, zmodComplexDef_17 k p a τ₀ ∈ K) (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), AuxNs6266 p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ ≠ γ • τ₀) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • τ₀) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∀ τ : ℍ, (∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : zmodComplexDef_17 0 p a τ ∈ K)
        (h₂ : zmodComplexDef_17 0 p a τ₀ ∈ K), v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) →
        ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have h_step_8035 := aux_lem_15322
  have h_step_25124 := aux_lem_29546
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have aux_sym_9163 : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have aux_sym_1392 : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have aux_sym_3543 : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    have h := h_step_14477
    rw [e, map_mul] at h
    refine le_antisymm (by simpa using le_of_valuation_nnreal_lem_12 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := h.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (le_of_valuation_nnreal_lem_12 v' _)
  have h_step_5088 : ((aux_sym_3180 0 p : ℂ))⁻¹ ∈ A := by
    have h_step_12914 : v' ((aux_sym_3180 0 p : ℕ) : K) = 1 := by
      have e : ((aux_sym_3180 0 p : ℕ) : K) = 2 * ((6 * p : ℕ) : K) := by
        simp only [aux_sym_3180, Fin.val_zero, zero_add, pow_one]
        push_cast
        ring
      rw [e, map_mul, aux_sym_3543, h_step_14477, mul_one]
    refine Subring.mem_map.2 ⟨((aux_sym_3180 0 p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, h_step_12914, inv_one]
    · simp
  have h_step_21601 : (aux_sym_540 p : Set ℂ) ⊆ A := by
    have h_step_2415 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    have h_step_43403 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K :=
      hcyc _ (by unfold aux_sym_540; exact Subring.subset_closure (Set.mem_singleton _))
    have h_step_19002 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine aux_sym_9163 h_step_43403 (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, h_step_43403⟩ : K) ^ p = 1 := by
        ext
        simpa using h_step_2415
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : aux_sym_540 p ≤ A := by
      unfold aux_sym_540
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 h_step_19002)
    exact hle
  have h_step_54585 : ∀ b : Fin 2 → ZMod p, zmodComplexDef_17 0 p b τ₀ ∈ A := fun b =>
    aux_sym_9163 (hξ 0 b) (le_of_valuation_subfield_lem K v' hcyc h_step_14477 τ₀ hj h_step_47659.le 0 b (hξ 0 b))
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Fin 2 → ZMod p, ∀ i, e i = Pi.single i 1 := ⟨_, fun _ => rfl⟩
  have he0 : ∀ i, e i ≠ 0 := fun i h => (one_ne_zero (α := ZMod p)) (by simpa [he] using congrFun h i)
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 2 × (Fin 2 → ZMod p)), ∀ ib, ib ∈ P ↔
      ib.2 ≠ 0 ∧ ib.2 ≠ e ib.1 ∧ ib.2 ≠ -e ib.1 :=
    ⟨Finset.univ.filter fun ib => ib.2 ≠ 0 ∧ ib.2 ≠ e ib.1 ∧ ib.2 ≠ -e ib.1,
      fun ib => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ ib ∈ P,
      (zmodComplexDef_17 0 p (e ib.1) z - zmodComplexDef_17 0 p ib.2 τ₀) ^ μ₀ := ⟨_, fun _ => rfl⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun ib _ => ?_
    have h := h_step_8035 0 p δ (e ib.1) z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have h_step_55675 : (fun z => T (γ • z)) = fun z => ∏ ib ∈ P,
        (zmodComplexDef_17 0 p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e ib.1)) z -
          zmodComplexDef_17 0 p ib.2 τ₀) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun ib _ => by rw [zmod_eq_of_prime_lem_4 h_step_8035 _ γ]
    obtain ⟨B, φ, hφ, aux_sym_4200⟩ := prod_mem_of_subring_complex_lem P _ fun ib _ =>
      (of_subring_zmod_lem h_step_25124 0 A h_step_21601 h_step_5088 (matrix_zmod_ne_zero_lem_2 γ⁻¹ (he0 ib.1))
        (h_step_54585 ib.2)).pow μ₀
    exact ⟨B, φ, h_step_55675 ▸ aux_sym_4200, fun n => aux_sym_1392 (hφ n)⟩
  · intro γ hγ
    obtain ⟨i, hmem⟩ : ∃ i : Fin 2,
        (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)) ∈ P := by
      by_contra hno
      push Not at hno
      have hcol : ∀ i, ∃ s : ZMod p, s * s = 1 ∧
          (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i) = s • e i := by
        intro i
        have h := hno i
        rw [hP] at h
        simp only [not_and, not_not] at h
        by_cases h1 : (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i) = e i
        · exact ⟨1, mul_one 1, by rw [h1, one_smul]⟩
        · exact ⟨-1, by ring, by rw [h (matrix_zmod_ne_zero_lem_2 _ (he0 i)) h1, neg_one_smul]⟩
      choose s hs hcol using hcol
      have h_step_1308 : ∀ i j, ((γ⁻¹.1 j i : ℤ) : ZMod p) =
          s i * (Pi.single i 1 : Fin 2 → ZMod p) j := by
        intro i j
        have h := congrFun (hcol i) j
        simpa [he, Matrix.mulVec_single_one] using h
      have h_step_44196 := h_step_1308 0 0
      have aux_sym_3145 := h_step_1308 1 0
      have h_step_42554 := h_step_1308 0 1
      have h_step_11541 := h_step_1308 1 1
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h_step_44196 aux_sym_3145 h_step_42554 h_step_11541
      have aux_sym_6395 := congrArg (Int.cast : ℤ → ZMod p) (γ.2.symm.trans (Matrix.det_fin_two γ.1))
      push_cast at aux_sym_6395
      rw [h_step_44196, aux_sym_3145, h_step_42554, h_step_11541] at aux_sym_6395
      have h_step_23173 : s 1 = s 0 := by linear_combination (-s 1) * hs 0 - s 0 * aux_sym_6395
      have hN : γ.1.map ((↑) : ℤ → ZMod p) = s 0 • 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [h_step_44196, aux_sym_3145, h_step_42554, h_step_11541, h_step_23173]
      rcases mul_self_eq_one_iff.1 (hs 0) with h1 | h1
      · exact hγ γ (by rw [hN, h1, one_smul]) rfl
      · refine hγ (-γ) ?_ (ModularGroup.SL_neg_smul γ τ₀)
        have hneg : (-γ).1.map ((↑) : ℤ → ZMod p) = -(γ.1.map ((↑) : ℤ → ZMod p)) := by
          ext a b
          simp [Matrix.SpecialLinearGroup.coe_neg]
        rw [hneg, hN, h1, neg_one_smul, neg_neg]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ ib ∈ P.erase
        (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)),
        (zmodComplexDef_17 0 p (e ib.1) z - zmodComplexDef_17 0 p ib.2 τ₀) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (zmodComplexDef_17 0 p (e i) z - zmodComplexDef_17 0 p (e i) (γ • τ₀)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, zmod_eq_of_prime_lem_4 h_step_8035 _ γ (e i)]
    have h_step_44942 : Continuous R := by
      have h_step_52087 : R = fun z => ∏ ib ∈ P.erase (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)),
          (zmodComplexDef_17 0 p (e ib.1) z - zmodComplexDef_17 0 p ib.2 τ₀) ^ μ₀ := funext hR
      rw [h_step_52087]
      exact continuous_finsetProd _ fun ib _ =>
        ((of_zmod_prime_lem_6 h_step_25124 _ (he0 ib.1)).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • τ₀ with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ :=
      dist_norm_le_of_complex_lem (of_zmod_prime_lem_6 h_step_25124 _ (he0 i)) z₀
    obtain ⟨ε₂, hε₂, h_step_18966⟩ := Metric.continuous_iff.1 h_step_44942 z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have aux_sym_1538 : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have aux_sym_5488 : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have h_step_10338 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := h_step_18966 z aux_sym_5488
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖zmodComplexDef_17 0 p (e i) z - zmodComplexDef_17 0 p (e i) z₀‖ ≤ C₁ * r :=
      (hlip z aux_sym_1538).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖zmodComplexDef_17 0 p (e i) z - zmodComplexDef_17 0 p (e i) z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_step_10338 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · intro τ hτ
    have hfac : ∀ ib ∈ P, ∃ h : zmodComplexDef_17 0 p (e ib.1) τ - zmodComplexDef_17 0 p ib.2 τ₀ ∈ K,
        v' ⟨_, h⟩ = 1 := by
      intro ib hib
      obtain ⟨aux_sym_989, hb1, hb2⟩ := (hP ib).1 hib
      obtain ⟨h₁, h₂, hlt⟩ := hτ (e ib.1) (he0 ib.1)
      have h₂' := hξ 0 ib.2
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e' : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := eq_of_valuation_subfield_lem_2 K v' hcyc h_step_14477 τ₀ hj h_step_47659 h_step_32715 (e ib.1) ib.2
        (he0 _) aux_sym_989 (Ne.symm hb1) (fun h => hb2 (by rw [h, neg_neg])) h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e', v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun ib hib => K.pow_mem (hfac ib hib).1 _
    refine ⟨hTK, ?_⟩
    have e' : (⟨T τ, hTK⟩ : K) = ∏ ib ∈ P.attach, (⟨_, (hfac ib.1 ib.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun ib => (zmodComplexDef_17 0 p (e ib.1) τ -
        zmodComplexDef_17 0 p ib.2 τ₀) ^ μ₀)).symm
    rw [e', map_prod]
    exact Finset.prod_eq_one fun ib _ => by rw [map_pow, (hfac ib.1 ib.2).2, one_pow]

end AuxNs3019.AuxNs273
