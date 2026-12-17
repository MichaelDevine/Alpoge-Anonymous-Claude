import Mathlib
import Proofs.Calculus.ComplexDerivEventuallyEq2
import Proofs.Polynomial.PolyRingHomComplexEq
import Proofs.Matrix.MatrixComplexAnalytic5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P.AuxNs1651

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem eq_of_complex_lem_62 (h_step_7660 : auxDef_10666) {w z : ℂ} (hw : w ∈ AuxNs14) (hz : z ∈ AuxNs14) (h : aux_sym_5590 z = aux_sym_5590 w) :
    ∃ g : SL(2, ℤ), z = aux_sym_1354 g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : aux_sym_8934 τ = aux_sym_8934 τ' := by
    rw [← complex_eq_lem_22, ← complex_eq_lem_22]
    exact h.symm
  obtain ⟨g, hg⟩ := h_step_7660 τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← complex_eq_lem_405] at h2
  exact h2

theorem aux_sym_216 (h_step_7660 : auxDef_10666) {n : ℕ} (V : AuxStruct209 n) (i : Fin n) (hi : i ∈ V.S) (A B : AuxStruct4)
    (h_step_22190 : aux_sym_3402 A B) :
    ∃ (M : ℕ+) (h_step_13202 : ℝ), 0 ≤ h_step_13202 ∧ ∀ aux_sym_2778 : ℝ, h_step_13202 ≤ aux_sym_2778 →
      ∀ (aux_sym_1143 : ℕ) (h_step_45438 : ℂ → ℂ), DifferentiableOn ℂ h_step_45438 (ball 0 1) →
        (∃ aux_sym_5701 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_step_45438 q‖ ≤ aux_sym_5701) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_step_45438 q).im) →
      ∃ aux_sym_5487 : Finset (AuxStruct203 n),
        (∀ β ∈ aux_sym_5487, β.e i = aux_sym_1143 ∧ β.φ i = h_step_45438 ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ AuxNs14) → aux_sym_3524 z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          aux_sym_262 B (aux_sym_2758 (u + Complex.I * aux_sym_2778) ^ (M : ℕ)) ≠ 0 →
          aux_sym_5590 (z i) = aux_sym_262 A (aux_sym_2758 (u + Complex.I * aux_sym_2778) ^ (M : ℕ)) /
            aux_sym_262 B (aux_sym_2758 (u + Complex.I * aux_sym_2778) ^ (M : ℕ)) →
          ∃ β ∈ aux_sym_5487, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = aux_sym_1354 g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ AuxNs14 ∧ aux_sym_5590 w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := aux_sym_1422.J.aux_lem_4689 (V.c k)
    exact ⟨τ, τ.im_pos, by rw [complex_eq_lem_22, hτ]⟩
  choose w hwH h_step_10780 using hw
  set F : Fin n → Polynomial AuxStruct4 := fun k => aux_sym_2222 (V.poly_complex_fld i k) A B with h_step_29193
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => ne_zero_of_poly_complex_lem_3 h_step_22190 (V.fld_1863 i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset AuxStruct4), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (aux_decl_609 (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = aux_sym_262 y s / aux_sym_262 (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := aux_lem_29819 (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose aux_sym_2418 aux_sym_8069 hP using h2
  set aux_sym_6869 : Fin n → AuxStruct4 := fun k => aux_sym_5212 (aux_sym_2418 k) (F k).leadingCoeff with h_step_25940
  have h_step_2843 : ∀ k ∈ V.S, aux_sym_6869 k ≠ 0 := fun k hk =>
    aux_ne_zero_lem_410 _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : AuxStruct4), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : AuxStruct4),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ aux_sym_3415 : ℝ, ∀ u : ℂ, aux_sym_3415 ≤ u.im →
        aux_sym_262 y (aux_sym_2758 u ^ ((f * m : ℕ+) : ℕ)) / aux_sym_262 (aux_sym_6869 k) (aux_sym_2758 u ^ ((f * m : ℕ+) : ℕ)) =
          aux_sym_5590 ((e' : ℂ) * u + aux_sym_262 φ (aux_sym_2758 u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := aux_lem_25933 y (aux_sym_6869 k) (h_step_2843 k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL h_step_29554 using h3
  have h4 : ∀ k (y : AuxStruct4) (m : ℕ+), ∃ (e' : ℕ) (φ : AuxStruct4) (aux_sym_3415 : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, aux_sym_3415 ≤ u.im →
        aux_sym_262 y (aux_sym_2758 u ^ ((fL k y * m : ℕ+) : ℕ)) / aux_sym_262 (aux_sym_6869 k) (aux_sym_2758 u ^ ((fL k y * m : ℕ+) : ℕ)) =
          aux_sym_5590 ((e' : ℂ) * u + aux_sym_262 φ (aux_sym_2758 u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, aux_sym_3415, h2⟩ := h_step_29554 k y hk m
      exact ⟨e', φ, aux_sym_3415, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL h_step_48308 h_step_48313 hL using h4
  obtain ⟨aux_sym_10920, h_step_34920⟩ : ∃ aux_sym_10920 : ℕ, aux_sym_10920 = (∏ k ∈ V.S, (aux_sym_2418 k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (aux_sym_8069 k).toFinset, ((aux_sym_2418 k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have h_step_28705 : 0 < aux_sym_10920 := by
    rw [h_step_34920]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have h_step_33288 : ∀ k ∈ V.S, (aux_sym_2418 k : ℕ) ∣ aux_sym_10920 := fun k hk => by
    rw [h_step_34920]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (aux_sym_2418 k : ℕ)) hk) _
  have h_step_18534 : ∀ k ∈ V.S, ∀ y ∈ (aux_sym_8069 k).toFinset, (aux_sym_2418 k : ℕ) * (fL k y : ℕ) ∣ aux_sym_10920 :=
    fun k hk y hy => by
      rw [h_step_34920]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (aux_sym_2418 k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (aux_sym_8069 k).toFinset, (aux_sym_2418 k : ℕ) * (fL k y : ℕ)) hk)) _
  set aux_sym_6987 : Fin n → ℕ := fun k => aux_sym_10920 / (aux_sym_2418 k : ℕ) with h_step_26198
  have hdk : ∀ k ∈ V.S, aux_sym_6987 k * (aux_sym_2418 k : ℕ) = aux_sym_10920 := fun k hk => Nat.div_mul_cancel (h_step_33288 k hk)
  have h_step_1113 : ∀ k ∈ V.S, aux_sym_6987 k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → AuxStruct4 → ℕ+ := fun k y => Nat.toPNat' (aux_sym_10920 / ((aux_sym_2418 k : ℕ) * (fL k y : ℕ)))
    with h_step_44347
  have h_step_5457 : ∀ k ∈ V.S, ∀ y ∈ (aux_sym_8069 k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = aux_sym_6987 k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := h_step_18534 k hk y hy
    have he : 0 < (aux_sym_2418 k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : aux_sym_10920 / ((aux_sym_2418 k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : aux_sym_6987 k = (fL k y : ℕ) * c := by
      simp only [h_step_26198]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [h_step_44347, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have h_step_54047 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (aux_decl_609 (F k) ((q ^ aux_sym_6987 k) ^ (aux_sym_2418 k : ℕ))).IsRoot x →
        ∃ y ∈ aux_sym_8069 k, x = aux_sym_262 y (q ^ aux_sym_6987 k) / aux_sym_262 (F k).leadingCoeff ((q ^ aux_sym_6987 k) ^ (aux_sym_2418 k : ℕ))) ∧
      (∀ x y : ℂ, aux_sym_262 B (q ^ aux_sym_10920) ≠ 0 → x = aux_sym_262 A (q ^ aux_sym_10920) / aux_sym_262 B (q ^ aux_sym_10920) →
        evalEval x y (V.poly_complex_fld i k) = 0 → (aux_decl_609 (F k) (q ^ aux_sym_10920)).IsRoot y) ∧
      aux_sym_262 (aux_sym_6869 k) (q ^ aux_sym_6987 k) = aux_sym_262 (F k).leadingCoeff ((q ^ aux_sym_6987 k) ^ (aux_sym_2418 k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((AuxNs4916.complex_tendsto_ne_lem_5 (aux_sym_6987 k) (h_step_1113 k hk)).eventually (hP k hk)).and
      (((AuxNs4916.complex_tendsto_lem_3 aux_sym_10920 h_step_28705.ne').eventually (complex_eventually_ne_zero_of_poly_lem (V.poly_complex_fld i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((AuxNs4916.complex_tendsto_lem_3 (aux_sym_6987 k) (h_step_1113 k hk)).eventually
      (AuxNs4916.nhds_lem_15 (aux_sym_2418 k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h_step_54047)
  obtain ⟨h_step_24939, h_step_5794, h_step_47049⟩ := norm_le_lem_258 hε
  have h5 : ∀ k (y : AuxStruct4), ∃ h_step_51329 : ℝ, k ∈ V.S → ∀ aux_sym_2778 : ℝ, h_step_51329 ≤ aux_sym_2778 →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * aux_sym_2778) +
        aux_sym_262 (h_step_48308 k y (mult k y)) ((Real.exp (-2 * Real.pi * aux_sym_2778) : ℂ) * q)) (ball 0 1) ∧
      (∃ aux_sym_5701 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * aux_sym_2778) +
        aux_sym_262 (h_step_48308 k y (mult k y)) ((Real.exp (-2 * Real.pi * aux_sym_2778) : ℂ) * q)‖ ≤ aux_sym_5701) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * aux_sym_2778) +
        aux_sym_262 (h_step_48308 k y (mult k y)) ((Real.exp (-2 * Real.pi * aux_sym_2778) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨h_step_51329, h_step_31370⟩ := complex_deriv_le_lem_18 (h_step_48308 k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨h_step_51329, fun _ => h_step_31370⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose aux_sym_5372 h_step_43800 using h5
  set aux_sym_990 : Finset AuxStruct4 := V.S.biUnion (fun k => (aux_sym_8069 k).toFinset) with h_step_23437
  obtain ⟨aux_sym_5393, h_step_5484⟩ := le_of_finset_lem_16 (V.S ×ˢ aux_sym_990)
    (fun p => max (aux_sym_5372 p.1 p.2) (h_step_48313 p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨aux_sym_10920, h_step_28705⟩, max (max h_step_24939 0) aux_sym_5393, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro aux_sym_2778 hy1 aux_sym_1143 h_step_45438 h_step_35030 h_step_54100 h_step_52928
  have h_step_3661 : h_step_24939 ≤ aux_sym_2778 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have h_step_27563 : 0 ≤ aux_sym_2778 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have h_step_16059 : ∀ k ∈ V.S, ∀ y ∈ (aux_sym_8069 k).toFinset, aux_sym_5372 k y ≤ aux_sym_2778 ∧ h_step_48313 k y (mult k y) ≤ aux_sym_2778 := by
    intro k hk y hy
    have h := h_step_5484 (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set h_step_16186 : ℝ := Real.exp (-2 * Real.pi * aux_sym_2778) with h_step_9817
  set T : Fin n → Finset AuxStruct4 := fun k => if k ∈ V.S ∧ k ≠ i then (aux_sym_8069 k).toFinset else {0}
    with h_step_53689
  set h_step_5853 : (Fin n → AuxStruct4) → Fin n → ℕ := fun σ k =>
    if k = i then aux_sym_1143 else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with h_step_8272
  set h_step_5174 : (Fin n → AuxStruct4) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then h_step_45438 else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * aux_sym_2778) + aux_sym_262 (h_step_48308 k (σ k) (mult k (σ k))) ((h_step_16186 : ℂ) * q)) else fun _ => w k
    with h_step_43151
  have h_step_35010 : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (h_step_5174 σ k) (ball 0 1) ∧
      (∃ aux_sym_5701 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_step_5174 σ k q‖ ≤ aux_sym_5701) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_step_5174 σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [h_step_43151, if_pos hki]
      exact ⟨h_step_35030, h_step_54100, h_step_52928⟩
    · by_cases hk : k ∈ V.S
      · have h_step_30879 : σ k ∈ (aux_sym_8069 k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [h_step_53689, if_pos (And.intro hk hki)] using this
        simp only [h_step_43151, if_neg hki, if_pos hk]
        exact h_step_43800 k (σ k) hk aux_sym_2778 (h_step_16059 k hk (σ k) h_step_30879).1
      · simp only [h_step_43151, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → AuxStruct4) → σ ∈ Fintype.piFinset T → AuxStruct203 n := fun σ hσ =>
    auxDef_6146 (h_step_5853 σ) (h_step_5174 σ) (fun k => (h_step_35010 σ hσ k).1)
      (aux_lem_23126 _ (fun k => (h_step_35010 σ hσ k).2.1) (fun k => (h_step_35010 σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, auxDef_6146, h_step_8272], by simp [mk, auxDef_6146, h_step_43151], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, auxDef_6146, h_step_8272, hki, hk], w k, fun q => by
      simp [mk, auxDef_6146, h_step_43151, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := aux_sym_2758 (u + Complex.I * aux_sym_2778) with h_step_42076
    have aux_sym_2439 : q0 ≠ 0 := ne_zero_of_complex_lem_95 _
    have h_step_35452 : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact h_step_47049 _ (by simp; linarith)
    have hE := hball h_step_35452 (Set.mem_compl_singleton_iff.mpr aux_sym_2439)
    change aux_sym_262 B (q0 ^ aux_sym_10920) ≠ 0 at hB
    change aux_sym_5590 (z i) = aux_sym_262 A (q0 ^ aux_sym_10920) / aux_sym_262 B (q0 ^ aux_sym_10920) at hA
    have hex : ∀ k, ∃ y : AuxStruct4, k ∈ V.S → k ≠ i → y ∈ aux_sym_8069 k ∧
        aux_sym_5590 (z k) = aux_sym_262 y (q0 ^ aux_sym_6987 k) / aux_sym_262 (F k).leadingCoeff ((q0 ^ aux_sym_6987 k) ^ (aux_sym_2418 k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have aux_sym_5102 := (hE k hk).2.1 (aux_sym_5590 (z i)) (aux_sym_5590 (z k)) hB hA (V.poly_fld i hi k hk (aux_sym_3524 z) hV)
        rw [← hdk k hk, pow_mul] at aux_sym_5102
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (aux_sym_5590 (z k)) aux_sym_5102
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose h_step_6593 h_step_41279 using hex
    set σ : Fin n → AuxStruct4 := fun k => if k ∈ V.S ∧ k ≠ i then h_step_6593 k else 0 with h_step_55035
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [h_step_55035, h_step_53689, if_pos h]
        exact Multiset.mem_toFinset.mpr (h_step_41279 k h.1 h.2).1
      · simp [h_step_55035, h_step_53689, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have h_step_50325 : (mk σ hσ).β u k ∈ AuxNs14 := mem_of_complex_lem_175 _ hu k
    apply eq_of_complex_lem_62 h_step_7660 h_step_50325 (hz k)
    by_cases hk : k ∈ V.S
    · have h_step_30879 : σ k = h_step_6593 k := by simp [h_step_55035, hk, hki]
      obtain ⟨hy, hx⟩ := h_step_41279 k hk hki
      have aux_sym_8175 : h_step_6593 k ∈ (aux_sym_8069 k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (h_step_6593 k) (mult k (h_step_6593 k)) hk).2 (u + Complex.I * aux_sym_2778) (by
        have := (h_step_16059 k hk (h_step_6593 k)   aux_sym_8175).2
        simp
        linarith)
      rw [h_step_5457 k hk (h_step_6593 k) aux_sym_8175, ← h_step_42076, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, auxDef_6146, AuxStruct203.β,    h_step_8272, h_step_43151, if_neg hki, if_pos hk, h_step_30879]
      rw [← complex_exp_eq_lem_25, ← h_step_42076]
      ring
    · rw [show aux_sym_5590 (z k) = V.c k from V.const k hk (aux_sym_3524 z) hV, ← h_step_10780 k]
      congr 1
      simp [mk, auxDef_6146, AuxStruct203.β, h_step_8272, h_step_43151, hki, hk]

end

end aux_sym_1422.P.AuxNs1651
