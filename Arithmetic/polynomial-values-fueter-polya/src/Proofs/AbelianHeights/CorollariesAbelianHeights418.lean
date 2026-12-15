module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.AbelianHeights.CorollariesZmodIffPred4

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def abelianHeightsDef_418 (L : PeriodPair) : PeriodPair where
  ω₁ := -L.ω₁
  ω₂ := L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have := LinearIndependent.pair_iff.1 L.indep (-s) t (by
      simp only [Complex.real_smul] at h ⊢
      push_cast
      linear_combination h)
    exact ⟨neg_eq_zero.mp this.1, this.2⟩

private lemma abelian_heights_eq_lem_1166 (L : PeriodPair) : (abelianHeightsDef_418 L).lattice = L.lattice := by
  ext z
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_418]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

private lemma abelian_heights_prop_lem_132 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (h : IsAbelianHeightsEqPred336 W L) : IsAbelianHeightsEqPred336 W (abelianHeightsDef_418 L) := by
  have hG : ∀ n, (abelianHeightsDef_418 L).G n = L.G n := fun n => by
    unfold PeriodPair.G
    rw [abelian_heights_eq_lem_1166]
  obtain ⟨h₂, h₃⟩ := h
  exact ⟨by rw [PeriodPair.g₂, hG, ← PeriodPair.g₂, h₂],
    by rw [PeriodPair.g₃, hG, ← PeriodPair.g₃, h₃]⟩

private lemma matrix_linear_ne_zero_lem_606 (L : PeriodPair) : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro h
  have hω₂ : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
  have core_arithmetic_eq_of_has_deriv_lem_2 : (((L.ω₁ / L.ω₂).re : ℝ) : ℂ) = L.ω₁ / L.ω₂ :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h])
  have := LinearIndependent.pair_iff.1 L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
    rw [one_smul, Complex.real_smul, Complex.ofReal_neg, core_arithmetic_eq_of_has_deriv_lem_2, neg_mul, div_mul_cancel₀ _ hω₂,
      add_neg_cancel])
  exact one_ne_zero this.1

private lemma abelian_heights_lt_lem_84 (hU : IsAbelianHeightsExistsPred252) {W : WeierstrassCurve ℂ}
    (hW : W.Δ ≠ 0) : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 W Λ ∧ 0 < (Λ.ω₁ / Λ.ω₂).im := by
  obtain ⟨L, hL⟩ := hU W hW
  rcases (matrix_linear_ne_zero_lem_606 L).lt_or_gt with h | h
  · refine ⟨abelianHeightsDef_418 L, abelian_heights_prop_lem_132 hL, ?_⟩
    change 0 < (-L.ω₁ / L.ω₂).im
    rw [neg_div, Complex.neg_im]
    exact neg_pos.mpr h
  · exact ⟨L, hL, h⟩

private lemma zmod_iff_lem_18 (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
    ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep ((p : ℝ) * k + n) ((p : ℝ) * l - m)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    refine ⟨⟨l, ?_⟩, ⟨-k, ?_⟩⟩
    · exact_mod_cast (sub_eq_zero.mp h₂).symm
    · have : (n : ℝ) = p * -k := by linarith
      exact_mod_cast this
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    refine PeriodPair.mem_lattice.mpr ⟨-l, k, ?_⟩
    rw [eq_div_iff hp']
    push_cast
    ring

private lemma abelian_heights_iff_of_prime_zmod_lem (Λ : PeriodPair) {p : ℕ} [Fact p.Prime]
    (v : Fin 2 → ZMod p) (m n : ℤ) :
    IsZmodIffPred4 p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔
      v 0 = m ∧ v 1 = n := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have e : IsZmodIffPred4 p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * Λ.ω₂ - ((((v 1).val : ℤ) - n : ℤ) : ℂ) * Λ.ω₁) / p := by
    simp only [IsZmodIffPred4]
    push_cast
    ring
  rw [e, zmod_iff_lem_18 Λ hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]

theorem inj_zmod_exists_of_prime_lem_2 (hU : IsAbelianHeightsExistsPred252) (h_subset_hyp_140 : IsSurjIffPred2) (W : WeierstrassCurve ℂ)
    (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∃ (Λ : PeriodPair) (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsAbelianHeightsEqPred336 W Λ ∧
      0 < (Λ.ω₁ / Λ.ω₂).im ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ v, v ≠ 0 → (e v).xRep 0 = Λ.weierstrassP (IsZmodIffPred4 p Λ v) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have h_lt_hyp_808 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  obtain ⟨Λ, hΛ, core_arithmetic_eq_of_has_deriv_lem⟩ := abelian_heights_lt_lem_84 hU hW
  obtain ⟨φ, h_surj_hyp_32, h_ne_zero_hyp_34, h_step_hyp_52698⟩ := h_subset_hyp_140 W Λ hΛ
  have h_log_eq_hyp_18 : ∀ a b, a - b ∈ Λ.lattice → φ a = φ b := fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (h_ne_zero_hyp_34 _).mpr h
  let e : (Fin 2 → ZMod p) →+ W.toAffine.Point :=
    { toFun := fun v => φ (IsZmodIffPred4 p Λ v)
      map_zero' := by simp [IsZmodIffPred4]
      map_add' := fun v w => by
        rw [← map_add]
        apply h_log_eq_hyp_18
        have key := (abelian_heights_iff_of_prime_zmod_lem Λ (v + w) ((v 0).val + (w 0).val : ℤ)
          ((v 1).val + (w 1).val : ℤ)).mpr ⟨by simp, by simp⟩
        have hsum : IsZmodIffPred4 p Λ v + IsZmodIffPred4 p Λ w =
            (((((v 0).val + (w 0).val : ℤ)) : ℂ) * Λ.ω₂ -
              ((((v 1).val + (w 1).val : ℤ)) : ℂ) * Λ.ω₁) / p := by
          simp only [IsZmodIffPred4]
          push_cast
          ring
        rw [hsum]
        exact key }
  have det_exists_lem_30 : ∀ v, φ (IsZmodIffPred4 p Λ v) = 0 → v = 0 := fun v h => by
    have core_arithmetic_eq_lem_15176 := (abelian_heights_iff_of_prime_zmod_lem Λ v 0 0).mp (by simpa using (h_ne_zero_hyp_34 _).mp h)
    funext i
    fin_cases i
    · simpa using core_arithmetic_eq_lem_15176.1
    · simpa using core_arithmetic_eq_lem_15176.2
  have hsurj : ∀ T : W.toAffine.Point, p • T = 0 → T ∈ e.range := by
    intro T hT
    obtain ⟨z, rfl⟩ := h_surj_hyp_32 T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← h_ne_zero_hyp_34, ← nsmul_eq_mul, map_nsmul]
      exact hT
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
    rw [AddMonoidHom.mem_range]
    refine ⟨![(n : ZMod p), ((-m : ℤ) : ZMod p)], ?_⟩
    change φ _ = φ z
    apply h_log_eq_hyp_18
    have hz' : z = ((n : ℂ) * Λ.ω₂ - ((-m : ℤ) : ℂ) * Λ.ω₁) / p := by
      rw [eq_div_iff h_lt_hyp_808]
      push_cast
      linear_combination -hmn
    rw [hz']
    exact (abelian_heights_iff_of_prime_zmod_lem Λ _ n (-m)).mpr ⟨rfl, rfl⟩
  exact ⟨Λ, e, hΛ, core_arithmetic_eq_of_has_deriv_lem, (injective_iff_map_eq_zero e).mpr det_exists_lem_30, hsurj,
    fun v core_arithmetic_eq_lem_15176 => h_step_hyp_52698 _ fun h => core_arithmetic_eq_lem_15176 (det_exists_lem_30 v ((h_ne_zero_hyp_34 _).mpr h))⟩

end Corollaries
