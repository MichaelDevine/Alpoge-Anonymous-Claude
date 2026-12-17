import Proofs.General.AuxLemmas912
import Proofs.Derivation.DerivationMvpolyLaurentEq2
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq2
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent2
import Proofs.Derivation.DerivationMvpolyPowerSeriesMem

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)


namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyLaurentNs9
open AuxNs3968 MvpolyPowerSeriesNs4

variable {R : Type} [CommRing R]

private lemma coeff_eq_of_laurent_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma laurent_mem_lem_2 {f : R⸨X⸩} (hf : f ∈ powerSeriesLaurentSubalgebraDef R) :
    LaurentSeries.derivative R f ∈ powerSeriesLaurentSubalgebraDef R := by
  rw [coeff_iff_of_laurent_lem_5] at hf ⊢
  intro n hn
  rw [coeff_eq_of_laurent_lem]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, mul_zero]
  · rw [h, Int.cast_zero, zero_mul]

private lemma coeff_lem_2 {a b : R⸨X⸩} (ha : a ∈ powerSeriesLaurentSubalgebraDef R) (hb : b ∈ powerSeriesLaurentSubalgebraDef R) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  have h := congrArg (fun f : R⸨X⸩ => f.coeff 0)
    (AuxNs3344.AuxNs1996.DerivationMvpolyNs41.laurent_lem a b)
  simp only [HahnSeries.coeff_add] at h
  rw [coeff_eq_of_laurent_lem_5 (laurent_mem_lem_2 ha) hb, coeff_eq_of_laurent_lem_5 ha (laurent_mem_lem_2 hb),
    coeff_eq_of_laurent_lem, coeff_eq_of_laurent_lem, coeff_eq_of_laurent_lem] at h
  simpa using h

private lemma aux_eq_lem_2552 {A : Type} [CommRing A] (a b : Fin 3 → A) (l : Fin 3) :
    (a ⨯₃ b) l = a (l + 1) * b (l + 2) - a (l + 2) * b (l + 1) := by
  fin_cases l <;> simp [cross_apply]

private lemma aeval_lem_22 {A : Type} [CommRing A] [Algebra R A] {σ : Type}
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (u : A) (v : σ → A) :
    aeval (fun j => u * v j) P = u ^ n * aeval v P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ j ∈ d.support, d j = n := by
    rw [← aux_sym_8921, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]
  ring

private lemma mvpoly_coeff_of_laurent_lem {G : AuxNs781 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : laurentDef_15 G x X ρ) (l : Fin 3) :
    x (l + 1) * (X (l + 2)).coeff 1 - x (l + 2) * (X (l + 1)).coeff 1 =
      ρ.coeff 0 * aeval x (pderiv l G) := by
  have hX : ∀ j, X j ∈ powerSeriesLaurentSubalgebraDef R := fun j => coeff_iff_of_laurent_lem_5.2 (h.2.1 j).2
  have hρ : ρ ∈ powerSeriesLaurentSubalgebraDef R := coeff_iff_of_laurent_lem_5.2 h.2.2.1
  have h1 := congrArg (fun f : R⸨X⸩ => f.coeff 0) (congrFun h.2.2.2.2 l)
  simp only [aux_eq_lem_2552, Pi.smul_apply, smul_eq_mul, aux_sym_5438, HahnSeries.coeff_sub] at h1
  rw [coeff_eq_of_laurent_lem_5 (hX _) (laurent_mem_lem_2 (hX _)),
    coeff_eq_of_laurent_lem_5 (hX _) (laurent_mem_lem_2 (hX _)),
    coeff_eq_of_laurent_lem_5 hρ (aeval_mem_of_mvpoly_laurent_lem _ _ hX), coeff_aeval_eq_of_mvpoly_lem_15 _ _ hX,
    coeff_eq_of_laurent_lem, coeff_eq_of_laurent_lem] at h1
  have hx : (fun j => (X j).coeff 0) = x := funext fun j => (h.2.1 j).1
  rw [hx, (h.2.1 _).1, (h.2.1 _).1] at h1
  rw [show aeval x (pderiv l G) = eval x (pderiv l G) from rfl]
  simpa using h1

private lemma aux_lem_29538 (hR : IsField R) {δ : ℕ} {G : AuxNs781 R} (hG : G.IsHomogeneous δ)
    {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : laurentDef_15 G x X ρ) (i : Fin 3) (hi : x i ≠ 0) :
    ∃ Y : Fin 3 → R⸨X⸩, (∀ j, Y j ∈ powerSeriesLaurentSubalgebraDef R ∧ (Y j).coeff 0 = x j) ∧
      Y i = algebraMap R R⸨X⸩ (x i) ∧ aeval Y G = 0 ∧ aux_decl_46 Y = aux_decl_46 X ∧
      ∀ l, x (l + 1) * (Y (l + 2)).coeff 1 - x (l + 2) * (Y (l + 1)).coeff 1 =
        ρ.coeff 0 * aeval x (pderiv l G) := by
  let _ : Field R := hR.toField
  have hX : ∀ j, X j ∈ powerSeriesLaurentSubalgebraDef R := fun j => coeff_iff_of_laurent_lem_5.2 (h.2.1 j).2
  obtain ⟨z, hz, h_step_48588⟩ := eq_of_laurent_coeff_lem_3 (hX i)
    (by rw [(h.2.1 i).1]; exact isUnit_iff_ne_zero.2 hi)
  have hc : ∀ a : R, (algebraMap R R⸨X⸩ a).coeff 0 = a := fun a => by
    rw [laurent_alg_hom_eq_lem_28]; simp
  have hxz : x i * z.coeff 0 = 1 := by
    have := congrArg (fun f : R⸨X⸩ => f.coeff 0) h_step_48588
    simp only [coeff_eq_of_laurent_lem_5 (hX i) hz, (h.2.1 i).1] at this
    simpa using this
  set u := algebraMap R R⸨X⸩ (x i) * z with h_step_24134
  have hu : u ∈ powerSeriesLaurentSubalgebraDef R := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hz
  have hu0 : u.coeff 0 = 1 := by
    rw [h_step_24134, coeff_eq_of_laurent_lem_5 (Subalgebra.algebraMap_mem _ _) hz, hc, hxz]
  have huX : ∀ j, (u * X j).coeff 0 = (X j).coeff 0 := fun j => by
    rw [coeff_eq_of_laurent_lem_5 hu (hX j), hu0, one_mul]
  have hunit : IsUnit u := by
    refine IsUnit.of_mul_eq_one (X i * algebraMap R R⸨X⸩ (x i)⁻¹) ?_
    calc u * (X i * algebraMap R R⸨X⸩ (x i)⁻¹)
        = algebraMap R R⸨X⸩ (x i * (x i)⁻¹) * (X i * z) := by rw [h_step_24134, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hi, map_one, h_step_48588, one_mul]
  refine ⟨fun j => u * X j, fun j => ⟨Subalgebra.mul_mem _ hu (hX j), by rw [huX, (h.2.1 j).1]⟩,
    ?_, ?_, MvpolyLaurentNs15.eq_of_laurent_coeff_lem X u hunit huX, fun l => ?_⟩
  · simp only [h_step_24134]
    rw [mul_assoc, mul_comm z, h_step_48588, mul_one]
  · rw [aeval_lem_22 hG, h.1, mul_zero]
  · simp only
    rw [coeff_lem_2 hu (hX _), coeff_lem_2 hu (hX _), hu0, (h.2.1 _).1, (h.2.1 _).1,
      ← mvpoly_coeff_of_laurent_lem h l]
    ring

private lemma laurent_alg_hom_eq_of_mvpoly_lem (cells : AuxNs3968.AuxNs204.AuxNs66) {G : AuxNs781 R} {x : Fin 3 → R}
    {Y Y' : Fin 3 → R⸨X⸩} {i j k : Fin 3} (hl : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k)
    (hik : i ≠ k) (hY : ∀ l, Y l ∈ powerSeriesLaurentSubalgebraDef R ∧ (Y l).coeff 0 = x l)
    (hY' : ∀ l, Y' l ∈ powerSeriesLaurentSubalgebraDef R ∧ (Y' l).coeff 0 = x l)
    (h_step_23325 : Y i = algebraMap R R⸨X⸩ (x i)) (h_step_2169 : Y' i = algebraMap R R⸨X⸩ (x i))
    (h_step_50571 : aeval Y G = 0) (h_step_44432 : aeval Y' G = 0) (hj : IsUnit ((Y j).coeff 1))
    (hj' : IsUnit ((Y' j).coeff 1)) (hk : IsUnit (aeval x (pderiv k G))) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), auxDef_8378 μ Φ ∧ (fun l => Φ (Y l)) = Y' := by
  have hc : ∀ (a : R) (n : ℤ), (algebraMap R R⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
    intro a n
    rw [laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  have param : ∀ Z : Fin 3 → R⸨X⸩, (∀ l, Z l ∈ powerSeriesLaurentSubalgebraDef R ∧ (Z l).coeff 0 = x l) →
      IsUnit ((Z j).coeff 1) → ∃ (μ : Rˣ) (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), auxDef_8378 μ Ψ ∧
        Ψ (single 1 1) = Z j - algebraMap R R⸨X⸩ (x j) := by
    intro Z aux_sym_5944 h_step_18074
    obtain ⟨Ψ, ⟨hΨ, h_step_11151⟩, -⟩ := cells.aux_sym_10313.aux_sym_2214 R h_step_18074.unit (Z j - algebraMap R R⸨X⸩ (x j))
      (by rw [HahnSeries.coeff_sub, hc]; simp) (fun n hn => by
        rw [HahnSeries.coeff_sub, hc]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
        · rw [coeff_iff_of_laurent_lem_5.1 (aux_sym_5944 j).1 n h]; simp [h.ne]
        · rw [(aux_sym_5944 j).2]; simp)
    exact ⟨_, Ψ, hΨ, h_step_11151⟩
  obtain ⟨μ, Ψ, hΨ, h_step_11151⟩ := param Y hY hj
  obtain ⟨μ', h_step_17131, h_step_44832, h_step_21143⟩ := param Y' hY' hj'
  have aux_sym_8186 := cells.aux_sym_10313.aux_sym_7914 R
  have hsymm := ((aux_sym_8186.2 μ).2 Ψ hΨ).1
  have hΦ := ((aux_sym_8186.2 μ⁻¹).2 Ψ.symm hsymm).2.1 μ' h_step_17131 h_step_44832
  set Φ := Ψ.symm.trans h_step_17131 with h_step_48962
  have h_step_3591 : ∀ a : R, Φ (algebraMap R R⸨X⸩ a) = algebraMap R R⸨X⸩ a := fun a => Φ.commutes a
  have h_step_39899 : Φ (Y j) = Y' j := by
    have e : Y j = (Y j - algebraMap R R⸨X⸩ (x j)) + algebraMap R R⸨X⸩ (x j) := by ring
    rw [e, map_add, h_step_3591, ← h_step_11151, h_step_48962, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, h_step_21143]
    ring
  have h_step_18790 : Φ (Y i) = Y' i := by rw [h_step_23325, h_step_3591, h_step_2169]
  have h_step_50368 : ∀ l, Φ (Y l) ∈ powerSeriesLaurentSubalgebraDef R ∧ (Φ (Y l)).coeff 0 = x l := fun l => by
    have := hΦ 0 (Y l) (coeff_iff_of_laurent_lem_5.1 (hY l).1)
    refine ⟨coeff_iff_of_laurent_lem_5.2 this.1, ?_⟩
    rw [this.2, zpow_zero, Units.val_one, one_mul, (hY l).2]
  refine ⟨_, Φ, hΦ, DerivationMvpolyNs23.eq_of_mvpoly_aeval_lem_5 G _ Y' k (fun l => (h_step_50368 l).1)
    (fun l => (hY' l).1) (fun l hl' => ?_) (by rw [(h_step_50368 k).2, (hY' k).2]) ?_ h_step_44432 ?_⟩
  · rcases hl l with rfl | rfl | rfl
    · exact h_step_18790
    · exact h_step_39899
    · exact absurd rfl hl'
  · have := comp_aeval_apply (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (f := Y) G
    rw [h_step_50571, map_zero] at this
    exact this.symm
  · rw [coeff_aeval_eq_of_mvpoly_lem_15 _ _ (fun l => (h_step_50368 l).1)]
    have : (fun l => (Φ (Y l)).coeff 0) = x := funext fun l => (h_step_50368 l).2
    rw [this]
    exact hk

private lemma aux_eq_lem_13137 (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

private lemma aux_ne_lem_182 (i : Fin 3) :
    (∀ l, l = i ∨ l = i + 1 ∨ l = i + 2) ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 ∧ i ≠ i + 1 := by
  fin_cases i <;> decide

theorem laurent_alg_hom_eq_lem_38 (cells : AuxNs3968.AuxNs204.AuxNs66) (hR : IsField R) {δ : ℕ} {G : AuxNs781 R}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → R} {X X' : Fin 3 → R⸨X⸩} {ρ ρ' : R⸨X⸩}
    (hX : laurentDef_15 G x X ρ) (hX' : laurentDef_15 G x X' ρ') (hx : x ≠ 0) (hg : aux_sym_5438 G x ≠ 0) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), auxDef_8378 μ Φ ∧
      (aux_decl_46 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = aux_decl_46 X' := by
  let _ : Field R := hR.toField
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨Y, hY, h_step_23325, h_step_50571, h_step_55352, h_step_43800⟩ := aux_lem_29538 hR hG hX i hi
  obtain ⟨Y', hY', h_step_2169, h_step_44432, h_step_12813, h_step_29230⟩ := aux_lem_29538 hR hG hX' i hi
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_eq_lem_13137 i
  obtain ⟨hl, h12, h_step_32407, aux_sym_3145⟩ := aux_ne_lem_182 i
  suffices ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), auxDef_8378 μ Φ ∧ (fun l => Φ (Y l)) = Y' by
    obtain ⟨μ, Φ, hΦ, h_step_27100⟩ := this
    have aux_sym_5060 := MvpolyLaurentNs15.laurent_alg_hom_eq_of_coeff_lem_2 Y Φ (fun l => by
      have := hΦ 0 (Y l) (coeff_iff_of_laurent_lem_5.1 (hY l).1)
      rw [this.2, zpow_zero, Units.val_one, one_mul])
    refine ⟨μ, Φ, hΦ, ?_⟩
    rw [← h_step_55352, aux_sym_5060, ← h_step_12813]
    exact congrArg aux_decl_46 h_step_27100
  have rel : ∀ (Z : Fin 3 → R⸨X⸩) (r : R), Z i = algebraMap R R⸨X⸩ (x i) →
      (∀ l, x (l + 1) * (Z (l + 2)).coeff 1 - x (l + 2) * (Z (l + 1)).coeff 1 =
        r * aeval x (pderiv l G)) →
      -(x i * (Z (i + 2)).coeff 1) = r * aeval x (pderiv (i + 1) G) ∧
        x i * (Z (i + 1)).coeff 1 = r * aeval x (pderiv (i + 2) G) ∧
        r * (x i * aeval x (pderiv i G) + x (i + 1) * aeval x (pderiv (i + 1) G) +
          x (i + 2) * aeval x (pderiv (i + 2) G)) = 0 := by
    intro Z r aux_sym_5944 hZc
    have hci : (Z i).coeff 1 = 0 := by rw [aux_sym_5944, laurent_alg_hom_eq_lem_28]; simp
    have a := hZc (i + 1)
    have b := hZc (i + 2)
    have c := hZc i
    rw [e1, e2, hci] at a
    rw [aux_sym_7858, aux_sym_755, hci] at b
    refine ⟨by linear_combination a, by linear_combination b, ?_⟩
    linear_combination (-x i) * c + (-x (i + 1)) * a + (-x (i + 2)) * b
  have h_step_22640 : ρ.coeff 0 ≠ 0 := hX.2.2.2.1.ne_zero
  have h_step_26751 : ρ'.coeff 0 ≠ 0 := hX'.2.2.2.1.ne_zero
  obtain ⟨a, b, d⟩ := rel Y _ h_step_23325 h_step_43800
  obtain ⟨a', b', -⟩ := rel Y' _ h_step_2169 h_step_29230
  have h_step_16954 := (mul_eq_zero.1 d).resolve_left h_step_22640
  by_cases h2 : aeval x (pderiv (i + 2) G) = 0
  · have h1 : aeval x (pderiv (i + 1) G) ≠ 0 := by
      intro h1
      apply hg
      have h0 : aeval x (pderiv i G) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at h_step_16954
        exact (mul_eq_zero.1 h_step_16954).resolve_left hi
      funext l
      rcases hl l with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    refine laurent_alg_hom_eq_of_mvpoly_lem cells (i := i) (j := i + 2) (k := i + 1)
      (fun l => by rcases hl l with h | h | h <;> simp [h]) h12.symm aux_sym_3145 hY hY' h_step_23325 h_step_2169 h_step_50571 h_step_44432
      (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 h1)
    · rw [hc, mul_zero, neg_zero] at a
      exact mul_ne_zero h_step_22640 h1 a.symm
    · rw [hc, mul_zero, neg_zero] at a'
      exact mul_ne_zero h_step_26751 h1 a'.symm
  · refine laurent_alg_hom_eq_of_mvpoly_lem cells (i := i) (j := i + 1) (k := i + 2) hl h12 h_step_32407 hY hY' h_step_23325 h_step_2169
      h_step_50571 h_step_44432 (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_)
      (isUnit_iff_ne_zero.2 h2)
    · rw [hc, mul_zero] at b
      exact mul_ne_zero h_step_22640 h2 b.symm
    · rw [hc, mul_zero] at b'
      exact mul_ne_zero h_step_26751 h2 b'.symm

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyLaurentNs9
