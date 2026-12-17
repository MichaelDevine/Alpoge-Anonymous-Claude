import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.Derivation.DerivationMvpolyMatrixLe3

noncomputable section
namespace aux_sym_5167.AuxNs2703
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416

namespace AuxNs514

theorem aux_lem_531 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x : K} (hx : x ∈ z.A) (n : ℕ) :
    z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, AuxNs1303.aux_lem_319]
  | succ n ih => rw [pow_succ, pow_succ, AuxNs1303.aux_lem_585 z (pow_mem hx n) hx, ih]

theorem aux_sym_63 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := AuxNs1303.aux_lem_585 z hx hx'
  rw [mul_inv_cancel₀ h0, AuxNs1303.aux_lem_319] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section Norms
variable (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
include hPL

theorem norm_eq_lem_7 : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem norm_eq_lem_5 (x : F) (n : ℕ) : w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_eq_lem_7 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

theorem aux_le_lem_3638 {ι : Type} (x : ι → F) : normDef_23 w x ≤ w.aux_sym_4393 := by
  unfold normDef_23
  split_ifs
  · exact le_rfl
  · exact ((hPL F).2.1 w 1 1).2.2.1

end Norms

theorem log_le_lem_438 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (aux_sym_5952 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have aux_sym_8200 : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have h_step_35628 : 0 < J := by
    rcases aux_sym_5952.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at aux_sym_8200
      exact absurd aux_sym_8200 (lt_irrefl 0)
  have h_step_24058 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at aux_sym_8200
      exact absurd aux_sym_8200 (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have aux_sym_5417 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' aux_sym_8200.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_step_24058.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at aux_sym_5417
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have aux_sym_8999 : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_step_24058
          exact absurd h_step_24058 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log aux_sym_8999 hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have aux_sym_6653 : (0 : ℝ) < den := by linarith
  have h_step_50404 : 0 ≤ Real.log B := Real.log_nonneg hB
  have h_step_33835 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have h_step_7688 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right aux_sym_6653).1 h_step_7688
  linarith

end AuxNs514

open AuxNs514 in
theorem aux_lem_10408 : AuxNs514 := by
  intro hPL h_step_18731 h_step_44540 F _ _ 𝒢 a L s r Φ t φ κ c h j w N h_step_14730 hfin hcard hreg ht hφ hκ h_step_10693 h_step_37330 hw
  classical
  obtain ⟨hm, aux_sym_7917, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have h_step_25479 : ∀ f, 𝒢.aux_sym_8954 2 L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.aux_sym_8954 2 (L + 1) f⁻¹ := fun f hf =>
    (h_step_18731 F 𝒢 a 2 L).2.2.2.2.1 f h_step_14730 hf
  obtain ⟨⟨l₀, hl₀⟩, h_step_50015⟩ := h_step_37330
  have : Nonempty (Fin r) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (𝒢.z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_step_1986 : 0 < w.norm (𝒢.z.val (j l₀)) := hpos _ ((h_step_25479 _ (hreg _ (h_step_10693 l₀).2)).1 hl₀)
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, AuxNs1303.aux_sym_290, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  have h_step_22019 : (⨆ l', w.norm (𝒢.z.val (j l'))) = w.norm (𝒢.z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (𝒢.z.val (j l'))) (Set.finite_range _).bddAbove l)
  let β := {x : 𝒢.K // x ∈ Φ ∧ ∃ (u : Fin 𝒢.s → 𝒢.K) (i : Fin r),
    x = (κ / (φ * j l)) ^ c.den * h i ^ c.num * aux_sym_7846 𝒢.D u ^ c.den ∧ (∀ e, u e ∈ Φ) ∧ aux_sym_7846 𝒢.D u ∈ Φ}
  haveI := hfin.to_subtype
  have hinj : Function.Injective fun x : β => (⟨x.1, x.2.1⟩ : Φ) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun p : Φ => (p : 𝒢.K)) hxy
    simpa using this
  haveI : Finite β := Finite.of_injective _ hinj
  letI : Fintype β := Fintype.ofFinite β
  have hβ : Fintype.card β ≤ Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ hinj
  obtain ⟨⟨bv, h_step_53089, u, i, rfl, h_step_6169, h_step_6407⟩, aux_sym_989, hle⟩ := h_step_44540 F (Fin s) β 𝒢 a L t (fun x : β => x.1) h_step_14730
    (by rw [Fintype.card_fin]; omega) (fun i => hreg _ (ht i)) (fun x => hreg _ x.2.1)
    (fun O hO => by
      obtain ⟨u, i, hu, aux_sym_5952, hb, aux_sym_6589⟩ := h_step_50015 l hjl O hO
      exact ⟨⟨_, hb, u, i, rfl, hu, aux_sym_5952⟩, aux_sym_6589⟩) w N hw
  have hden := c.den_pos
  have h_step_35628 : aux_sym_7846 𝒢.D u ≠ 0 := fun h0 => aux_sym_989 (by simp only; rw [h0, zero_pow hden.ne', mul_zero])
  have h_step_1004 : φ ≠ 0 := fun h0 => aux_sym_989 (by simp only; rw [h0, zero_mul, div_zero, zero_pow hden.ne', zero_mul, zero_mul])
  have h_step_18868 : κ ≠ 0 := fun h0 => aux_sym_989 (by simp only; rw [h0, zero_div, zero_pow hden.ne', zero_mul, zero_mul])
  have hA : ∀ f ∈ Φ, f ∈ 𝒢.z.A := fun f hf => (hreg f hf).1
  have h_step_5317 : φ⁻¹ ∈ 𝒢.z.A := ((h_step_25479 φ (hreg φ hφ)).2).1
  have hji : (j l)⁻¹ ∈ 𝒢.z.A := ((h_step_25479 _ (hreg _ (h_step_10693 l).2)).2).1
  have h_step_18673 := hA κ hκ
  have hφA := hA φ hφ
  have h_step_14430 := hA _ (h_step_10693 l).2
  have aux_sym_1977 := hA _ (h_step_10693 i).1
  have h_step_46070 := hA _ h_step_6407
  have hq : κ / (φ * j l) = κ * φ⁻¹ * (j l)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  have h_step_290 : κ * φ⁻¹ * (j l)⁻¹ ∈ 𝒢.z.A := mul_mem (mul_mem h_step_18673 h_step_5317) hji
  have hbv : 𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * aux_sym_7846 𝒢.D u ^ c.den) =
      (𝒢.z.val κ / 𝒢.z.val φ * (𝒢.z.val (j l))⁻¹) ^ c.den * 𝒢.z.val (h i) ^ c.num *
        𝒢.z.val (aux_sym_7846 𝒢.D u) ^ c.den := by
    rw [hq, AuxNs1303.aux_lem_585 _ (mul_mem (pow_mem h_step_290 _) (pow_mem aux_sym_1977 _)) (pow_mem h_step_46070 _),
      AuxNs1303.aux_lem_585 _ (pow_mem h_step_290 _) (pow_mem aux_sym_1977 _), AuxNs514.aux_lem_531 _ h_step_290,
      AuxNs514.aux_lem_531 _ aux_sym_1977, AuxNs514.aux_lem_531 _ h_step_46070,
      AuxNs1303.aux_lem_585 _ (mul_mem h_step_18673 h_step_5317) hji, AuxNs1303.aux_lem_585 _ h_step_18673 h_step_5317,
      AuxNs514.aux_sym_63 _ hφA h_step_5317 h_step_1004, AuxNs514.aux_sym_63 _ h_step_14430 hji hjl, div_eq_mul_inv]
  have aux_sym_9715 : w.norm (𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * aux_sym_7846 𝒢.D u ^ c.den)) =
      (w.norm (𝒢.z.val κ / 𝒢.z.val φ) * (w.norm (𝒢.z.val (j l)))⁻¹) ^ c.den * w.norm (𝒢.z.val (h i)) ^ c.num *
        w.norm (𝒢.z.val (aux_sym_7846 𝒢.D u)) ^ c.den := by
    rw [hbv, (hm w _ _).1, (hm w _ _).1, AuxNs514.norm_eq_lem_5 hPL, AuxNs514.norm_eq_lem_5 hPL,
      AuxNs514.norm_eq_lem_5 hPL, (hm w _ _).1,
      (hm w (𝒢.z.val (j l)) (𝒢.z.val (j l))).2.1]
  have hle' := hle
  simp only at hle'
  rw [aux_sym_9715] at hle'
  have h_step_34571 := (h_step_25479 κ (hreg κ hκ)).1 h_step_18868
  have h_step_5731 := (h_step_25479 φ (hreg φ hφ)).1 h_step_1004
  have h_step_9721 := (h_step_25479 _ (hreg _ (h_step_10693 l).2)).1 hjl
  have hH : w.norm (𝒢.z.val (h i)) ≤ ⨆ i', w.norm (𝒢.z.val (h i')) :=
    le_ciSup (f := fun i' => w.norm (𝒢.z.val (h i'))) (Set.finite_range _).bddAbove i
  have key := AuxNs514.log_le_lem_438 (hpos _ (div_ne_zero h_step_34571 h_step_5731)) (hpos _ h_step_9721) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (aux_sym_7917 w _ 1).1 hden hle'
  have hch := AuxNs514.aux_le_lem_3638 hPL w (𝒢.z.val ∘ u)
  refine ⟨u, h_step_6169, h_step_35628, ?_⟩
  rw [h_step_22019, NNRat.cast_def]
  linarith

end aux_sym_5167.AuxNs2703
