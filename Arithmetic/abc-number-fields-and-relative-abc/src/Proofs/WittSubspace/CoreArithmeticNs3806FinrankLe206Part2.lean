import Proofs.WittSubspace.WittSubspaceNs612LogLe1510Part2
import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184Part2
import Proofs.WittSubspace.WittSubspaceNs60FrobeniusWittSubspaceMem
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510Part2

noncomputable section
namespace Arithmetic2.Variants.CoreArithmeticNs3806
open NumberField Module Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open AbcStatement (ht)

namespace WittSubspaceNs678

variable {F : Type} [Field F] [NumberField F]

theorem finrank_le_lem_206 (F : Type) [Field F] [NumberField F] : 1 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := log_le_lem_1510 F
  unfold finrankLogDef_14
  nlinarith

theorem log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← WittSubspaceNs612.WittSubspaceNs50.WittSubspaceNs720.log_height_finrank_ne_zero_lem_8, ← WittSubspaceNs612.WittSubspaceNs50.WittSubspaceNs720.log_height_finrank_ne_zero_lem_8,
    ← WittSubspaceNs612.WittSubspaceNs50.WittSubspaceNs720.log_height_finrank_ne_zero_lem_8, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem finrank_ne_zero_lem_20 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← WittSubspaceNs612.WittSubspaceNs50.WittSubspaceNs720.log_height_finrank_ne_zero_lem_8, ← WittSubspaceNs612.WittSubspaceNs50.WittSubspaceNs720.log_height_finrank_ne_zero_lem_8] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem log_height_le_lem_150 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (log_height_le_lem_132 x y⁻¹).trans_eq (by rw [(WittSubspaceNs612.WittSubspaceNs50.log_height_eq_lem_8 F).1 y])

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 x y).1

theorem abs_le_lem_486 (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  induction n with
  | zero =>
    have h := ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, Arithmetic2.artinGaloisDef]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [polynomial_rings_le_lem_316 (x ^ n) x]

theorem card_sum_le_lem_26 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHeightFinrankDef_2 (g i) ≤ B) :
    logHeightFinrankDef_2 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, Arithmetic2.artinGaloisDef, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (logHeightFinrankDef_2 (g a)) (logHeightFinrankDef_2 (∑ i ∈ s, g i)) ≤ B + s.card :=
        max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem log_supp_eq_lem_4 {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem witt_subspace_le_lem_324 {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s)
    (he : 0 ≤ e)
    (matrix_linear_eq_zero_lem_1192 : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 matrix_linear_eq_zero_lem_1192 he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith

theorem inf_place_ne_zero_of_fin_place_lem (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem fin_place_log_ne_zero_of_inf_place_lem (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem fin_place_log_finite_lem_2 {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F}
    (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (log_height_le_lem_26 : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S,
        -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (log_supp_eq_lem_4 hU).toFinset ∪
      (log_supp_eq_lem_4 hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (log_supp_eq_lem_4 (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have h_supp_hyp_8 : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have h_supp_hyp_2 : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (log_supp_eq_lem_4 (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ h_supp_hyp_2,
    finsum_eq_sum_of_support_subset _ h_supp_hyp_8]
  have matrix_linear_exists_lem_288 : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := log_height_le_lem_26 w
    have hU' := inf_place_ne_zero_of_fin_place_lem w hU
    have hn' := inf_place_ne_zero_of_fin_place_lem w (hn (b w))
    have hβ' := inf_place_ne_zero_of_fin_place_lem w (hβ (b w))
    have h_ne_zero_hyp_1552 := inf_place_ne_zero_of_fin_place_lem w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow,
      Real.log_mul hβ'.ne' h_ne_zero_hyp_1552.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw =>
          (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => matrix_linear_exists_lem_288 w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem artin_galois_le_lem_2796 {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hE : 1 ≤ E)
    (h_le_hyp_12090 : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J +
        ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h_step_hyp_4904 : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have h_le_hyp_9114 : (1 : ℝ) ≤ A + 2 := by linarith
  have matrix_linear_exists_of_surj_lem : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have h_step_hyp_59336 : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := witt_subspace_le_lem_324 hA hA' hp hps hk matrix_linear_exists_of_surj_lem hc hcc
  have log_sum_prod_exists_lem := witt_subspace_le_lem_324 hA hA' hp hps zero_le_one h1s zero_le_one h_step_hyp_59336
  have abelian_heights_eq_lem_2914 := witt_subspace_le_lem_324 zero_le_one h_le_hyp_9114 hp hps zero_le_one h1s hc hcc
  have val_fld_1812 := witt_subspace_le_lem_324 zero_le_one h_le_hyp_9114 hp hps hp hps zero_le_one h_step_hyp_59336
  have val_fld_5106 := witt_subspace_le_lem_324 zero_le_one h_le_hyp_9114 hp hps hp hps hc hcc
  have val_fld_2816 := witt_subspace_le_lem_324 zero_le_one h_le_hyp_9114 hp hps zero_le_one h1s zero_le_one h_step_hyp_59336
  have val_fld_4138 := witt_subspace_le_lem_324 zero_le_one h_le_hyp_9114 zero_le_one h1s zero_le_one h1s zero_le_one h_step_hyp_59336
  have val_fld_5732 := witt_subspace_le_lem_324 zero_le_one h_le_hyp_9114 hk matrix_linear_exists_of_surj_lem zero_le_one h1s hc hcc
  rw [← hK] at m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 val_fld_5732
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left h_le_hyp_12090 (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left h_le_hyp_12090 (by positivity)
  have matrix_linear_eq_lem_9940 : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have matrix_linear_eq_lem_662 : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left h_le_hyp_12090 (by positivity)
  have matrix_linear_eq_lem_8308 : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have mvpolyPolyDef_950 := mul_le_mul_of_nonneg_right m1 h_lt_hyp_1466
  have core_arithmetic_eq_lem_9840 := mul_le_mul_of_nonneg_right log_sum_prod_exists_lem h_lt_hyp_1466
  have prop_fld_68 := mul_le_mul_of_nonneg_right abelian_heights_eq_lem_2914 h_lt_hyp_1466
  have prop_fld_1064 := mul_le_mul_of_nonneg_right val_fld_1812 h_lt_hyp_1466
  have h_eq_hyp_8928 := mul_le_mul_of_nonneg_right val_fld_5106 h_lt_hyp_1466
  have h_eq_hyp_8372 := mul_le_mul_of_nonneg_right val_fld_2816 h_lt_hyp_1466
  have h_eq_hyp_5620 := mul_le_mul_of_nonneg_right val_fld_4138 h_lt_hyp_1466
  have h_eq_hyp_2750 := mul_le_mul_of_nonneg_right val_fld_5732 h_lt_hyp_1466
  have f2 := mul_le_mul_of_nonneg_right log_sum_prod_exists_lem h_step_hyp_4904
  have linear_recurrence_iff_lem_14 := mul_le_mul_of_nonneg_right val_fld_2816 h_step_hyp_4904
  have matrix_linear_eq_zero_lem_944 := mul_le_mul_of_nonneg_right val_fld_4138 h_step_hyp_4904
  have g2 : A * 1 * 1 * 1 ≤ K := witt_subspace_le_lem_324 hA hA' zero_le_one h1s zero_le_one h1s zero_le_one h_step_hyp_59336
  have h_eq_hyp_9582 := mul_le_mul_of_nonneg_right g2 h_step_hyp_4904
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end WittSubspaceNs678

open WittSubspaceNs678 in
theorem witt_subspace_eq_lem_392 : WittSubspaceNs678 := by
  classical
  intro hden hdom h_step_hyp_57348 ζ φ _ _ A C F _ _ J z β a b matrix_eq_zero_lem_168 hz hβ hzb hza
  have val_fld_2826 := finrank_le_lem_206 F
  have hJ1 : 1 ≤ J := val_fld_2826.trans matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have h_compact_hyp_6 : C ≤ max C 0 := le_max_left _ _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have deriv_card_coeff_prop_lem : ∀ f i, ht (z f i) ≤ max C 0 * J :=
      fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right h_compact_hyp_6 h_lt_hyp_1466)
  have h_step_hyp_61750 : ∀ f, ht (β f) ≤ max C 0 * J :=
      fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h_compact_hyp_6 h_lt_hyp_1466)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have h_sum_hyp_166 : ∀ f, ∑ i, ht (z f i) + 2 * finrankLogDef_14 F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => deriv_card_coeff_prop_lem f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w h_step_hyp_41738 h_step_hyp_29862 h_eq_hyp_6202 using fun f => hden F ζ (z f) ν (h_sum_hyp_166 f)
  have core_arithmetic_le_lem_1142 : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (h_step_hyp_41738 f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, h_step_hyp_26274⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have h_sum_hyp_128 : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 :=
      fun f => div_ne_zero (pow_ne_zero _ (core_arithmetic_le_lem_1142 f true)) (hβ f).1
  have h_le_hyp_6660 : Θ ≠ 0 := by
    intro h0
    have h := h_step_hyp_26274 v₀ (a v₀)
    rw [h_sum_hyp_128, h0, map_zero] at h
    exact (fin_place_log_ne_zero_of_inf_place_lem v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, h_le_hyp_6554, prop_fld_1538, h_step_hyp_50320, hlist, h_step_hyp_49394, h_step_hyp_20648⟩ :=
    h_step_hyp_57348 F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have h_ne_zero_hyp_1588 : (U : F) ≠ 0 := fun h => h_le_hyp_6554 (by exact_mod_cast h)
  obtain ⟨h_step_hyp_23374, h_lt_hyp_968⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have h_sum_hyp_344 : ∑ f, ht ((β f)⁻¹) + 2 * finrankLogDef_14 F ≤ h_step_hyp_23374 := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((WittSubspaceNs612.WittSubspaceNs50.log_height_eq_lem_8 F).1 (β f)).trans_le (h_step_hyp_61750 f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [h_lt_hyp_968]; nlinarith
  obtain ⟨D, q, h_step_hyp_14018, -, -⟩ := hden F φ (fun f => (β f)⁻¹) h_step_hyp_23374 h_sum_hyp_344
  have hD0 : (D true : F) ≠ 0 := fun h => (h_step_hyp_14018 true).1 (by exact_mod_cast h)
  have h_step_hyp_52294 : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((h_step_hyp_14018 true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have h_le_hyp_7532 : 0 ≤ (Fintype.card φ + 2 : ℝ) * finrankLogDef_14 F + A * ν + h_step_hyp_23374 := by
    have : 0 ≤ h_step_hyp_23374 := by rw [h_lt_hyp_968]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ finrankLogDef_14 F := by linarith
    positivity
  have h_step_hyp_33926 : logHeightFinrankDef_2 (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * finrankLogDef_14 F + A * ν + h_step_hyp_23374) + Fintype.card φ := by
    have h := card_sum_le_lem_26 Finset.univ (fun f => y f * n f true ^ A * q true f) h_le_hyp_7532 fun f _ => by
      have h1 := polynomial_rings_le_lem_316 (y f * n f true ^ A) (q true f)
      have h2 := polynomial_rings_le_lem_316 (y f) (n f true ^ A)
      have h3 := abs_le_lem_486 (n f true) A
      have h4 : (A : ℝ) * logHeightFinrankDef_2 (n f true) ≤ A * ν :=
          mul_le_mul_of_nonneg_left (h_step_hyp_41738 f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((h_step_hyp_14018 true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have h_le_hyp_9314 : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * finrankLogDef_14 F + A * ν + h_step_hyp_23374 + Fintype.card φ) +
      h_step_hyp_23374 := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [h_step_hyp_52294]; field_simp
    rw [hq]
    have h1 := log_height_le_lem_150 ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := Arithmetic2.V.WittSubspaceNs60.witt_subspace_le_lem_990 (∑ f, y f * n f true ^ A * q true f)
    have h3 := Arithmetic2.V.WittSubspaceNs60.witt_subspace_le_lem_990 (D true)
    linarith [(h_step_hyp_14018 true).2.1]
  have h_step_hyp_10380 : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := log_height_le_lem_150 ((n f false : F) ^ A) (β f * Θ)
    have h2 := log_height_le_lem_132 (β f) Θ
    rw [finrank_ne_zero_lem_20] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((Arithmetic2.V.WittSubspaceNs60.witt_subspace_le_lem_990 _).trans (h_step_hyp_41738 f false).2.1) (Nat.cast_nonneg A)
    linarith [h_step_hyp_61750 f]
  have h_sum_hyp_56 : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * finrankLogDef_14 F ≤
      Fintype.card φ * (A * ν + max C 0 * J +
          (((Fintype.card φ + 2 : ℝ) * finrankLogDef_14 F + A * ν + h_step_hyp_23374 +
        Fintype.card φ) + h_step_hyp_23374)) + (Fintype.card φ + 5) * finrankLogDef_14 F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤
          A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * finrankLogDef_14 F +
        A * ν + h_step_hyp_23374 + Fintype.card φ) + h_step_hyp_23374) by linarith [h_step_hyp_10380 f, h_le_hyp_9314])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, h_mvpoly_poly_eq_hyp_2, val_fld_1100, h_card_le_hyp_196⟩ := artin_galois_le_lem_2796 (Nat.cast_nonneg A)
      (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 val_fld_2826 matrix_eq_zero_lem_168
  have val_fld_532 : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (cardDef_66 ζ φ A C : ℝ) := by
    unfold cardDef_66
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have h_le_hyp_5224 := mul_le_mul_of_nonneg_right val_fld_532 h_lt_hyp_1466
  have h_step_hyp_62672 := mul_le_mul_of_nonneg_right val_fld_532 (by linarith : (0 : ℝ) ≤ finrankLogDef_14 F)
  have h_mem_hyp_3592 : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), logHeightFinrankDef_2 x ≤ cardDef_66 ζ φ A C * J :=
      fun x hx => by
    have h := hlist x hx
    rw [hν, h_lt_hyp_968] at h_sum_hyp_56
    linarith
  have h_le_hyp_12830 := h_mem_hyp_3592 U List.mem_cons_self
  have h_eq_hyp_1384 := h_mem_hyp_3592 μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h_step_hyp_45870 : ∀ f, logHeightFinrankDef_2 (g f) ≤ cardDef_66 ζ φ A C * J := fun f => h_mem_hyp_3592 (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) :=
      fun v => by
    have h := h_step_hyp_26274 v (a v)
    rw [h_sum_hyp_128] at h
    have h_eq_hyp_8556 := fin_place_log_ne_zero_of_inf_place_lem v (core_arithmetic_le_lem_1142 (a v) true)
    have h_eq_hyp_9166 := fin_place_log_ne_zero_of_inf_place_lem v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) h_eq_hyp_9166.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (h_step_hyp_29862 (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_inf_place_finrank_hyp : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F,
      v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248] at h
    linarith
  have h_finrank_eq_hyp_34 := fin_place_log_finite_lem_2 A (finrank ℚ F * (2 * finrankLogDef_14 F)) b h_ne_zero_hyp_1588 h_le_hyp_6660 (fun f => core_arithmetic_le_lem_1142 f false)
    (fun f => (hβ f).1) (fun w => h_step_hyp_20648 w (b w))
    (fun f S hS => h_eq_hyp_6202 f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have h_eq_hyp_6392 := WittSubspaceNs612.WittSubspaceNs50.witt_subspace_eq_lem_1144 F (U : F) h_ne_zero_hyp_1588
  have h_step_hyp_51752 := WittSubspaceNs612.WittSubspaceNs50.witt_subspace_eq_lem_1144 F Θ h_le_hyp_6660
  have combinatorics_graph_ne_zero_lem_98 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 U U).2.2.2.2.2.2.2.1 h_le_hyp_6554
  have h_eq_hyp_322 : Arithmetic2.V.infPlaceFinPlaceDef_2 β a b ≤ Arithmetic2.artinGaloisDef
      (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * finrankLogDef_14 F := by
    unfold Arithmetic2.V.infPlaceFinPlaceDef_2
    linarith
  have h_finrank_le_hyp_20 : Arithmetic2.V.infPlaceFinPlaceDef_2 β a b / finrank ℚ F ≤
      Arithmetic2.artinGaloisDef (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * finrankLogDef_14 F := by
    rw [div_le_iff₀ core_arithmetic_exists_lem_828]
    have e : Arithmetic2.artinGaloisDef (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = Arithmetic2.artinGaloisDef (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ core_arithmetic_exists_lem_828.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * finrankLogDef_14 F, fun f s => h_step_hyp_41738 f s,
    fun f => ⟨hy f, h_step_hyp_45870 f⟩, ?_, ?_, h_le_hyp_6554, h_le_hyp_12830, prop_fld_1538, ?_, h_eq_hyp_1384, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact h_le_hyp_6660
  · rw [← hΘ, h_step_hyp_49394]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f,
        (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, h_le_hyp_6660]
    rw [← h]; ring
  · unfold Arithmetic2.AllDegreesForm.logNorm
    linarith

end Arithmetic2.Variants.CoreArithmeticNs3806
