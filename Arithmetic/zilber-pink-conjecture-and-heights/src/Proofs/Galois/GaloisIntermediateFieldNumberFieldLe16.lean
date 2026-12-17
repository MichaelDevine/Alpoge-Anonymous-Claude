import Proofs.Complex.DetComplexLe
import Proofs.Padic.PadicMatrixSubmodule3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace107
import Proofs.NumberField.NumberFieldPolyFinrank32
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq31
import Proofs.Matrix.MatrixDetFinrank25
import Proofs.Polynomial.PolyMatrixSubmoduleIff5

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.E
open Pointwise
theorem aux_le_lem_2516 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {c : ℕ} (_ : c ≤ aux_sym_6930) : ∃ e ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_13440 c e := ⟨2 * c + 2 * ((c + 1).factorial * 2 ^ c) * c, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun P X hX h0 h => by
  classical
  obtain ⟨y', p, b⟩ := h _ (Nat.find_spec h0)
  refine ⟨_, Nat.find_spec h0, ?_⟩
  replace b := (Nat.cast_le.2 (Nat.find_min' h0 p)).trans b
  generalize Nat.find h0 = y at b
  have h_step_43083 := Real.log_natCast_nonneg y
  have aux_sym_8729 : 1 ≤ X := by linarith
  rcases le_total (Real.log y) X with l | l
  · refine b.trans ((pow_le_pow_left₀ (by linarith) (show _ ≤ X ^ 2 by nlinarith) c).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ aux_sym_8729 le_self_add
  have aux_sym_3129 : (0 : ℝ) < y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith))
  have e := Real.pow_div_factorial_le_exp _ h_step_43083 (c + 1)
  rw [Real.exp_log aux_sym_3129, div_le_iff₀ (by positivity)] at e
  have aux_sym_6691 : (y : ℝ) ≤ (2 * Real.log y) ^ c := b.trans (pow_le_pow_left₀ (by linarith) (by linarith) c)
  have k : Real.log y ≤ ((c + 1).factorial * 2 ^ c : ℕ) := le_of_mul_le_mul_left (a := Real.log y ^ c) (by
    rw [← pow_succ]
    refine e.trans ((mul_le_mul_of_nonneg_right aux_sym_6691 (by positivity)).trans_eq ?_)
    push_cast
    ring) (pow_pos (by linarith) c)
  generalize (c + 1).factorial * 2 ^ c = K at k ⊢
  have aux_sym_5555 : 2 * Real.log y ≤ X ^ (2 * K) :=
    calc _ ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by norm_num) hX _
  refine aux_sym_6691.trans ((pow_le_pow_left₀ (by linarith) aux_sym_5555 c).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ aux_sym_8729 le_add_self⟩
end aux_sym_6671.E
namespace aux_sym_6671.aux_sym_6929.aux_sym_1633
open NumberField Finset
open Module (finrank)
open E (AuxStruct297)
open aux_sym_2639.aux_sym_1633 (ring_hom_complex_eq_lem_27)
theorem aux_lem_29847 (d : ℕ) : ∃ c ≤ (d.factorial + d * d) * 2, aux_sym_4729.AuxNs4961.auxDef_4725 d c := ⟨(d.factorial + d * d) * 2, le_rfl, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_940 m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => aux_sym_5555 (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := ring_hom_complex_eq_lem_27 (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (finrank_le_of_submodule_lem_2 (T := T d) (fun z _ => m (aux_sym_5336.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end aux_sym_6671.aux_sym_6929.aux_sym_1633
namespace aux_sym_6671.E.AuxNs712
open Polynomial
open W (aux_sym_1830)
open aux_sym_7836 (AuxNs5604)
theorem aux_le_lem_7967 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (S : aux_sym_10109) (D : AuxStruct54) (_ : (S.C D).r 3 ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_2140 S D c := ⟨(S.C D).r 3 + 4, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun y k η ⟨hy, fd, _, _⟩ ⟨aux_sym_5940, s, s0, hs⟩ => by
  choose N aux_sym_3759 b hN using fun i => aux_sym_62 (hs i).1 (hs i).2 aux_sym_5940
  have aux_sym_5355 := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => aux_sym_3759 i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (aux_sym_3759 i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (aux_sym_5355.ne y hy)
  have aux_sym_6544 : aux_sym_7836.aux_sym_225 (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, aux_sym_4469, hT⟩ := aux_sym_5355.aux_sym_4076 y hy
  refine ⟨hy, ⟨T, aux_sym_4469, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, aux_sym_6544, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := aux_sym_3266 v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := aux_sym_369 v u (d'.trans_le (min_le_right _ _))
  have aux_sym_3389 := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ aux_sym_3389 q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.aux_sym_2268 _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩
end aux_sym_6671.E.AuxNs712
namespace aux_sym_6671.E.AuxNs712
open Polynomial NumberField Module
open W (aux_sym_1830)
theorem aux_le_lem_9097 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (S : aux_sym_10109) (D : AuxStruct54) (az : aux_sym_4729.aux_sym_1701 aux_sym_6930 ((S.C D).ζ 3)) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D c := by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, cl, m0, hm⟩ := aux_sym_4729.AuxNs4961.aux_ne_zero_lem_908 az
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  replace cl : c ≤ aux_sym_4729.A 2 aux_sym_6930 := cl.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨c + 7, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun y k η ⟨hy, fd, aux_sym_10749, rk⟩ ⟨aux_sym_5940, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, aux_sym_3759, e, hw, -⟩ := aux_sym_2804 (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have aux_sym_6643 : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 aux_sym_3759 (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, aux_sym_1830 (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.aux_sym_3091.mono (W.aux_sym_3091.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) aux_sym_10749
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have aux_sym_9404 : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ aux_sym_6643 ▸ div_mem (aux_sym_9404 i) (aux_sym_9404 i')⟩,
    ⟨p0, _, aux_sym_6643, fun i => ⟨aux_sym_9404 i, hb i⟩⟩, (finrank_le_of_submodule_lem_2 (submodule_lem (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.aux_sym_3091.mono hm (le_add_of_nonneg_left p0)
    · exact W.aux_sym_3091.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have aux_sym_1183 : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have aux_sym_6438 : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two aux_sym_1183 c)
    have aux_sym_6135 : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have aux_sym_1912 : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two aux_sym_1183 3
    have aux_sym_10581 : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at aux_sym_6438 aux_sym_6135
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end aux_sym_6671.E.AuxNs712
namespace aux_sym_6671.aux_sym_3065
open NumberField Module
open E (AuxStruct297 aux_sym_8136)
open Cardinal
theorem aux_le_lem_6368 (c₁ e : ℕ) : ∃ C ≤ 4 ^ (2 * c₁ + e + 3), 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have h_step_11716 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_step_504 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, ht ▸ le_rfl, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC
theorem aux_le_lem_5807 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (h_step_34840 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_963 c) (h_step_37381 : AuxNs2424.auxDef_6416) (hD : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10167 c) (hR : _root_.aux_sym_9078.aux_sym_6091.auxDef_3853) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_648 c := by
  classical
  obtain ⟨c₁, _, hc₁⟩ := h_step_34840
  obtain ⟨c₂, _, hc₂⟩ := hD
  obtain ⟨C, h_step_8670, aux_sym_6041, hCA⟩ := aux_le_lem_6368 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, h_step_8670.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, h_step_47642⟩ := hO
  have aux_sym_11025 : NumberField k := ⟨⟩
  obtain ⟨L, aux_sym_6271⟩ := iff_of_subgroup_lem_11 k N
  have h_step_48183 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((aux_sym_6271 y).1 hy).2 σ hσ
  have h_step_53199 : L ≤ intermediateFieldComplexDef k := fun y hy => ((aux_sym_6271 y).1 hy).1
  have h_step_34942 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_step_53199).toLinearMap
      fun a b h => (IntermediateField.inclusion h_step_53199).toRingHom.injective h
  have h_step_25519 : NumberField L := ⟨⟩
  have h_step_10567 : N ≤ aux_sym_2949 L := fun σ hσ => (mem_fixingSubgroup_iff aux_sym_5908).2 fun y hy => h_step_48183 σ hσ y hy
  have aux_sym_6804 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le h_step_47642
    rw [finrank_eq_of_number_field_lem_2 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_step_10567
    rw [finrank_eq_of_number_field_lem_2 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_6804) this
  have h_step_48531 : ∀ (σ : aux_sym_5908) (x : ℂ), x ∈ intermediateFieldComplexDef k → σ x ∈ intermediateFieldComplexDef k := fun σ x hx =>
    (complex_eq_lem_690 k σ ⟨x, hx⟩) ▸ (algHomDef_232 k σ ⟨x, hx⟩).2
  have h_step_44041 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_step_42628, hfix⟩ := (aux_sym_6271 x).1 hx
    refine (aux_sym_6271 _).2 ⟨h_step_48531 _ _ h_step_42628, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let aux_sym_1453 : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, h_step_44041 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : aux_sym_5908))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : aux_sym_5908) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : aux_sym_5908))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : aux_sym_5908) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := aux_sym_1453.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_step_36334 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let aux_sym_9700 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_step_32517 : NumberField aux_sym_9700 := ⟨⟩
  have h_step_50758 : IsGalois aux_sym_9700 L := galois_intermediate_field_of_alg_hom_lem _
  let σ : L ≃ₐ[aux_sym_9700] L := intermediateFieldAlgHomSubgroupDef σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_step_25804, h_step_6008⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have h_step_2071 : ∀ b, b ∈ h_step_25804 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_step_6008, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_step_25804, b := ⟨_, rfl⟩
  have aux_sym_6653 : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_step_25804, b := Finset.prod_pos fun b hb => ((h_step_2071 b).1 hb).2.1
  have h_step_23892 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr aux_sym_6653) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_step_34589, aux_sym_7917⟩ := hc₁ aux_sym_9700 L σ r' h_step_23892
  have h_step_44639 : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_step_25804, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_step_44639)
  obtain ⟨v, h_step_12434, aux_sym_6589, -, -⟩ := h_step_37381 aux_sym_9700 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_step_34589
  have hρ : τ⁻¹ * v.σ ∈ N := mem_of_subgroup_lem_12 k N h_step_47642 _ fun x h_step_42628 hfix => by
    have hxL : x ∈ L := (aux_sym_6271 x).2 ⟨h_step_42628, hfix⟩
    have e' : v.σ x = τ x := (aux_sym_6589 ⟨x, hxL⟩).trans (h_step_36334 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_step_5122 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨h_step_20519, h_step_45010, -⟩ := hℓ
    refine ⟨h_step_20519, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, aux_sym_8036⟩ := hR L ℓ h_step_20519 (Int.natCast_dvd.2 h_step_45010)
    exact aux_sym_8036 (h_step_48183 σ' (hU ℓ O σ' h_step_20519 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have h_step_11788 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_step_5122 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (h_step_11788 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 h_step_11788)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have h_step_37280 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_step_31396 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h_step_43442 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_step_35506 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h_step_46586 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_42921 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans h_step_43442) hS0 (by positivity)
  have h_step_38942 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_step_30970 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_step_25804, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_step_25804, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have aux_sym_6544 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have aux_sym_1186 : ∀ b ∈ h_step_25804, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((h_step_2071 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 aux_sym_6544) (Finset.prod_ne_zero_iff.2 aux_sym_1186), Real.log_mul n1 aux_sym_6544,
      Real.log_prod aux_sym_1186]
  have h_step_37358 : ∑ b ∈ h_step_25804, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_step_25804, Real.log b ≤ ∑ b ∈ h_step_25804, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((h_step_2071 b).1 hb).2.1) ((h_step_2071 b).1 hb).2.2
      _ = h_step_25804.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_6008 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_step_35506)
  have h_step_14678 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_step_17933 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_step_50473 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left h_step_46586 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_step_35506) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left h_step_50473 (Nat.cast_nonneg _)
  have h_step_42392 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_step_30970]
    push_cast
    nlinarith
  have h_step_37485 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := aux_sym_7917
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ h_step_37485 h_step_42392 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_step_12434, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_step_25804, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((h_step_2071 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩
end aux_sym_6671.aux_sym_3065
namespace aux_sym_6671.aux_sym_3065
open Matrix LieModule LieAlgebra aux_sym_6671.L
open aux_sym_6929 (aux_sym_10453 AuxNs2394)
open aux_sym_2639 (aux_sym_6650 aux_sym_9307)
open LieAlgebra.IsKilling
theorem aux_le_lem_1425 (n : ℕ) : ∃ c ≤ n ^ n, aux_sym_4729.AuxNs4961.auxDef_2133 n c := by
  exact ⟨n ^ n, le_rfl, fun L e 𝔰 _ hs hc => ⟨AuxNs406.fin hs hc, AuxNs406.aux_sym_4779 hs hc, AuxNs406.aux_decl_369 hs hc⟩⟩
end aux_sym_6671.aux_sym_3065
namespace aux_sym_6671.aux_sym_3065
open Matrix
theorem aux_lem_25563 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_5615 : auxDef_11148) (D : AuxStruct54) (aux_sym_10448 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_11365 D c) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_12718 D c := by
  obtain ⟨c, _, hc⟩ := aux_sym_10448
  refine ⟨((c + 1) * c + 1) * c + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun y U t B h h_step_37784 => ?_⟩
  have r := aux_eq_zero_lem_1430 aux_sym_10256 aux_sym_5655 aux_sym_5615 y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, aux_eq_zero_lem_1791 aux_sym_5615 y U t B h h_step_37784⟩, aux_le_lem_8852 aux_sym_5655 aux_sym_5615 c hc y U t B h, r.2.1, r.2.2⟩
end aux_sym_6671.aux_sym_3065
