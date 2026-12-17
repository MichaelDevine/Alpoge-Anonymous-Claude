import Proofs.IntermediateField.IntermediateFieldMatrixFinrank9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe12
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleLe3
import Proofs.MvPolynomial.MvpolyMatrixDet191
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T.H
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 aux_sym_9078.aux_sym_7320.T IntermediateField
theorem aux_lem_5311 (base : aux_sym_4729.aux_sym_10314.auxDef_369) (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (g1 : auxDef_7294) (ht : aux_sym_4729.aux_sym_10314.aux_sym_6091) : aux_sym_7303.AuxNs4110 := fun g => by
  obtain ⟨c, hc, aux_sym_3555⟩ := aux_sym_3555 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, aux_sym_1112, g1⟩ := g1 g
  obtain ⟨C, en⟩ := aux_le_lem_9580 g hc
  obtain ⟨κ, cs⟩ := submodule_le_lem_27 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', aux_sym_8421⟩ := aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_sym_8421 aux_lem_15994 (aux_sym_3693 aux_lem_18853 base (aux_decl_247 aux_lem_18853)) (aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067) g M c 𝒯 b hM
  have aux_sym_2279 : IsIntegral ℚ _ := ((aux_lem_5273 hM).isIntegral (by positivity)).tower_top
  have aux_sym_1371 := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 (aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_decl_229 (aux_lem_5273 hM) (by positivity))
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ +
    (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)),
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : AuxNs196 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : AuxNs196 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : AuxNs196 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : aux_sym_4373 N τ V := ⟨hτ, fun k => ⟨show _ = _ from aux_eq_lem_6066 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [aux_eq_lem_6066]
      exact (aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 (hA k).symm).trans (aux_eq_lem_13430 _ _))) _ hs).eq⟩
  have aux_sym_5049 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.aux_decl_297 (ι := Fin m × aux_sym_6975 g × aux_sym_6975 g) (C * (N + 1))
    (fun d (σ : aux_sym_3628 g) => aux_sym_4373 N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.aux_sym_1952 hp
  obtain ⟨k₁, aux_sym_5336, aux_sym_5555⟩ := aux_sym_8421 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ aux_sym_1112 dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := aux_sym_3555 τ' mk.tgt
    obtain ⟨u', -, aux_sym_1850⟩ := (AuxNs6879.aux_sym_5002 aux_lem_18853 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.aux_sym_79 mk.tgt aux_sym_1850 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.aux_sym_307 (AuxNs6879.aux_sym_5002 aux_lem_18853) mk
    obtain ⟨V'', p''⟩ := p'.aux_sym_79 r.1 (fun n _ => (aux_sym_539 γ n).1) (fun n _ => ⟨1, (aux_sym_539 γ n).2.1⟩) fun φ h =>
      ⟨_, aux_sym_4629 γ mk.tgt h, fun n _ => (aux_sym_539 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := aux_sym_3555 τ hτ
  obtain ⟨N', n1, aux_sym_6544⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨aux_sym_4629 γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [trace_eq_lem_59, trace_eq_lem_59, aux_eq_lem_16149 fun n _ => aux_eq_lem_2623 (aux_sym_539 γ n).2.1 (aux_sym_539 γ n).1 ((aux_sym_539 γ n).2.2 _) ((aux_sym_539 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.aux_lem_84 γ * V l - V l * T.aux_lem_84 γ * V k + aux_sym_5049 k l) * γ⁻¹.1) (by
      rw [T.aux_eq_lem_16387 aux_lem_15994 γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (matrixDef_73 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_73 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (aux_eq_lem_13430 _ _).trans (congrArg (· * _) (aux_eq_lem_13430 _ _))⟩)
  replace n1 := (aux_sym_10718 aux_lem_15994 aux_lem_27086 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := aux_lem_15994 g
  rw [l1, l1, ← ((aux_sym_3490 _ (aux_sym_1247 γ).1).2 τ hτ).2.2 _ (aux_sym_1247 γ⁻¹).1, ← T.aux_sym_2869, T.aux_lem_84, aux_eq_lem_9282, (aux_sym_2187 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, aux_sym_9368, -⟩ := ht τ k₁ N' aux_sym_5336 n1
  · refine ⟨Function.ne_iff.2 (aux_ne_zero_lem_848 b hτ), s, s0, fun i => ?_⟩
    have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
    have aux_sym_9368 : (2 : ℝ) ≤ N + 2 := by linarith
    have aux_sym_6360 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    have x1 := one_le_two.trans aux_sym_9368
    suffices h : (Module.finrank ℚ k₁ : ℝ) * (3 * (N + 2) ^ κ) ≤ (N + 2) ^ (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)) from
      aux_sym_7303.P.aux_sym_377 (i := aux_sym_5336.2.1) (W.aux_sym_3091.mono (hs i).2 ((T.up aux_sym_9368 (by positivity) ((mul_le_mul_of_nonneg_left y2 (Nat.cast_nonneg _)).trans h) _).trans
        (pow_le_pow_right₀ x1 le_self_add))) (hs i).1 (((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
          linarith [one_le_pow₀ (n := κ) x1])).trans h).trans ((pow_le_pow_right₀ x1 le_add_self).trans
            ((aux_sym_7303.aux_sym_8114 _).trans (sub_le_self _ zero_le_one))))
    refine le_trans ?_ (aux_decl_80 _ _ aux_sym_9368)
    have aux_sym_2778 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (aux_decl_80 (2 * C + 1) 1 aux_sym_9368) _)
    refine (mul_le_mul (Nat.cast_le.2 aux_sym_5555) le_rfl (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_2778 C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel aux_sym_5049 hs
    have le := aux_sym_9368.trans (((aux_lem_29848 g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
end aux_sym_6671.aux_sym_10278.T.H
