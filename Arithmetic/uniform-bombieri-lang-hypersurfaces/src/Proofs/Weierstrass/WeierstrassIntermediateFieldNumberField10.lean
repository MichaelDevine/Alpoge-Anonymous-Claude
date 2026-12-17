import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank5
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank8
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe10
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField2
import Proofs.Weierstrass.WeierstrassPolyAlgHom2
import Proofs.General.AuxLemmas550
import Proofs.General.AuxLemmas547
import Proofs.NumberField.NumberFieldValuationFinrankEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly22
import Proofs.General.AuxLemmas557
import Proofs.General.AuxLemmas452

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.AuxNs6310.WeierstrassIntermediateFieldNs4

open aux_sym_8266 aux_sym_8266.F aux_sym_8266.G NumberField IsDedekindDomain

def weierstrassNumberFieldFinrankDef_36 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], numberFieldFinrankDef_59 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
      AuxNs1802 W N T → aux_sym_2312 A B (Module.finrank ℚ K) ^ aux_sym_5336 < N → ∀ fr : Frame W,
        fr.H ≤ (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) * (Core.aux_sym_2850 (aux_sym_2312 A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem aux_lem_4031 (h_step_33338 : weierstrassNumberFieldFinrankDef_18) (h_step_47486 : G.numberFieldFinrankRingHomDef_30) (h_step_27543 : G.numberFieldFinrankIdealDef_23) (aux_sym_2568 : weierstrassNumberFieldLogDef) (aux_sym_4641 : weierstrassNumberFieldFinrankDef_11) :
    weierstrassNumberFieldFinrankDef_36 := by
  intro A B hA K _ _ hU W _ N T h_step_55044 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := aux_le_lem_10062 hA B hd
  have h_step_7190 : 0 < N := h_step_55044.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
  have hK0 : fr.aux_sym_5451 ≠ 0 := fun h => WeierstrassIntermediateFieldNs2.aux_ne_zero_lem_569 fr (congrArg Subtype.val h)
  have hK1 : fr.aux_sym_5451 ≠ 1 := fun h => WeierstrassIntermediateFieldNs2.aux_ne_lem_26 fr (congrArg Subtype.val h)
  let aux_sym_7933 : auxDef_1251 fr.aux_sym_5451 := ⟨fr.aux_sym_5451, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_step_44196 : aux_sym_7933 ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have aux_sym_3145 : aux_sym_7933 ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have h_step_34630 : Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) ≤ Module.finrank ℚ (aux_sym_7328 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (auxDef_1251 fr.aux_sym_5451).val.toLinearMap) Subtype.val_injective
  have hd' := h_step_33338 K W
  have h_step_40779 := hU (auxDef_1251 fr.aux_sym_5451) (h_step_34630.trans hd') aux_sym_7933 h_step_44196 aux_sym_3145
  clear hU
  generalize h_step_4589 : aux_sym_2312 A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_33788 := WeierstrassIntermediateFieldNs2.log_le_lem_471 h_step_7190
  have hM : (1 : ℝ) ≤ (Core.aux_sym_2850 k : ℝ) := by
    have : 1 ≤ Core.aux_sym_2850 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = aux_decl_372 fr.lam + 1 := rfl
  have hh := IntermediateFieldNumberFieldNs21.aux_le_lem_7207 fr.lam
  have aux_sym_8602 : aux_decl_372 aux_sym_7933 = aux_decl_372 fr.lam := by
    have a := aux_lem_33105 (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W) (algebraMap (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W)) aux_sym_7933
    have b := aux_lem_33105 (aux_sym_7328 W) (AlgebraicClosure K) (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)) fr.aux_sym_5451
    have a' : aux_decl_372 fr.aux_sym_5451 = aux_decl_372 aux_sym_7933 := a
    have b' : aux_decl_372 fr.lam = aux_decl_372 fr.aux_sym_5451 := b
    exact (b'.trans a').symm
  rw [aux_sym_8602] at h_step_40779
  have aux_sym_1930 : 1 ≤ Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) := Module.finrank_pos
  have hfr := h_step_47486 (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W) (algebraMap (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W)) aux_sym_7933 h_step_44196 aux_sym_3145
  have hr0 := (h_step_27543 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933 h_step_44196 aux_sym_3145).1
  have hR := (h_step_27543 (aux_sym_7328 W) fr.aux_sym_5451 hK0 hK1).1
  have h_step_16127 := aux_sym_2568 K W N T h_step_55044 fr
  have h_step_48382 := aux_sym_4641 K W N T h_step_55044 fr k hk
  rw [hH] at h_step_16127 h_step_48382 ⊢
  have h_step_28823 : (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) * numberFieldFinrankLogDef_59 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933 ≤
      (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 := hfr
  generalize Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) = n0 at *
  generalize Module.finrank ℚ (aux_sym_7328 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_step_8984 : (1 : ℝ) ≤ n0 := by exact_mod_cast aux_sym_1930
  have h_step_3297 : (n0 : ℝ) ≤ d' := by exact_mod_cast h_step_34630
  have h_step_47154 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_step_48382 with h | h | h
  · have : (1 : ℝ) ≤ (Core.aux_sym_2850 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.aux_sym_2850 k : ℝ) ≤ (Core.aux_sym_2850 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_step_33788
    nlinarith
  · exfalso
    have h1 := WeierstrassIntermediateFieldNs2.aux_le_lem_6107 k hk
    have h2 : (16 * Core.aux_sym_2850 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.aux_sym_2850 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_step_11217 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_step_3297 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_step_47154 _
      have aux_sym_10146 : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← h_step_4589]; exact Nat.le_ceil _
      have aux_sym_10046 : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have aux_sym_4544 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 aux_sym_10046) (by linarith)
      have aux_sym_6327 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_step_43334 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_step_30106 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold aux_sym_5336; norm_num)) hN)
        exact_mod_cast this
      have h_step_47642 : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_step_30106 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 h_step_47642
    have aux_sym_7560 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h_step_42510 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_step_19245 : numberFieldFinrankLogDef_59 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933 ≤ (d' : ℝ) * numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 := by nlinarith
    have key := WeierstrassIntermediateFieldNs2.aux_le_lem_6559 (A * (n0 : ℝ) ^ B) d' k (Core.aux_sym_2850 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451) (numberFieldFinrankLogDef_59 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933)
      (numberFieldFinrankLogDef_31 (auxDef_1251 fr.aux_sym_5451)) (aux_decl_372 fr.lam) (by positivity) (by linarith) h_step_11217 hk' hM (by positivity) h_step_43334 aux_sym_7560 h_step_42510
      h_step_33788 hh hR h_step_19245 h_step_16127 h h_step_40779
    have : 0 ≤ aux_decl_372 fr.lam + 1 := by linarith
    linarith

theorem aux_lem_5875 (h_step_28428 : G.aux_sym_5196) (h_step_37854 : weierstrassNumberFieldFinrankDef_36) : weierstrassNumberFieldFinrankDef_70 := by
  intro A B hA K _ _ hU W _ N hS
  by_cases hN : N ≤ aux_sym_2312 A B (Module.finrank ℚ K) ^ aux_sym_5336
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := aux_le_lem_10062 hA B hd
    have h_step_7190 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have h_step_55044 : AuxNs1802 W N T := ⟨h_step_7190, hT, hσ⟩
    obtain ⟨fr⟩ := aux_lem_22676 K W
    have h1 := h_step_37854 A B hA K hU W N T h_step_55044 hN fr
    have hj := WeierstrassIntermediateFieldNs2.aux_eq_lem_175 fr
    have h2 := aux_lem_33105 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_step_28428 (AlgebraicClosure K) fr.lam (WeierstrassIntermediateFieldNs2.aux_ne_zero_lem_569 fr) (WeierstrassIntermediateFieldNs2.aux_ne_lem_26 fr)
    rw [← hj, h2] at h3
    exact WeierstrassIntermediateFieldNs2.le_of_log_lem_68 _ hk _ _ _ (WeierstrassIntermediateFieldNs2.log_le_lem_471 h_step_7190) h3 h1

theorem aux_lem_15210 (h0 : weierstrassNumberFieldFinrankDef_70) : weierstrassNumberFieldFinrankDef_24 := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N h_step_35176 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_step_34334 : (1024 : ℝ) ≤ (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast aux_le_lem_10062 hA B hd
  have hdk := IntermediateFieldNumberFieldNs21.aux_le_lem_8868 hA B (Module.finrank ℚ K)
  have h_step_15621 := hIE K W N h_step_35176 hS
  have h_step_44196 := h0 A B hA K hU W N hS
  generalize aux_sym_5336 = e at h_step_44196 ⊢
  set k : ℝ := (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have aux_sym_5406 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [aux_sym_5406]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_step_44196 with h1 | h2
  · have h_step_48525 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have aux_sym_5944 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have aux_sym_9222 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans aux_sym_9222
    have aux_sym_1266 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans aux_sym_5944
    have hZ2 := Real.self_le_rpow_of_one_le aux_sym_1266 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have aux_sym_514 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have aux_sym_8602 : 0 ≤ aux_decl_372 W.j := IntermediateFieldNumberFieldNs21.aux_le_lem_7207 _
    exact IntermediateFieldNumberFieldNs21.le_of_log_lem_23 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk aux_sym_8602 h2 h_step_15621

theorem aux_lem_19773 (hA : weierstrassNumberFieldFinrankDef_24) (hIE : auxDef_674) : weierstrassNumberFieldFinrankDef_66 := by
  intro A B hA1 K _ _ hU W _ N aux_sym_7610 hs
  exact hA A B auxDef_1228 auxDef_8749 hA1 (by unfold auxDef_1228; exact one_le_pow₀ (by norm_num)) (by unfold auxDef_8749; norm_num) hIE
    K hU W N aux_sym_7610 hs

end aux_sym_8266.AuxNs6310.WeierstrassIntermediateFieldNs4

namespace aux_sym_8266.AuxNs6310

theorem aux_lem_8829 : aux_sym_8266.weierstrassNumberFieldFinrankDef_70 :=
  WeierstrassIntermediateFieldNs4.aux_lem_5875 aux_sym_8266.G.aux_lem_9796
    (WeierstrassIntermediateFieldNs4.aux_lem_4031 aux_sym_8266.F.aux_lem_11698 aux_sym_8266.G.aux_lem_3061 aux_sym_8266.G.aux_lem_21193 aux_sym_8266.F.aux_lem_22730
      (aux_sym_8266.aux_sym_8946.aux_lem_13532 aux_sym_8266.F.aux_lem_18222))

theorem aux_lem_32879 : aux_sym_8266.weierstrassNumberFieldFinrankDef_24 := WeierstrassIntermediateFieldNs4.aux_lem_15210 aux_lem_8829

theorem aux_lem_22641 : aux_sym_8266.weierstrassNumberFieldFinrankDef_66 := WeierstrassIntermediateFieldNs4.aux_lem_19773 aux_lem_32879 aux_sym_8266.aux_sym_8946.aux_lem_12163

end aux_sym_8266.AuxNs6310
