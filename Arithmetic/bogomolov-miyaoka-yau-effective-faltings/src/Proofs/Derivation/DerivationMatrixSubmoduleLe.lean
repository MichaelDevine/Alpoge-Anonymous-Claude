module
public import Proofs.Derivation.DerivationMatrixSubmodule2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

private theorem aux_le_lem_6346 (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2

private theorem aux_le_lem_5509 {a b k l : ℕ} (hab : a ≤ b) (aux_sym_8910 : k ≤ l) : aux_sym_4185 a k ≤ aux_sym_4185 b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) aux_sym_8910

private theorem aux_lt_lem_312 (a k : ℕ) : 0 < aux_sym_4185 a k := by
  unfold aux_sym_4185
  exact pow_pos (by omega) k

private theorem aux_le_lem_10469 {a k : ℕ} (hk : 0 < k) : a ≤ aux_sym_4185 a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _

private theorem aux_lem_33159 {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]

private theorem of_derivation_lem_67 {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.auxDef_13995 f v u G) : 𝒢.auxDef_13995 f v u G' := by
  unfold Germ.auxDef_13995 AuxNs6593 at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩

theorem aux_sym_5637 : auxDef_10324 := by
  intro h_step_53597 h_step_42683 h_step_3579 h_step_54912 h_step_35076 h_step_15660 𝒢 s a k X L J ι _ f hs hk hka h_step_21980 aux_sym_4697 h_step_23585
  obtain ⟨hM, -⟩ := h_step_54912
  have hsa : 𝒢.s ≤ a := h_step_21980.1
  have h_step_4123 : a ≤ L := h_step_21980.2.1
  have hL : 0 < L := h_step_21980.2.2.1
  have hX : 2 ≤ X := h_step_21980.2.2.2.1
  have h_step_25470 : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have h_step_32326 : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have h_step_12389 : up s (up s a) ≤ auxDef_4738 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have h_step_21554 : auxDef_4738 s (up s (up s a)) ≤ auxDef_4738 s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have h_step_49771 : 0 < aux_sym_199 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have h_step_38727 : aux_sym_199 s (up s a) ≤ aux_sym_199 s (up s (up s a)) := (hM s s _ _ le_rfl h_step_32326).2.2.2.2.2
  have h_step_30308 : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have h_step_7159 : aux_sym_4185 (up s a) 10 ≤ aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 :=
    aux_le_lem_5509 (h_step_32326.trans (h_step_12389.trans h_step_21554)) (by norm_num)
  have h_step_42964 : aux_sym_199 (s + 1) a =
      (aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 * aux_sym_199 s (up s (up s a))) ^ (2 * s + 6) := by
    rw [aux_sym_199]
  have hcpos : 0 < aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 := aux_lt_lem_312 _ _
  have h_step_31164 : aux_sym_4185 (up s a) 10 ≤ aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 * aux_sym_199 s (up s (up s a)) :=
    calc aux_sym_4185 (up s a) 10 ≤ aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 := h_step_7159
      _ ≤ aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 * aux_sym_199 s (up s (up s a)) := Nat.le_mul_of_pos_right _ h_step_49771
  have h_step_37211 : aux_sym_199 s (up s a) ≤ aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 * aux_sym_199 s (up s (up s a)) :=
    calc aux_sym_199 s (up s a) ≤ aux_sym_199 s (up s (up s a)) := h_step_38727
      _ ≤ aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 * aux_sym_199 s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 * aux_sym_199 s (up s (up s a)) := Nat.mul_pos hcpos h_step_49771
  generalize hA : aux_sym_4185 (auxDef_4738 s (up s (up s a)) ^ 4) 13 * aux_sym_199 s (up s (up s a)) = A at h_step_42964 h_step_31164 h_step_37211 hA1
  have h_step_43564 : up s a ≤ A := (aux_le_lem_10469 (by norm_num)).trans h_step_31164
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have h_step_26449 : up s a ≤ A ^ 3 * L :=
    h_step_43564.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have h_step_27253 : 𝒢.aux_decl_607 a X L (aux_sym_199 (s + 1) a * L) J := h_step_21980
  have h_step_37347 := (h_step_3579 ℚ 𝒢 a X L).2.2.2.2.2.2 _ J h_step_27253
  have h_step_13092 : 𝒢.aux_decl_607 (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (h_step_37347.2 (up s a) (A ^ 3 * L) _ (hsa.trans h_step_25470) h_step_26449 (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [h_step_42964, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have h_step_26873 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(h_step_3579 ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_41498 := (h_step_3579 ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have h_step_45874 : 𝒢.submoduleLinIndepDef_5 a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨aux_sym_4697.1.1, fun l => ⟨(h_step_3579 ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (aux_sym_4697.1.2 l).1,
      (aux_sym_4697.1.2 l).2⟩⟩, aux_sym_4697.2⟩, h_step_23585, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => h_step_26873 _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact h_step_41498.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact h_step_41498.1.2 x i
      · exact x.elim
  have hQ : 𝒢.auxDef_13995 f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.aux_sym_6674 (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = matrixDef_95 ι := Matrix.ext fun e _ => e.elim
    unfold Germ.auxDef_13995
    rw [hrows]
    exact (h_step_53597.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h_step_29992 := h_step_37347.1
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_35628 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) h_step_29992
  have aux_sym_5406 : 4 * a ^ 2 ≤ 2 ^ size (aux_sym_199 (s + 1) a * L) := by
    have h_step_42010 : 0 < aux_sym_199 (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have h_step_23104 : a ≤ aux_sym_199 (s + 1) a * L := h_step_4123.trans (Nat.le_mul_of_pos_left _ h_step_42010)
    have h2 : a ≤ 2 ^ (aux_sym_199 (s + 1) a * L) := h_step_23104.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (aux_le_lem_6346 a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have h_step_5574 : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h_step_19400 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have aux_sym_5417 : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ h_step_17142]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) h_step_5574 (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (aux_sym_199 (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast aux_sym_5406) h_step_19400 (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := h_step_29992
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with h_step_35466
  have aux_sym_9449 : 0 ≤ J / k := div_nonneg h_step_35628 h_step_17142.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [h_step_35466, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact aux_lem_33159 hs0 aux_sym_9449 aux_sym_5417
  have h_step_24673 : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) aux_sym_9449
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) aux_sym_9449
    linarith only [h1, h2, hΛ]
  have h_step_51039 : -J ≤ Λ := by linarith only [h_step_24673, h_step_35628]
  rcases h_step_42683 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 𝒢.D f) (Real.exp (-Λ)) (fun l => (aux_sym_4697.1.2 l).2) h_step_23585
    (Real.exp_pos _) with h_step_2522 | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', h_step_51448, h_step_56064, h_step_14020⟩ :=
      h_step_35076 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka h_step_30308 h_step_31164 h_step_13092 h_step_45874 le_rfl hQ
        h_step_51039 h_step_2522
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := h_step_51448.1
    have h_step_159 : up s a ≤ L' := h_step_51448.2.1
    have hL' : 0 < L' := h_step_51448.2.2.1
    have h_step_39207 : 𝒢'.aux_decl_607 (up s a) X' L' (aux_sym_199 s (up s a) * L') J :=
      (((h_step_3579 ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J h_step_51448).2 (up s a) L' _ hs' h_step_159 hL').1
        (Nat.mul_le_mul_right _ h_step_37211)
    refine h_step_15660 s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans h_step_25470) h_step_39207
      h_step_56064 (of_derivation_lem_67 ?_ h_step_14020)
    rw [min_eq_left (le_mul_of_one_le_left h_step_24673 hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [h_step_35466]
    ring

end aux_sym_5167.V.AuxNs1303
