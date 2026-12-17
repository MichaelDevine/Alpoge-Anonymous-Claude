module
public import Proofs.Derivation.DerivationMatrixSubmodule2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479

namespace AuxNs1771

lemma aux_lem_25807 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : AuxNs6593 x V U G) : AuxNs6593 x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩

lemma aux_le_lem_9428 {a b : ℕ} (k : ℕ) (h : a ≤ b) : aux_sym_4185 a k ≤ aux_sym_4185 b k :=
  Nat.pow_le_pow_left (by omega) k

lemma aux_le_lem_5617 {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.aux_decl_607 a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm

lemma aux_lem_8971 (h_step_3579 : derivationMvpolyLogDef) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.aux_decl_607 a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.aux_decl_607 a₁ X L₁ L₁' J :=
  (((h_step_3579 ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'

lemma of_derivation_lem_189 (h_step_3579 : derivationMvpolyLogDef) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (aux_sym_5952 : 0 ≤ J) (h : 𝒢.submoduleLinIndepDef_5 a X L J f v u) :
    𝒢.submoduleLinIndepDef_5 a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨h_step_41242, h_step_714⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.aux_sym_8954 X L g → 𝒢.aux_sym_8954 X L₂ g := fun g hg => (h_step_3579 ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨h_step_41242, fun b i => mono _ (h_step_714 b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) aux_sym_5952

lemma of_derivation_lem_187 (h_step_53597 : matrixDetDef_27) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.auxDef_13995 f v u G) : 𝒢.auxDef_13995 (Sum.elim f f') v u G :=
  h_step_53597.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.aux_sym_6674 v f) (𝒢.aux_sym_6674 u f)
    (𝒢.aux_sym_6674 v (Sum.elim f f')) (𝒢.aux_sym_6674 u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h

lemma lin_indep_lem_17 {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f).row) : LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h

lemma aux_le_lem_489 {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (aux_sym_5952 : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg aux_sym_5952 (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have aux_sym_2099 : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]

lemma aux_le_lem_3474 (n k : ℕ) {J : ℝ} (aux_sym_5952 : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg aux_sym_5952 (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht

end AuxNs1771

open AuxNs1771 in
theorem aux_sym_598 : AuxNs1771 := by
  intro h_step_53597 h_step_3579 h_step_54912 h_step_23315 h_step_19757 h_step_35076 n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka h_step_21980 h_step_45874 hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have aux_sym_5952 : 0 ≤ J := aux_le_lem_5617 h_step_21980
  have hs : 𝒢.s ≤ a := h_step_21980.1
  have h_step_14704 : 0 < L := h_step_21980.2.2.1
  have hX : 1 ≤ X := by have := h_step_21980.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := auxDef_4738 n b ^ 4
  have h_step_55599 : a ≤ a' := (h_step_54912.1 n n a a le_rfl le_rfl).1
  have h_step_19042 : a' ≤ b := (h_step_54912.1 n n a' a' le_rfl le_rfl).1
  have h_step_26809 : up r a ≤ a' := (h_step_54912.1 r n a a hrn le_rfl).2.1
  have h_step_29224 : up r a' ≤ b := (h_step_54912.1 r n a' a' hrn le_rfl).2.1
  have h_step_23559 : b ≤ S := (h_step_54912.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : auxDef_4738 r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (h_step_54912.1 r n a' b hrn h_step_19042).2.2.2.1 4
  have h_step_8699 : 0 < aux_sym_199 n b := (h_step_54912.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have h_step_30843 : a' ≤ S := h_step_19042.trans h_step_23559
  set L₁ := S * L with hL₁
  set L₂ := L₁ + aux_sym_4185 a' 7 with hL₂
  have h_step_17998 : S ≤ L₁ := Nat.le_mul_of_pos_right S h_step_14704
  have h_step_140 : S ≤ L₂ := h_step_17998.trans (Nat.le_add_right _ _)
  have h_step_34365 : 0 < L₁ := by omega
  have h_step_31592 : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := aux_sym_4185 S 13 * aux_sym_199 n b with hY
  set A := aux_sym_4185 b 10 * aux_sym_199 n b with hA
  have h_step_5457 : aux_sym_199 (n + 1) a = Y ^ (2 * n + 6) := rfl
  have h_step_7159 : ∀ j, aux_sym_4185 S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have h_step_46545 : aux_sym_4185 b 10 ≤ c ^ 10 := (aux_le_lem_9428 10 h_step_23559).trans (h_step_7159 10).le
  have h_step_15395 : aux_sym_4185 a' 7 ≤ c ^ 7 := (aux_le_lem_9428 7 h_step_30843).trans (h_step_7159 7).le
  have h_step_52638 : aux_sym_199 n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * aux_sym_199 n b := by rw [hY, h_step_7159]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have h_step_40752 : 1 ≤ c ^ 13 * aux_sym_199 n b := Nat.mul_pos (Nat.pow_pos hc1) h_step_8699
  have h_step_640 : c ^ 8 ≤ c ^ 13 * aux_sym_199 n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ h_step_8699)
  have h_step_44914 : aux_sym_4185 b 10 * aux_sym_199 n b ≤ c ^ 13 * aux_sym_199 n b :=
    Nat.mul_le_mul_right _ (h_step_46545.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have h_step_51914 : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : aux_sym_4185 a' 7 ≤ c ^ 7 * L := h_step_15395.trans (Nat.le_mul_of_pos_right _ h_step_14704)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have h_step_44003 : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * aux_sym_199 n b) ^ j * L ≤ aux_sym_199 (n + 1) a * L := fun j hj => by
    rw [h_step_5457]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_step_40752 hj)
  have h_step_41418 : 𝒢.aux_decl_607 a' X L₁ (L₁ + aux_sym_4185 a' 7) J := by
    refine aux_lem_8971 h_step_3579 h_step_21980 (hs.trans h_step_55599) (h_step_30843.trans h_step_17998) h_step_34365 ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := h_step_51914
      _ ≤ (c ^ 13 * aux_sym_199 n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact h_step_640)
      _ ≤ _ := h_step_44003 1 (by omega)
  have h_step_40788 : 𝒢.submoduleLinIndepDef_5 a X L₁ J f v u :=
    of_derivation_lem_189 h_step_3579 le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX aux_sym_5952 h_step_45874
  rcases h_step_23315 𝒢 a a' k X L₁ r J ι β f v u hk hka h_step_26809 h_step_41418 h_step_40788 with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', aux_sym_4697, h_step_2522⟩ := hSA
    have h_step_16008 : 𝒢.submoduleLinIndepDef_5 a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := of_derivation_lem_189 (L₂ := L₂) h_step_3579 h_step_55599 (by omega) hX aux_sym_5952 h_step_40788
      exact ⟨aux_sym_4697, lin_indep_lem_17 f f' hli, hbasis, hinv⟩
    have h_step_24974 : 𝒢.aux_decl_607 b X L₂ ((aux_sym_4185 b 10 * aux_sym_199 n b) ^ (2 * r + 3) * L₂) J := by
      refine aux_lem_8971 h_step_3579 h_step_21980 (hs.trans (h_step_55599.trans h_step_19042)) (h_step_23559.trans h_step_140) h_step_31592 ?_
      calc (aux_sym_4185 b 10 * aux_sym_199 n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * aux_sym_199 n b) ^ (2 * r + 3) * ((c ^ 13 * aux_sym_199 n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h_step_44914 _) (h_step_51914.trans (Nat.mul_le_mul_right _ h_step_640))
        _ = (c ^ 13 * aux_sym_199 n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := h_step_44003 _ (by omega)
    have h_step_41509 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) aux_sym_5952) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self aux_sym_5952 (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', h_step_51448, h_step_56064, hQ'⟩ :=
      h_step_35076 𝒢 a' b k (aux_sym_4185 b 10 * aux_sym_199 n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans h_step_55599) h_step_29224 (Nat.le_mul_of_pos_right _ h_step_8699) h_step_24974 h_step_16008 h_step_41509
        (of_derivation_lem_187 h_step_53597 f f' v u hQ) hΛ (by rwa [neg_neg])
    have h_step_39207 : 𝒢'.aux_decl_607 b X' L' (aux_sym_199 n b * L') J :=
      aux_lem_8971 h_step_3579 h_step_51448 h_step_51448.1 h_step_51448.2.1 h_step_51448.2.2.1 (Nat.mul_le_mul_right _ h_step_52638)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (h_step_55599.trans h_step_19042))
      h_step_39207 h_step_56064 (aux_lem_25807 (aux_le_lem_489 hrn aux_sym_5952) hQ')
  ·
    rw [← hL₂] at hAlg
    have h_step_30756 : 𝒢.aux_decl_607 S X L₂ (aux_sym_4185 S 11 * L₂) J := by
      refine aux_lem_8971 h_step_3579 h_step_21980 (hs.trans (h_step_55599.trans h_step_30843)) h_step_140 h_step_31592 ?_
      calc aux_sym_4185 S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (h_step_7159 11)) h_step_51914
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * aux_sym_199 n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ h_step_8699) 2)
        _ ≤ _ := h_step_44003 2 (by omega)
    exact h_step_19757 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans h_step_55599) hsym h_step_30756
      (of_derivation_lem_189 (L₂ := L₂) h_step_3579 h_step_55599 (by omega) hX aux_sym_5952 h_step_40788) hAlg
      (aux_lem_25807 (aux_le_lem_3474 (n + 1) k aux_sym_5952) hQ)

end aux_sym_5167.V.AuxNs1303
