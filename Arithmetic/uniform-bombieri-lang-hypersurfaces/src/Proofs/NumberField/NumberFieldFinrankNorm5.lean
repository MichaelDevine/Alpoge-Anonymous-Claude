module
public import Proofs.Sheaf.SheafNumberFieldDerivationEq
public import Proofs.NumberField.NumberFieldFinrankNorm4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs5360
open aux_sym_5167.AuxNs416.AuxNs5360

section Sum
variable {F : Type} [Field F] [NumberField F]

open Classical in
def auxDef_713 {ι : Type} (κ : ι → F) (φ : F) (c : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (x : T → ℝ) (R : ℕ+)
    (w : aux_sym_9762 F) : ℝ :=
  logDef_105 κ φ c T (fun _ => 1) R w + if hw : w ∈ T then x ⟨w, hw⟩ else 0

theorem finrank_norm_of_finset_lem (hPL : AuxNs1230) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F) (hφ : φ ≠ 0)
    (c : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (x : T → ℝ) (R : ℕ+) :
    (auxDef_713 κ φ c T x R).support.Finite ∧ ∑ᶠ w, auxDef_713 κ φ c T x R w =
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (x w - w.1.aux_sym_4393) -
        2 * finrank ℚ F * Real.log (R : ℕ) := by
  classical
  obtain ⟨hfin, hsum⟩ := norm_log_of_finset_lem_2 hPL κ hκ φ hφ c T (fun _ => 1) (fun _ => one_ne_zero) R
  set X : aux_sym_9762 F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have h_step_31492 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have h_step_35875 : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_step_31492 w (Finset.mem_coe.not.mp hT))
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (h_step_31492 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  have heq : auxDef_713 κ φ c T x R = fun w => logDef_105 κ φ c T (fun _ => 1) R w + X w := by
    funext w
    simp only [auxDef_713, hX]
  refine ⟨heq ▸ (hfin.union h_step_35875).subset (Function.support_add _ _), ?_⟩
  rw [heq, finsum_add_distrib hfin h_step_35875, hsum, hXs]
  simp only [norm_eq_of_number_field_lem_4 hPL, Real.log_one, neg_zero, zero_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

end Sum

private theorem aux_le_lem_10142 {A C L L' J B B' c N : ℝ} (h : A - C * L + L' ≤ J + B) (hc : c ≤ N)
    (hB : 0 ≤ B') : A - N - B + (-C * L + L') ≤ J - c + B' := by
  linarith

private theorem aux_le_lem_5919 {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - 0 - B + 0 ≤ J - c + B' := by
  linarith

private theorem aux_le_lem_994 {S A B C Y E₀ D aux_sym_8950 : ℝ} (hS : S = A + B - C) (h_step_13787 : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ aux_sym_8950) : A + B ≤ Y + aux_sym_8950 := by
  linarith

theorem of_log_lem_35 (hPL : AuxNs1230) (h_step_35767 : auxDef_13547) (h_step_11496 : AuxNs6223)
    (hFE : numberFieldDerivationLinearMapDef) (hCF : numberFieldDef_35) (h_step_29835 : sheafNumberFieldDerivationDef_2) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (hS : AuxNs32.AuxNs263 G) (h_step_15831 : AuxNs6245 G) (hBC : numberFieldNormDef G) (h_step_13420 : numberFieldNormDef_5 G)
    (h_step_41299 : numberFieldNormLogDef_6 G) (h_step_14151 : numberFieldFinrankNormDef G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (h_step_49295 : numberFieldFinrankNormDef_6 e err)
    {E : ℕ → ℕ → ℕ} {aux_sym_1204 : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (aux_sym_5499 G e g d) ≤ E g d)
    (h_step_38681 : ∀ g d (L : ℝ), 0 ≤ L → err (aux_sym_5678 G g) d L +
      (d * G (aux_sym_10864 G g) + 2 * d * Real.log (G (aux_sym_10864 G g)).factorial) ≤ aux_sym_1204 g d L) :
    numberFieldFinrankNormDef_4 E aux_sym_1204 := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have h_step_52168 := aux_sym_5016 hG
  obtain ⟨h1, h_step_47984, hpos, h_step_35680, hab, aux_sym_5187, h_step_55654⟩ := aux_sym_2227 hG e g (finrank ℚ F)
  have h_step_5611 := h_step_52168 (aux_sym_5499 G e g (finrank ℚ F))
  have h_step_6029 := hE g (finrank ℚ F)
  have aux_sym_4939 := h_step_52168 (aux_sym_10864 G g)
  have hgg := h_step_52168 g
  have h_step_48824 : G g ≤ aux_sym_10864 G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans h_step_47984)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, h_step_7754, hgen⟩ := h_step_15831 k V q s 𝒜 F P (hP 0)
  rcases hgen (aux_sym_5499 G e g (finrank ℚ F)) (aux_sym_7553 (by omega) h𝒜) with hx | hz
  · exact Or.inl (aux_lem_7501 h_step_6029 hx)
  have h_step_52450 : ∀ b ≤ aux_sym_5499 G e g (finrank ℚ F), auxDef_12161 b 𝒜.τ z := fun b hb =>
    aux_lem_19923 hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | h_step_6270
  · exact Or.inl (aux_lem_7501 (by omega) hx)
  obtain ⟨aux_sym_1508, aux_sym_2511⟩ := (h_step_35767 k V 𝒜.τ 𝒜.independent).2
  have hxc := eq_of_derivation_lem_157 𝒜 aux_sym_1508
  have h_step_56048 : ∀ b f, aux_sym_9536 b 𝒜.τ f → aux_sym_9536 b ((aux_sym_3627 𝒜 aux_sym_1508).x ∘ aux_sym_3062 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, auxDef_12161 b 𝒜.τ z → auxDef_12161 b ((aux_sym_3627 𝒜 aux_sym_1508).x ∘ aux_sym_3062 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (aux_sym_3627 𝒜 aux_sym_1508).x ∘ aux_sym_3062 𝒜 = P.aux_sym_42 ∘ 𝒜.τ := by
    funext i
    rw [← h_step_7754]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, aux_sym_6190 b (z.val ∘ (aux_sym_3627 𝒜 aux_sym_1508).x ∘ aux_sym_3062 𝒜) →
      aux_sym_6190 b (P.aux_sym_42 ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases h_step_14151 (aux_sym_10864 G g) (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) (q + 1) s m 𝒜.t a σ
      (of_derivation_lem_131 h𝒜 h1 aux_sym_1508) (by omega) hA.1 (by omega)
      (fun i j => h_step_56048 _ _ <| aux_sym_10705 (by omega) (h𝒜.2 i j))
      (fun i => ⟨aux_ne_zero_lem_90 (hU i) (ha i).1,
        h_step_56048 _ _ <| aux_sym_10705 (by omega) (ha i).2⟩)
      (fun l => h_step_56048 _ _ <| aux_sym_10705 (by omega) (hσ l)) hA.2.1
      (aux_lem_10897 hA)
      (fun i O hO l => aux_mem_lem_1119 hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (h_step_52450 _ h_step_55654)) with hx | h_step_13691
  · exact Or.inl (aux_lem_7501 (by omega) (hxe _ hx))
  rcases h_step_49295 (aux_sym_5678 G g) (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜)
      (of_derivation_lem_131 h𝒜 (by omega) aux_sym_1508) (of_derivation_lem_126 𝒜 aux_sym_1508 aux_sym_2511) F z
      (hxg _ (h_step_52450 _ aux_sym_5187))
      with hx | hsum
  · exact Or.inl (aux_lem_7501 (by omega) (hxe _ hx))
  right
  intro c T Y W aux_sym_2906 h j hc hD
  rw [← h_step_7754]
  have hb : ∀ (w : aux_sym_9762 F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (aux_decl_18 (aux_sym_10864 G g)) := by
    intro w j
    rw [h_step_7754]
    exact (h_step_6270 w (c w) (hc w) j).trans (aux_le_lem_3410 hPL w h_step_48824)
  have h_step_21571 : auxDef_12161 (G g) 𝒜.τ z := h_step_52450 _ (by omega)
  have h_step_18868 : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (aux_lem_253 hG hS 𝒜.independent h_step_21571 (hκ i).2 (aux_ne_zero_lem_90 (hU i) (hκ i).1)).2.2.2
  have h_step_1004 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_step_47166 : z.val φ ≠ 0 := (aux_lem_253 hG hS 𝒜.independent h_step_21571 hφ h_step_1004).2.2.2
  set x : T → ℝ := fun w => -(aux_sym_2906 w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) with h_step_5469
  obtain ⟨hfin, h_step_36914⟩ := finrank_norm_of_finset_lem hPL (fun i => z.val (κ i)) h_step_18868 (z.val φ) h_step_47166 c T x
    (aux_decl_18 (G (aux_sym_10864 G g)))
  have h_step_53332 := hPL F
  have h_step_46413 : ∀ (w : aux_sym_9762 F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (h_step_53332.2.1 w N 1).1
  have h_step_26064 : ∀ (w : aux_sym_9762 F) {ι : Type} (u : ι → F), normDef_23 w u ≤ w.aux_sym_4393 := by
    intro w ι u
    unfold normDef_23
    split
    · exact le_rfl
    · exact (h_step_53332.2.1 w 1 1).2.2.1
  have key := hsum (auxDef_713 (fun i => z.val (κ i)) (z.val φ) c T x (aux_decl_18 (G (aux_sym_10864 G g)))) hfin
    (fun w => by
      by_cases hw : w ∈ T
      · have h_step_10580 := hD ⟨w, hw⟩
        obtain ⟨u, hu, aux_sym_5952, hle⟩ := norm_log_ne_zero_of_sheaf_lem hPL h_step_29835 hG hS h_step_13420 𝒜 h𝒜 aux_sym_1508 aux_sym_2511 hK hφ (hκ (c w))
          (hU (c w)) h_step_10580.1 h_step_10580.2.1 h_step_10580.2.2.1 h_step_10580.2.2.2.1 h_step_10580.2.2.2.2 z (h_step_52450 _ h_step_55654) w (hb w)
        refine ⟨u, fun i => h_step_56048 _ _ <| aux_sym_10705 (by omega) (hu i), aux_sym_5952, ?_⟩
        simp only [auxDef_713, logDef_105, hw, ↓reduceDIte, ↓reduceIte, mul_one, h_step_5469]
        exact aux_le_lem_10142 hle (h_step_26064 w _) (h_step_46413 w _)
      · obtain ⟨u, hu, aux_sym_5952, hle⟩ := norm_log_ne_zero_of_number_field_lem_2 h_step_11496 hFE hCF hG hS h_step_41299 𝒜 h𝒜 aux_sym_1508 aux_sym_2511 hK hφ
          (hκ (c w)) (hU (c w)) z (h_step_52450 _ h_step_55654) w (hb w)
        refine ⟨u, fun i => h_step_56048 _ _ <| aux_sym_10705 (by omega) (hu i), aux_sym_5952, ?_⟩
        simp only [auxDef_713, logDef_105, hw, ↓reduceDIte, ↓reduceIte, mul_one]
        exact aux_le_lem_5919 hle (h_step_46413 w _))
  have h_step_8519 : 0 ≤ logHeight (z.val ∘ (aux_sym_3627 𝒜 aux_sym_1508).x) := by
    refine aux_sym_5167.AuxNs416.AuxNs5360.aux_le_lem_113 hPL _ 0 ?_
    change z.val ((aux_sym_3627 𝒜 aux_sym_1508).x 0) = 1
    rw [(aux_sym_3627 𝒜 aux_sym_1508).x_zero]
    simp only [aux_sym_5167.V.AuxStruct13.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have h_step_37835 := aux_le_lem_1764 h_step_8519 hpos hab (h_step_13691 c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_step_26660 := h_step_38681 g (finrank ℚ F) _ hL
  have hR : (((aux_decl_18 (G (aux_sym_10864 G g)) : ℕ+) : ℕ) : ℝ) = ((G (aux_sym_10864 G g)).factorial : ℝ) :=
    rfl
  rw [hR] at h_step_36914
  exact aux_le_lem_994 h_step_36914 h_step_37835 h_step_26660

end AuxNs5360

theorem aux_lem_6904 : AuxNs5360 := by
  intro hPL h_step_35767 h_step_11496 hFE hCF h_step_29835 G G' hL hS h_step_15831 hBC h_step_13420 h_step_41299 h_step_14151
  exact ⟨fun h_step_49295 => AuxNs5360.of_log_lem_35 hPL h_step_35767 h_step_11496 hFE hCF h_step_29835 hL.1 hS h_step_15831 hBC h_step_13420 h_step_41299 h_step_14151
      h_step_49295 (fun g d => (aux_sym_5167.AuxNs416.AuxNs5360.log_le_lem_365 hL g d).1)
      (fun g d L h_step_14704 => (aux_sym_5167.AuxNs416.AuxNs5360.log_le_lem_365 hL g d).2 L h_step_14704),
    fun h_step_49295 => AuxNs5360.of_log_lem_35 hPL h_step_35767 h_step_11496 hFE hCF h_step_29835 hL.1 hS h_step_15831 hBC h_step_13420 h_step_41299 h_step_14151
      h_step_49295 (fun g d => (aux_sym_5167.AuxNs416.AuxNs5360.log_le_lem_101 hL g d).1)
      (fun g d L h_step_14704 => (aux_sym_5167.AuxNs416.AuxNs5360.log_le_lem_101 hL g d).2 L h_step_14704)⟩

end aux_sym_5167.AuxNs416.AuxNs4368
