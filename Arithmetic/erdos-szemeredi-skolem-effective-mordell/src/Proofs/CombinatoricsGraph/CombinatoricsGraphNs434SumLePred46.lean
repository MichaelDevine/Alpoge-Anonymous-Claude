module
public import Proofs.CoreArithmetic.CoreArithmeticNs2732SumMem1266
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs802SumMem1238
public import Proofs.CoreArithmetic.CoreArithmeticNs944CoreArithmetic184

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CombinatoricsGraphNs434
open Finset Real CoreArithmeticNs1374 CoreArithmeticNs2244 CoreArithmeticNs944 CombinatoricsGraphNs802
open scoped Classical

variable {Ω α β γ : Type}

def IsSumLePred46 (μ : CoreArithmeticNs1810 Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l) *
    logDef_64 (μ.normDef_24 (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.normDef_24 (fun ω => lam ω = l))

private theorem core_arithmetic_le_lem_990 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem core_arithmetic_le_lem_6330 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem combinatorics_graph_eq_lem_1190 (μ : CoreArithmeticNs1810 Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.normDef_24 E = μ.normDef_24 F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl

private theorem combinatorics_graph_le_lem_2984 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.normDef_24 E / μ.normDef_24 F ∧ μ.normDef_24 E / μ.normDef_24 F ≤ 1 :=
  ⟨div_nonneg (core_arithmetic_le_lem_990 μ hμ E) (core_arithmetic_le_lem_990 μ hμ F), div_le_one_of_le₀ (core_arithmetic_le_lem_6330 μ hμ h) (core_arithmetic_le_lem_990 μ hμ F)⟩

theorem combinatorics_graph_le_lem_2532 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ IsSumLePred46 μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (core_arithmetic_le_lem_990 μ hμ _) ?_
  obtain ⟨h0, h1⟩ := combinatorics_graph_le_lem_2984 μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (core_arithmetic_le_lem_128 h0 h1)

theorem sum_mem_lem_334 (μ : CoreArithmeticNs1810 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.abelianHeightsDef_846 B Y = ∑ y ∈ μ.supp.image Y,
      coreArithmeticDef_184 (μ.normDef_24 fun ω => B ω ∧ Y ω = y) (μ.normDef_24 fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  rw [sum_mem_lem_1706]
  unfold CoreArithmeticNs1810.artinGaloisDef_934
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := core_arithmetic_eq_lem_12860 μ B (fun ω => Y ω = y)
  unfold coreArithmeticDef_184
  rw [h]

theorem sum_mem_lem_1582 (μ : CoreArithmeticNs1810 Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.abelianHeightsDef_846 B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (coreArithmeticDef_184 (μ.normDef_24 fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.normDef_24 fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        coreArithmeticDef_184 (μ.normDef_24 fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.normDef_24 fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [sum_mem_lem_334]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply combinatorics_graph_eq_lem_1190; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.normDef_24 E = 0 := by
      intro E hE
      unfold CoreArithmeticNs1810.normDef_24
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [coreArithmeticDef_184]

theorem combinatorics_graph_prop_lem_1234 (hL : IsLogEqZeroPred) {ε θ : ℝ} (hε : 0 < ε) (prop_fld_734 : ε ≤ 1)
    (hθ : IsLogExistsPred54 ε θ) (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.IsPrimeSpectrumMemPred2 W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.normDef_24 (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.normDef_24 (fun ω => P (lam ω) (Z ω)) * μ.normDef_24 (fun ω => Q (V ω)))
    (h_step_hyp_40276 : ∀ l, 2 * μ.normDef_24 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.normDef_24 fun ω => lam ω = l)
    (h_ne_zero_hyp_828 : ∀ k : ℤ, 0 ≤ k → μ.abelianHeightsDef_846 (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.abelianHeightsDef_846 (fun ω => k < Z ω) lam < μ.abelianHeightsDef_846 (fun ω => k < Z ω) W)
    (R a n r : ℕ) (h_eq_hyp_5188 : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.normDef_24 (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.normDef_24 (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.normDef_24 (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    IsSumLePred46 μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (IsSumLePred46 μ Z lam R + μ.normDef_24 (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.normDef_24 (fun ω => (a : ℤ) - R < V ω) with h_step_hyp_2108
  set ArtinGaloisNs2422 := IsSumLePred46 μ Z lam ((a + n - 1 : ℕ) : ℝ) with h_step_hyp_16464
  set IsSubmodulePropPred2 := IsSumLePred46 μ Z lam R with h_step_hyp_52068
  have hw0 : 0 ≤ w := core_arithmetic_le_lem_990 μ hμ _
  have h_step_hyp_46990 : 0 ≤ IsSubmodulePropPred2 := combinatorics_graph_le_lem_2532 μ hμ Z lam _
  have h_ne_zero_hyp_2022 : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with h_step_hyp_21154
  have hs : s.card = n := by simp [h_step_hyp_21154]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have norm_le_lem_480 : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have h_step_hyp_44948 : ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l) = 1 := by
    have h := sum_mem_lem_1624 μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold CoreArithmeticNs1810.normDef_24
    simpa using hμ.2
  have mvpoly_poly_ideal_exists_lem_42 : ∑ k ∈ s, μ.abelianHeightsDef_846 (fun ω => k < Z ω) W ≤ ε / 128 * n * (IsSubmodulePropPred2 + w) := by
    calc ∑ k ∈ s, μ.abelianHeightsDef_846 (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (coreArithmeticDef_184 (μ.normDef_24 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.normDef_24 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              coreArithmeticDef_184 (μ.normDef_24 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.normDef_24 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have diff_det_eq_of_matrix_lem_6 : μ.IsPrimeSpectrumMemPred2 W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' h_step_hyp_25444 h
            have h' := hW ω hω ω' h_step_hyp_25444 h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 diff_det_eq_of_matrix_lem_6
          rw [sum_mem_lem_1582] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (coreArithmeticDef_184 (μ.normDef_24 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.normDef_24 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              coreArithmeticDef_184 (μ.normDef_24 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.normDef_24 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.normDef_24 (fun ω => lam ω = l) *
            logDef_64 (μ.normDef_24 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.normDef_24 (fun ω => lam ω = l)) +
            μ.normDef_24 (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have h_step_hyp_8128 := sum_le_lem_500 μ hμ Z V lam hind l R a n r h_eq_hyp_5188 θ hV₁
          have h_eq_hyp_7936 := sum_le_lem_1220 μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := core_arithmetic_le_lem_990 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine sum_mem_of_card_lem_4 hε prop_fld_734 hθ s n hs _ _ _ _ _ _ w
            (fun k _ => core_arithmetic_le_lem_990 μ hμ _) (fun k _ => core_arithmetic_le_lem_990 μ hμ _)
            (fun k _ => core_arithmetic_le_lem_990 μ hμ _) (fun k _ => core_arithmetic_le_lem_990 μ hμ _) ?_ ?_ hp0
            (core_arithmetic_le_lem_6330 μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine core_arithmetic_le_lem_6330 μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact core_arithmetic_le_lem_6330 μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.normDef_24 (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.normDef_24 (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => combinatorics_graph_eq_lem_1190 μ fun ω => and_assoc.symm
              _ ≤ _ := h_step_hyp_8128
              _ ≤ _ := mul_le_mul_of_nonneg_right norm_le_lem_480 hp0
          · calc ∑ k ∈ s, μ.normDef_24 (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.normDef_24 (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => combinatorics_graph_eq_lem_1190 μ fun ω => and_assoc.symm
              _ ≤ _ := h_eq_hyp_7936
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right norm_le_lem_480 hp0
                nlinarith
      _ = ε / 128 * n * (IsSubmodulePropPred2 + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h_step_hyp_44948, one_mul]
          rfl
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k ∈ s, ArtinGaloisNs2422 / 2 ≤ μ.abelianHeightsDef_846 (fun ω => k < Z ω) lam := by
    intro k hk
    have core_arithmetic_exists_lem_758 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have h_mem_hyp_2636 : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (sum_le_lem_1464 μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (core_arithmetic_le_lem_990 μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := combinatorics_graph_le_lem_2984 μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := combinatorics_graph_le_lem_2984 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact core_arithmetic_le_lem_3826 h0
        (div_le_div_of_nonneg_right (core_arithmetic_le_lem_6330 μ hμ himp) (core_arithmetic_le_lem_990 μ hμ _)) h1
    · intro l
      refine le_trans ?_ (h_step_hyp_40276 l)
      have := core_arithmetic_le_lem_6330 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra h_eventually_hyp_128
  have hcon := not_le.mp h_eventually_hyp_128
  have h_le_hyp_9538 : 0 < ArtinGaloisNs2422 := lt_of_le_of_lt (by positivity) hcon
  have coeff_ne_zero_of_val_lem : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (ArtinGaloisNs2422 / 2) < μ.abelianHeightsDef_846 (fun ω => k < Z ω) W := by
    intro k hk
    have hl := polynomial_rings_le_of_mvpoly_poly_lem_152 k hk
    have core_arithmetic_exists_lem_758 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases h_ne_zero_hyp_828 k core_arithmetic_exists_lem_758 with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty coeff_ne_zero_of_val_lem hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum mvpoly_poly_ideal_exists_lem_42
  have e1 : (n : ℝ) * (ε * (ArtinGaloisNs2422 / 2)) = (n * ε / 2) * ArtinGaloisNs2422 := by ring
  have e2 : ε / 128 * n * (IsSubmodulePropPred2 + w) = (n * ε / 2) * ((IsSubmodulePropPred2 + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith

end Corollaries.SumProduct.CombinatoricsGraphNs434
