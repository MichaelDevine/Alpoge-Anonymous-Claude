module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs762CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3382CombinatoricsGraphLe
public import Proofs.CoreArithmetic.ConvexMeasureNs808CoreArithmeticLe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CombinatoricsGraphNs310
open Finset Real CoreArithmeticNs1374 CombinatoricsGraphNs434
open scoped Classical

variable {Ω Ω₁ Ω₂ α β γ δ : Type}

private lemma combinatorics_graph_le_lem_2950 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma combinatorics_graph_le_lem_478 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma combinatorics_graph_le_lem_874 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.normDef_24 G ≤ μ.normDef_24 E + μ.normDef_24 F := by
  rw [← CoreArithmeticNs2244.core_arithmetic_eq_lem_12860 μ E G]
  exact add_le_add (combinatorics_graph_le_lem_478 μ hμ fun ω h' => h'.1)
    (combinatorics_graph_le_lem_478 μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)

private lemma combinatorics_graph_eq_lem_1240 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) (h : μ.normDef_24 (fun ω => ¬ E ω) ≤ 0) :
    μ.normDef_24 E = 1 := by
  have h0 : 0 ≤ μ.normDef_24 (fun ω => ¬ E ω) := combinatorics_graph_le_lem_2950 μ hμ _
  have hs : μ.normDef_24 E + μ.normDef_24 (fun ω => ¬ E ω) = 1 := by
    unfold CoreArithmeticNs1810.normDef_24
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith

private lemma sum_le_lem_938 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (Z : Ω → ℤ) (c : Ω → δ)
    (h_step_hyp_40276 : ∀ l, 2 * μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.normDef_24 fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.normDef_24 (fun ω => c ω = l) *
      logDef_64 (μ.normDef_24 (fun ω => c ω = l ∧ E ω) / μ.normDef_24 (fun ω => c ω = l))) / 2 ≤ μ.abelianHeightsDef_846 B c := by
  refine le_trans ?_ (CoreArithmeticNs2244.sum_le_lem_1464 μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_478 μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (h_step_hyp_40276 l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := combinatorics_graph_le_lem_2950 μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply CoreArithmeticNs2244.core_arithmetic_le_lem_3826
  · exact div_nonneg (combinatorics_graph_le_lem_2950 μ hμ _) hm
  · exact div_le_div_of_nonneg_right (combinatorics_graph_le_lem_478 μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (combinatorics_graph_le_lem_478 μ hμ fun ω h => h.2) hm

def IsCombinatoricsGraphLePred4 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : CoreArithmeticNs1810 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsSumLePred20 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.normDef_24 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.normDef_24 (fun ω => A (c ω) (Z ω)) * μ.normDef_24 (fun ω => B (V ω))) →
    μ.IsPrimeSpectrumMemPred2 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.normDef_24 fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) c < μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) W) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.normDef_24 (fun ω => V ω < -(r : ℤ)) ≤ θ →
      μ.normDef_24 (fun ω => (r : ℤ) < V ω) ≤ θ →
    IsSumLePred46 μ Z c (4 * R) ≤ (IsSumLePred46 μ Z c R + μ.normDef_24 (fun ω => (R : ℤ) < V ω)) / 32

def IsCombinatoricsGraphLePred54 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : CoreArithmeticNs1810 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsSumLePred20 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.normDef_24 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.normDef_24 (fun ω => A (c ω) (Z ω)) * μ.normDef_24 (fun ω => B (V ω))) →
    μ.IsPrimeSpectrumMemPred2 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.normDef_24 fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) c < μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) W) →
    μ.normDef_24 (fun ω => V ω < 0) ≤ θ → μ.normDef_24 (fun ω => 0 < V ω) ≤ θ →
    IsSumLePred46 μ Z c 0 ≤ (IsSumLePred46 μ Z c 0 + μ.normDef_24 (fun ω => 0 < V ω)) / 32

theorem combinatorics_graph_le_lem_1796 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogEqZeroPred) (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ IsCombinatoricsGraphLePred4 ε θ := by
  obtain ⟨θ, hθ, h_le_hyp_564, hS⟩ := CombinatoricsGraphNs762.combinatorics_graph_le_lem_1340 witt_subspace_eq_of_mvpoly_poly_lem_350 ε hε prop_fld_734
  refine ⟨θ, hθ, h_le_hyp_564, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind diff_det_eq_of_matrix_lem_6 h_step_hyp_40276 hnc r R hR hrR hneg hpos
  set T := IsSumLePred46 μ Z c (4 * R) with h_step_hyp_58650
  set A := IsSumLePred46 μ Z c R with h_step_hyp_56000
  set w := μ.normDef_24 (fun ω => (R : ℤ) < V ω) with h_step_hyp_2108
  have hA : 0 ≤ A := combinatorics_graph_le_lem_2532 μ hμ Z c R
  have hw : 0 ≤ w := combinatorics_graph_le_lem_2950 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_mem_hyp_2062 : ∀ j ∈ range R,
      ε * T / 2 < μ.abelianHeightsDef_846 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : T / 2 ≤ μ.abelianHeightsDef_846 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      sum_le_lem_938 μ hμ Z c h_step_hyp_40276 (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.abelianHeightsDef_846 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.abelianHeightsDef_846 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind diff_det_eq_of_matrix_lem_6 r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have h_step_hyp_51396 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) h_mem_hyp_2062
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_step_hyp_51396
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have mvpoly_poly_ideal_exists_lem_42 : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_lt_hyp_1972 : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith

theorem combinatorics_graph_le_lem_2484 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogEqZeroPred) (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ IsCombinatoricsGraphLePred54 ε θ := by
  obtain ⟨θ, hθ, h_le_hyp_564, hS⟩ := CoreArithmeticNs3382.core_arithmetic_lt_lem_692 witt_subspace_eq_of_mvpoly_poly_lem_350 ε hε prop_fld_734
  refine ⟨θ, hθ, h_le_hyp_564, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind diff_det_eq_of_matrix_lem_6 h_step_hyp_40276 hnc hneg hpos
  set T := IsSumLePred46 μ Z c 0 with h_step_hyp_58650
  set w := μ.normDef_24 (fun ω => 0 < V ω) with h_step_hyp_2108
  have hA : 0 ≤ T := combinatorics_graph_le_lem_2532 μ hμ Z c 0
  have hw : 0 ≤ w := combinatorics_graph_le_lem_2950 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : T / 2 ≤ μ.abelianHeightsDef_846 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    sum_le_lem_938 μ hμ Z c h_step_hyp_40276 (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have h_mem_hyp_2062 : ε * T / 2 < μ.abelianHeightsDef_846 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.abelianHeightsDef_846 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 hε.le
      linarith
  have h_step_hyp_50286 : (∑ l ∈ μ.supp.image c, μ.normDef_24 (fun ω => c ω = l) *
      logDef_64 (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l))) = T := by
    rw [h_step_hyp_58650]
    unfold IsSumLePred46
    simp only [Int.cast_pos]
  have mvpoly_poly_ideal_exists_lem_42 := hS μ Z V c W hμ hind diff_det_eq_of_matrix_lem_6 hneg hpos (ε * T / 16) (by positivity)
  rw [h_step_hyp_50286] at mvpoly_poly_ideal_exists_lem_42
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_lt_hyp_1972 : 0 < ε * T := by positivity
  linarith

private lemma abs_lt_lem_174 {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'

private lemma combinatorics_graph_eq_lem_4920 (μ : CoreArithmeticNs1810 Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    IsSumLtPred30 μ X lam t =
      IsSumLePred46 μ (fun ω => 1 * X ω) lam t + IsSumLePred46 μ (fun ω => -1 * X ω) lam t := by
  unfold IsSumLtPred30
  rw [Finset.sum_pair (by norm_num)]
  rfl

private lemma combinatorics_graph_le_lem_290 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => s * X ω.1 < -t) ≤ IsAbsLtPred μ₁ μ₂ X Y t ∧
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => t < s * X ω.1) ≤ IsAbsLtPred μ₁ μ₂ X Y t) ∧
    ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => s * Y ω.2 < -t) ≤ IsAbsLtPred μ₁ μ₂ X Y t ∧
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => t < s * Y ω.2) ≤ IsAbsLtPred μ₁ μ₂ X Y t) := by
  rw [ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => s * X x < -t), ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => t < s * X x),
    ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => s * Y y < -t), ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := combinatorics_graph_le_lem_2950 μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := combinatorics_graph_le_lem_2950 μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := combinatorics_graph_le_lem_478 μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => abs_lt_lem_174 hs (Or.inr h)
  have x₂ := combinatorics_graph_le_lem_478 μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => abs_lt_lem_174 hs (Or.inl h)
  have y₁ := combinatorics_graph_le_lem_478 μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => abs_lt_lem_174 hs (Or.inr h)
  have y₂ := combinatorics_graph_le_lem_478 μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => abs_lt_lem_174 hs (Or.inl h)
  unfold IsAbsLtPred
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma combinatorics_graph_eq_lem_4040 (ε : ℝ) (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => B (s * Y ω.2))) ∧
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' h_step_hyp_25444 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [ConvexMeasureNs808.core_arithmetic_eq_lem_13736 μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' h_step_hyp_25444 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [ConvexMeasureNs808.core_arithmetic_eq_lem_24278 μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ

private lemma combinatorics_graph_eq_lem_2256 (ε : ℝ) (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => B (s * X ω.1))) ∧
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' h_step_hyp_25444 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, ConvexMeasureNs808.core_arithmetic_eq_lem_13736 μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => B (s * X x)),
      ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' h_step_hyp_25444 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [ConvexMeasureNs808.core_arithmetic_eq_lem_1658 μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ

private lemma combinatorics_graph_le_lem_896 {ε θ : ℝ} (hD : IsCombinatoricsGraphLePred4 ε θ) (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : IsAbsLtPred μ₁ μ₂ X Y r ≤ θ) :
    IsSumLePred46 μ₁ (fun x => s * X x) lam (4 * R) ≤
      (IsSumLePred46 μ₁ (fun x => s * X x) lam R + IsSumLePred46 μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := combinatorics_graph_eq_lem_4040 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := combinatorics_graph_le_lem_290 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (ConvexMeasureNs808.core_arithmetic_eq_lem_16108 μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [ConvexMeasureNs808.core_arithmetic_eq_lem_6100 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    ConvexMeasureNs808.core_arithmetic_eq_lem_6100 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.normDef_24 (fun y => (R : ℤ) < s * Y y) ≤ μ₂.normDef_24 (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    combinatorics_graph_le_lem_478 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := ConvexMeasureNs808.core_arithmetic_le_lem_6294 μ₂ h₂ (fun y => s * Y y) mu R
  linarith

private lemma combinatorics_graph_le_lem_528 {ε θ : ℝ} (hD : IsCombinatoricsGraphLePred4 ε θ) (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : IsAbsLtPred μ₁ μ₂ X Y r ≤ θ) :
    IsSumLePred46 μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (IsSumLePred46 μ₂ (fun y => s * Y y) mu R + IsSumLePred46 μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := combinatorics_graph_eq_lem_2256 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := combinatorics_graph_le_lem_290 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (ConvexMeasureNs808.core_arithmetic_eq_lem_16108 μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [ConvexMeasureNs808.core_arithmetic_eq_lem_9558 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    ConvexMeasureNs808.core_arithmetic_eq_lem_9558 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.normDef_24 (fun x => (R : ℤ) < s * X x) ≤ μ₁.normDef_24 (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    combinatorics_graph_le_lem_478 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := ConvexMeasureNs808.core_arithmetic_le_lem_6294 μ₁ h₁ (fun x => s * X x) lam R
  linarith

private lemma combinatorics_graph_le_lem_24 {ε θ : ℝ} (IsConvexMeasureExistsPred82 : IsCombinatoricsGraphLePred54 ε θ) (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : IsAbsLtPred μ₁ μ₂ X Y 0 ≤ θ) :
    IsSumLePred46 μ₁ (fun x => s * X x) lam 0 ≤
      (IsSumLePred46 μ₁ (fun x => s * X x) lam 0 + IsSumLePred46 μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := combinatorics_graph_eq_lem_4040 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := combinatorics_graph_le_lem_290 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := IsConvexMeasureExistsPred82 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (ConvexMeasureNs808.core_arithmetic_eq_lem_16108 μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [ConvexMeasureNs808.core_arithmetic_eq_lem_6100 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    ConvexMeasureNs808.core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.normDef_24 (fun y => 0 < s * Y y) ≤ μ₂.normDef_24 (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    combinatorics_graph_le_lem_478 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := ConvexMeasureNs808.core_arithmetic_le_lem_6294 μ₂ h₂ (fun y => s * Y y) mu 0
  linarith

private lemma combinatorics_graph_le_lem_36 {ε θ : ℝ} (IsConvexMeasureExistsPred82 : IsCombinatoricsGraphLePred54 ε θ) (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : IsAbsLtPred μ₁ μ₂ X Y 0 ≤ θ) :
    IsSumLePred46 μ₂ (fun y => s * Y y) mu 0 ≤
      (IsSumLePred46 μ₂ (fun y => s * Y y) mu 0 + IsSumLePred46 μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := combinatorics_graph_eq_lem_2256 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := combinatorics_graph_le_lem_290 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := IsConvexMeasureExistsPred82 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (ConvexMeasureNs808.core_arithmetic_eq_lem_16108 μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [ConvexMeasureNs808.core_arithmetic_eq_lem_9558 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    ConvexMeasureNs808.core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.normDef_24 (fun x => 0 < s * X x) ≤ μ₁.normDef_24 (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    combinatorics_graph_le_lem_478 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := ConvexMeasureNs808.core_arithmetic_le_lem_6294 μ₁ h₁ (fun x => s * X x) lam 0
  linarith

private lemma combinatorics_graph_eq_zero_lem_418 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : IsSumLePred46 μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : IsSumLePred46 μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.normDef_24 (fun ω => X ω = 0) = 1 := by
  apply combinatorics_graph_eq_lem_1240 μ hμ
  have p₁ := ConvexMeasureNs808.core_arithmetic_le_lem_6294 μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := ConvexMeasureNs808.core_arithmetic_le_lem_6294 μ hμ (fun ω => -1 * X ω) lam 0
  have := combinatorics_graph_le_lem_874 μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith

theorem combinatorics_graph_le_lem_830 : IsLogEqZeroPred → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W →
    (IsAbsLtPred μ₁ μ₂ X Y 0 ≤ θ → (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → IsAbsLtPred μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      IsSumLtPred30 μ₁ X lam (4 * R) + IsSumLtPred30 μ₂ Y mu (4 * R) ≤
        (IsSumLtPred30 μ₁ X lam R + IsSumLtPred30 μ₂ Y mu R) / 8 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 ε hε prop_fld_734
  obtain ⟨θ₁, hθ₁, h_step_hyp_3138, hD⟩ := combinatorics_graph_le_lem_1796 witt_subspace_eq_of_mvpoly_poly_lem_350 ε hε prop_fld_734
  obtain ⟨val_fld_6330, hθ₀, -, IsConvexMeasureExistsPred82⟩ := combinatorics_graph_le_lem_2484 witt_subspace_eq_of_mvpoly_poly_lem_350 ε hε prop_fld_734
  refine ⟨min θ₁ val_fld_6330, lt_min hθ₁ hθ₀, (min_le_left _ _).trans (by linarith), ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : IsAbsLtPred μ₁ μ₂ X Y 0 ≤ val_fld_6330 := ht.trans (min_le_right _ _)
    have a₁ := combinatorics_graph_le_lem_24 IsConvexMeasureExistsPred82 μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := combinatorics_graph_le_lem_24 IsConvexMeasureExistsPred82 μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := combinatorics_graph_le_lem_36 IsConvexMeasureExistsPred82 μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := combinatorics_graph_le_lem_36 IsConvexMeasureExistsPred82 μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := combinatorics_graph_le_lem_2532 μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := combinatorics_graph_le_lem_2532 μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := combinatorics_graph_le_lem_2532 μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := combinatorics_graph_le_lem_2532 μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [ConvexMeasureNs808.core_arithmetic_eq_lem_13736 μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      combinatorics_graph_eq_zero_lem_418 μ₁ h₁ X lam (by linarith) (by linarith),
      combinatorics_graph_eq_zero_lem_418 μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hθ : min θ₁ val_fld_6330 ≤ θ₁ := min_le_left _ _
    have ht' : IsAbsLtPred μ₁ μ₂ X Y r ≤ θ₁ := ht.trans hθ
    have h_le_hyp_7308 : (r : ℝ) ≤ θ₁ * R := hrR.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ₁ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right h_step_hyp_3138 (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := combinatorics_graph_le_lem_896 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR h_le_hyp_7308 ht'
    have a₂ := combinatorics_graph_le_lem_896 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR h_le_hyp_7308 ht'
    have b₁ := combinatorics_graph_le_lem_528 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR h_le_hyp_7308 ht'
    have b₂ := combinatorics_graph_le_lem_528 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR h_le_hyp_7308 ht'
    have c₁ := combinatorics_graph_le_lem_2532 μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := combinatorics_graph_le_lem_2532 μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := combinatorics_graph_le_lem_2532 μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := combinatorics_graph_le_lem_2532 μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [combinatorics_graph_eq_lem_4920, combinatorics_graph_eq_lem_4920, combinatorics_graph_eq_lem_4920, combinatorics_graph_eq_lem_4920]
    linarith

end Corollaries.SumProduct.CombinatoricsGraphNs310
