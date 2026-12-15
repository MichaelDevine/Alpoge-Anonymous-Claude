module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.CombinatoricsGraph.ExplicitConstantsFormCombinatoricsGraphLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs672SumMem256
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs424CombinatoricsGraphIff
public import Proofs.CoreArithmetic.SumProductSum614

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real CoreArithmeticNs1374 CoreArithmeticNs2244 CoreArithmeticNs2732 CombinatoricsGraphNs424
open scoped Classical

theorem abs_le_lem_1728 (ε θ : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (hθ : 0 < θ) (h_step_hyp_16452 : θ ≤ 1 / 2) :
    0 < (ε * θ / 24) ^ 2 / 2 ∧ (ε * θ / 24) ^ 2 / 2 ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < IsAbsLtPred μ₁ μ₂ X Y (r - 1 : ℕ) →
      (ε * θ / 24) ^ 2 / 2 ≤ ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumEqPred W).normDef_24 (fun p =>
          (⌈(ε * θ / 24) ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr h_norm_le_hyp_48
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂ with h_step_hyp_31554
  have hν : ν.IsSumLePred20 := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with h_step_hyp_13634
  have h_le_hyp_2576 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have h_mem_hyp_1262 : logDef_64 (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := log_abs_le_lem_166 matrix_linear_exists_lem_1318.le core_arithmetic_eq_lem_1284
    rw [h_step_hyp_13634]; rw [ht] at this; linarith
  have h_eq_hyp_2206 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.IsSumEqPred W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [CoreArithmeticNs1810.IsSumEqPred, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have h_step_hyp_22396 := abelian_heights_le_lem_348 ν hν W
  have h_card_hyp_2 : μ₁.normDef_24 (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine combinatorics_graph_le_lem_874 μ₁ h₁.1 fun ω _ h => ?_
    rw [h_eq_hyp_2206] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have h_step_hyp_58904 : μ₂.normDef_24 (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine combinatorics_graph_le_lem_874 μ₂ h₂.1 fun ω _ h => ?_
    rw [h_eq_hyp_2206] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : CoreArithmeticNs1810 Ω') (hμ : μ.IsSumLePred20) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.normDef_24 (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.normDef_24 fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) cl < ν.abelianHeightsDef_846 (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.IsSumEqPred W).normDef_24 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D h_step_hyp_40276 hnc h_eq_hyp_6070
    refine abs_le_lem_1618 ν hν W D r hr (t ^ 2 / 2) c (by positivity) h_le_hyp_2576 h_mem_hyp_1262 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have h_le_hyp_10940 : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := combinatorics_graph_le_lem_1838 μ hμ Z cl h_step_hyp_40276 _ hρ
    have hmono := combinatorics_graph_le_lem_2374 μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt h_le_hyp_10940 h)
    have hH : θ / 8 < μ.abelianHeightsDef_846 (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.abelianHeightsDef_846 (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [h_step_hyp_13634]; nlinarith
      linarith
  have h_step_hyp_25796 : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.IsSumEqPred W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.IsSumEqPred W).normDef_24 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.IsSumEqPred W).normDef_24 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (combinatorics_graph_le_lem_2374 _ h_step_hyp_22396 fun p hp hle => (hD p hp) ▸ hle)
  have h_step_hyp_56650 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.IsSumEqPred W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have h_step_hyp_34860 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.IsSumEqPred W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have h_step_hyp_6324 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.normDef_24 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.normDef_24 fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have h_step_hyp_29898 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.normDef_24 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.normDef_24 fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have h_eq_hyp_914 : θ / 4 < μ₁.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.normDef_24 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold IsAbsLtPred at h_norm_le_hyp_48
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases h_eq_hyp_914 with h | h | h | h
  · exact h_step_hyp_25796 (fun ω => 1 * X ω.1) (h_step_hyp_56650 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (h_step_hyp_6324 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_step_hyp_25796 (fun ω => -1 * X ω.1) (h_step_hyp_56650 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (h_step_hyp_6324 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact h_step_hyp_25796 (fun ω => 1 * Y ω.2) (h_step_hyp_34860 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (h_step_hyp_29898 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_step_hyp_25796 (fun ω => -1 * Y ω.2) (h_step_hyp_34860 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (h_step_hyp_29898 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)


theorem core_arithmetic_prop_lem_1132 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogEqZeroPred) (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (h_le_hyp_564 : θ ≤ 1 / 4) (hW : CoreArithmeticNs2830 ε θ) :
    CoreArithmeticNs3818 ε ((ε * θ / 24) ^ 2 / 2) (52 / (θ * ((ε * θ / 24) ^ 2 / 2))) := by
  have decay := @combinatorics_graph_le_lem_1402 witt_subspace_eq_of_mvpoly_poly_lem_350 ε hε θ hθ h_le_hyp_564 hW
  obtain ⟨hκ, h_le_hyp_2576, sc⟩ := abs_le_lem_1728 ε θ hε prop_fld_734 hθ (by linarith)
  set κ₁ := (ε * θ / 24) ^ 2 / 2 with hκ₁
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  have H : IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W := ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩
  obtain ⟨d0, derivDef_48⟩ := decay μ₁ μ₂ X lam Y mu W H
  have ex : ∃ r : ℕ, IsAbsLtPred μ₁ μ₂ X Y r ≤ θ := by
    obtain ⟨T, hT⟩ := CombinatoricsGraphNs672.combinatorics_graph_eq_zero_lem_88 μ₁ μ₂ X Y
    exact ⟨T, hT ▸ hθ.le⟩
  by_cases hr : Nat.find ex = 0
  · left
    apply d0
    have := Nat.find_spec ex
    rwa [hr, Nat.cast_zero] at this
  · right
    set r := Nat.find ex with h_step_hyp_7974
    have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have hlt : θ < IsAbsLtPred μ₁ μ₂ X Y ((r - 1 : ℕ) : ℝ) :=
      lt_of_not_ge (Nat.find_min ex (by omega))
    have hs := sc μ₁ μ₂ X lam Y mu W H r r1 hlt
    set R₁ := ⌈(r : ℝ) / θ⌉₊ with hR₁
    have h_le_hyp_12184 : 1 ≤ R₁ := Nat.one_le_iff_ne_zero.mpr (by
      rw [hR₁]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hE := CombinatoricsGraphNs672.abs_le_lem_2050 μ₁ μ₂ X lam Y mu h₁ h₂ R₁ h_le_hyp_12184 (fun R hR => by
      apply derivDef_48 r R r1 (Nat.find_spec ex)
      have h1 : (r : ℝ) / θ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
      rw [div_le_iff₀ hθ] at h1
      linarith)
    refine ⟨⌈κ₁ * r⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hs, ?_⟩
    have hc1 : (R₁ : ℝ) ≤ r / θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h_eq_hyp_9246 : 1 ≤ (r : ℝ) / θ := by rw [le_div_iff₀ hθ]; linarith
    have hΔ : κ₁ * r ≤ (⌈κ₁ * r⌉₊ : ℝ) := Nat.le_ceil _
    have key : 26 * (R₁ : ℝ) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ := by
      have : 52 / (θ * κ₁) * (κ₁ * r) = 52 * (r / θ) := by field_simp
      have h3 : 52 / (θ * κ₁) * (κ₁ * r) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      linarith
    linarith


theorem CoreArithmeticNs3818.mono {ε κ₁ K₁ h_step_hyp_47846 K₁' : ℝ} (h : CoreArithmeticNs3818 ε κ₁ K₁) (hκ : h_step_hyp_47846 ≤ κ₁) (hK : K₁ ≤ K₁') :
    CoreArithmeticNs3818 ε h_step_hyp_47846 K₁' := by
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  rcases h μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂ with h0 | ⟨Δ, hΔ, hp, hE⟩
  · exact Or.inl h0
  · refine Or.inr ⟨Δ, hΔ, hκ.trans hp, hE.trans ?_⟩
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    nlinarith

theorem core_arithmetic_eq_lem_5774 : CoreArithmeticNs48 := by
  intro s ε prop_fld_734 h_lt_hyp_750
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have h_le_hyp_15174 : 1 ≤ s := by exact_mod_cast hs1
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ (5000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (1000 * s ^ 2) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by norm_num)
  have h_le_hyp_810 : 2 ^ 16 * s ^ 2 ≤ 2 ^ (1000 * s ^ 2) := by
    have det_eq_lem_132 : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ h_le_hyp_15174
    calc 2 ^ 16 * s ^ 2 ≤ 2 ^ 16 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (16 + s ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (1000 * s ^ 2) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have h_le_hyp_14862 : (2 : ℝ) ^ 16 * (s : ℝ) ^ 2 ≤ E := by rw [hE]; exact_mod_cast h_le_hyp_810
  have h_eq_hyp_6070 : (2 : ℝ) ^ (16000 * s ^ 2) = M ^ 3 * E := by
    rw [hM, hE, ← pow_mul, ← pow_add]; congr 1; ring
  have h_le_hyp_564 : 1 / M ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ M := by
      rw [hM]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (5000 * s ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact one_div_le_one_div_of_le (by norm_num) h4
  have h_ne_zero_hyp_2022 : 0 < 1 / M := by positivity
  have hW : CoreArithmeticNs2830 ε (1 / M) := by
    have h := (log_exp_le_lem_82 ε hε0 prop_fld_734).2.2
    refine h.mono ?_
    rw [hM]
    exact log_exp_le_lem_110 s ε prop_fld_734 h_lt_hyp_750
  have hB : CoreArithmeticNs3818 ε ((ε * (1 / M) / 24) ^ 2 / 2) (52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2))) :=
    core_arithmetic_prop_lem_1132 core_arithmetic_le_lem_932 ε hε0 prop_fld_734 (1 / M) h_ne_zero_hyp_2022 h_le_hyp_564 hW
  have hκ : 1 / (1152 * (s : ℝ) ^ 2 * M ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    have e1 : ε * (1 / M) / 24 = ε / (24 * M) := by field_simp
    have e2 : (1 : ℝ) / (1152 * (s : ℝ) ^ 2 * M ^ 2) = (1 / (s : ℝ) / (24 * M)) ^ 2 / 2 := by
      field_simp; ring
    rw [e1, e2]
    gcongr
  have h_le_hyp_9524 : 1152 * (s : ℝ) ^ 2 * M ^ 2 ≤ M ^ 3 * E := by
    have h1 : 1152 * (s : ℝ) ^ 2 ≤ M * E := by nlinarith
    calc 1152 * (s : ℝ) ^ 2 * M ^ 2 = (1152 * (s : ℝ) ^ 2) * M ^ 2 := by ring
      _ ≤ (M * E) * M ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ 3 * E := by ring
  have h1 : 1 / (2 : ℝ) ^ (16000 * s ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    rw [h_eq_hyp_6070]
    exact (one_div_le_one_div_of_le (by positivity) h_le_hyp_9524).trans hκ
  have h2 : 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ (2 : ℝ) ^ (16000 * s ^ 2) := by
    rw [h_eq_hyp_6070]
    have hpos : 0 < 1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2)) := by positivity
    calc 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ 52 / (1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2))) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul_of_nonneg_left hκ (by positivity))
      _ = 59904 * (s : ℝ) ^ 2 * M ^ 3 := by field_simp; ring
      _ ≤ M ^ 3 * E := by nlinarith [pow_pos (lt_of_lt_of_le one_pos hM1) 3]
  exact @CoreArithmeticNs3818.mono ε _ _ _ _ hB h1 h2

end Corollaries.SumProduct.ExplicitConstantsForm
