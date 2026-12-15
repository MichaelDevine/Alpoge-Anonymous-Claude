module
public import Proofs.CoreArithmetic.CoreArithmeticNs2732SumMem1266

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CombinatoricsGraphNs424
open Finset Real CoreArithmeticNs1374 CoreArithmeticNs2244 CoreArithmeticNs2732
open scoped Classical

variable {Ω γ : Type}

theorem combinatorics_graph_iff_lem_416 (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

theorem card_abs_iff_lem (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := combinatorics_graph_iff_lem_416 j a
      have e2 := combinatorics_graph_iff_lem_416 j b
      push_cast at e1 e2
      rw [e1, e2] at h
      simp only [Finset.coe_Ico, Set.mem_Ico, min_le_iff, lt_max_iff]
      omega)
    (fun x _ y _ hxy => by simpa using hxy)
  rw [Int.card_Ico] at hsub
  have h0 : 0 ≤ max a b - min a b := by omega
  have : ((max a b - min a b).toNat : ℤ) = |a - b| := by
    rw [Int.toNat_of_nonneg h0, max_sub_min_eq_abs, abs_sub_comm]
  omega

theorem abelian_heights_le_lem_348 (ν : CoreArithmeticNs1810 Ω) (hν : ν.IsSumLePred20) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (ν.IsSumEqPred W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)

theorem abs_le_lem_1618 (ν : CoreArithmeticNs1810 Ω) (hν : ν.IsSumLePred20) (W : Ω → γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (h_le_hyp_2576 : 2 * κ ≤ 1) (hc : logDef_64 (2 * κ) ≤ c)
    (h_lt_hyp_186 : ∀ j < r, c < ν.abelianHeightsDef_846 (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.IsSumEqPred W).normDef_24 (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set core_arithmetic_eq_of_prime_lem_4 := ν.IsSumEqPred W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => core_arithmetic_eq_of_prime_lem_4.normDef_24 (E j) with h_step_hyp_38540
  have hw : ∀ p, 0 ≤ core_arithmetic_eq_of_prime_lem_4.w p := abelian_heights_le_lem_348 ν hν W
  have hq : ∀ j ∈ Finset.range r, c < logDef_64 (q j) := fun j hj =>
    (h_lt_hyp_186 j (Finset.mem_range.mp hj)).trans_le (core_arithmetic_iff_lem_222 ν hν _ W)
  have polynomial_rings_eq_lem_1442 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * core_arithmetic_eq_of_prime_lem_4.normDef_24 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ core_arithmetic_eq_of_prime_lem_4.supp, core_arithmetic_eq_of_prime_lem_4.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [h_step_hyp_38540, CoreArithmeticNs1810.normDef_24, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_ite, mul_comm]
      left
      congr
    have h_le_hyp_7034 : ∑ p ∈ core_arithmetic_eq_of_prime_lem_4.supp, core_arithmetic_eq_of_prime_lem_4.w p = 1 := by
      have := core_arithmetic_eq_lem_11454 ν hν W
      simpa [CoreArithmeticNs1810.normDef_24] using this
    have h2 : ∀ p ∈ core_arithmetic_eq_of_prime_lem_4.supp, core_arithmetic_eq_of_prime_lem_4.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then core_arithmetic_eq_of_prime_lem_4.w p else 0) + κ * r * core_arithmetic_eq_of_prime_lem_4.w p := by
      intro p _
      have hN := card_abs_iff_lem (D p.1) (D p.2) r
      have log_le_fld_16 : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have h_le_hyp_9900 := mul_le_mul_of_nonneg_left log_le_fld_16 (hw p)
      have h_eq_hyp_8678 : 0 ≤ κ * r * core_arithmetic_eq_of_prime_lem_4.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have h_lt_hyp_510 : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ core_arithmetic_eq_of_prime_lem_4.supp, core_arithmetic_eq_of_prime_lem_4.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ core_arithmetic_eq_of_prime_lem_4.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then core_arithmetic_eq_of_prime_lem_4.w p else 0) + κ * r * core_arithmetic_eq_of_prime_lem_4.w p) :=
          Finset.sum_le_sum h2
      _ = r * core_arithmetic_eq_of_prime_lem_4.normDef_24 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_le_hyp_7034, ← Finset.sum_filter]
          simp [CoreArithmeticNs1810.normDef_24]
  have h_sum_mem_hyp_160 : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have matrix_eq_zero_lem_168 := core_arithmetic_eq_lem_338.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) h_sum_mem_hyp_160 (fun j _ => Set.mem_Ici.mpr (polynomial_rings_eq_lem_1442 j))
  simp only [smul_eq_mul] at matrix_eq_zero_lem_168
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * logDef_64 (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * logDef_64 (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, h_sum_mem_hyp_160, one_mul] at this
  have h_eq_hyp_8354 : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * core_arithmetic_eq_of_prime_lem_4.normDef_24 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * core_arithmetic_eq_of_prime_lem_4.normDef_24 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        core_arithmetic_eq_of_prime_lem_4.normDef_24 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (polynomial_rings_eq_lem_1442 j)
  have := core_arithmetic_le_lem_3826 hm0 h_eq_hyp_8354 h_le_hyp_2576
  linarith

section CoreArithmeticNs3364
variable {Ω₁ Ω₂ α β : Type}

theorem combinatorics_graph_le_lem_2374 {Ω' : Type} (ν : CoreArithmeticNs1810 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.normDef_24 E ≤ ν.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem combinatorics_graph_le_lem_874 {Ω' : Type} (ν : CoreArithmeticNs1810 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.normDef_24 G ≤ ν.normDef_24 E + ν.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  calc ∑ ω ∈ ν.supp.filter G, ν.w ω ≤ ∑ ω ∈ ν.supp.filter E ∪ ν.supp.filter F, ν.w ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_union] at hω ⊢
        rcases h ω hω.1 hω.2 with h' | h'
        · exact Or.inl ⟨hω.1, h'⟩
        · exact Or.inr ⟨hω.1, h'⟩
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun ω (_ : ω ∈ ν.supp.filter E ∩ ν.supp.filter F) => hw ω]

theorem log_abs_le_lem_166 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : logDef_64 (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [logDef_64]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [logDef_64, polynomial_rings_mem_of_mvpoly_poly_lem_170]
  nlinarith

theorem combinatorics_graph_le_lem_1838 (μ : CoreArithmeticNs1810 Ω₁) (hμ : μ.IsSumLePred20) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (h_step_hyp_40276 : ∀ l, 2 * μ.normDef_24 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.normDef_24 fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.normDef_24 (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine core_arithmetic_le_lem_3920 μ hμ _ lam fun l => le_trans ?_ (h_step_hyp_40276 l)
  have := combinatorics_graph_le_lem_2374 μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith

theorem tensorLiouvilleDef_6 (ε θ : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (hθ : 0 < θ) (h_step_hyp_16452 : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), IsCoreArithmeticPropPred14 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < IsAbsLtPred μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumEqPred W).normDef_24 (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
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

end CoreArithmeticNs3364

end Corollaries.SumProduct.CombinatoricsGraphNs424
