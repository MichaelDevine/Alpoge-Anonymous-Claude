module
public import Proofs.Finset.FinsetSumEq9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs6
open Finset Real LogFinsetNs3 ConvexLogNs FinsetSumNs9
open scoped Classical

variable {Ω γ : Type}

theorem aux_iff_lem_1723 (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

theorem finset_card_iff_lem_3 (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := aux_iff_lem_1723 j a
      have e2 := aux_iff_lem_1723 j b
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

theorem aux_le_lem_2722 (ν : aux_sym_4778 Ω) (hν : ν.sumDef_69) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (ν.aux_decl_2 W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)

theorem aux_le_lem_7165 (ν : aux_sym_4778 Ω) (hν : ν.sumDef_69) (W : Ω → γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (h_step_9480 : 2 * κ ≤ 1) (hc : logDef_113 (2 * κ) ≤ c)
    (h_step_4828 : ∀ j < r, c < ν.auxDef_13926 (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.aux_decl_2 W).aux_sym_10912 (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set aux_sym_1175 := ν.aux_decl_2 W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => aux_sym_1175.aux_sym_10912 (E j) with h_step_34025
  have hw : ∀ p, 0 ≤ aux_sym_1175.w p := aux_le_lem_2722 ν hν W
  have hq : ∀ j ∈ Finset.range r, c < logDef_113 (q j) := fun j hj =>
    (h_step_4828 j (Finset.mem_range.mp hj)).trans_le (aux_iff_lem_383 ν hν _ W)
  have aux_sym_2439 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have h_step_54435 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * aux_sym_1175.aux_sym_10912 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ aux_sym_1175.supp, aux_sym_1175.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [h_step_34025, aux_sym_4778.aux_sym_10912, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_ite, mul_comm]
      left
      congr
    have h_step_25190 : ∑ p ∈ aux_sym_1175.supp, aux_sym_1175.w p = 1 := by
      have := aux_eq_lem_7349 ν hν W
      simpa [aux_sym_4778.aux_sym_10912] using this
    have h2 : ∀ p ∈ aux_sym_1175.supp, aux_sym_1175.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then aux_sym_1175.w p else 0) + κ * r * aux_sym_1175.w p := by
      intro p _
      have hN := finset_card_iff_lem_3 (D p.1) (D p.2) r
      have aux_sym_3331 : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have h_step_35341 := mul_le_mul_of_nonneg_left aux_sym_3331 (hw p)
      have h_step_49592 : 0 ≤ κ * r * aux_sym_1175.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have h_step_13248 : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ aux_sym_1175.supp, aux_sym_1175.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ aux_sym_1175.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then aux_sym_1175.w p else 0) + κ * r * aux_sym_1175.w p) :=
          Finset.sum_le_sum h2
      _ = r * aux_sym_1175.aux_sym_10912 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_step_25190, ← Finset.sum_filter]
          simp [aux_sym_4778.aux_sym_10912]
  have h_step_54913 : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have aux_sym_5952 := convex_lem_2.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) h_step_54913 (fun j _ => Set.mem_Ici.mpr (aux_sym_2439 j))
  simp only [smul_eq_mul] at aux_sym_5952
  have aux_sym_8976 : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * logDef_113 (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * logDef_113 (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, h_step_54913, one_mul] at this
  have h_step_47938 : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * aux_sym_1175.aux_sym_10912 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * aux_sym_1175.aux_sym_10912 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        aux_sym_1175.aux_sym_10912 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (aux_sym_2439 j)
  have := aux_le_lem_5835 hm0 h_step_47938 h_step_9480
  linarith

section AuxStruct286
variable {Ω₁ Ω₂ α β : Type}

theorem aux_le_lem_8130 {Ω' : Type} (ν : aux_sym_4778 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.aux_sym_10912 E ≤ ν.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem aux_le_lem_3045 {Ω' : Type} (ν : aux_sym_4778 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.aux_sym_10912 G ≤ ν.aux_sym_10912 E + ν.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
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

theorem aux_le_lem_8633 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : logDef_113 (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [logDef_113]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have aux_sym_7560 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [logDef_113, aux_sym_7560]
  nlinarith

theorem aux_le_lem_6172 (μ : aux_sym_4778 Ω₁) (hμ : μ.sumDef_69) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (h_step_35556 : ∀ l, 2 * μ.aux_sym_10912 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.aux_sym_10912 fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.aux_sym_10912 (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine aux_le_lem_6005 μ hμ _ lam fun l => le_trans ?_ (h_step_35556 l)
  have := aux_le_lem_8130 μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith

theorem aux_sym_226 (ε θ : ℝ) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) (hθ : 0 < θ) (h_step_14488 : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), auxDef_2626 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < auxDef_45 μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.aux_decl_100 μ₂).aux_decl_2 W).aux_sym_10912 (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have aux_sym_9449 : 0 < t := by positivity
  have aux_sym_799 : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr h_step_14683
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.aux_decl_100 μ₂ with h_step_27830
  have hν : ν.sumDef_69 := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with h_step_12036
  have h_step_9480 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have h_step_15435 : logDef_113 (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := aux_le_lem_8633 aux_sym_9449.le aux_sym_799
    rw [h_step_12036]; rw [ht] at this; linarith
  have h_step_12771 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.aux_decl_2 W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [aux_sym_4778.aux_decl_2, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have h_step_19795 := aux_le_lem_2722 ν hν W
  have h_step_360 : μ₁.aux_sym_10912 (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine aux_le_lem_3045 μ₁ h₁.1 fun ω _ h => ?_
    rw [h_step_12771] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have h_step_52138 : μ₂.aux_sym_10912 (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine aux_le_lem_3045 μ₂ h₂.1 fun ω _ h => ?_
    rw [h_step_12771] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : aux_sym_4778 Ω') (hμ : μ.sumDef_69) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.aux_sym_10912 (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.aux_sym_10912 fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) cl < ν.auxDef_13926 (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.aux_decl_2 W).aux_sym_10912 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D h_step_35556 hnc h_step_34892
    refine aux_le_lem_7165 ν hν W D r hr (t ^ 2 / 2) c (by positivity) h_step_9480 h_step_15435 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have h_step_39101 : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := aux_le_lem_6172 μ hμ Z cl h_step_35556 _ hρ
    have hmono := aux_le_lem_8130 μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt h_step_39101 h)
    have hH : θ / 8 < μ.auxDef_13926 (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.auxDef_13926 (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [h_step_12036]; nlinarith
      linarith
  have h_step_22803 : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.aux_decl_2 W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.aux_decl_2 W).aux_sym_10912 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.aux_decl_2 W).aux_sym_10912 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (aux_le_lem_8130 _ h_step_19795 fun p hp hle => (hD p hp) ▸ hle)
  have h_step_50164 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.aux_decl_2 W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have h_step_30732 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.aux_decl_2 W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have h_step_5526 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.aux_sym_10912 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.aux_sym_10912 fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have h_step_26400 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.aux_sym_10912 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.aux_sym_10912 fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have h_step_5414 : θ / 4 < μ₁.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.aux_sym_10912 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold auxDef_45 at h_step_14683
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases h_step_5414 with h | h | h | h
  · exact h_step_22803 (fun ω => 1 * X ω.1) (h_step_50164 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (h_step_5526 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_step_22803 (fun ω => -1 * X ω.1) (h_step_50164 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (h_step_5526 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact h_step_22803 (fun ω => 1 * Y ω.2) (h_step_30732 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (h_step_26400 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_step_22803 (fun ω => -1 * Y ω.2) (h_step_30732 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (h_step_26400 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)

end AuxStruct286

end AuxNs3019.AuxNs6261.LogFinsetNs6
