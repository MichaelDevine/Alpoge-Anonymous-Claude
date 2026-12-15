module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

namespace MatrixLinearStateNs
variable (σ : MatrixLinearStateNs K) (C : Finset K)

private noncomputable def IsSubmoduleIffPred (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2

private noncomputable def val_prod_le_lem (y : K × K) : Finset K := (σ.IsSubmoduleIffPred C y).image Prod.snd


private lemma witt_subspace_iff_lem_130 {y p : K × K} :
    p ∈ σ.IsSubmoduleIffPred C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter

private lemma witt_subspace_mem_lem_646 {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.IsSubmoduleIffPred C y :=
  (σ.witt_subspace_iff_lem_130 C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩

private lemma tensor_liouville_eq_lem_860 {y p : K × K} (hp : p ∈ σ.IsSubmoduleIffPred C y) : σ.IsSubmoduleIffPred C p = σ.IsSubmoduleIffPred C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.witt_subspace_iff_lem_130 C).1 hp
  ext z
  rw [σ.witt_subspace_iff_lem_130 C, σ.witt_subspace_iff_lem_130 C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩

private lemma witt_subspace_mem_lem_118 {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.IsSubmoduleIffPred C y) : y ∈ σ.IsSubmoduleIffPred C p := by
  rw [σ.tensor_liouville_eq_lem_860 C hp]; exact σ.witt_subspace_mem_lem_646 C hy

private lemma witt_subspace_subset_lem_4 (y : K × K) : σ.IsSubmoduleIffPred C y ⊆ σ.A' ×ˢ C := filter_subset _ _

private lemma witt_subspace_eq_lem_10 (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.IsSubmoduleIffPred C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨h_lt_hyp_808, h1, -⟩ := (σ.witt_subspace_iff_lem_130 C).1 hp
  obtain ⟨-, h_eq_hyp_8490, -⟩ := (σ.witt_subspace_iff_lem_130 C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 h_lt_hyp_808).2)
  have : p.1 = p'.1 := by
    rw [← e] at h_eq_hyp_8490
    exact mul_right_cancel₀ hc (h1.trans h_eq_hyp_8490.symm)
  exact Prod.ext this e

private lemma sum_mem_lem_1594 (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.val_prod_le_lem C y) = #(σ.IsSubmoduleIffPred C y) :=
  card_image_of_injOn (σ.witt_subspace_eq_lem_10 C h0 y)

private lemma sum_mem_lem_1932 (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.val_prod_le_lem C y, g c = ∑ p ∈ σ.IsSubmoduleIffPred C y, g p.2 :=
  sum_image (σ.witt_subspace_eq_lem_10 C h0 y)

private lemma witt_subspace_mem_lem_652 {y p : K × K} (hp : p ∈ σ.IsSubmoduleIffPred C y) : σ.val_prod_le_lem C p = σ.val_prod_le_lem C y := by
  rw [val_prod_le_lem, val_prod_le_lem, σ.tensor_liouville_eq_lem_860 C hp]

private lemma witt_subspace_mem_lem_236 {y : K × K} {c : K} (hc : c ∈ σ.val_prod_le_lem C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨h_lt_hyp_808, -, -, h⟩ := (σ.witt_subspace_iff_lem_130 C).1 hp
  exact ⟨(mem_product.1 h_lt_hyp_808).2, h⟩

private lemma sum_mem_lem_900 (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.IsSubmoduleIffPred C y, h p) / #(σ.IsSubmoduleIffPred C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.IsSubmoduleIffPred C y, h p) / #(σ.IsSubmoduleIffPred C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.IsSubmoduleIffPred C y then h p / #(σ.IsSubmoduleIffPred C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.witt_subspace_subset_lem_4 C y)]
        exact sum_congr rfl fun p hp => by rw [σ.tensor_liouville_eq_lem_860 C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.IsSubmoduleIffPred C p then h p / #(σ.IsSubmoduleIffPred C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.IsSubmoduleIffPred C y
        · simp only [hpy, σ.witt_subspace_mem_lem_118 C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.IsSubmoduleIffPred C p := fun h => hpy (σ.witt_subspace_mem_lem_118 C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.witt_subspace_subset_lem_4 C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.IsSubmoduleIffPred C p) := by exact_mod_cast card_pos.2 ⟨p, σ.witt_subspace_mem_lem_646 C hp⟩
        field_simp

private lemma sum_mem_lem_1724 (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.val_prod_le_lem C y, G (σ.val_prod_le_lem C y) c) / #(σ.val_prod_le_lem C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.val_prod_le_lem C y) y.2 := by
  rw [← σ.sum_mem_lem_900 C (fun p => G (σ.val_prod_le_lem C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.sum_mem_lem_1932 C h0, σ.sum_mem_lem_1594 C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.witt_subspace_mem_lem_652 C hp]

private lemma sum_mem_lem_950 (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]

private lemma witt_subspace_iff_lem_68 {B : Finset K} {ω h_step_hyp_41136 : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.core_arithmetic_eq_lem_9530 ω = σ.core_arithmetic_eq_lem_9530 h_step_hyp_41136 ↔ (ω.1, ω.2.2) ∈ σ.IsSubmoduleIffPred C (h_step_hyp_41136.1, h_step_hyp_41136.2.2) := by
  rw [σ.witt_subspace_iff_lem_130 C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩

private lemma sum_mem_lem_1904 {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.schemes_curves_eq_lem_2 B C).sumDef_6 (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.sum_mem_lem_950 C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]

private lemma sum_mem_lem_1266 {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred σ.core_arithmetic_eq_lem_9530).normDef_24 (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.val_prod_le_lem C y).filter (E y.1 y.2)) : ℝ) / #(σ.val_prod_le_lem C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ h_step_hyp_41136 ∈ X, (σ.schemes_curves_eq_lem_2 B C).normDef_24 (fun ω => σ.core_arithmetic_eq_lem_9530 ω = σ.core_arithmetic_eq_lem_9530 h_step_hyp_41136) =
      #B * #(σ.IsSubmoduleIffPred C (h_step_hyp_41136.1, h_step_hyp_41136.2.2)) / #X := by
    intro h_step_hyp_41136 _
    rw [CoreArithmeticNs1810.normDef_24, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.IsSubmoduleIffPred C (h_step_hyp_41136.1, h_step_hyp_41136.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.IsSubmoduleIffPred C (h_step_hyp_41136.1, h_step_hyp_41136.2.2) <;> simp [h, σ.witt_subspace_iff_lem_68 C hω, MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, hX]
    rw [σ.sum_mem_lem_950 C B (fun a c => if (a, c) ∈ σ.IsSubmoduleIffPred C (h_step_hyp_41136.1, h_step_hyp_41136.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.witt_subspace_subset_lem_4 C _), sum_const, nsmul_eq_mul]
    ring
  rw [CoreArithmeticNs1810.normDef_24, sum_filter]
  have hsupp : ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred σ.core_arithmetic_eq_lem_9530).supp = (X ×ˢ X).filter (fun p => σ.core_arithmetic_eq_lem_9530 p.1 = σ.core_arithmetic_eq_lem_9530 p.2) := by
    ext p; simp [CoreArithmeticNs1810.IsSumEqPred, MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.val_prod_le_lem C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.val_prod_le_lem C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.IsSubmoduleIffPred C (ω.1, ω.2.2)) / #X) with core_arithmetic_eq_lem_15176
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.IsSubmoduleIffPred C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.witt_subspace_mem_lem_646 C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.IsSubmoduleIffPred C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' h_step_hyp_25444 => ?_) ?_
    · have hw : ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred σ.core_arithmetic_eq_lem_9530).w (ω, ω') = v := by
        show (σ.schemes_curves_eq_lem_2 B C).w ω * (σ.schemes_curves_eq_lem_2 B C).w ω' / (σ.schemes_curves_eq_lem_2 B C).normDef_24 (fun x => σ.core_arithmetic_eq_lem_9530 x = σ.core_arithmetic_eq_lem_9530 ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.core_arithmetic_eq_lem_9530 ω = σ.core_arithmetic_eq_lem_9530 ω' ↔ (ω'.1, ω'.2.2) ∈ σ.IsSubmoduleIffPred C (ω.1, ω.2.2) := eq_comm.trans (σ.witt_subspace_iff_lem_68 C h_step_hyp_25444)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.IsSubmoduleIffPred C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.sum_mem_lem_950 C B (fun a c => if (a, c) ∈ σ.IsSubmoduleIffPred C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.IsSubmoduleIffPred C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.IsSubmoduleIffPred C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.witt_subspace_subset_lem_4 C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.val_prod_le_lem C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.IsSubmoduleIffPred C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [MatrixLinearStateNs.val_prod_le_lem, filter_image]
      exact card_image_of_injOn ((σ.witt_subspace_eq_lem_10 C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.sum_mem_lem_1594 C h0, core_arithmetic_eq_lem_15176, hXY]
    field_simp
  rw [σ.sum_mem_lem_950 C B (fun a c => (#((σ.val_prod_le_lem C (a, c)).filter (E a c)) : ℝ) / #(σ.val_prod_le_lem C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp

private lemma witt_subspace_le_lem_1112 {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (h_step_hyp_23802 : (#(σ.schemes_curves_prop_lem_1272 B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.IsSubmoduleIffPred C y)) := by
  have h_lt_hyp_1470 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.IsSubmoduleIffPred C (a, c)) < R₀) : ℝ) ≤
      #C / 2 + (if a ∈ σ.schemes_curves_prop_lem_1272 B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.schemes_curves_prop_lem_1272 B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.IsSubmoduleIffPred C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.convexMeasureDef_866 C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.convexMeasureDef_866 C a p.2 < R₀) =
          #B * #(C.filter fun c => σ.convexMeasureDef_866 C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.convexMeasureDef_866 C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.IsSubmoduleIffPred C (a, c)) < R₀) = #(C.filter fun c => σ.convexMeasureDef_866 C a c < R₀) := rfl
      rw [e]
      nlinarith
  have h_le_hyp_2026 : #((σ.A' ×ˢ C).filter fun y => #(σ.IsSubmoduleIffPred C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.IsSubmoduleIffPred C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.IsSubmoduleIffPred C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.schemes_curves_prop_lem_1272 B C R₀) * #C / 2 := by
    rw [h_le_hyp_2026, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.schemes_curves_prop_lem_1272 B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have h_le_hyp_7034 := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.IsSubmoduleIffPred C y))
  simp_rw [not_le] at h_le_hyp_7034
  have h_le_hyp_7490 : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.IsSubmoduleIffPred C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.IsSubmoduleIffPred C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast h_le_hyp_7034
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith

end MatrixLinearStateNs

private noncomputable def IsCoreArithmeticExistsPred22 (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0

omit [NumberField K] in
private lemma sum_mem_lem_1432 {Γ : Finset K} (h : Γ.Nonempty) : IsCoreArithmeticExistsPred22 Γ ∈ Γ := by
  simp only [IsCoreArithmeticExistsPred22, h, ↓reduceDIte]
  exact h.choose_spec

omit [Field K] [NumberField K] in
private lemma sum_mem_lem_1898 (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl

omit [NumberField K] in
private lemma witt_subspace_lt_of_inf_place_lem_4 {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (artin_galois_le_lem_16 K).r c c')
    (w : InfinitePlace K) : w c < 2 * w c' := by
  have e : ⌊Real.logb 2 (w c)⌋ = ⌊Real.logb 2 (w c')⌋ := congrFun h w
  have p : 0 < w c := w.pos_iff.2 hc
  have p' : 0 < w c' := w.pos_iff.2 hc'
  have h1 : Real.logb 2 (w c) < (⌊Real.logb 2 (w c')⌋ : ℝ) + 1 := e ▸ Int.lt_floor_add_one _
  have h2 : (⌊Real.logb 2 (w c')⌋ : ℝ) ≤ Real.logb 2 (w c') := Int.floor_le _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) p] at h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) p'] at h2
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  linarith

theorem witt_subspace_eq_lem_98 : IsPrimeSpectrumExistsPred := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ h_step_hyp_44066 hR₀ hB hC h_step_hyp_23740 h_log_eq_hyp_24 hP h_eq_hyp_9392 hst mvpoly_poly_supp_mem_lem_114
  obtain ⟨zmodDef_48, -, h_step_hyp_23802, -⟩ := hst
  choose! Δ m mvpoly_poly_supp_mem_lem_114 using mvpoly_poly_supp_mem_lem_114
  have h_step_hyp_36436 : (σ.A' ×ˢ C).Nonempty := zmodDef_48.2.1.product hC
  have h_lt_hyp_2004 : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast h_step_hyp_36436.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.val_prod_le_lem C),
      (#((σ.A' ×ˢ C).filter fun y => σ.val_prod_le_lem C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.val_prod_le_lem C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.val_prod_le_lem C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have coeff_ne_zero_of_val_lem : ∀ y ∈ σ.A' ×ˢ C, (σ.val_prod_le_lem C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.witt_subspace_mem_lem_646 C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.val_prod_le_lem C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.val_prod_le_lem C y = Γ) / #(σ.A' ×ˢ C),
    σ.IsPrimeSpectrumMemPred P C, Δ, fun q Γ => m q (IsCoreArithmeticExistsPred22 Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨coeff_ne_zero_of_val_lem y hy, fun h => h_log_eq_hyp_24 (σ.witt_subspace_mem_lem_236 C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨h_eq_zero_hyp_128, h1⟩ := σ.witt_subspace_mem_lem_236 C hc
    obtain ⟨h_le_hyp_5740, h2⟩ := σ.witt_subspace_mem_lem_236 C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, witt_subspace_lt_of_inf_place_lem_4 (ne_of_mem_of_not_mem h_eq_zero_hyp_128 h_log_eq_hyp_24) (ne_of_mem_of_not_mem h_le_hyp_5740 h_log_eq_hyp_24)
      (h_eq_hyp_9392 hr)⟩
    by_cases h_ideal_hyp_104 : q ∈ P
    · simp only [MatrixLinearStateNs.IsPrimeSpectrumMemPred, mem_filter, not_and, not_or, not_not] at hq
      exact (hq h_ideal_hyp_104).2 c h_eq_zero_hyp_128 c' h_le_hyp_5740 hr
    · rw [hP q h_ideal_hyp_104 c (mem_union_right _ h_eq_zero_hyp_128), hP q h_ideal_hyp_104 c' (mem_union_right _ h_le_hyp_5740)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ h_lt_hyp_2004]
    have h4 := σ.witt_subspace_le_lem_1112 C hB h_step_hyp_44066 h_step_hyp_23802
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.val_prod_le_lem C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.IsSubmoduleIffPred C y) :=
      filter_congr fun y _ => by rw [σ.sum_mem_lem_1594 C h_log_eq_hyp_24]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, matrix_linear_eq_lem_5150, -⟩, h_step_hyp_10114⟩ := mvpoly_poly_supp_mem_lem_114 q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q (IsCoreArithmeticExistsPred22 Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.sum_mem_lem_1724 C h_log_eq_hyp_24 fun Γ c => |(nat_deg_exists_lem q c : ℝ) - m q (IsCoreArithmeticExistsPred22 Γ)|]
      rw [σ.sum_mem_lem_1904 C hB fun _ c => |(nat_deg_exists_lem q c : ℝ) - m q c|] at matrix_linear_eq_lem_5150
      refine le_trans (le_of_eq ?_) matrix_linear_eq_lem_5150
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨h_lt_hyp_808, h1⟩ := σ.witt_subspace_mem_lem_236 C (sum_mem_lem_1432 (coeff_ne_zero_of_val_lem y hy))
      rw [← hm _ (mem_product.1 hy).2 _ h_lt_hyp_808 h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine h_step_hyp_10114.trans (le_of_eq ?_)
      rw [MatrixLinearStateNs.IsPrimeSpectrumLePred, σ.sum_mem_lem_1266 C hB h_log_eq_hyp_24 fun a c c' =>
        R₀ ≤ σ.convexMeasureDef_866 C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.val_prod_le_lem C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.sum_mem_lem_1724 C h_log_eq_hyp_24 G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.convexMeasureDef_866 C y.1 y.2 = #(σ.val_prod_le_lem C y) := (σ.sum_mem_lem_1594 C h_log_eq_hyp_24 y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := sum_mem_lem_1898 (σ.val_prod_le_lem C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp

end Corollaries.SumProduct
