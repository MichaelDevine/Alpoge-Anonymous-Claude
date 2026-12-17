module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

namespace AuxNs3019.AuxNs6261
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

namespace AuxNs343
variable (σ : AuxNs343 K) (C : Finset K)

private noncomputable def aux_sym_205 (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2

private noncomputable def aux_sym_5600 (y : K × K) : Finset K := (σ.aux_sym_205 C y).image Prod.snd


private lemma aux_iff_lem_2027 {y p : K × K} :
    p ∈ σ.aux_sym_205 C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter

private lemma aux_mem_lem_2681 {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.aux_sym_205 C y :=
  (σ.aux_iff_lem_2027 C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩

private lemma aux_lem_29859 {y p : K × K} (hp : p ∈ σ.aux_sym_205 C y) : σ.aux_sym_205 C p = σ.aux_sym_205 C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.aux_iff_lem_2027 C).1 hp
  ext z
  rw [σ.aux_iff_lem_2027 C, σ.aux_iff_lem_2027 C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩

private lemma aux_mem_lem_646 {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.aux_sym_205 C y) : y ∈ σ.aux_sym_205 C p := by
  rw [σ.aux_lem_29859 C hp]; exact σ.aux_mem_lem_2681 C hy

private lemma aux_subset_lem_141 (y : K × K) : σ.aux_sym_205 C y ⊆ σ.A' ×ˢ C := filter_subset _ _

private lemma aux_lem_186 (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.aux_sym_205 C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨h_step_20161, h1, -⟩ := (σ.aux_iff_lem_2027 C).1 hp
  obtain ⟨-, h_step_48525, -⟩ := (σ.aux_iff_lem_2027 C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 h_step_20161).2)
  have : p.1 = p'.1 := by
    rw [← e] at h_step_48525
    exact mul_right_cancel₀ hc (h1.trans h_step_48525.symm)
  exact Prod.ext this e

private lemma aux_eq_lem_12413 (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.aux_sym_5600 C y) = #(σ.aux_sym_205 C y) :=
  card_image_of_injOn (σ.aux_lem_186 C h0 y)

private lemma sum_eq_lem_813 (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.aux_sym_5600 C y, g c = ∑ p ∈ σ.aux_sym_205 C y, g p.2 :=
  sum_image (σ.aux_lem_186 C h0 y)

private lemma aux_eq_lem_16130 {y p : K × K} (hp : p ∈ σ.aux_sym_205 C y) : σ.aux_sym_5600 C p = σ.aux_sym_5600 C y := by
  rw [aux_sym_5600, aux_sym_5600, σ.aux_lem_29859 C hp]

private lemma aux_mem_lem_1037 {y : K × K} {c : K} (hc : c ∈ σ.aux_sym_5600 C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨h_step_20161, -, -, h⟩ := (σ.aux_iff_lem_2027 C).1 hp
  exact ⟨(mem_product.1 h_step_20161).2, h⟩

private lemma sum_eq_lem_404 (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.aux_sym_205 C y, h p) / #(σ.aux_sym_205 C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.aux_sym_205 C y, h p) / #(σ.aux_sym_205 C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.aux_sym_205 C y then h p / #(σ.aux_sym_205 C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.aux_subset_lem_141 C y)]
        exact sum_congr rfl fun p hp => by rw [σ.aux_lem_29859 C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.aux_sym_205 C p then h p / #(σ.aux_sym_205 C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.aux_sym_205 C y
        · simp only [hpy, σ.aux_mem_lem_646 C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.aux_sym_205 C p := fun h => hpy (σ.aux_mem_lem_646 C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.aux_subset_lem_141 C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.aux_sym_205 C p) := by exact_mod_cast card_pos.2 ⟨p, σ.aux_mem_lem_2681 C hp⟩
        field_simp

private lemma sum_mem_of_finset_lem_61 (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.aux_sym_5600 C y, G (σ.aux_sym_5600 C y) c) / #(σ.aux_sym_5600 C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.aux_sym_5600 C y) y.2 := by
  rw [← σ.sum_eq_lem_404 C (fun p => G (σ.aux_sym_5600 C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.sum_eq_lem_813 C h0, σ.aux_eq_lem_12413 C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.aux_eq_lem_16130 C hp]

private lemma aux_lem_15722 (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]

private lemma iff_of_finset_lem_32 {B : Finset K} {ω h_step_36316 : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.aux_sym_4220 ω = σ.aux_sym_4220 h_step_36316 ↔ (ω.1, ω.2.2) ∈ σ.aux_sym_205 C (h_step_36316.1, h_step_36316.2.2) := by
  rw [σ.aux_iff_lem_2027 C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩

private lemma sum_eq_of_finset_lem_146 {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.aux_decl_3 B C).sumDef_7 (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.aux_lem_15722 C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]

private lemma sum_lem_156 {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.aux_decl_3 B C).aux_decl_2 σ.aux_sym_4220).aux_sym_10912 (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.aux_sym_5600 C y).filter (E y.1 y.2)) : ℝ) / #(σ.aux_sym_5600 C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ h_step_36316 ∈ X, (σ.aux_decl_3 B C).aux_sym_10912 (fun ω => σ.aux_sym_4220 ω = σ.aux_sym_4220 h_step_36316) =
      #B * #(σ.aux_sym_205 C (h_step_36316.1, h_step_36316.2.2)) / #X := by
    intro h_step_36316 _
    rw [aux_sym_4778.aux_sym_10912, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.aux_sym_205 C (h_step_36316.1, h_step_36316.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.aux_sym_205 C (h_step_36316.1, h_step_36316.2.2) <;> simp [h, σ.iff_of_finset_lem_32 C hω, AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, hX]
    rw [σ.aux_lem_15722 C B (fun a c => if (a, c) ∈ σ.aux_sym_205 C (h_step_36316.1, h_step_36316.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.aux_subset_lem_141 C _), sum_const, nsmul_eq_mul]
    ring
  rw [aux_sym_4778.aux_sym_10912, sum_filter]
  have hsupp : ((σ.aux_decl_3 B C).aux_decl_2 σ.aux_sym_4220).supp = (X ×ˢ X).filter (fun p => σ.aux_sym_4220 p.1 = σ.aux_sym_4220 p.2) := by
    ext p; simp [aux_sym_4778.aux_decl_2, AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.aux_sym_5600 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.aux_sym_5600 C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.aux_sym_205 C (ω.1, ω.2.2)) / #X) with aux_sym_6589
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.aux_sym_205 C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.aux_mem_lem_2681 C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.aux_sym_205 C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' h_step_22505 => ?_) ?_
    · have hw : ((σ.aux_decl_3 B C).aux_decl_2 σ.aux_sym_4220).w (ω, ω') = v := by
        show (σ.aux_decl_3 B C).w ω * (σ.aux_decl_3 B C).w ω' / (σ.aux_decl_3 B C).aux_sym_10912 (fun x => σ.aux_sym_4220 x = σ.aux_sym_4220 ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.aux_sym_4220 ω = σ.aux_sym_4220 ω' ↔ (ω'.1, ω'.2.2) ∈ σ.aux_sym_205 C (ω.1, ω.2.2) := eq_comm.trans (σ.iff_of_finset_lem_32 C h_step_22505)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.aux_sym_205 C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.aux_lem_15722 C B (fun a c => if (a, c) ∈ σ.aux_sym_205 C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.aux_sym_205 C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.aux_sym_205 C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.aux_subset_lem_141 C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.aux_sym_5600 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.aux_sym_205 C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [AuxNs343.aux_sym_5600, filter_image]
      exact card_image_of_injOn ((σ.aux_lem_186 C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.aux_eq_lem_12413 C h0, aux_sym_6589, hXY]
    field_simp
  rw [σ.aux_lem_15722 C B (fun a c => (#((σ.aux_sym_5600 C (a, c)).filter (E a c)) : ℝ) / #(σ.aux_sym_5600 C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp

private lemma le_of_finset_lem_119 {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (h_step_21078 : (#(σ.aux_sym_8494 B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.aux_sym_205 C y)) := by
  have h_step_35682 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.aux_sym_205 C (a, c)) < R₀) : ℝ) ≤
      #C / 2 + (if a ∈ σ.aux_sym_8494 B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.aux_sym_8494 B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.aux_sym_205 C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.aux_sym_10513 C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.aux_sym_10513 C a p.2 < R₀) =
          #B * #(C.filter fun c => σ.aux_sym_10513 C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.aux_sym_10513 C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.aux_sym_205 C (a, c)) < R₀) = #(C.filter fun c => σ.aux_sym_10513 C a c < R₀) := rfl
      rw [e]
      nlinarith
  have h_step_7475 : #((σ.A' ×ˢ C).filter fun y => #(σ.aux_sym_205 C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.aux_sym_205 C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.aux_sym_205 C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.aux_sym_8494 B C R₀) * #C / 2 := by
    rw [h_step_7475, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.aux_sym_8494 B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have h_step_25190 := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.aux_sym_205 C y))
  simp_rw [not_le] at h_step_25190
  have h_step_26779 : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.aux_sym_205 C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.aux_sym_205 C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast h_step_25190
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith

end AuxNs343

private noncomputable def aux_sym_357 (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0

omit [NumberField K] in
private lemma aux_mem_lem_1882 {Γ : Finset K} (h : Γ.Nonempty) : aux_sym_357 Γ ∈ Γ := by
  simp only [aux_sym_357, h, ↓reduceDIte]
  exact h.choose_spec

omit [Field K] [NumberField K] in
private lemma sum_eq_of_finset_lem_144 (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl

omit [NumberField K] in
private lemma lt_of_place_lem_9 {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (aux_decl_198 K).r c c')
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

theorem aux_sym_590 : numberFieldFinsetDef_3 := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ h_step_38926 hR₀ hB hC h_step_21031 h_step_30890 hP h_step_53620 hst aux_sym_9897
  obtain ⟨aux_sym_1515, -, h_step_21078, -⟩ := hst
  choose! Δ m aux_sym_9897 using aux_sym_9897
  have h_step_32150 : (σ.A' ×ˢ C).Nonempty := aux_sym_1515.2.1.product hC
  have h_step_48149 : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast h_step_32150.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.aux_sym_5600 C),
      (#((σ.A' ×ˢ C).filter fun y => σ.aux_sym_5600 C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.aux_sym_5600 C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.aux_sym_5600 C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have aux_sym_8036 : ∀ y ∈ σ.A' ×ˢ C, (σ.aux_sym_5600 C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.aux_mem_lem_2681 C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.aux_sym_5600 C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.aux_sym_5600 C y = Γ) / #(σ.A' ×ˢ C),
    σ.finsetDef_9 P C, Δ, fun q Γ => m q (aux_sym_357 Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨aux_sym_8036 y hy, fun h => h_step_30890 (σ.aux_mem_lem_1037 C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨h_step_43568, h1⟩ := σ.aux_mem_lem_1037 C hc
    obtain ⟨h_step_20640, h2⟩ := σ.aux_mem_lem_1037 C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, lt_of_place_lem_9 (ne_of_mem_of_not_mem h_step_43568 h_step_30890) (ne_of_mem_of_not_mem h_step_20640 h_step_30890)
      (h_step_53620 hr)⟩
    by_cases h_step_38416 : q ∈ P
    · simp only [AuxNs343.finsetDef_9, mem_filter, not_and, not_or, not_not] at hq
      exact (hq h_step_38416).2 c h_step_43568 c' h_step_20640 hr
    · rw [hP q h_step_38416 c (mem_union_right _ h_step_43568), hP q h_step_38416 c' (mem_union_right _ h_step_20640)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ h_step_48149]
    have h4 := σ.le_of_finset_lem_119 C hB h_step_38926 h_step_21078
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.aux_sym_5600 C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.aux_sym_205 C y) :=
      filter_congr fun y _ => by rw [σ.aux_eq_lem_12413 C h_step_30890]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, aux_sym_4200, -⟩, h_step_8903⟩ := aux_sym_9897 q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q (aux_sym_357 Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.sum_mem_of_finset_lem_61 C h_step_30890 fun Γ c => |(aux_sym_61 q c : ℝ) - m q (aux_sym_357 Γ)|]
      rw [σ.sum_eq_of_finset_lem_146 C hB fun _ c => |(aux_sym_61 q c : ℝ) - m q c|] at aux_sym_4200
      refine le_trans (le_of_eq ?_) aux_sym_4200
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨h_step_20161, h1⟩ := σ.aux_mem_lem_1037 C (aux_mem_lem_1882 (aux_sym_8036 y hy))
      rw [← hm _ (mem_product.1 hy).2 _ h_step_20161 h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine h_step_8903.trans (le_of_eq ?_)
      rw [AuxNs343.auxDef_1209, σ.sum_lem_156 C hB h_step_30890 fun a c c' =>
        R₀ ≤ σ.aux_sym_10513 C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.aux_sym_5600 C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.sum_mem_of_finset_lem_61 C h_step_30890 G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.aux_sym_10513 C y.1 y.2 = #(σ.aux_sym_5600 C y) := (σ.aux_eq_lem_12413 C h_step_30890 y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := sum_eq_of_finset_lem_144 (σ.aux_sym_5600 C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp

end AuxNs3019.AuxNs6261
