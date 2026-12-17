module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.FinsetSumEq10
public import Proofs.Finset.FinsetSumEq8
public import Proofs.NumberField.NumberFieldFinset5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldFinsetNs2
open Finset NumberField IsDedekindDomain AuxNs6555
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem aux_le_lem_8761 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 (fun ω => E ω ∧ F ω) + μ.aux_sym_10912 (fun ω => ¬ F ω) := by
  unfold aux_sym_4778.aux_sym_10912
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩

theorem eq_of_finset_lem_324 {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (aux_sym_4778.aux_sym_250 (A' ×ˢ B ×ˢ C)).aux_sym_10912 (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [FinsetSumNs2.eq_of_finset_lem_306]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]

theorem aux_le_lem_1999 {B C : Finset K} {σ : AuxNs343 K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.aux_sym_8494 B C R₀) (h_step_43564 : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.aux_sym_10513 C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.aux_sym_10513 C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨h_step_43564, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.aux_sym_10513 C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.aux_sym_10513 C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.aux_sym_10513 C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.aux_sym_10513 C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.aux_sym_10513 C a c < R₀) = C.filter fun c => R₀ ≤ σ.aux_sym_10513 C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.aux_sym_10513 C a c) := by omega
  exact_mod_cast this

theorem le_of_finset_lem_98 {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : AuxNs343 K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.auxDef_8551 P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.aux_decl_3 B C).aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)).aux_sym_10912
      fun p => p.1.1 - p.2.1 ∉ auxDef_11150 q k) :
    κ / 4 ≤ ((σ.aux_decl_3 B C).aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)).aux_sym_10912
      fun x => x.1.1 - x.2.1 ∉ auxDef_11150 q k ∧ R₀ ≤ σ.aux_sym_10513 C x.1.1 x.1.2.2 := by
  have hμ := NumberFieldFinsetNs4.aux_lem_19987 hst.1.2.1 hB hC
  set ν := (σ.aux_decl_3 B C).aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1) with hν
  have h_step_25197 := NumberFieldFinsetNs4.aux_le_lem_2722 (σ.aux_decl_3 B C) hμ fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.aux_sym_8494 B C R₀
  have hg0 := FinsetSumNs11.le_of_finset_lem_95 σ.A' B C (fun p : K × K => (p.1 + p.2, aux_sym_269 P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ auxDef_11150 q k) (fun a c => R₀ ≤ σ.aux_sym_10513 C a c) good
    (fun a ha => by
      have h := aux_le_lem_1999 R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.aux_sym_10912 (fun x => x.1.1 - x.2.1 ∉ auxDef_11150 q k ∧ good x.1.1) ≤
      2 * ν.aux_sym_10912 (fun x => x.1.1 - x.2.1 ∉ auxDef_11150 q k ∧ R₀ ≤ σ.aux_sym_10513 C x.1.1 x.1.2.2) := hg0
  have hsplit := aux_le_lem_8761 ν h_step_25197 (fun x => x.1.1 - x.2.1 ∉ auxDef_11150 q k) (fun x => good x.1.1)
  have h_step_21078 : ν.aux_sym_10912 (fun x => ¬ good x.1.1) ≤ #(σ.aux_sym_8494 B C R₀) / #σ.A' := by
    rw [hν, FinsetSumNs2.aux_eq_lem_10979 (σ.aux_decl_3 B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← eq_of_finset_lem_324 σ.A' B C (σ.aux_sym_8494 B C R₀) (filter_subset _ _) hB hC]
    refine NumberFieldFinsetNs4.aux_le_lem_139 _ hμ.1 fun ω hω h => ?_
    have h_step_22505 : ω.1 ∈ σ.A' := by simpa [AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨h_step_22505, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.aux_sym_8494 B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith

end AuxNs3019.AuxNs6261.NumberFieldFinsetNs2
