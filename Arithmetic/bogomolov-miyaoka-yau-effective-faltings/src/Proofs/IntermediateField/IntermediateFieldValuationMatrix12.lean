import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs2968

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem aux_lem_37 (V : ValuationSubring F) {α β : Type} (s : Finset α) (u : Finset β) (f : α → F) (g : β → F) :
    (s ×ˢ u).sup (fun p => V.valuation (f p.1 * g p.2)) =
      s.sup (fun i => V.valuation (f i)) * u.sup (fun j => V.valuation (g j)) := by
  rw [Finset.sup_product_left]
  have h : ∀ x : V.ValueGroup, u.sup (fun j => x * V.valuation (g j)) = x * u.sup (fun j => V.valuation (g j)) :=
    fun x => (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => x * y) (fun _ _ h => by dsimp only; gcongr)
      (by simp [bot_eq_zero])).symm
  simp only [map_mul, h]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * u.sup (fun j => V.valuation (g j)))
    (fun _ _ h => by dsimp only; gcongr) (by simp [bot_eq_zero])).symm

theorem alg_hom_finset_le_lem_20 (hs : AuxNs96) (G H : Finset F)
    (h_step_27684 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → H.sup V.valuation ≤ G.sup V.valuation) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring F, (∀ a ∈ A, algebraMap Ω F a ∈ V) →
      H.sup V.valuation ≤ G.sup V.valuation := by
  have key : ∀ w ∈ H, ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • w ∈ aux_sym_5846 G V := fun w hw =>
    hs Ω F F G w fun V hV => (iff_of_finset_lem_49 V G w).2 ((Finset.le_sup hw).trans (h_step_27684 V hV))
  choose A hA using key
  refine ⟨H.attach.biUnion fun w => A w.1 w.2, fun V hV => Finset.sup_le fun w hw => ?_⟩
  have := hA w hw V 1 V.one_mem fun a ha => by
    rw [one_mul]
    exact hV a (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, ha⟩)
  rw [one_smul] at this
  exact (iff_of_finset_lem_49 V G w).1 this

theorem aux_iff_lem_991 (b : Valuation Ω ℝ≥0) (s : Finset (Fin ρ → Ω)) (f : Fin ρ → (Fin ρ → Ω) → Ω)
    (hf : ∀ j, ∑ e ∈ s, f j e • e = Pi.single j 1) (hs : ∀ e ∈ s, ∀ j, b (e j) ≤ 1)
    (hfb : ∀ j, ∀ e ∈ s, b (f j e) ≤ 1) (v : Fin ρ → Ω) :
    v ∈ Submodule.span b.integer (s : Set (Fin ρ → Ω)) ↔ ∀ j, b (v j) ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => simp
    | add x y _ _ hx hy => exact fun j => (b.map_add _ _).trans (max_le (hx j) (hy j))
    | smul c x _ hx =>
      intro j
      change b ((c : Ω) * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' c.2 (hx j)
  · intro aux_sym_6589
    have e : v = ∑ j, ∑ e ∈ s, (v j * f j e) • e := by
      simp_rw [mul_smul, ← Finset.smul_sum, hf]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun x hx => ?_
    have hc : v j * f j x ∈ b.integer := by
      rw [Valuation.mem_integer_iff, map_mul]
      exact mul_le_one' (aux_sym_6589 j) (hfb j x hx)
    exact Submodule.smul_mem _ (⟨_, hc⟩ : b.integer) (Submodule.subset_span hx)

theorem matrix_lem_110 (b : Valuation Ω ℝ≥0) {v : Fin ρ → Ω} (aux_sym_6589 : ∀ j, b (v j) ≤ 1) :
    v ∈ Submodule.span b.integer (Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω)) := by
  have e : v = ∑ j, v j • (1 : Matrix (Fin ρ) (Fin ρ) Ω) j := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (⟨v j, (Valuation.mem_integer_iff _ _).2 (aux_sym_6589 j)⟩ : b.integer)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem aux_le_lem_5930 (b : Valuation Ω ℝ≥0) {x y : Fin ρ → Ω} (hx : ∀ j, b (x j) ≤ 1) (hy : ∀ j, b (y j) ≤ 1) :
    b (x ⬝ᵥ y) ≤ 1 :=
  b.map_sum_le fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx j) (hy j)

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs2968

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36 AuxNs2968
open scoped NNReal Classical Matrix

theorem aux_sym_6706 : auxDef_12994 := by
  intro k aux_sym_3262 aux_sym_6598 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE n d hd
  have aux_sym_6281 := k.aux_sym_5298 hB
  have hC := k.aux_sym_5632
  obtain ⟨-, hd'⟩ := aux_sym_6598 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hd' n d hd
  have hf : ∀ j : Fin ρ, ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ aux_sym_4847 d, f e • e = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : Ω) ∈ Submodule.span Ω (aux_sym_4847 d : Set (Fin ρ → Ω)) := by rw [hd.base.2]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose f hf using hf
  let aux_sym_8878 : Finset F := (d ×ˢ (d ×ˢ d)).image fun p => p.1.g.2 * (p.2.1.g.2 * p.2.2.g.2)
  let aux_sym_5587 : Finset F := ((d ×ˢ (d ×ˢ d)) ×ˢ E.l).image fun p => p.1.1.s * (p.1.2.1.s * p.1.2.2.s) * p.2
  have h_step_39561 : ∀ V : ValuationSubring F, aux_sym_8878.sup V.valuation = aux_sym_178 d V ^ 3 := fun V => by
    have h1 := aux_lem_37 V d (d ×ˢ d) (fun i : AuxNs5020 Ω F ρ => i.g.2) (fun q : AuxNs5020 Ω F ρ × AuxNs5020 Ω F ρ => q.1.g.2 * q.2.g.2)
    have h2 := aux_lem_37 V d d (fun i : AuxNs5020 Ω F ρ => i.g.2) (fun i : AuxNs5020 Ω F ρ => i.g.2)
    simp only at h1 h2
    simp only [aux_sym_8878, Finset.sup_image, Function.comp_def]
    rw [h1, h2, aux_sym_178, pow_three]
  have h_step_2161 : ∀ V : ValuationSubring F, aux_sym_5587.sup V.valuation = aux_sym_6786 d V ^ 3 * E.l.sup V.valuation := fun V => by
    have h0 := aux_lem_37 V (d ×ˢ (d ×ˢ d)) E.l (fun q : AuxNs5020 Ω F ρ × AuxNs5020 Ω F ρ × AuxNs5020 Ω F ρ => q.1.s * (q.2.1.s * q.2.2.s))
      (fun q : F => q)
    have h1 := aux_lem_37 V d (d ×ˢ d) (fun i : AuxNs5020 Ω F ρ => i.s) (fun q : AuxNs5020 Ω F ρ × AuxNs5020 Ω F ρ => q.1.s * q.2.s)
    have h2 := aux_lem_37 V d d (fun i : AuxNs5020 Ω F ρ => i.s) (fun i : AuxNs5020 Ω F ρ => i.s)
    simp only at h0 h1 h2
    simp only [aux_sym_5587, Finset.sup_image, Function.comp_def]
    rw [h0, h1, h2, aux_sym_6786, pow_three]
  have h_step_27684 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → aux_sym_8878.sup V.valuation = aux_sym_5587.sup V.valuation :=
    fun V hV => by
      obtain ⟨h1, h2, -⟩ := hd.sec V hV
      rw [h_step_39561, h_step_2161, h1, h2, pow_succ]
  obtain ⟨A1, hA1⟩ := alg_hom_finset_le_lem_20 aux_sym_3262.aux_sym_10485 aux_sym_8878 aux_sym_5587 fun V hV => (h_step_27684 V hV).ge
  obtain ⟨A2, hA2⟩ := alg_hom_finset_le_lem_20 aux_sym_3262.aux_sym_10485 aux_sym_5587 aux_sym_8878 fun V hV => (h_step_27684 V hV).le
  have a1 := aux_lem_15195 aux_sym_6281 {t}
  have a2 := aux_lem_15195 aux_sym_6281 (Finset.univ.image E.κ)
  have a3 := aux_lem_15195 aux_sym_6281 ((Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
  have aux_sym_6438 := aux_lem_15195 aux_sym_6281 (d.image AuxNs5020.c)
  have aux_sym_6135 := aux_lem_15195 aux_sym_6281 ((aux_sym_4847 d ×ˢ Finset.univ).image fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
  have aux_sym_1912 := aux_lem_15195 aux_sym_6281 ((Finset.univ ×ˢ aux_sym_4847 d).image fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
  have a7 := aux_lem_15195 aux_sym_6281 (A1 ∪ A2)
  refine aux_lem_21580 (aux_sym_6281.both _ _ a1 (aux_sym_6281.both _ _ a2 (aux_sym_6281.both _ _ a3 (aux_sym_6281.both _ _ aux_sym_6438 (aux_sym_6281.both _ _ aux_sym_6135
    (aux_sym_6281.both _ _ aux_sym_1912 a7)))))) fun b ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ => ?_
  have ht : b.1 t ≤ 1 := (h1 t (Finset.mem_singleton_self t)).1
  have hκ : ∀ j, b.1 (E.κ j) ≤ 1 := fun j => (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have h_step_53136 : ∀ a j, b.1 (E.Ξ a j) ≤ 1 := fun a j =>
    (h3 _ (Finset.mem_image_of_mem (fun p : Fin r × Fin ρ => E.Ξ p.1 p.2) (Finset.mem_univ (a, j)))).1
  have hc : ∀ i ∈ d, b.1 i.c ≤ 1 ∧ (i.c ≠ 0 → b.1 i.c = 1) := fun i hi => h4 _ (Finset.mem_image_of_mem _ hi)
  have aux_sym_2136 : ∀ e ∈ aux_sym_4847 d, ∀ j, b.1 (e j) ≤ 1 := fun e he j =>
    (h5 _ (Finset.mem_image_of_mem (fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
      (Finset.mem_product.2 ⟨he, Finset.mem_univ j⟩ : (e, j) ∈ aux_sym_4847 d ×ˢ Finset.univ))).1
  have hfb : ∀ j, ∀ e ∈ aux_sym_4847 d, b.1 (f j e) ≤ 1 := fun j e he =>
    (aux_sym_10106 _ (Finset.mem_image_of_mem (fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
      (Finset.mem_product.2 ⟨Finset.mem_univ j, he⟩ : (j, e) ∈ Finset.univ ×ˢ aux_sym_4847 d))).1
  have hball : aux_decl_65 b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} := by
    ext v
    simp only [aux_decl_65, Set.mem_ofPred_eq, aux_iff_lem_991 b.1 (aux_sym_4847 d) f hf aux_sym_2136 hfb, Pi.smul_apply, smul_eq_mul, map_mul]
    constructor
    · intro h j
      obtain ⟨i, hi, aux_sym_8999⟩ := hd.base.1
      simpa [(hc i hi).2 aux_sym_8999] using h i hi j
    · exact fun h i hi j => mul_le_one' (hc i hi).1 (h j)
  have aux_sym_3753 : ∀ j, ∀ k, b.1 ((1 : Matrix (Fin ρ) (Fin ρ) Ω) j k) ≤ 1 := fun j k => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h_step_32201 : ∀ V, AuxNs1608 b.1 V → aux_sym_6786 d V ≠ 0 ∧ aux_sym_178 d V ≠ 0 ∧
      aux_sym_178 d V ^ 3 * aux_sym_8248 t E V = aux_sym_6786 d V ^ 3 * E.l.sup V.valuation := fun V hV => by
    have hA : ∀ a ∈ A1 ∪ A2, algebraMap Ω F a ∈ V := fun a ha => hV a (h7 a ha).1
    have e := le_antisymm (hA2 V fun a ha => hA a (Finset.mem_union_right _ ha))
      (hA1 V fun a ha => hA a (Finset.mem_union_left _ ha))
    have h_step_50472 : aux_sym_8248 t E V = 1 := by
      rw [aux_sym_8248, max_eq_left ((V.valuation_le_one_iff _).2 (hV t ht)), one_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 hg0
    refine ⟨fun h => hi ?_, fun h => hi' ?_, ?_⟩
    · have hle : V.valuation i.1.s ≤ aux_sym_6786 d V := Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.s) i.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · have hle : V.valuation i'.1.g.2 ≤ aux_sym_178 d V := Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.g.2) i'.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · rw [h_step_50472, mul_one, ← h_step_39561, ← h_step_2161, e]
  have hmem : ∀ v, v ∈ aux_decl_65 b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := fun v => by rw [hball]; rfl
  refine ⟨hball, ⟨1, 1, fun v aux_sym_6589 => matrix_lem_110 b.1 ((hmem v).1 aux_sym_6589), fun j => ⟨(hmem _).2 (aux_sym_3753 j),
    fun a => aux_le_lem_5930 b.1 (fun k => h_step_53136 a k) (aux_sym_3753 j)⟩, by simp, by simp⟩, fun v aux_sym_6589 => ?_, ?_, h_step_32201⟩
  · rw [map_mul]
    exact mul_le_one' (aux_le_lem_5930 b.1 hκ ((hmem v).1 aux_sym_6589)) ht
  · refine ⟨by simp, fun y V hV => ⟨1, one_ne_zero, by simp [aux_sym_6360], ?_⟩, fun q _ _ _ => by simp [sum_aux_3],
      fun q _ _ _ => by simp [sum_aux_3], fun q _ _ _ => by simp [sum_aux_3]⟩
    have hH : AuxNs1608 b.1 V := fun a ha => (hV _).2 ⟨y.aux_sym_1816 hC.fld_124 a, by
      rw [y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]; exact ha⟩
    simp only [map_one, one_mul]
    exact (h_step_32201 V hH).2.2.ge

end aux_sym_5167.AuxNs6225.AuxNs18
