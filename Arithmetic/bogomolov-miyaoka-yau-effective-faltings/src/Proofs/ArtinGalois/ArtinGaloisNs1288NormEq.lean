import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1288

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem norm_eq_lem (V : ValuationSubring F) {α β : Type} (s : Finset α) (u : Finset β) (f : α → F) (g : β → F) :
    (s ×ˢ u).sup (fun p => V.valuation (f p.1 * g p.2)) =
      s.sup (fun i => V.valuation (f i)) * u.sup (fun j => V.valuation (g j)) := by
  rw [Finset.sup_product_left]
  have h : ∀ x : V.ValueGroup, u.sup (fun j => x * V.valuation (g j)) = x * u.sup (fun j => V.valuation (g j)) :=
    fun x => (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => x * y) (fun _ _ h => by dsimp only; gcongr)
      (by simp [bot_eq_zero])).symm
  simp only [map_mul, h]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * u.sup (fun j => V.valuation (g j)))
    (fun _ _ h => by dsimp only; gcongr) (by simp [bot_eq_zero])).symm

theorem val_le_lem_258 (hs : CoreArithmeticNs48) (G H : Finset F)
    (h_step_hyp_31388 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → H.sup V.valuation ≤ G.sup V.valuation) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring F, (∀ a ∈ A, algebraMap Ω F a ∈ V) →
      H.sup V.valuation ≤ G.sup V.valuation := by
  have key : ∀ w ∈ H, ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V := fun w hw =>
    hs Ω F F G w fun V hV => (val_iff_lem_346 V G w).2 ((Finset.le_sup hw).trans (h_step_hyp_31388 V hV))
  choose A hA using key
  refine ⟨H.attach.biUnion fun w => A w.1 w.2, fun V hV => Finset.sup_le fun w hw => ?_⟩
  have := hA w hw V 1 V.one_mem fun a ha => by
    rw [one_mul]
    exact hV a (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, ha⟩)
  rw [one_smul] at this
  exact (val_iff_lem_346 V G w).1 this

theorem submodule_iff_of_lin_indep_lem_2 (b : Valuation Ω ℝ≥0) (s : Finset (Fin ρ → Ω)) (f : Fin ρ → (Fin ρ → Ω) → Ω)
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
  · intro core_arithmetic_eq_lem_15176
    have e : v = ∑ j, ∑ e ∈ s, (v j * f j e) • e := by
      simp_rw [mul_smul, ← Finset.smul_sum, hf]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun x hx => ?_
    have hc : v j * f j x ∈ b.integer := by
      rw [Valuation.mem_integer_iff, map_mul]
      exact mul_le_one' (core_arithmetic_eq_lem_15176 j) (hfb j x hx)
    exact Submodule.smul_mem _ (⟨_, hc⟩ : b.integer) (Submodule.subset_span hx)

theorem matrix_iff_lem_140 (b : Valuation Ω ℝ≥0) {v : Fin ρ → Ω} (core_arithmetic_eq_lem_15176 : ∀ j, b (v j) ≤ 1) :
    v ∈ Submodule.span b.integer (Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω)) := by
  have e : v = ∑ j, v j • (1 : Matrix (Fin ρ) (Fin ρ) Ω) j := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (⟨v j, (Valuation.mem_integer_iff _ _).2 (core_arithmetic_eq_lem_15176 j)⟩ : b.integer)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem norm_le_lem_688 (b : Valuation Ω ℝ≥0) {x y : Fin ρ → Ω} (hx : ∀ j, b (x j) ≤ 1) (hy : ∀ j, b (y j) ≤ 1) :
    b (x ⬝ᵥ y) ≤ 1 :=
  b.map_sum_le fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx j) (hy j)

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1288

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12 ArtinGaloisNs1288
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_6254 : IsArtinGaloisEqPred2052 := by
  intro k abs_exists_lem_148 matrix_eq_of_mvpoly_poly_lem_14 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE n d hd
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hB
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨-, hd'⟩ := matrix_eq_of_mvpoly_poly_lem_14 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hd' n d hd
  have hf : ∀ j : Fin ρ, ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ sum_eq_lem_1098 d, f e • e = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : Ω) ∈ Submodule.span Ω (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) := by rw [hd.base.2]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose f hf using hf
  let ArtinGaloisNs2546 : Finset F := (d ×ˢ (d ×ˢ d)).image fun p => p.1.g.2 * (p.2.1.g.2 * p.2.2.g.2)
  let MatrixLinearNs1458 : Finset F := ((d ×ˢ (d ×ˢ d)) ×ˢ E.l).image fun p => p.1.1.s * (p.1.2.1.s * p.1.2.2.s) * p.2
  have h_step_hyp_44814 : ∀ V : ValuationSubring F, ArtinGaloisNs2546.sup V.valuation = sumDef_8 d V ^ 3 := fun V => by
    have h1 := norm_eq_lem V d (d ×ˢ d) (fun i : MatrixLinearBaseNs Ω F ρ => i.g.2) (fun q : MatrixLinearBaseNs Ω F ρ × MatrixLinearBaseNs Ω F ρ => q.1.g.2 * q.2.g.2)
    have h2 := norm_eq_lem V d d (fun i : MatrixLinearBaseNs Ω F ρ => i.g.2) (fun i : MatrixLinearBaseNs Ω F ρ => i.g.2)
    simp only at h1 h2
    simp only [ArtinGaloisNs2546, Finset.sup_image, Function.comp_def]
    rw [h1, h2, sumDef_8, pow_three]
  have h_step_hyp_2514 : ∀ V : ValuationSubring F, MatrixLinearNs1458.sup V.valuation = mvpoly_poly_ideal_mem_lem_34 d V ^ 3 * E.l.sup V.valuation := fun V => by
    have h0 := norm_eq_lem V (d ×ˢ (d ×ˢ d)) E.l (fun q : MatrixLinearBaseNs Ω F ρ × MatrixLinearBaseNs Ω F ρ × MatrixLinearBaseNs Ω F ρ => q.1.s * (q.2.1.s * q.2.2.s))
      (fun q : F => q)
    have h1 := norm_eq_lem V d (d ×ˢ d) (fun i : MatrixLinearBaseNs Ω F ρ => i.s) (fun q : MatrixLinearBaseNs Ω F ρ × MatrixLinearBaseNs Ω F ρ => q.1.s * q.2.s)
    have h2 := norm_eq_lem V d d (fun i : MatrixLinearBaseNs Ω F ρ => i.s) (fun i : MatrixLinearBaseNs Ω F ρ => i.s)
    simp only at h0 h1 h2
    simp only [MatrixLinearNs1458, Finset.sup_image, Function.comp_def]
    rw [h0, h1, h2, mvpoly_poly_ideal_mem_lem_34, pow_three]
  have h_step_hyp_31388 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ArtinGaloisNs2546.sup V.valuation = MatrixLinearNs1458.sup V.valuation :=
    fun V hV => by
      obtain ⟨h1, h2, -⟩ := hd.sec V hV
      rw [h_step_hyp_44814, h_step_hyp_2514, h1, h2, pow_succ]
  obtain ⟨A1, hA1⟩ := val_le_lem_258 abs_exists_lem_148.MatrixLinearNs2798 ArtinGaloisNs2546 MatrixLinearNs1458 fun V hV => (h_step_hyp_31388 V hV).ge
  obtain ⟨A2, hA2⟩ := val_le_lem_258 abs_exists_lem_148.MatrixLinearNs2798 MatrixLinearNs1458 ArtinGaloisNs2546 fun V hV => (h_step_hyp_31388 V hV).le
  have a1 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 {t}
  have a2 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 (Finset.univ.image E.κ)
  have a3 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 ((Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
  have polynomial_rings_le_lem_1128 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 (d.image MatrixLinearBaseNs.c)
  have polynomial_rings_le_lem_1056 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 ((sum_eq_lem_1098 d ×ˢ Finset.univ).image fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
  have polynomial_rings_exists_lem_148 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 ((Finset.univ ×ˢ sum_eq_lem_1098 d).image fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
  have a7 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 (A1 ∪ A2)
  refine matrix_linear_eq_lem_9138 (mvpolyPolySumDef_62.both _ _ a1 (mvpolyPolySumDef_62.both _ _ a2 (mvpolyPolySumDef_62.both _ _ a3 (mvpolyPolySumDef_62.both _ _ polynomial_rings_le_lem_1128 (mvpolyPolySumDef_62.both _ _ polynomial_rings_le_lem_1056
    (mvpolyPolySumDef_62.both _ _ polynomial_rings_exists_lem_148 a7)))))) fun b ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ => ?_
  have ht : b.1 t ≤ 1 := (h1 t (Finset.mem_singleton_self t)).1
  have hκ : ∀ j, b.1 (E.κ j) ≤ 1 := fun j => (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have h_step_hyp_60028 : ∀ a j, b.1 (E.Ξ a j) ≤ 1 := fun a j =>
    (h3 _ (Finset.mem_image_of_mem (fun p : Fin r × Fin ρ => E.Ξ p.1 p.2) (Finset.mem_univ (a, j)))).1
  have hc : ∀ i ∈ d, b.1 i.c ≤ 1 ∧ (i.c ≠ 0 → b.1 i.c = 1) := fun i hi => h4 _ (Finset.mem_image_of_mem _ hi)
  have core_arithmetic_eq_lem_4516 : ∀ e ∈ sum_eq_lem_1098 d, ∀ j, b.1 (e j) ≤ 1 := fun e he j =>
    (h5 _ (Finset.mem_image_of_mem (fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
      (Finset.mem_product.2 ⟨he, Finset.mem_univ j⟩ : (e, j) ∈ sum_eq_lem_1098 d ×ˢ Finset.univ))).1
  have hfb : ∀ j, ∀ e ∈ sum_eq_lem_1098 d, b.1 (f j e) ≤ 1 := fun j e he =>
    (core_arithmetic_eq_lem_23628 _ (Finset.mem_image_of_mem (fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
      (Finset.mem_product.2 ⟨Finset.mem_univ j, he⟩ : (j, e) ∈ Finset.univ ×ˢ sum_eq_lem_1098 d))).1
  have hball : core_arithmetic_mem_lem_4 b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} := by
    ext v
    simp only [core_arithmetic_mem_lem_4, Set.mem_ofPred_eq, submodule_iff_of_lin_indep_lem_2 b.1 (sum_eq_lem_1098 d) f hf core_arithmetic_eq_lem_4516 hfb, Pi.smul_apply, smul_eq_mul, map_mul]
    constructor
    · intro h j
      obtain ⟨i, hi, matrix_linear_eq_zero_lem_1390⟩ := hd.base.1
      simpa [(hc i hi).2 matrix_linear_eq_zero_lem_1390] using h i hi j
    · exact fun h i hi j => mul_le_one' (hc i hi).1 (h j)
  have matrix_linear_le_lem_796 : ∀ j, ∀ k, b.1 ((1 : Matrix (Fin ρ) (Fin ρ) Ω) j k) ≤ 1 := fun j k => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h_step_hyp_36490 : ∀ V, MatrixLinearNs622 b.1 V → mvpoly_poly_ideal_mem_lem_34 d V ≠ 0 ∧ sumDef_8 d V ≠ 0 ∧
      sumDef_8 d V ^ 3 * absDef_436 t E V = mvpoly_poly_ideal_mem_lem_34 d V ^ 3 * E.l.sup V.valuation := fun V hV => by
    have hA : ∀ a ∈ A1 ∪ A2, algebraMap Ω F a ∈ V := fun a ha => hV a (h7 a ha).1
    have e := le_antisymm (hA2 V fun a ha => hA a (Finset.mem_union_right _ ha))
      (hA1 V fun a ha => hA a (Finset.mem_union_left _ ha))
    have h_step_hyp_57022 : absDef_436 t E V = 1 := by
      rw [absDef_436, max_eq_left ((V.valuation_le_one_iff _).2 (hV t ht)), one_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 hg0
    refine ⟨fun h => hi ?_, fun h => hi' ?_, ?_⟩
    · have hle : V.valuation i.1.s ≤ mvpoly_poly_ideal_mem_lem_34 d V := Finset.le_sup (f := fun i : MatrixLinearBaseNs Ω F ρ => V.valuation i.s) i.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · have hle : V.valuation i'.1.g.2 ≤ sumDef_8 d V := Finset.le_sup (f := fun i : MatrixLinearBaseNs Ω F ρ => V.valuation i.g.2) i'.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · rw [h_step_hyp_57022, mul_one, ← h_step_hyp_44814, ← h_step_hyp_2514, e]
  have hmem : ∀ v, v ∈ core_arithmetic_mem_lem_4 b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := fun v => by rw [hball]; rfl
  refine ⟨hball, ⟨1, 1, fun v core_arithmetic_eq_lem_15176 => matrix_iff_lem_140 b.1 ((hmem v).1 core_arithmetic_eq_lem_15176), fun j => ⟨(hmem _).2 (matrix_linear_le_lem_796 j),
    fun a => norm_le_lem_688 b.1 (fun k => h_step_hyp_60028 a k) (matrix_linear_le_lem_796 j)⟩, by simp, by simp⟩, fun v core_arithmetic_eq_lem_15176 => ?_, ?_, h_step_hyp_36490⟩
  · rw [map_mul]
    exact mul_le_one' (norm_le_lem_688 b.1 hκ ((hmem v).1 core_arithmetic_eq_lem_15176)) ht
  · refine ⟨by simp, fun y V hV => ⟨1, one_ne_zero, by simp [matrixLinearDef_900], ?_⟩, fun q _ _ _ => by simp [matrixLinearDef_392],
      fun q _ _ _ => by simp [matrixLinearDef_392], fun q _ _ _ => by simp [matrixLinearDef_392]⟩
    have hH : MatrixLinearNs622 b.1 V := fun a ha => (hV _).2 ⟨y.artin_galois_eq_lem_1500 hC.val_fld_270 a, by
      rw [y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]; exact ha⟩
    simp only [map_one, one_mul]
    exact (h_step_hyp_36490 V hH).2.2.ge

end Arithmetic2.Parshin.ArtinGaloisNs2
