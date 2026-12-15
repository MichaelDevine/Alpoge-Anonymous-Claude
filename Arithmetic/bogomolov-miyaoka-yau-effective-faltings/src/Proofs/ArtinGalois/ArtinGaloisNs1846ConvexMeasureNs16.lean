import Proofs.ArtinGalois.ArtinGaloisNs1846SumEq1344

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

structure ConvexMeasureNs16 (W : ValuationSubring K) (f : L) where
  d : tot_deg_sum_prod_exists_lem W f → ℕ
  rank : ∀ V, d V = finrank ((ResidueField W)⟮V.1.zmodZmodDef f⟯) V.1.PolynomialRingsStruct14
  c : ∀ V : tot_deg_sum_prod_exists_lem W f, Basis (Fin (d V)) ((ResidueField W)⟮V.1.zmodZmodDef f⟯) V.1.PolynomialRingsStruct14
  b : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (d V)) → L
  mem : ∀ i, b i ∈ tendsto_eq_lem_112 W.toSubring f
  self : ∀ i : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (d V)), i.1.1.zmodZmodDef (b i) = c i.1 i.2
  other : ∀ (i : Σ V : tot_deg_sum_prod_exists_lem W f, Fin (d V)) (V : tot_deg_sum_prod_exists_lem W f), V ≠ i.1 → V.1.zmodZmodDef (b i) = 0

variable {W : ValuationSubring K} [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct204)
  (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem artin_galois_mem_lem_1194 (hf : Transcendental K f) {x : L} (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V :=
  (((h.closure K L W hW f hf).2.2.2.2.1 x).1 hx).2

theorem artin_galois_eq_lem_3094 (hf : Transcendental K f) : Nonempty (ConvexMeasureNs16 W f) := by
  classical
  have hb := h.basic K L W hW
  have cl := h.closure K L W hW f hf
  haveI : IsAlgClosed (ResidueField W) := hb.1
  have fd : ∀ V : tot_deg_sum_prod_exists_lem W f, FiniteDimensional ((ResidueField W)⟮V.1.zmodZmodDef f⟯) V.1.PolynomialRingsStruct14 := fun V => by
    haveI := (hb.2.2.1 V.1).1
    exact separable_exists_lem_6 (((hb.2.2.1 V.1).2.2.1 f).1 V.2)
  let d := fun V : tot_deg_sum_prod_exists_lem W f => finrank ((ResidueField W)⟮V.1.zmodZmodDef f⟯) V.1.PolynomialRingsStruct14
  let c := fun V : tot_deg_sum_prod_exists_lem W f => Module.finBasis ((ResidueField W)⟮V.1.zmodZmodDef f⟯) V.1.PolynomialRingsStruct14
  choose x hx using fun i : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (d V)) =>
    cl.2.2.2.2.2.2.2.2 (Function.update (0 : ∀ V : Comp2 L W, V.PolynomialRingsStruct14) i.1.1 (c i.1 i.2))
  choose p hp1 h_step_hyp_53576 using fun i => cl.2.2.2.2.2.2.1 (x i) fun V hV => (hx i V hV).1
  have hw : ∀ i : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (d V)), i.1.1.zmodZmodDef (aeval f (p i)) ≠ 0 := fun i =>
    Comp2.val_iff_lem_198 _ |>.2 (hp1 i _ i.1.2)
  have h_lt_hyp_1256 : ∀ i : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (d V)), i.1.1.zmodZmodDef (aeval f (p i)) ∈ (ResidueField W)⟮i.1.1.zmodZmodDef f⟯ :=
    fun i => artin_galois_mem_of_coeff_lem_6 h hW i.1.2 ((matrix_linear_mem_of_mvpoly_poly_lem_218 h hW i.1.2 _).1 ((i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le))
  let w : ∀ V : tot_deg_sum_prod_exists_lem W f, Fin (d V) → ((ResidueField W)⟮V.1.zmodZmodDef f⟯)ˣ := fun V j =>
    Units.mk0 ⟨_, h_lt_hyp_1256 ⟨V, j⟩⟩ fun e => hw ⟨V, j⟩ (congrArg Subtype.val e)
  refine ⟨⟨d, fun _ => rfl, fun V => (c V).unitsSMul (w V), fun i => aeval f (p i) * x i, h_step_hyp_53576, fun i => ?_,
    fun i V hV => ?_⟩⟩
  · have hm := (i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le
    rw [i.1.1.zmod_le_lem_74 hm (hx i _ i.1.2).1, (hx i _ i.1.2).2, Function.update_self, Basis.unitsSMul_apply,
      Units.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, Units.val_mk0]
  · have hm := (V.1.V.valuation_le_one_iff _).1 (hp1 i _ V.2).le
    rw [V.1.zmod_le_lem_74 hm (hx i _ V.2).1, (hx i _ V.2).2, Function.update_of_ne (fun e => hV (Subtype.ext e)),
      Pi.zero_apply, mul_zero]

theorem sum_eq_lem_20 (hf : Transcendental K f) (Λ : ConvexMeasureNs16 W f) [Fintype (tot_deg_sum_prod_exists_lem W f)]
    {a : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯) (coeff_ne_zero_of_val_lem : ∃ i, a i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation (∑ i, a i / algebraMap K L t * Λ.b i) = 1 := by
  classical
  obtain ⟨t, t0, ht, ⟨⟨V, hV⟩, ideal_zmod_eventually_lem⟩, _, h1⟩ := val_exists_lem_98 h hW hf ha coeff_ne_zero_of_val_lem
  refine ⟨t, t0, ht, V, hV, ?_⟩
  have bV : ∀ i, Λ.b i ∈ V.V := fun i => artin_galois_mem_lem_1194 h hW hf (Λ.mem i) V hV
  have sV : ∀ i, a i / algebraMap K L t ∈ V.V := fun i => ht i V hV
  let μ : Fin (Λ.d ⟨V, hV⟩) → (ResidueField W)⟮V.zmodZmodDef f⟯ := fun j =>
    ⟨V.zmodZmodDef (a ⟨⟨V, hV⟩, j⟩ / algebraMap K L t),
      artin_galois_mem_lem_548 h hW hf hV (div_mem (ha _) (IntermediateField.algebraMap_mem _ _)) (sV _)⟩
  have h_step_hyp_26672 : V.zmodZmodDef (∑ i, a i / algebraMap K L t * Λ.b i) = ∑ j, μ j • Λ.c ⟨V, hV⟩ j := by
    rw [sum_eq_lem_1344 _ _ _ fun i _ => V.V.mul_mem _ _ (sV i) (bV i), Fintype.sum_sigma,
      Finset.sum_eq_single (⟨V, hV⟩ : tot_deg_sum_prod_exists_lem W f)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.zmod_le_lem_74 (sV _) (bV _), Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩)
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.zmod_le_lem_74 (sV _) (bV _), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  refine V.val_iff_lem_198.1 fun e => ?_
  rw [h_step_hyp_26672] at e
  have := Fintype.linearIndependent_iff.1 (Λ.c ⟨V, hV⟩).linearIndependent μ e ideal_zmod_eventually_lem
  exact V.val_iff_lem_198.2 (h1 V hV) (congrArg Subtype.val this)

theorem mvpoly_poly_val_le_lem (hf : Transcendental K f) (Λ : ConvexMeasureNs16 W f) [Fintype (tot_deg_sum_prod_exists_lem W f)] :
    LinearIndependent K⟮f⟯ Λ.b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hi => ?_
  obtain ⟨t, t0, _, V, _, h1⟩ := sum_eq_lem_20 h hW hf Λ (a := fun i => (g i : L)) (fun i => (g i).2)
    ⟨i, fun e => hi (Subtype.ext e)⟩
  have : ∑ i, (g i : L) / algebraMap K L t * Λ.b i = (algebraMap K L t)⁻¹ * ∑ i, g i • Λ.b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  rw [this, hg, mul_zero, map_zero] at h1
  exact zero_ne_one h1

theorem combinatorics_graph_eq_of_finrank_lem (hf : Transcendental K f) (Λ : ConvexMeasureNs16 W f) [Fintype (tot_deg_sum_prod_exists_lem W f)]
    {a : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hx : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, ∑ i, a i * Λ.b i ∈ V.V) : ∀ i, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, a i ∈ V.V := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨core_arithmetic_le_lem_4728, PolynomialRingsNs1990, hV1, hi1⟩ := hc
  obtain ⟨t, t0, ht, V, hV, h1⟩ := sum_eq_lem_20 h hW hf Λ ha ⟨core_arithmetic_le_lem_4728, fun e => hi1 (e ▸ PolynomialRingsNs1990.V.zero_mem)⟩
  have convexMeasureDef_648 : t ∉ W := fun absDef_436 => hi1 (by
    have := PolynomialRingsNs1990.V.mul_mem _ _ (ht core_arithmetic_le_lem_4728 PolynomialRingsNs1990 hV1) ((artin_galois_mem_lem_718 PolynomialRingsNs1990 t).2 absDef_436)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this)
  have IsMatrixLinearExistsPred212 : W.valuation t⁻¹ < 1 := (val_iff_lem_18 W (inv_ne_zero t0)).2 (by rwa [inv_inv])
  have : ∑ i, a i / algebraMap K L t * Λ.b i = (∑ i, a i * Λ.b i) * algebraMap K L t⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv₀]; ring
  rw [this] at h1
  have := val_lt_lem_188 V.V (hx V hV) ((coeff_val_iff_lem V _).2 IsMatrixLinearExistsPred212)
  rw [h1] at this; exact lt_irrefl _ this

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
