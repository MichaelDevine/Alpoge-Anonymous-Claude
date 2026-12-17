import Proofs.IntermediateField.IntermediateFieldValuationPolyEq23

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4087
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

structure aux_sym_57 (W : ValuationSubring K) (f : L) where
  d : aux_decl_481 W f → ℕ
  rank : ∀ V, d V = finrank ((ResidueField W)⟮V.1.aux_sym_27 f⟯) V.1.auxDef_206
  c : ∀ V : aux_decl_481 W f, Basis (Fin (d V)) ((ResidueField W)⟮V.1.aux_sym_27 f⟯) V.1.auxDef_206
  b : (Σ V : aux_decl_481 W f, Fin (d V)) → L
  mem : ∀ i, b i ∈ aux_sym_2147 W.toSubring f
  self : ∀ i : (Σ V : aux_decl_481 W f, Fin (d V)), i.1.1.aux_sym_27 (b i) = c i.1 i.2
  other : ∀ (i : Σ V : aux_decl_481 W f, Fin (d V)) (V : aux_decl_481 W f), V ≠ i.1 → V.1.aux_sym_27 (b i) = 0

variable {W : ValuationSubring K} [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct152)
  (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem aux_mem_lem_2364 (hf : Transcendental K f) {x : L} (hx : x ∈ aux_sym_2147 W.toSubring f) : ∀ V ∈ aux_decl_481 W f, x ∈ V.V :=
  (((h.closure K L W hW f hf).2.2.2.2.1 x).1 hx).2

theorem aux_nonempty_lem_33 (hf : Transcendental K f) : Nonempty (aux_sym_57 W f) := by
  classical
  have hb := h.basic K L W hW
  have cl := h.closure K L W hW f hf
  haveI : IsAlgClosed (ResidueField W) := hb.1
  have fd : ∀ V : aux_decl_481 W f, FiniteDimensional ((ResidueField W)⟮V.1.aux_sym_27 f⟯) V.1.auxDef_206 := fun V => by
    haveI := (hb.2.2.1 V.1).1
    exact aux_lem_9664 (((hb.2.2.1 V.1).2.2.1 f).1 V.2)
  let d := fun V : aux_decl_481 W f => finrank ((ResidueField W)⟮V.1.aux_sym_27 f⟯) V.1.auxDef_206
  let c := fun V : aux_decl_481 W f => Module.finBasis ((ResidueField W)⟮V.1.aux_sym_27 f⟯) V.1.auxDef_206
  choose x hx using fun i : (Σ V : aux_decl_481 W f, Fin (d V)) =>
    cl.2.2.2.2.2.2.2.2 (Function.update (0 : ∀ V : AuxNs5 L W, V.auxDef_206) i.1.1 (c i.1 i.2))
  choose p hp1 h_step_47421 using fun i => cl.2.2.2.2.2.2.1 (x i) fun V hV => (hx i V hV).1
  have hw : ∀ i : (Σ V : aux_decl_481 W f, Fin (d V)), i.1.1.aux_sym_27 (aeval f (p i)) ≠ 0 := fun i =>
    AuxNs5.aux_iff_lem_786 _ |>.2 (hp1 i _ i.1.2)
  have h_step_31256 : ∀ i : (Σ V : aux_decl_481 W f, Fin (d V)), i.1.1.aux_sym_27 (aeval f (p i)) ∈ (ResidueField W)⟮i.1.1.aux_sym_27 f⟯ :=
    fun i => aeval_mem_of_poly_coeff_lem h hW i.1.2 ((aux_sym_10512 h hW i.1.2 _).1 ((i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le))
  let w : ∀ V : aux_decl_481 W f, Fin (d V) → ((ResidueField W)⟮V.1.aux_sym_27 f⟯)ˣ := fun V j =>
    Units.mk0 ⟨_, h_step_31256 ⟨V, j⟩⟩ fun e => hw ⟨V, j⟩ (congrArg Subtype.val e)
  refine ⟨⟨d, fun _ => rfl, fun V => (c V).unitsSMul (w V), fun i => aeval f (p i) * x i, h_step_47421, fun i => ?_,
    fun i V hV => ?_⟩⟩
  · have hm := (i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le
    rw [i.1.1.aux_sym_6601 hm (hx i _ i.1.2).1, (hx i _ i.1.2).2, Function.update_self, Basis.unitsSMul_apply,
      Units.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, Units.val_mk0]
  · have hm := (V.1.V.valuation_le_one_iff _).1 (hp1 i _ V.2).le
    rw [V.1.aux_sym_6601 hm (hx i _ V.2).1, (hx i _ V.2).2, Function.update_of_ne (fun e => hV (Subtype.ext e)),
      Pi.zero_apply, mul_zero]

theorem aux_sym_110 (hf : Transcendental K f) (Λ : aux_sym_57 W f) [Fintype (aux_decl_481 W f)]
    {a : (Σ V : aux_decl_481 W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯) (aux_sym_8036 : ∃ i, a i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ aux_decl_481 W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ aux_decl_481 W f, V.V.valuation (∑ i, a i / algebraMap K L t * Λ.b i) = 1 := by
  classical
  obtain ⟨t, t0, ht, ⟨⟨V, hV⟩, aux_sym_3336⟩, _, h1⟩ := aux_sym_4791 h hW hf ha aux_sym_8036
  refine ⟨t, t0, ht, V, hV, ?_⟩
  have bV : ∀ i, Λ.b i ∈ V.V := fun i => aux_mem_lem_2364 h hW hf (Λ.mem i) V hV
  have sV : ∀ i, a i / algebraMap K L t ∈ V.V := fun i => ht i V hV
  let μ : Fin (Λ.d ⟨V, hV⟩) → (ResidueField W)⟮V.aux_sym_27 f⟯ := fun j =>
    ⟨V.aux_sym_27 (a ⟨⟨V, hV⟩, j⟩ / algebraMap K L t),
      aux_sym_4630 h hW hf hV (div_mem (ha _) (IntermediateField.algebraMap_mem _ _)) (sV _)⟩
  have h_step_23599 : V.aux_sym_27 (∑ i, a i / algebraMap K L t * Λ.b i) = ∑ j, μ j • Λ.c ⟨V, hV⟩ j := by
    rw [sum_lem_128 _ _ _ fun i _ => V.V.mul_mem _ _ (sV i) (bV i), Fintype.sum_sigma,
      Finset.sum_eq_single (⟨V, hV⟩ : aux_decl_481 W f)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.aux_sym_6601 (sV _) (bV _), Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩)
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.aux_sym_6601 (sV _) (bV _), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  refine V.aux_iff_lem_786.1 fun e => ?_
  rw [h_step_23599] at e
  have := Fintype.linearIndependent_iff.1 (Λ.c ⟨V, hV⟩).linearIndependent μ e aux_sym_3336
  exact V.aux_iff_lem_786.2 (h1 V hV) (congrArg Subtype.val this)

theorem aux_lem_150 (hf : Transcendental K f) (Λ : aux_sym_57 W f) [Fintype (aux_decl_481 W f)] :
    LinearIndependent K⟮f⟯ Λ.b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hi => ?_
  obtain ⟨t, t0, _, V, _, h1⟩ := aux_sym_110 h hW hf Λ (a := fun i => (g i : L)) (fun i => (g i).2)
    ⟨i, fun e => hi (Subtype.ext e)⟩
  have : ∑ i, (g i : L) / algebraMap K L t * Λ.b i = (algebraMap K L t)⁻¹ * ∑ i, g i • Λ.b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  rw [this, hg, mul_zero, map_zero] at h1
  exact zero_ne_one h1

theorem aux_sym_313 (hf : Transcendental K f) (Λ : aux_sym_57 W f) [Fintype (aux_decl_481 W f)]
    {a : (Σ V : aux_decl_481 W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hx : ∀ V ∈ aux_decl_481 W f, ∑ i, a i * Λ.b i ∈ V.V) : ∀ i, ∀ V ∈ aux_decl_481 W f, a i ∈ V.V := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨aux_sym_7635, aux_sym_9435, hV1, hi1⟩ := hc
  obtain ⟨t, t0, ht, V, hV, h1⟩ := aux_sym_110 h hW hf Λ ha ⟨aux_sym_7635, fun e => hi1 (e ▸ aux_sym_9435.V.zero_mem)⟩
  have aux_sym_8043 : t ∉ W := fun aux_sym_8248 => hi1 (by
    have := aux_sym_9435.V.mul_mem _ _ (ht aux_sym_7635 aux_sym_9435 hV1) ((aux_sym_5914 aux_sym_9435 t).2 aux_sym_8248)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this)
  have aux_sym_4070 : W.valuation t⁻¹ < 1 := (aux_iff_lem_60 W (inv_ne_zero t0)).2 (by rwa [inv_inv])
  have : ∑ i, a i / algebraMap K L t * Λ.b i = (∑ i, a i * Λ.b i) * algebraMap K L t⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv₀]; ring
  rw [this] at h1
  have := aux_lt_lem_846 V.V (hx V hV) ((aux_sym_3768 V _).2 aux_sym_4070)
  rw [h1] at this; exact lt_irrefl _ this

end aux_sym_5167.AuxNs99.AuxNs4087
