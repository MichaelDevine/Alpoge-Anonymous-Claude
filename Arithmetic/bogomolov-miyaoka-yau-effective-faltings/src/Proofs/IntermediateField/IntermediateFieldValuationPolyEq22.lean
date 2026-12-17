import Proofs.IntermediateField.IntermediateFieldPolyFinrankDefs

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4087
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} [IsAlgClosed K] [CharZero K]
  [aux_sym_6047 K L] (h : AuxStruct152) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem aux_sym_4869 (hf : Transcendental K f) {y : L} {p : K[X]} (hp : polyTraceAevalDef f y p) :
    (Algebra.trace K⟮f⟯ L y : L) = aeval f p := hp

theorem coeff_lt_lem_5 (hf : Transcendental K f) : ∀ y ∈ aux_sym_2147 W.toSubring f, (∀ β ∈ aux_sym_2147 W.toSubring f, ∀ p n,
    polyTraceAevalDef f (y * β) p → W.valuation (p.coeff n) < 1) → ∀ V ∈ aux_decl_481 W f, V.V.valuation y < 1 := by
  intro y hy ht V hV
  haveI : FiniteDimensional K⟮f⟯ L := aux_lem_9664 hf
  have cl := h.closure K L W hW f hf
  refine lt_of_trace_alg_hom_lem (F := K⟮f⟯) V.V (fun q => by
    rw [← map_ratCast (algebraMap K L)]; exact (aux_sym_5914 V _).2 (hW q)) (aux_mem_lem_2364 h hW hf hy V hV) fun k hk => ?_
  have hA : y ^ (k - 1) ∈ aux_sym_2147 W.toSubring f := pow_mem hy _
  obtain ⟨p, hp, hpW⟩ := cl.2.2.2.2.2.1 _ (mul_mem hy hA)
  have e : y * y ^ (k - 1) = y ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [IntermediateField.algebraMap_apply, ← e, aux_sym_4869 h hW hf hp]
  exact (coeff_aeval_iff_of_poly_lem_2 h hW hf hV hpW).2 fun n => ht _ hA p n hp

theorem submodule_lem (hf : Transcendental K f) (Λ : aux_sym_57 W f) [Fintype (aux_decl_481 W f)] :
    Submodule.span K⟮f⟯ (Set.range Λ.b) = ⊤ := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := aux_lem_9664 hf
  have cl := h.closure K L W hW f hf
  by_contra hS
  obtain ⟨φ, h_step_1004, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
  have hB := traceForm_nondegenerate K⟮f⟯ L
  set x := ((Algebra.traceForm K⟮f⟯ L).toDual hB).symm φ with h_step_5469
  have hx : ∀ z, Algebra.trace K⟮f⟯ L (x * z) = φ z := fun z => by
    rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hB, h_step_5469, LinearEquiv.apply_symm_apply]
  have x0 : x ≠ 0 := fun e => h_step_1004 (by
    ext z; rw [LinearMap.zero_apply, ← hx z, e, zero_mul, map_zero])
  have h_step_17733 : ∀ i, φ (Λ.b i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht, aux_sym_1489, hV0, h1⟩ := aux_sym_226 h hW cl.1 cl.2.1 x0
  obtain ⟨p, hp1, h_step_47421⟩ := cl.2.2.2.2.2.2.1 (x / algebraMap K L t) ht
  set x' := aeval f p * (x / algebraMap K L t) with h_step_35762
  let g : K⟮f⟯ := aeval (AdjoinSimple.gen K f) p * (algebraMap K K⟮f⟯ t)⁻¹
  have hg : ∀ z, x' * z = g • (x * z) := fun z => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_inv, IntermediateField.coe_algebraMap_apply, h_step_35762]
    ring
  have hx' : ∀ z, Algebra.trace K⟮f⟯ L (x' * z) = g * φ z := fun z => by
    rw [hg, LinearMap.map_smul, smul_eq_mul, hx]
  have h_step_7423 : aux_sym_1489.V.valuation x' = 1 := by rw [h_step_35762, Valuation.map_mul, hp1 aux_sym_1489 hV0, h1, one_mul]
  refine (coeff_lt_lem_5 h hW hf x' h_step_47421 ?_ aux_sym_1489 hV0).ne h_step_7423
  intro β hβ q n hq
  have h_step_44502 : ∀ V ∈ aux_decl_481 W f, β ∈ V.V := aux_mem_lem_2364 h hW hf hβ
  have hμ : ∀ i : (Σ V : aux_decl_481 W f, Fin (Λ.d V)), (((Λ.c i.1).repr (i.1.1.aux_sym_27 β) i.2 : _) : i.1.1.auxDef_206) ∈
      (ResidueField W)⟮i.1.1.aux_sym_27 f⟯ := fun i => ((Λ.c i.1).repr (i.1.1.aux_sym_27 β) i.2).2
  choose r h_step_26005 h_step_24458 h_step_12771 using fun i => aux_eq_lem_12959 h hW i.1.2 (hμ i)
  set z := β - ∑ i, r i * Λ.b i with h_step_4499
  have h_step_51795 : ∀ i, ∀ V ∈ aux_decl_481 W f, r i ∈ V.V := fun i V hV => aux_mem_lem_2016 h hW hf (h_step_26005 i) i.1.2 hV (h_step_24458 i)
  have bV : ∀ i, ∀ V ∈ aux_decl_481 W f, Λ.b i ∈ V.V := fun i => aux_mem_lem_2364 h hW hf (Λ.mem i)
  have hz : ∀ V ∈ aux_decl_481 W f, V.V.valuation z < 1 := by
    intro V hV
    have sV : ∑ i, r i * Λ.b i ∈ V.V := sum_mem fun i _ => V.V.mul_mem _ _ (h_step_51795 i V hV) (bV i V hV)
    refine (V.aux_lem_5454 (sub_mem (h_step_44502 V hV) sV)).1 ?_
    rw [V.aux_eq_lem_5028 (h_step_44502 V hV) sV, sum_lem_128 _ _ _ fun i _ => V.V.mul_mem _ _ (h_step_51795 i V hV) (bV i V hV),
      Fintype.sum_sigma, Finset.sum_eq_single (⟨V, hV⟩ : aux_decl_481 W f), sub_eq_zero]
    · conv_lhs => rw [← (Λ.c ⟨V, hV⟩).sum_repr (V.aux_sym_27 β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.aux_sym_6601 (h_step_51795 _ V hV) (bV _ V hV), h_step_12771 ⟨⟨V, hV⟩, j⟩, Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩).symm
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.aux_sym_6601 (h_step_51795 _ V hV) (bV _ V hV), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  have h_step_9315 : ∀ V ∈ aux_decl_481 W f, x' ∈ V.V := fun V hV => by
    rw [h_step_35762]; exact V.V.mul_mem _ _ ((V.V.valuation_le_one_iff _).1 (hp1 V hV).le) (ht V hV)
  have aux_sym_4595 := trace_lt_lem_3 h hW hf (x := x' * z) (fun V hV => aux_lt_lem_846 V.V (h_step_9315 V hV) (hz V hV)) hV0
  have aux_sym_6778 : Algebra.trace K⟮f⟯ L (x' * β) = Algebra.trace K⟮f⟯ L (x' * z) := by
    have e : x' * β = x' * z + ∑ i, (⟨r i, h_step_26005 i⟩ : K⟮f⟯) • (x' * Λ.b i) := by
      simp only [h_step_4499, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_sub, Finset.mul_sum]
      have e2 : ∀ i, r i * (x' * Λ.b i) = x' * (r i * Λ.b i) := fun i => by ring
      simp only [e2, sub_add_cancel]
    rw [e, map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.map_smul, hx', h_step_17733, mul_zero, smul_zero]
  obtain ⟨q', hq', h_step_4602⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_step_47421 hβ)
  have qq : q = q' := (transcendental_iff_injective.1 hf) ((aux_sym_4869 h hW hf hq).symm.trans (aux_sym_4869 h hW hf hq'))
  subst qq
  refine (coeff_aeval_iff_of_poly_lem_2 h hW hf hV0 h_step_4602).1 ?_ n
  rw [← aux_sym_4869 h hW hf hq, aux_sym_6778]; exact aux_sym_4595

theorem aux_lem_335 (hf : Transcendental K f) (Λ : aux_sym_57 W f) [Fintype (aux_decl_481 W f)] :
    Fintype.card (Σ V : aux_decl_481 W f, Fin (Λ.d V)) = finrank K⟮f⟯ L := by
  haveI : FiniteDimensional K⟮f⟯ L := aux_lem_9664 hf
  exact (finrank_eq_card_basis (Basis.mk (aux_lem_150 h hW hf Λ) (submodule_lem h hW hf Λ).ge)).symm

end aux_sym_5167.AuxNs99.AuxNs4087
