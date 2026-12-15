import Proofs.ArtinGalois.ArtinGaloisNs1846ConvexMeasureNs16

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} [IsAlgClosed K] [CharZero K]
  [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct204) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem prod_mem_lem_156 (hf : Transcendental K f) {y : L} {p : K[X]} (hp : IsMatrixLinearEqPred782 f y p) :
    (Algebra.trace K⟮f⟯ L y : L) = aeval f p := hp

theorem coeff_val_lt_lem_2 (hf : Transcendental K f) : ∀ y ∈ tendsto_eq_lem_112 W.toSubring f, (∀ β ∈ tendsto_eq_lem_112 W.toSubring f, ∀ p n,
    IsMatrixLinearEqPred782 f (y * β) p → W.valuation (p.coeff n) < 1) → ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation y < 1 := by
  intro y hy ht V hV
  haveI : FiniteDimensional K⟮f⟯ L := separable_exists_lem_6 hf
  have cl := h.closure K L W hW f hf
  refine val_lt_lem_130 (F := K⟮f⟯) V.V (fun q => by
    rw [← map_ratCast (algebraMap K L)]; exact (artin_galois_mem_lem_718 V _).2 (hW q)) (artin_galois_mem_lem_1194 h hW hf hy V hV) fun k hk => ?_
  have hA : y ^ (k - 1) ∈ tendsto_eq_lem_112 W.toSubring f := pow_mem hy _
  obtain ⟨p, hp, hpW⟩ := cl.2.2.2.2.2.1 _ (mul_mem hy hA)
  have e : y * y ^ (k - 1) = y ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [IntermediateField.algebraMap_apply, ← e, prod_mem_lem_156 h hW hf hp]
  exact (coeff_val_iff_lem_2 h hW hf hV hpW).2 fun n => ht _ hA p n hp

theorem submodule_mem_lem_2 (hf : Transcendental K f) (Λ : ConvexMeasureNs16 W f) [Fintype (tot_deg_sum_prod_exists_lem W f)] :
    Submodule.span K⟮f⟯ (Set.range Λ.b) = ⊤ := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := separable_exists_lem_6 hf
  have cl := h.closure K L W hW f hf
  by_contra hS
  obtain ⟨φ, h_ne_zero_hyp_34, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
  have hB := traceForm_nondegenerate K⟮f⟯ L
  set x := ((Algebra.traceForm K⟮f⟯ L).toDual hB).symm φ with h_step_hyp_6264
  have hx : ∀ z, Algebra.trace K⟮f⟯ L (x * z) = φ z := fun z => by
    rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hB, h_step_hyp_6264, LinearEquiv.apply_symm_apply]
  have x0 : x ≠ 0 := fun e => h_ne_zero_hyp_34 (by
    ext z; rw [LinearMap.zero_apply, ← hx z, e, zero_mul, map_zero])
  have h_step_hyp_20040 : ∀ i, φ (Λ.b i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht, matrix_linear_eq_zero_lem_172, hV0, h1⟩ := tensorLiouvilleDef_6 h hW cl.1 cl.2.1 x0
  obtain ⟨p, hp1, h_step_hyp_53576⟩ := cl.2.2.2.2.2.2.1 (x / algebraMap K L t) ht
  set x' := aeval f p * (x / algebraMap K L t) with h_step_hyp_40498
  let g : K⟮f⟯ := aeval (AdjoinSimple.gen K f) p * (algebraMap K K⟮f⟯ t)⁻¹
  have hg : ∀ z, x' * z = g • (x * z) := fun z => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_inv, IntermediateField.coe_algebraMap_apply, h_step_hyp_40498]
    ring
  have hx' : ∀ z, Algebra.trace K⟮f⟯ L (x' * z) = g * φ z := fun z => by
    rw [hg, LinearMap.map_smul, smul_eq_mul, hx]
  have h_val_hyp_46 : matrix_linear_eq_zero_lem_172.V.valuation x' = 1 := by rw [h_step_hyp_40498, Valuation.map_mul, hp1 matrix_linear_eq_zero_lem_172 hV0, h1, one_mul]
  refine (coeff_val_lt_lem_2 h hW hf x' h_step_hyp_53576 ?_ matrix_linear_eq_zero_lem_172 hV0).ne h_val_hyp_46
  intro β hβ q n hq
  have h_mem_hyp_3424 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, β ∈ V.V := artin_galois_mem_lem_1194 h hW hf hβ
  have hμ : ∀ i : (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (Λ.d V)), (((Λ.c i.1).repr (i.1.1.zmodZmodDef β) i.2 : _) : i.1.1.PolynomialRingsStruct14) ∈
      (ResidueField W)⟮i.1.1.zmodZmodDef f⟯ := fun i => ((Λ.c i.1).repr (i.1.1.zmodZmodDef β) i.2).2
  choose r h_step_hyp_29440 h_step_hyp_27662 h_eq_hyp_2206 using fun i => artin_galois_exists_lem_812 h hW i.1.2 (hμ i)
  set z := β - ∑ i, r i * Λ.b i with h_step_hyp_5108
  have h_step_hyp_58512 : ∀ i, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, r i ∈ V.V := fun i V hV => artin_galois_mem_lem_1000 h hW hf (h_step_hyp_29440 i) i.1.2 hV (h_step_hyp_27662 i)
  have bV : ∀ i, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, Λ.b i ∈ V.V := fun i => artin_galois_mem_lem_1194 h hW hf (Λ.mem i)
  have hz : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation z < 1 := by
    intro V hV
    have sV : ∑ i, r i * Λ.b i ∈ V.V := sum_mem fun i _ => V.V.mul_mem _ _ (h_step_hyp_58512 i V hV) (bV i V hV)
    refine (V.coeff_iff_lem_18 (sub_mem (h_mem_hyp_3424 V hV) sV)).1 ?_
    rw [V.core_arithmetic_eq_lem_7778 (h_mem_hyp_3424 V hV) sV, sum_eq_lem_1344 _ _ _ fun i _ => V.V.mul_mem _ _ (h_step_hyp_58512 i V hV) (bV i V hV),
      Fintype.sum_sigma, Finset.sum_eq_single (⟨V, hV⟩ : tot_deg_sum_prod_exists_lem W f), sub_eq_zero]
    · conv_lhs => rw [← (Λ.c ⟨V, hV⟩).sum_repr (V.zmodZmodDef β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.zmod_le_lem_74 (h_step_hyp_58512 _ V hV) (bV _ V hV), h_eq_hyp_2206 ⟨⟨V, hV⟩, j⟩, Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩).symm
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.zmod_le_lem_74 (h_step_hyp_58512 _ V hV) (bV _ V hV), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  have h_mem_hyp_754 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x' ∈ V.V := fun V hV => by
    rw [h_step_hyp_40498]; exact V.V.mul_mem _ _ ((V.V.valuation_le_one_iff _).1 (hp1 V hV).le) (ht V hV)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := val_lt_lem_32 h hW hf (x := x' * z) (fun V hV => val_lt_lem_188 V.V (h_mem_hyp_754 V hV) (hz V hV)) hV0
  have matrix_linear_mem_lem_1702 : Algebra.trace K⟮f⟯ L (x' * β) = Algebra.trace K⟮f⟯ L (x' * z) := by
    have e : x' * β = x' * z + ∑ i, (⟨r i, h_step_hyp_29440 i⟩ : K⟮f⟯) • (x' * Λ.b i) := by
      simp only [h_step_hyp_5108, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_sub, Finset.mul_sum]
      have e2 : ∀ i, r i * (x' * Λ.b i) = x' * (r i * Λ.b i) := fun i => by ring
      simp only [e2, sub_add_cancel]
    rw [e, map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.map_smul, hx', h_step_hyp_20040, mul_zero, smul_zero]
  obtain ⟨q', hq', h_step_hyp_5242⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_step_hyp_53576 hβ)
  have qq : q = q' := (transcendental_iff_injective.1 hf) ((prod_mem_lem_156 h hW hf hq).symm.trans (prod_mem_lem_156 h hW hf hq'))
  subst qq
  refine (coeff_val_iff_lem_2 h hW hf hV0 h_step_hyp_5242).1 ?_ n
  rw [← prod_mem_lem_156 h hW hf hq, matrix_linear_mem_lem_1702]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560

theorem card_eq_lem_10 (hf : Transcendental K f) (Λ : ConvexMeasureNs16 W f) [Fintype (tot_deg_sum_prod_exists_lem W f)] :
    Fintype.card (Σ V : tot_deg_sum_prod_exists_lem W f, Fin (Λ.d V)) = finrank K⟮f⟯ L := by
  haveI : FiniteDimensional K⟮f⟯ L := separable_exists_lem_6 hf
  exact (finrank_eq_card_basis (Basis.mk (mvpoly_poly_val_le_lem h hW hf Λ) (submodule_mem_lem_2 h hW hf Λ).ge)).symm

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
