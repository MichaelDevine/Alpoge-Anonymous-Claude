module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe22
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K] {σ : AuxNs38} {ξ υ : K}
  {x : σ.AuxInd2 → k}

private theorem aux_le_lem_6772 {A : aux_sym_4569 k K} {s : Fin 3 → K} (h0 : s 0 ∈ aux_sym_2217 A) (h1 : s 1 ∈ aux_sym_2217 A)
    (hs0 : s 0 ≠ 0) (hx : auxDef_2065 s ≠ 0) : (aux_sym_3308 k (auxDef_2065 s))⁻ ≤ aux_sym_3308 k (s 0) + A := by
  have hmul : auxDef_2065 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  rw [Finsupp.le_def]
  intro P
  have a := (aux_iff_lem_1910 hs0).1 h0 P
  have b := (aux_iff_lem_1910 hs1).1 h1 P
  have c := P.aux_lem_136 hx hs0
  rw [hmul] at c
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    aux_eq_lem_1001, Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem aux_lem_16166 {A : aux_sym_4569 k K} {s : Fin 3 → K} (hs0 : s 0 ≠ 0) (hx : auxDef_2065 s ≠ 0)
    (he : (aux_sym_3308 k (auxDef_2065 s))⁻ = aux_sym_3308 k (s 0) + A) (P : aux_sym_360 k K) : AuxNs2323 A (s 0) P ∨ AuxNs2323 A (s 1) P := by
  have hmul : auxDef_2065 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  have c := P.aux_lem_136 hx hs0
  rw [hmul] at c
  have e := DFunLike.congr_fun he P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    aux_eq_lem_1001, Finsupp.coe_zero, Pi.zero_apply] at e
  unfold AuxNs2323
  rw [P.aux_eq_lem_12141 hs0, P.aux_eq_lem_12141 hs1, WithZero.exp_inj, WithZero.exp_inj]
  omega

namespace AuxNs38

private theorem Core.aux_mem_lem_426 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x))
    (c : σ.Γ) (j : Fin 3) :
    σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c j ∈ aux_sym_2217 (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ) := by
  have hm := h.aux_mem_lem_2134 hc (σ.s c j)
  simp only [auxDef_284, σ.aux_sym_8720] at hm
  exact hm

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem Core.aux_lem_18832 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) :
    σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base 1) 0 ^ 19 =
      σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.inf 0) *
          σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0 ^ 9 +
        σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.inf 1) *
          σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0 ^ 8 := by
  obtain ⟨aux_sym_7039, -, hy⟩ := hc.aux_ne_zero_lem_912
  have hinf := h.inf
  simp only [auxDef_10965] at hinf
  obtain ⟨q, hq⟩ := hinf
  have he := congrArg (aevalAeval ξ υ) hq
  rw [map_mul, aux_sym_7039.aeval_eq_zero, zero_mul, map_sub, sub_eq_zero] at he
  simp only [map_add, map_mul, map_pow, pow_mul'] at he
  simp only [auxDef_6814, auxDef_284, polyDef_167, aux_sym_10157, σ.aux_sym_6531, pow_mul']
  have hz := pow_ne_zero σ.auxDef_1669 hy
  generalize aevalAeval ξ υ (derivative (aux_sym_4716 x σ.aux_decl_918)) ^ σ.auxDef_1669 = z at hz he ⊢
  field_simp
  linear_combination he

private theorem Core.aux_le_lem_4137 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x))
    (P : aux_sym_360 k K) :
    0 ≤ P.aux_sym_61 (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0) + 4 * aux_sym_10661 k ξ P ∧
      -(P.aux_sym_61 (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0) + 4 * aux_sym_10661 k ξ P) ≤ P.aux_sym_61 ξ ∧
      (1 ≤ P.aux_sym_61 (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0) + 4 * aux_sym_10661 k ξ P →
        P.aux_sym_61 ξ = -1 ∧ P.aux_sym_61 (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0) + 4 * aux_sym_10661 k ξ P = 1) := by
  obtain ⟨aux_sym_7039, hsep, -⟩ := hc.aux_ne_zero_lem_912
  have hξ : ξ ≠ 0 := aux_sym_7039.transcendental.ne_zero
  have hs0 := hc.ne_zero σ.aux_decl_918
  have hmul : ξ * σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0 =
      σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 1 := by
    calc ξ * σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0 =
        σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 *
          σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0 := by rw [hc.fld_1807]
      _ = _ := div_mul_cancel₀ _ hs0
  have hs1 : σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 1 ≠ 0 := hmul ▸ mul_ne_zero hξ hs0
  have a := (aux_iff_lem_1910 hs0).1 (h.aux_mem_lem_426 hc σ.aux_decl_918 0) P
  have b := (aux_iff_lem_1910 hs1).1 (h.aux_mem_lem_426 hc σ.aux_decl_918 1) P
  have c := P.aux_lem_136 hξ hs0
  rw [hmul] at c
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at a b
  refine ⟨by omega, by omega, fun ho => ?_⟩
  have hnot : ¬σ.auxDef_920 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base 0) P := fun hg => by
    have he := h.aux_lem_25073 hc hg
    unfold AuxNs2323 at he
    rw [P.aux_eq_lem_12141 hs0, WithZero.exp_inj] at he
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he
    omega
  have he1 := h.aux_lem_25073 hc ((h.aux_lem_13037 hc P).resolve_left hnot)
  unfold AuxNs2323 at he1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he1
  have aux_sym_8854 := (exp_iff_lem_10.1 (h.aux_mem_lem_2134 hc (σ.inf 0))) P
  have hga := (exp_iff_lem_10.1 (h.aux_mem_lem_2134 hc (σ.inf 1))) P
  simp only [σ.aux_sym_6531, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at aux_sym_8854 hga
  have aux_sym_6589 := P.1.map_add (σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.inf 0) *
      σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0 ^ 9)
    (σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.inf 1) *
      σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0 ^ 8)
  rw [← h.aux_lem_18832 hc, map_pow, map_mul, map_mul, map_pow, map_pow, he1, P.aux_eq_lem_12141 hs0] at aux_sym_6589
  have hv' := aux_sym_6589.trans (max_le_max (mul_le_mul_left aux_sym_8854 _) (mul_le_mul_left hga _))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at hv'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv'
  have hW : aux_sym_10661 k ξ P = P.aux_sym_61 (aux_sym_1376 k P.u ξ) := aux_eq_lem_946 hsep P
  have h_step_52772 : ¬P.1 ξ ≤ 1 := fun hreg => by
    have := (P.aux_lem_29087 _).2 (aux_le_lem_2068 P hreg)
    omega
  have h_step_52745 : ¬0 ≤ P.aux_sym_61 ξ := fun h0 => h_step_52772 ((P.aux_lem_29087 ξ).1 h0)
  have aux_sym_6653 : aux_sym_1376 k P.u ξ ≠ 0 := fun h0 => by
    rw [h0] at hW
    simp only [aux_sym_360.aux_sym_61, map_zero, WithZero.log_zero, neg_zero] at hW
    omega
  have hd := exp_le_lem_306 P hξ
  rw [P.aux_eq_lem_12141 aux_sym_6653, WithZero.exp_le_exp] at hd
  omega

theorem Core.aux_le_lem_6946 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) :
    (∀ P : aux_sym_360 k K, -1 ≤ P.aux_sym_61 ξ) ∧
      (aux_sym_3308 k ξ)⁻ = aux_sym_3308 k (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0) +
        ((4 : ℕ) : ℤ) • aux_sym_10661 k ξ := by
  refine ⟨fun P => ?_, Finsupp.ext fun P => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.aux_le_lem_4137 hc P
    by_cases ho : 1 ≤ P.aux_sym_61 (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0) + 4 * aux_sym_10661 k ξ P
    · exact (h2 ho).1.ge
    · omega
  · obtain ⟨h0, h1, h2⟩ := h.aux_le_lem_4137 hc P
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
      aux_eq_lem_1001, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases ho : 1 ≤ P.aux_sym_61 (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) σ.aux_decl_918 0) + 4 * aux_sym_10661 k ξ P
    · obtain ⟨h3, h4⟩ := h2 ho
      omega
    · omega

theorem Core.aux_sym_7173 (h : Core x) (hk : AuxNs2901 k σ.auxDef_1669) (hc : AuxNs2547 ξ υ (polyDef_45 x)) :
    AuxNs5939 x ξ υ := by
  have hp := h.aux_lem_30649 hk hc
  obtain ⟨-, hsep, -⟩ := hp.aux_ne_zero_lem_912
  have aux_sym_8921 : ∀ c, (aux_sym_3308 k (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c))⁻.degree = σ.auxDef_1669 := fun c => by
    rw [finrank_eq_lem_58 (hp.aux_sym_3472 c).transcendental, ← (hp.aux_sym_3472 c).natDegree_eq, hp.natDegree_eq c]
  have hdx := (aux_eq_lem_6994 hsep).1
  have hg := σ.two_le
  have h_step_38034 : aux_sym_2928 k K = σ.g := by
    have h1 := aux_sym_8921 σ.aux_decl_918
    rw [hp.fld_1807, (h.aux_le_lem_6946 hp).2, map_add, aux_lem_19154, map_zsmul, hdx, auxDef_1669] at h1
    simp only [Nat.cast_ofNat, smul_eq_mul] at h1
    omega
  have h_step_31574 : ∀ c P, AuxNs2323 (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ) (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 0) P ∨
      AuxNs2323 (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ) (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 1) P := fun c =>
    aux_lem_16166 (hp.ne_zero c) (hp.aux_sym_3472 c).transcendental.ne_zero <|
      aux_eq_lem_10485 (aux_le_lem_6772 (h.aux_mem_lem_426 hp c 0) (h.aux_mem_lem_426 hp c 1) (hp.ne_zero c)
        (hp.aux_sym_3472 c).transcendental.ne_zero) <| by
        have h1 := aux_sym_8921 c
        simp only [aux_sym_10431] at h1
        rw [h1, map_add, aux_lem_19154, map_zsmul, hdx, h_step_38034, auxDef_1669]
        simp only [Nat.cast_ofNat, smul_eq_mul]
        omega
  exact
    { aux_sym_9579 := h_step_38034
      natDegree_eq := hp.natDegree_eq
      aux_sym_7565 := fun c =>
        { mem := h.aux_mem_lem_426 hp c
          free := h_step_31574 c
          transcendental := (hp.aux_sym_3472 c).transcendental
          aux_sym_5582 := (hp.aux_sym_3472 c).aux_sym_5582
          aux_sym_3472 := hp.aux_sym_3472 c
          fld_1937 := by rw [hp.natDegree_eq c]; exact hp.fld_1937 c
          aux_sym_4098 := hp.aux_sym_4098 c }
      fld_1807 := hp.fld_1807
      fld_2242 := hp.fld_2242
      mem := h.aux_mem_lem_2134 hp
      cover := h.aux_lem_13037 hp
      aux_sym_6812 := (h.aux_le_lem_6946 hp).1
      value := h.aux_lem_21904 hp }

theorem AuxNs5939.aux_decl_210 (h : AuxNs5939 x ξ υ) {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ} {f : α → σ.aux_sym_4509}
    {L : α → auxDef_43 d → k} (hL : AuxNs348 x f L) (hw : 2 ≤ w) (hf : ∀ a, σ.wt (f a) = w)
    (hcard : Fintype.card α = (2 * w - 1) * (σ.g - 1)) :
    (LinearIndependent k fun a => σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (f a)) ∧
      Submodule.span k (Set.range fun a => σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (f a)) = submoduleDef_147 k ξ w := by
  obtain ⟨aux_sym_7039, hsep, -⟩ := h.toAuxStruct20.aux_lem_30649.aux_ne_zero_lem_912
  have h_step_6366 : ∀ a, σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (f a) =
      aux_sym_10157 ξ υ (polyDef_45 x) σ.auxDef_1669 w (polyDef_198 x (f a)) := fun a => by
    simp only [auxDef_284, polyDef_167, hf a]
  have hli : LinearIndependent k fun a => σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (f a) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [h_step_6366] at ht
    rw [← sum_eq_of_poly_finset_lem_5] at ht
    have h0 : aux_sym_10157 ξ υ (polyDef_45 x) σ.auxDef_1669 w (∑ a, t a • polyDef_198 x (f a)) =
        aux_sym_10157 ξ υ (polyDef_45 x) σ.auxDef_1669 w 0 := by
      rw [ht]
      simp [aux_sym_10157]
    rw [aux_sym_7039.iff_of_poly_lem_8 hsep, sub_zero] at h0
    exact congrFun (AuxNs4957.aux_eq_zero_lem_32 (poly_lem_7 x _) hL h0)
  refine ⟨hli, ?_⟩
  have hle : Submodule.span k (Set.range fun a => σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (f a)) ≤
      submoduleDef_147 k ξ w := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    have hm := h.mem (f a)
    rw [hf a] at hm
    exact hm
  have hg := σ.two_le
  have hrank := finrank_eq_lem_81 hsep hw (h.aux_sym_9579 ▸ hg)
  rw [h.aux_sym_9579] at hrank
  have hfin : Module.finrank k (submoduleDef_147 k ξ w) = Fintype.card α := by
    have h_step_42509 : ((Fintype.card α : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((σ.g : ℤ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    exact_mod_cast hrank.trans h_step_42509.symm
  have : FiniteDimensional k (submoduleDef_147 k ξ w) :=
    Module.finite_of_finrank_pos (by rw [hfin, hcard]; exact Nat.mul_pos (by omega) (by omega))
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hfin])

end AuxNs38

end aux_sym_5167.aux_sym_3096
