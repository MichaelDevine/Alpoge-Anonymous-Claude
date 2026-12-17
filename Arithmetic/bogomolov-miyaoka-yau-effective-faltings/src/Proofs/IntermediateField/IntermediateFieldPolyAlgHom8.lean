module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe7

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K] {σ : AuxNs38} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.aux_sym_4509 → k[X][Y]}

private theorem aux_lem_26191 {A : aux_sym_4569 k K} {s f : K} {P : aux_sym_360 k K} (h : AuxNs2323 A s P) (hf : f ≠ 0) :
    AuxNs2323 (A - aux_sym_3308 k f) (s * f) P := by
  rw [AuxNs2323, map_mul, h, P.aux_eq_lem_12141 hf, ← WithZero.exp_add, Finsupp.sub_apply, aux_eq_lem_1001, sub_eq_add_neg]

theorem AuxNs5568.aux_lem_129 {A : aux_sym_4569 k K} {s : Fin 3 → K} {E : k[X][Y]} (h : AuxNs5568 A s E) {f : K} (hf : f ≠ 0) :
    AuxNs5568 (A - aux_sym_3308 k f) (fun j => s j * f) E ∧ auxDef_2065 (fun j => s j * f) = auxDef_2065 s ∧
      auxDef_13601 (fun j => s j * f) = auxDef_13601 s := by
  have hx : auxDef_2065 (fun j => s j * f) = auxDef_2065 s := mul_div_mul_right _ _ hf
  have hy : auxDef_13601 (fun j => s j * f) = auxDef_13601 s := mul_div_mul_right _ _ hf
  refine ⟨⟨⟨fun i => ?_, fun P => (h.free P).imp (aux_lem_26191 · hf) (aux_lem_26191 · hf), ?_, ?_⟩,
    ?_, h.fld_1937, ?_⟩, hx, hy⟩
  · rcases eq_or_ne (s i) 0 with e | e
    · simp [e]
    rw [aux_iff_lem_1617 (mul_ne_zero e hf), aux_lem_28156 e hf]
    convert (aux_iff_lem_1617 e).1 (h.mem i) using 1
    abel
  · rw [hx]; exact h.transcendental
  · rw [hx, hy]; exact h.aux_sym_5582
  · rw [hx, hy]; exact h.aux_sym_3472
  · rw [hx]; exact h.aux_sym_4098

namespace AuxNs38

theorem aux_eq_lem_13776 (hg : aux_sym_2928 k K = σ.g) {x₀ : K} (hx₀ : auxDef_12956 k x₀) {s : σ.Γ → Fin 3 → K}
    (hs : ∀ c, AuxNs5568 (((4 : ℕ) : ℤ) • aux_sym_10661 k x₀) (s c) (G c)) (hξ : ξ = auxDef_2065 (s σ.aux_decl_918))
    (h_step_11329 : υ = auxDef_13601 (s σ.aux_decl_918)) {a : k} (ha : a ≠ 0)
    (hN : ∀ c j, σ.auxDef_6814 ξ υ G N c j = a • (s c j * aux_sym_1376 k ξ x₀ ^ 4))
    (hmem : ∀ t, σ.auxDef_284 ξ υ G N t ∈ submoduleDef_147 k ξ (σ.wt t))
    (hcov : ∀ P : aux_sym_360 k K, AuxNs6688 (auxDef_2065 (s (σ.base 0))) (auxDef_13601 (s (σ.base 0))) (G (σ.base 0)) P ∨
      AuxNs6688 (auxDef_2065 (s (σ.base 1))) (auxDef_13601 (s (σ.base 1))) (G (σ.base 1)) P)
    (h_step_32982 : ∀ P : aux_sym_360 k K, P.aux_sym_61 (s σ.aux_decl_918 0) + (((4 : ℕ) : ℤ) • aux_sym_10661 k x₀) P ≤ 1) :
    σ.AuxStruct20 ξ υ G N ∧ (∀ c, σ.aux_sym_10431 ξ υ G N c = auxDef_2065 (s c)) ∧ ∀ c, σ.aux_sym_2797 ξ υ G N c = auxDef_13601 (s c) := by
  have hsep : auxDef_12956 k ξ := hξ ▸ (hs σ.aux_decl_918).aux_sym_4098
  have hD : aux_sym_1376 k ξ x₀ ≠ 0 := (aux_iff_lem_1412 hsep).1 hx₀
  have ha' : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hf : algebraMap k K a * aux_sym_1376 k ξ x₀ ^ 4 ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hD)
  have h_step_6366 : ∀ c, σ.auxDef_6814 ξ υ G N c = fun j => s c j * (algebraMap k K a * aux_sym_1376 k ξ x₀ ^ 4) :=
    fun c => funext fun j => by rw [hN, Algebra.smul_def]; ring
  have h_step_37899 : ((4 : ℕ) : ℤ) • aux_sym_10661 k x₀ - aux_sym_3308 k (algebraMap k K a * aux_sym_1376 k ξ x₀ ^ 4) =
      ((4 : ℕ) : ℤ) • aux_sym_10661 k ξ := by
    rw [aux_lem_28156 ha' (pow_ne_zero _ hD), alg_hom_iff_lem_55.2 ⟨a, rfl⟩, zero_add, ← zpow_natCast, aux_eq_lem_4976,
      aux_eq_lem_2051 hsep hx₀, smul_add, add_sub_cancel_right]
  have hc : ∀ c, AuxNs5568 (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ) (σ.auxDef_6814 ξ υ G N c) (G c) ∧
      auxDef_2065 (σ.auxDef_6814 ξ υ G N c) = auxDef_2065 (s c) ∧ auxDef_13601 (σ.auxDef_6814 ξ υ G N c) = auxDef_13601 (s c) := by
    intro c
    rw [h_step_6366 c, ← h_step_37899]
    exact (hs c).aux_lem_129 hf
  have hcx : ∀ c, σ.aux_sym_10431 ξ υ G N c = auxDef_2065 (s c) := fun c => (hc c).2.1
  have h_step_52055 : ∀ c, σ.aux_sym_2797 ξ υ G N c = auxDef_13601 (s c) := fun c => (hc c).2.2
  have aux_sym_8921 : ∀ c, (G c).natDegree = σ.auxDef_1669 := fun c => by
    have e := (hc c).1.poly_eq_lem_2
    rw [map_zsmul, (aux_eq_lem_6994 hsep).1, hg, smul_eq_mul] at e
    simp only [auxDef_1669]
    push_cast at e
    omega
  have h_step_51652 : ∀ P : aux_sym_360 k K, -1 ≤ P.aux_sym_61 ξ := fun P => by
    have e := congrArg (· P) (hs σ.aux_decl_918).aux_sym_8112
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply,
      aux_eq_lem_1001, ← hξ] at e
    have := h_step_32982 P
    omega
  refine ⟨⟨hg, aux_sym_8921, fun c => (hc c).1, (hcx _).trans hξ.symm, (h_step_52055 _).trans h_step_11329.symm, hmem, fun P => ?_, h_step_51652⟩,
    hcx, h_step_52055⟩
  simpa only [auxDef_920, hcx, h_step_52055] using hcov P

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxStruct20.aux_lem_19390 (h : σ.AuxStruct20 ξ υ G N) : AuxNs2547 ξ υ (G σ.aux_decl_918) :=
  h.aux_lem_30649.aux_ne_zero_lem_912.1

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxStruct20.aux_lem_20657 (h : σ.AuxStruct20 ξ υ G N) : auxDef_12956 k ξ :=
  h.aux_lem_30649.aux_ne_zero_lem_912.2.1

theorem AuxStruct20.aux_sym_8112 (h : σ.AuxStruct20 ξ υ G N) (c : σ.Γ) :
    (aux_sym_3308 k (σ.aux_sym_10431 ξ υ G N c))⁻ = aux_sym_3308 k (σ.auxDef_6814 ξ υ G N c 0) + ((4 : ℕ) : ℤ) • aux_sym_10661 k ξ :=
  (h.aux_sym_7565 c).toAuxStruct170.aux_sym_8112

theorem AuxStruct20.aux_iff_lem_1270 (h : σ.AuxStruct20 ξ υ G N) (c : σ.Γ) (P : aux_sym_360 k K) :
    σ.auxDef_920 ξ υ G N c P ↔ AuxNs2323 (((4 * σ.auxDef_1669 : ℕ) : ℤ) • aux_sym_10661 k ξ)
      (σ.polyDef_167 ξ υ G (4 * σ.auxDef_1669) (N (σ.s c 0) * σ.polyDef_147 G N c)) P := by
  have e : ((4 * σ.auxDef_1669 : ℕ) : ℤ) • aux_sym_10661 k ξ = ((G c).natDegree : ℤ) • (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ) := by
    rw [h.natDegree_eq c, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.aux_lem_30649.aux_lem_8403 c, e, (h.aux_sym_7565 c).poly_iff_lem_4]

theorem Core.aux_lem_8664 {x : σ.AuxInd2 → k} (h : Core x) (hA : σ.AuxStruct20 ξ υ (aux_sym_4716 x) (polyDef_198 x)) :
    AuxNs5939 x ξ υ :=
  { hA with value := h.aux_lem_21904 hA.aux_lem_30649 }

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxNs5939.aux_sym_9804 {x : σ.AuxInd2 → k} (h : AuxNs5939 x ξ υ) (c : σ.Γ) (t : σ.aux_sym_4509) :
    σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) t *
        aevalAeval (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
          (derivative (aux_sym_4716 x c)) ^ (σ.wt t * σ.auxDef_1669) =
      aevalAeval (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
        (aux_sym_1845 x c t) * aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) ^ σ.wt t := by
  have hG : aevalAeval (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
      (derivative (aux_sym_4716 x c)) ≠ 0 :=
    (h.aux_sym_7565 c).aux_sym_3472.aux_iff_lem_940.2 (h.aux_sym_7565 c).aux_sym_4098
  rw [h.value c t, polyDef_134, aux_sym_10157, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hG)]

end AuxNs38

end aux_sym_5167.aux_sym_3096
