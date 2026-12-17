module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

private theorem aux_lem_26912 {k F : Type} [Field k] [Field F] [Algebra k F] {V : AuxNs4790 k} (P : V.AuxStruct13 F) {f : V.K}
    (hf : AuxNs1037 P.pt f) (n : ℕ) : P.aux_sym_42 (f ^ n) = P.aux_sym_42 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.aux_lem_450, map_one]
  | succ n ih => rw [pow_succ, pow_succ, P.aux_lem_10141 ((aux_sym_5398 P.pt).pow_mem hf n) hf, ih]

private theorem norm_eq_lem_5 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero =>
    have h := (hL F).1 w 1 1
    have h1 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
    have h2 := h.1
    rw [one_mul] at h2
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm)
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

private theorem norm_lt_lem_29 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {x : F} (hx : x ≠ 0) :
    0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h.symm)

private theorem prod_le_of_number_field_lem (hL : AuxNs1230) {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (w : aux_sym_9762 F) (N : ι → ℕ+) (i : ι) : w.bound (N i) ≤ w.bound (∏ j, N j) := by
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

theorem number_field_finrank_le_lem_6 (hL : AuxNs1230) (hP : numberFieldNormDef_3) {k : Type} [Field k] [NumberField k]
    {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s) (A : V.AuxNs84) (a : Fin (q + 1) → V.K)
    (ha : ∀ i, A.auxDef_9563 (𝒜.U i) (a i)) (m : ℕ) (σ₀ : V.K) (hσ : A.AuxNs6166 m σ₀) (N : ℕ+) :
    ∃ N'' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (c : aux_sym_9762 F → Fin (q + 1)),
      (∀ w, P.pt ∈ (𝒜.U (c w)).1) → P.pt ∉ A.aux_decl_382 → AuxNs5534 P.pt σ₀ →
      (∀ (w : aux_sym_9762 F) j, w.norm (P.aux_sym_42 (𝒜.t (c w) j)) ≤ w.bound N) →
        (fun w : aux_sym_9762 F ↦ -Real.log (w.norm (P.aux_sym_42 (a (c w))))).support.Finite ∧
          -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (a (c w)))) := by
  classical
  have hmem : ∀ i, σ₀ * a i ^ m ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    (𝒜.aux_sym_9165 i _).1 fun x hx => by
      have he := A.aux_ne_zero_lem_859 x
      have h : σ₀ * a i ^ m = σ₀ * A.eqn x ^ m * (a i / A.eqn x) ^ m := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m he)]
      rw [h]
      exact (aux_sym_5398 x).mul_mem (hσ x) ((aux_sym_5398 x).pow_mem (ha i x hx).2.1 m)
  choose N' hN' using fun i => hP k V (Fin s) (𝒜.t i) _ (hmem i) N
  refine ⟨∏ i, N' i, fun F _ _ _ P c hc hA h_step_43696 ht => ?_⟩
  have hunit : ∀ w, AuxNs5534 P.pt (a (c w)) := fun w => by
    have h2 : AuxNs5534 P.pt (A.eqn P.pt) := by
      by_contra h
      exact hA h
    have h3 := (ha (c w) P.pt (hc w)).mul h2
    rwa [div_mul_cancel₀ _ (A.aux_ne_zero_lem_859 _)] at h3
  have hx0 : P.aux_sym_42 σ₀ ≠ 0 := P.aux_sym_6882.2 h_step_43696
  have key : ∀ w : aux_sym_9762 F, Real.log (w.norm (P.aux_sym_42 σ₀)) - Real.log (w.bound (∏ i, N' i)) ≤
      m * -Real.log (w.norm (P.aux_sym_42 (a (c w)))) := fun w => by
    have hreg : ∀ j, AuxNs1037 P.pt (𝒜.t (c w) j) := fun j =>
      (𝒜.aux_sym_9165 (c w) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hc w)
    obtain ⟨-, hle⟩ := hN' (c w) F P w hreg (ht w)
    rw [P.aux_lem_10141 h_step_43696.2.1 ((aux_sym_5398 P.pt).pow_mem (hunit w).2.1 m), aux_lem_26912 P (hunit w).2.1,
      ((hL F).1 w _ _).1, norm_eq_lem_5 hL] at hle
    have hx := norm_lt_lem_29 hL w hx0
    have hy := norm_lt_lem_29 hL w (P.aux_sym_6882.2 (hunit w))
    have h := Real.log_le_log (by positivity) (hle.trans (prod_le_of_number_field_lem hL w N' (c w)))
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    rw [mul_neg]
    linarith
  have h_step_19583 : ∀ i, {w : aux_sym_9762 F | P.aux_sym_42 (a i) ≠ 0 ∧ w.norm (P.aux_sym_42 (a i)) ≠ 1}.Finite := fun i => by
    by_cases h : P.aux_sym_42 (a i) = 0
    · exact Set.finite_empty.subset fun w hw => hw.1 h
    · exact ((hL F).2.2.1 _ h).1.subset fun w hw => hw.2
  have hfin : (fun w : aux_sym_9762 F ↦ -Real.log (w.norm (P.aux_sym_42 (a (c w))))).support.Finite := by
    refine (Set.finite_iUnion h_step_19583).subset fun w hw => Set.mem_iUnion.2 ⟨c w, ?_⟩
    refine ⟨P.aux_sym_6882.2 (hunit w), fun h1 => hw ?_⟩
    simp [h1]
  have h1 : (fun w : aux_sym_9762 F ↦ Real.log (w.norm (P.aux_sym_42 σ₀))).support.Finite :=
    ((hL F).2.2.1 _ hx0).1.subset fun w hw h => hw (by simp [h])
  have aux_sym_6804 : (((∏ i, N' i : ℕ+) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have h2 : (fun w : aux_sym_9762 F ↦ Real.log (w.bound (∏ i, N' i))).support.Finite :=
    ((hL F).2.2.1 _ aux_sym_6804).1.subset fun w hw h => hw (by simp only [aux_sym_9762.bound, h, inv_one, max_self, Real.log_one])
  have hsum := finsum_le_finsum ((h1.union h2).subset (Function.support_sub _ _))
    (hfin.subset (Function.support_mul_subset_right _ _)) key
  rw [finsum_sub_distrib h1 h2, ((hL F).2.2.1 _ hx0).2, (hL F).2.2.2.1, ← mul_finsum] at hsum
  exact ⟨hfin, by linarith⟩

end aux_sym_5167.AuxNs416.AuxNs973
