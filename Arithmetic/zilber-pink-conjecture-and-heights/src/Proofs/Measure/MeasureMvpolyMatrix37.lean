module

public import Proofs.Measure.MeasureFilterNnrealEq7

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3110
open aux_sym_3844 AuxStruct26

section AuxStruct328
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem of_matrix_lem_160 (t : Matrix κ ι M.toAuxStruct26.subalgebraDef_25) :
    GaloisConnection (Sub.matrixDef_198 t : M.Sub ι → M.Sub κ) (Sub.matrixComapDef t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem aux_le_lem_6037 (f : M.toAuxStruct26.subalgebraDef_25) {A F : M.Sub ι} (h : F ≤ Sub.linearMapComapDef_2 f ⊥) :
    aux_sym_6360 (A.linearMapDef_4 f : M.Sub ι) + aux_sym_6360 F ≤ aux_sym_6360 (A ⊔ F) := by
  have h₁ := aux_eq_lem_3533 f (A ⊔ F)
  have h₂ := aux_sym_4351.monotone ((Sub.aux_lem_23800 f).monotone_l (le_sup_left : A ≤ A ⊔ F))
  have h₃ := aux_sym_4351.monotone (le_inf le_sup_right h : F ≤ (A ⊔ F) ⊓ Sub.linearMapComapDef_2 f ⊥)
  linarith

theorem eq_of_matrix_lem_276 (t : Matrix κ ι M.toAuxStruct26.subalgebraDef_25) (A : M.Sub ι) (B : M.Sub κ) :
    aux_sym_6360 (A.matrixDef_198 t ⊔ B : M.Sub κ) - aux_sym_6360 B = aux_sym_6360 A - aux_sym_6360 (A ⊓ B.matrixComapDef t) := by
  have h := congrArg ENNReal.toReal (AuxStruct318.eq_of_matrix_lem_599 _ t A B)
  rwa [aux_eq_lem_6490, aux_eq_lem_6490, AuxStruct315.rel, AuxStruct315.rel, inf_eq_right.2 le_sup_right] at h

theorem le_of_matrix_lem_128 (t : Matrix Unit ι M.toAuxStruct26.subalgebraDef_25) (U : M.Sub Unit) (i : ι) :
    U.linearMapDef_4 (t () i) ≤ (U.pow ι).matrixDef_198 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.aux_lem_614.2 fun j => ?_, funext fun u => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simp only [Pi.single_eq_of_ne hj]
      exact U.1.zero_mem
  · rw [sum_eq_of_matrix_lem_36, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end AuxStruct328

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep)
  (t : aux_sym_9450.aux_sym_384 dep → ℕ)

theorem aux_eq_lem_8879 (f : S.m.N.toAuxStruct26.subalgebraDef_25) :
    (S.aux_decl_164 t).linearMapDef_4 f = Sub.linearMapDef_4 (f * S.m.a.G.aux_sym_297 (S.aux_sym_13 t)) ⊤ :=
  (Sub.aux_eq_lem_2636 f _ ⊤).symm

theorem aux_lem_29572 {a : aux_sym_9450.aux_sym_87 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563) :
    aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤
      aux_sym_6360 (((S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1))).linearMapDef_4
        (S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)))) := by
  rw [← Sub.aux_eq_lem_2636, aux_eq_lem_8879, S.mvpoly_lem_234, ← aux_eq_lem_8879]
  have h₁ := aux_eq_lem_3533 (S.h.μ (MvPolynomial.monomial a 1)) (S.aux_decl_164 t)
  have h₂ := aux_sym_4351.monotone (inf_le_inf_left (S.aux_decl_164 t) (S.mvpoly_le_lem_74 h))
  linarith

theorem aux_le_lem_5283 (𝒜 : Finset (aux_sym_9450.aux_sym_87 dep))
    (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563) :
    𝒜.card * (aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) ≤
      aux_sym_6360 (𝒜.sup fun a => (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (aux_sym_9450.aux_decl_372 S.p) with
  | empty => simp [aux_eq_zero_lem_1398]
  | x_2 => infer_instance
  | insert a 𝒜 ha aux_sym_2099 ih =>
    simp only [Finset.sup_insert]
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul]
    refine le_trans ?_ (aux_le_lem_6037 (S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a))) (Finset.sup_le fun a' ha' =>
      (Sub.aux_lem_23800 _ _ _).1 (by rw [← Sub.aux_eq_lem_2636, aux_eq_lem_8879,
        S.mvpoly_eq_zero_lem_44 (by rintro rfl; exact ha ha') (aux_sym_2099 a' ha') t, Sub.aux_sym_7480])))
    linarith [aux_lem_29572 S t (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem mvpoly_card_le_lem_8 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : aux_sym_9450.aux_sym_87 dep}
    (ha : aux_sym_9450.aux_sym_10383 S.p 1 a <
      S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) :
    (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.aux_sym_60 {d | ∑ β, S.aux_sym_8177 d β < S.P.N - 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep)} := by
  refine (S.mvpoly_le_lem_184 a t).trans (S.m.a.G.aux_le_lem_365 fun d ⟨s, hs, hd⟩ _ => ?_)
  have hsum : ∑ β, S.aux_sym_8177 d β ≤ ∑ β, (3 * S.P.Δ + (s β : ℝ) / (S.p : ℝ) ^ β.1.2 + 1) :=
    Finset.sum_le_sum fun β _ => by
      have h₁ := ((S.aux_lem_3956.1 hd) β).2
      have h₂ := (div_le_one (by linarith [aux_le_lem_73 S β])).2 (aux_le_lem_73 S β)
      rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
      linarith [ht β]
  simp only [Finset.sum_add_distrib, ← sum_eq_lem_698, hs 1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hb : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.cast_nonneg _
  show _ < _
  nlinarith [mul_nonneg hb (sub_nonneg.2 S.aux_le_lem_3918)]

theorem card_le_lem_433 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0
      (S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).ncard *
        (aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) + aux_sym_6360 (S.m.lift (S.X.AuxStruct4 S.P)) ≤
      aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift (S.X.AuxStruct4 S.P) : S.m.N.Sub Unit) := by
  classical
  set N' := S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ
  have hN : N' ≤ S.P.N := by
    nlinarith [S.aux_le_lem_3918, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep))]
  have fin := aux_lem_6506 (fun β => aux_le_lem_73 S β) 0 0 N'
  have low : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563 := fun a ha β => by
    have h₁ : (a β : ℝ) / (S.p : ℝ) ^ β.1.2 ≤ _ := (aux_le_lem_8792 _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    have h₂ : S.P.N ≤ (S.aux_sym_9563 : ℝ) := Nat.le_ceil _
    have hp := aux_le_lem_73 S β
    rw [div_le_iff₀ (by linarith)] at h₁
    exact_mod_cast (show (a β : ℝ) ≤ (S.p : ℝ) ^ β.1.2 * S.aux_sym_9563 by nlinarith)
  have deg := fun a (ha : a ∈ fin.toFinset) => aux_lem_8533.1 (fin.mem_toFinset.1 ha)
  set F := fin.toFinset.sup fun a => (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 := Finset.sup_le fun a ha =>
    le_of_matrix_lem_128 S.auxDef_140 _ ⟨a, (deg a ha).trans_le hN⟩
  have meet := le_bot_iff.1 ((inf_le_inf (Finset.sup_le fun a ha => mvpoly_card_le_lem_8 S t ht (deg a ha))
    S.card_sum_le_lem_50).trans ((S.m.a.G.aux_eq_lem_242 _ _).symm.le.trans ((S.m.a.G.aux_le_lem_365 fun d h _ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact (h.2.not_gt h.1).elim).trans S.m.a.G.aux_eq_lem_150.le)))
  have h₁ := aux_eq_lem_14465 F (S.m.lift (S.X.AuxStruct4 S.P))
  have h₂ := aux_sym_4351.monotone (sup_le_sup_right inside (S.m.lift (S.X.AuxStruct4 S.P)))
  have h₃ := aux_le_lem_5283 S t _ low
  rw [meet, aux_eq_zero_lem_1398] at h₁
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3110
