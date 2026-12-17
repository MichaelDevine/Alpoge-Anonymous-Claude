module

public import Proofs.Measure.MeasureFilterNnrealEq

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
  rw [aux_eq_lem_3533 f (A ⊔ F)]
  exact add_le_add (aux_sym_4351.monotone ((Sub.aux_lem_23800 f).monotone_l le_sup_left))
    (aux_sym_4351.monotone (le_inf le_sup_right h))

theorem eq_of_matrix_lem_276 (t : Matrix κ ι M.toAuxStruct26.subalgebraDef_25) (A : M.Sub ι) (B : M.Sub κ) :
    aux_sym_6360 (A.matrixDef_198 t ⊔ B : M.Sub κ) - aux_sym_6360 B = aux_sym_6360 A - aux_sym_6360 (A ⊓ B.matrixComapDef t) := by
  have h := congrArg ENNReal.toReal (M.eq_of_matrix_lem_599 t A B)
  rw [aux_eq_lem_6490, aux_eq_lem_6490, AuxStruct315.rel, AuxStruct315.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem le_of_matrix_lem_128 (t : Matrix Unit ι M.toAuxStruct26.subalgebraDef_25) (U : M.Sub Unit) (i : ι) :
    U.linearMapDef_4 (t () i) ≤ (U.pow ι).matrixDef_198 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.aux_lem_614.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [sum_eq_of_matrix_lem_36, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end AuxStruct328

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ)

theorem aux_eq_lem_8879 (f : S.m.N.toAuxStruct26.subalgebraDef_25) :
    (S.aux_decl_164 t).linearMapDef_4 f = Sub.linearMapDef_4 (f * S.m.a.G.aux_sym_297 (S.aux_sym_13 t)) ⊤ := (Sub.aux_eq_lem_2636 _ _ _).symm

theorem aux_lem_29572 {a : aux_sym_9450.aux_sym_87 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563) :
    aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤
      aux_sym_6360 (((S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1))).linearMapDef_4 (S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)))) := by
  rw [← Sub.aux_eq_lem_2636, aux_eq_lem_8879, S.mvpoly_lem_234, ← aux_eq_lem_8879]
  have h₁ := aux_eq_lem_3533 (S.h.μ (MvPolynomial.monomial a 1)) (S.aux_decl_164 t)
  have h₂ := aux_sym_4351.monotone (inf_le_inf_left (S.aux_decl_164 t) (S.mvpoly_le_lem_74 h))
  linarith

theorem aux_le_lem_5283 (𝒜 : Finset (aux_sym_9450.aux_sym_87 dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563) :
    𝒜.card * (aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) ≤
      aux_sym_6360 (𝒜.sup fun a => (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (aux_sym_9450.aux_decl_372 (dep := dep) S.p) with
  | empty => simp [aux_eq_zero_lem_1398]
  | insert a s aux_sym_10975 aux_sym_2099 ih =>
    have kill : (s.sup fun a' => (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.linearMapComapDef_2 (S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.aux_lem_23800 _ _ _).1 <| by
      rw [← Sub.aux_eq_lem_2636, aux_eq_lem_8879, S.mvpoly_eq_zero_lem_44 (ne_of_mem_of_not_mem ha' aux_sym_10975) (aux_sym_2099 a' ha'), Sub.aux_sym_7480]
    have h₁ := aux_le_lem_6037 (A := (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := aux_lem_29572 S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem aux_sym_10975, Nat.cast_succ]
    linarith

theorem mvpoly_card_le_lem_8 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : aux_sym_9450.aux_sym_87 dep}
    (ha : aux_sym_9450.aux_sym_10383 S.p 1 a < S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) :
    (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.aux_sym_60 {d | ∑ β, S.aux_sym_8177 d β < S.P.N - 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep)} := by
  refine (S.mvpoly_le_lem_184 a t).trans (S.m.a.G.aux_le_lem_365 ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.aux_sym_8177 d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.aux_lem_3956.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (aux_le_lem_73 S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← sum_eq_lem_698, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 8 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.aux_le_lem_3918 (Nat.cast_nonneg _)
  have aux_sym_989 : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.cast_nonneg _
  show ∑ β, S.aux_sym_8177 d β < _
  linarith

theorem card_le_lem_433 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).ncard *
        (aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) + aux_sym_6360 (S.m.lift (S.X.AuxStruct4 S.P)) ≤
      aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift (S.X.AuxStruct4 S.P) : S.m.N.Sub Unit) := by
  have fin := aux_lem_6506 (aux_le_lem_73 S) 0 0 (S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)
  have aux_sym_8131 : 0 ≤ 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ := by have := S.aux_le_lem_3918; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563 := fun a ha β => by
    have h₁ := (aux_le_lem_8792 _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (aux_le_lem_73 S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ ≤ S.aux_sym_9563 := (sub_le_self _ aux_sym_8131).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (aux_le_lem_73 S β)))
  have lead := aux_le_lem_5283 S t _ small
  set F := fin.toFinset.sup fun a => (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 := Finset.sup_le fun a ha =>
    le_of_matrix_lem_128 S.auxDef_140 _ ⟨a, (aux_lem_8533.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have aux_sym_3679 := Finset.sup_le fun a ha => mvpoly_card_le_lem_8 S t ht (aux_lem_8533.1 (fin.mem_toFinset.1 ha))
  have aux_sym_6434 : F ⊓ S.m.lift (S.X.AuxStruct4 S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf aux_sym_3679 S.card_sum_le_lem_50).trans ?_
    rw [← AuxNs3239.aux_eq_lem_242, ← S.m.a.G.aux_eq_lem_150]
    exact S.m.a.G.aux_le_lem_365 fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := aux_eq_lem_14465 F (S.m.lift (S.X.AuxStruct4 S.P))
  have mono := aux_sym_4351.monotone (sup_le_sup_right inside (S.m.lift (S.X.AuxStruct4 S.P)))
  rw [aux_sym_6434, aux_eq_zero_lem_1398] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3110
