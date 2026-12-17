module

public import Proofs.Metric.ZmodDistNnrealEq4

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodDistNs9

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

section Carry
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ)
  {M m : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem aux_eq_lem_1551 (a : ℕ) (c : Pl → ℤ) (b : Box M) (d : Box m) (π : Pl) :
    auxDef_8226 e a (auxDef_2243 e 1 c b) d π = auxDef_8226 e a b d π := by
  simp only [auxDef_8226, aux_eq_lem_2386]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem aux_eq_lem_2023 (a : ℕ) (b : Box M) (d : Box m) (π : Pl) :
    auxDef_8226 e a (e.auxDef_439 b) (e.auxDef_439 d) π = auxDef_8226 e a b d π := by
  simp [auxDef_8226, aux_sym_6449.auxDef_439, aux_lem_18492 e π]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem aux_le_lem_262 {a : ℕ} (ha : 1 ≤ a) (b : Box M) (d : Box m) (π : Pl) :
    |(auxDef_8226 e a b d π : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  set x : ℤ := (((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ)
  set y : ℤ := (((d (e.up π)).val % a : ℕ) : ℤ)
  have hx0 : 0 ≤ x := Int.emod_nonneg _ ha0.ne'
  have hx1 : x < a := Int.emod_lt_of_pos _ ha0
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hy1 : y < a := by
    have := Nat.mod_lt ((d (e.up π)).val) (by omega : 0 < a)
    simp only [y]
    exact_mod_cast this
  have h0 : 0 ≤ (x + y) / (a : ℤ) := Int.ediv_nonneg (by omega) ha0.le
  have h1 : (x + y) / (a : ℤ) ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul ha0]
    omega
  have : auxDef_8226 e a b d π = (x + y) / (a : ℤ) := rfl
  rw [this, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (((x + y) / (a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    linarith
  · exact_mod_cast h1

def finsetDef_239 (a : ℕ) (s : Finset Pl) (b : Box M) (d : Box m) : Box M :=
  auxDef_2243 e 1 (fun π => if π ∈ s then -auxDef_8226 e a b d π else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem aux_eq_lem_6147 (a : ℕ) (b : Box M) (d : Box m) : finsetDef_239 e a ∅ b d = b := by
  have : (fun π : Pl => if π ∈ (∅ : Finset Pl) then -auxDef_8226 e a b d π else 0) = 0 := by
    funext π
    simp
  rw [finsetDef_239, this, aux_eq_lem_6382]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem of_finset_lem_310 (a : ℕ) {s : Finset Pl} {π : Pl} (hπ : π ∉ s) (b : Box M) (d : Box m) :
    finsetDef_239 e a (insert π s) b d =
      auxDef_2103 e π (fun c => -auxDef_8226 e a c.1 c.2 π) (finsetDef_239 e a s b d) d := by
  unfold auxDef_2103 finsetDef_239
  rw [aux_eq_lem_7698]
  congr 1
  funext π'
  simp only [Pi.add_apply, aux_eq_lem_8057, aux_eq_lem_2023, Finset.mem_insert]
  by_cases h : π' = π
  · subst h
    simp [hπ]
  · simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem finset_eq_lem_149 (a : ℕ) (b : Box M) (d : Box m) :
    finsetDef_239 e a Finset.univ b d = auxDef_2243 e 1 (fun π => -auxDef_8226 e a b d π) b := by
  simp [finsetDef_239]

end Carry

section Loop
variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : aux_sym_6449 Pl h_step_43816 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem dist_card_le_of_nnreal_lem_2 {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AuxNs3805 sc (M α) (st' α)) (y₀ : AuxStruct302 w (Box m))
    {a : ℕ} (ha : 1 ≤ a) {A : aux_sym_1797 → Box M} {X : aux_sym_1797 → Box m} (h_step_34477 : AuxNs2909 (aux_sym_352 A X)) {δ₁ : ℝ}
    (hM : ∀ π, 4 ≤ M (e.lo π))
    (hδ : ∀ π, 50 * sc.e + 20 * aux_sym_2300 (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤ δ₁)
    (hH : H (aux_sym_352 (fun o => e.auxDef_439 (A o)) (fun o => e.auxDef_439 (X o))) ≤ sc.G) (s : Finset Pl) :
    AuxNs2909 (aux_sym_352 (fun o => finsetDef_239 e a s (A o) (X o)) X) ∧
      dist ((nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)).Y A ⊞₂ (nnreal_aux 1 e.auxDef_439 y₀).Y X)
        ((nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)).Y (fun o => finsetDef_239 e a s (A o) (X o)) ⊞₂
          (nnreal_aux 1 e.auxDef_439 y₀).Y X) ≤ s.card * δ₁ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [aux_eq_lem_6147, dist_self, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact h_step_34477
  | insert π s hπ ih =>
    obtain ⟨hu, hd⟩ := ih
    have heq : (fun o => finsetDef_239 e a (insert π s) (A o) (X o)) =
        fun o => auxDef_2103 e π (fun c => -auxDef_8226 e a c.1 c.2 π) (finsetDef_239 e a s (A o) (X o)) (X o) :=
      funext fun o => of_finset_lem_310 e a hπ (A o) (X o)
    rw [heq]
    refine ⟨aux_lem_18316 e hu π _, ?_⟩
    have aux_sym_10764 : (fun o => e.auxDef_439 (finsetDef_239 e a s (A o) (X o))) = fun o => e.auxDef_439 (A o) :=
      funext fun o => aux_eq_lem_8057 e _ _
    have h_step_47210 : H (aux_sym_352 (fun o => e.auxDef_439 (finsetDef_239 e a s (A o) (X o))) (fun o => e.auxDef_439 (X o))) ≤ sc.G := by
      rw [aux_sym_10764]
      exact hH
    have step := dist_le_of_nnreal_lem_59 e J' y₀ hu π (fun c => -auxDef_8226 e a c.1 c.2 π)
      (fun c => by push_cast; rw [abs_neg]; exact aux_le_lem_262 e ha c.1 c.2 π) (hM π) h_step_47210
    rw [Finset.card_insert_of_notMem hπ]
    push_cast
    linarith [dist_triangle ((nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)).Y A ⊞₂ (nnreal_aux 1 e.auxDef_439 y₀).Y X)
      ((nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)).Y (fun o => finsetDef_239 e a s (A o) (X o)) ⊞₂
          (nnreal_aux 1 e.auxDef_439 y₀).Y X)
      ((nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)).Y
          (fun o => auxDef_2103 e π (fun c => -auxDef_8226 e a c.1 c.2 π) (finsetDef_239 e a s (A o) (X o)) (X o)) ⊞₂
          (nnreal_aux 1 e.auxDef_439 y₀).Y X), hδ π]

end Loop
end aux_sym_10207.aux_sym_5838.AuxNs6233
