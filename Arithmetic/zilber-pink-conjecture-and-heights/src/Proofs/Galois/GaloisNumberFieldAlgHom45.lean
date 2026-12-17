module
public import Proofs.Galois.GaloisNumberFieldAlgHom38

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : aux_sym_6503} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section h_step_1380
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def auxDef_1363 (v : ℕ → aux_sym_1797 → 𝓞 L) (h j : ℕ) : aux_sym_1797 → 𝓞 L := if j < h then fun o => aux_sym_1850 b (G.X j o) else v j

def optionDef_64 (v : ℕ → aux_sym_1797 → 𝓞 L) (r : ℕ) (x : aux_sym_1797 → 𝓞 L) : Option (Fin r ⊕ Fin (G.n - r)) → aux_sym_1797 → 𝓞 L :=
  fun α => α.elim x fun β => G.auxDef_1363 v r (G.optionDef_5 r (some β))

theorem aux_eq_lem_5450 (v : ℕ → aux_sym_1797 → 𝓞 L) {r : ℕ} (hr : r < G.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ G.n) : G.optionDef_64 v r (G.auxDef_1363 v h r) (G.aux_sym_225 r hr j) = G.auxDef_1363 v h j := by
  unfold aux_sym_225
  split_ifs with a1 a2 a3
  · simp only [optionDef_64, Option.elim, optionDef_5, auxDef_1363, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.auxDef_1363 v r (r + 1 + (j - r - 1)) = G.auxDef_1363 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold auxDef_1363
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end h_step_1380

theorem dist_finset_le_lem_3 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {sc : AuxStruct286} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (C : AuxNs423 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : aux_sym_360 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → aux_sym_1797 → 𝓞 L) (aux_sym_9275 : ℕ → ℕ) [∀ j, NeZero (aux_sym_9275 j)]
    (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.aux_sym_10933 k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (aux_sym_10930 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (aux_sym_9275 k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < G.n, AuxNs2909 fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o))
    (hiv : ∀ j < G.n, w.algHomDef_175 1 (fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o)) = v j)
    (h_step_14993 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_64 v k (w.algHomDef_175 1 (G.X k))) x →
      w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_64 v k (v k)) x' →
      dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • x')) ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 =>
        (aux_sym_10930 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 h_step_11866.1) (v h_step_11866.1 o)))
      ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.aux_decl_33 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have h_step_8984 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have aux_sym_9572 : 1 ≤ sc.T := by nlinarith
  have hc : w.aux_sym_9065 ≤ sc.T := by
    by_cases h1 : w.aux_sym_9065 ≤ 1
    · linarith
    · exact (le_self_pow₀ (le_of_lt (not_le.1 h1)) (by norm_num : (10 : ℕ) ≠ 0)).trans hF.aux_sym_7415.2.2.2
  have hω : w.AuxStruct101 sc.ω := hF.aux_sym_7415.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with aux_sym_1930 | hnpos
  · simp [aux_sym_6969, aux_sym_1930, aux_sym_4518]
  let q : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim (fun p => G.aux_sym_10933 p.1) (fun p => aux_sym_9275 p.1)
  haveI : ∀ i, NeZero (q i) := fun i => by
    cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let cd : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim Prod.fst Prod.fst
  let lb : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → L ≃ₐ[ℚ] L := Sum.elim Prod.snd Prod.snd
  let aux_sym_1634 : ∀ i, w.AuxStruct96 sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl p => aux_sym_6957 (G.n - p.1) p.1 p.2
    | .inr p => aux_sym_10930 (G.n - p.1) p.1 p.2
  let aux_sym_6885 : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i) := fun i =>
    match i with
    | .inl p => G.X p.1
    | .inr p => fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 p.1) (v p.1 o)
  let sh : ℕ → Finset ((ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L))) := fun h =>
    (Finset.range h ×ˢ Finset.univ).disjSum (Finset.Ico h G.n ×ˢ Finset.univ)
  let Q : ℕ → w.W.M.F := fun h => aux_sym_4518 (sh h) fun i => (aux_sym_1634 i).Y (aux_sym_6885 i)
  have h_step_55250 : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.AuxNs6522 sc (G.nnrealOptionDef_2 C r) (G.optionDef_64 v r (G.auxDef_1363 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine of_exp_log_lem_5 w G C hr hF.aux_sym_9024 (sh h) cd lb ?_ ?_ ?_ q aux_sym_1634 hc hω aux_sym_6885 ?_ _ ?_ hF.fld_2091 hF.share
      hF.fld_2645 hF.fld_5 hF.log_fld_12 hN hF.fld_440
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, cd, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (⟨i, σ⟩ | ⟨i, σ⟩) hi (⟨j, τ⟩ | ⟨j, τ⟩) hj hij hl <;>
        simp [sh, cd, lb, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij hl ⊢ <;>
        first | exact ⟨hij, hl⟩ | omega
    · intro j hj τ'
      by_cases h_step_52762 : j < h
      · exact ⟨.inl (j, τ'), by simp [sh, Finset.inl_mem_disjSum, h_step_52762], rfl, rfl⟩
      · exact ⟨.inr (j, τ'), by simp [sh, Finset.inr_mem_disjSum]; omega, rfl, rfl⟩
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact G.aux_lem_17867 (by omega)
      · exact hu j (by omega)
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show cd (Sum.inl (j, τ)) = j from rfl, G.aux_eq_lem_5450 v hr h1 h2 (by omega)]
        simp only [auxDef_1363, if_pos (show j < h by omega)]
        rfl
      · rw [show cd (Sum.inr (j, τ)) = j from rfl, G.aux_eq_lem_5450 v hr h1 h2 (by omega)]
        simp only [auxDef_1363, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have aux_sym_3920 : w.AuxNs6522 sc (G.nnrealOptionDef_2 C (G.n - 1)) (G.optionDef_64 v (G.n - 1) (G.auxDef_1363 v G.n (G.n - 1)))
      (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) := by
    have hr : G.n - 1 < G.n := by omega
    exact of_exp_log_lem_5 w G C hr hF.aux_sym_9024 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => G.aux_sym_10933 p.1) (fun p => aux_sym_6957 (G.n - p.1) p.1 p.2) hc hω (fun p => G.X p.1)
      (fun p hp => G.aux_lem_17867 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.optionDef_64 v (G.n - 1) (G.auxDef_1363 v G.n (G.n - 1)))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.aux_eq_lem_5450 v hr (by omega) (by omega) hj.le]
        simp only [auxDef_1363, if_pos hj])
      hF.fld_2091 hF.share hF.fld_2645 hF.fld_5 hF.log_fld_12 hN hF.fld_440
  let B : w.W.M.F := aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 =>
    (aux_sym_10930 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 h_step_11866.1) (v h_step_11866.1 o)
  have h_step_29259 : w.AuxNs6522 sc (G.nnrealOptionDef_2 C 0) (G.optionDef_64 v 0 (G.auxDef_1363 v 0 0)) B := by
    have hr : 0 < G.n := hnpos
    exact of_exp_log_lem_5 w G C hr hF.aux_sym_9024 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => aux_sym_9275 p.1) (fun p => aux_sym_10930 (G.n - p.1) p.1 p.2) hc hω
      (fun p o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 p.1) (v p.1 o))
      (fun p hp => hu p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.optionDef_64 v 0 (G.auxDef_1363 v 0 0))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.aux_eq_lem_5450 v hr le_rfl (by omega) hj.le]
        simp only [auxDef_1363, if_neg (Nat.not_lt_zero _)]
        exact (hiv p.1 hj).symm)
      hF.fld_2091 hF.share hF.fld_2645 hF.fld_5 hF.log_fld_12 hN hF.fld_440
  let P : ℕ → w.W.M.F := fun h =>
    if h = 0 then B else if h = G.n then G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957 else Q h
  let f := fun h => (w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • P h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_64 v k (w.algHomDef_175 1 (G.X k))) (P (k + 1)) := by
      have e1 : w.algHomDef_175 1 (G.X k) = G.auxDef_1363 v (k + 1) k := by
        unfold auxDef_1363
        rw [if_pos (Nat.lt_succ_self k)]
      rw [e1]
      by_cases aux_sym_11025 : k + 1 = G.n
      · have hP : P (k + 1) = G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957 := by
          simp only [P]
          rw [if_neg (Nat.succ_ne_zero k), if_pos aux_sym_11025]
        rw [hP]
        have hk' : k = G.n - 1 := by omega
        subst hk'
        rw [aux_sym_11025]
        exact aux_sym_3920
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, aux_sym_11025]
        rw [hP]
        exact h_step_55250 k hk (k + 1) (by omega) le_rfl
    have hx' : w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_64 v k (v k)) (P k) := by
      have e1 : v k = G.auxDef_1363 v k k := by simp [auxDef_1363]
      rw [e1]
      by_cases aux_sym_6142 : k = 0
      · subst aux_sym_6142
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_step_29259
      · have hP : P k = Q k := by simp [P, aux_sym_6142, show k ≠ G.n by omega]
        rw [hP]
        exact h_step_55250 k hk k le_rfl (by omega)
    exact h_step_14993 k hk (P (k + 1)) (P k) hx hx'
  have aux_sym_749 := dist_le_range_sum_dist f G.n
  have hsum : ∑ i ∈ Finset.range G.n, dist (f i) (f (i + 1)) ≤ G.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range G.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = G.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f G.n = (w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) := by
    simp [f, P, show G.n ≠ 0 by omega]
  show dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact aux_sym_749.trans hsum

end aux_sym_9833.Field.AuxNs6046
