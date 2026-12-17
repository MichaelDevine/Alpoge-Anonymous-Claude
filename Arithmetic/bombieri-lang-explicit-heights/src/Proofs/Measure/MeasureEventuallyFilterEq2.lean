module

public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Measure.MeasurableMeasureZmod7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

theorem sum_eq_of_nnreal_lem_20 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem aux_eq_lem_3538 {n : ℕ} (κ : ℝ) (t : ℝ≥0) : aux_sym_127 n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [aux_sym_127]
  | succ m => simpa [aux_sym_127, mul_assoc] using sum_eq_of_nnreal_lem_20 m.succ_pos t fun j => (j + 1) * κ
theorem eq_zero_of_nnreal_lem_38 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : aux_sym_5807 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem aux_sym_9642 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : aux_sym_5807 a l = a l + aux_sym_5807 a (l + 1) := by
  rw [aux_sym_5807, aux_sym_5807, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem aux_lem_8687 {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : aux_sym_5807 (a + a') l = aux_sym_5807 a l + aux_sym_5807 a' l := by
  rw [aux_sym_5807, aux_sym_5807, aux_sym_5807, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem le_of_nnreal_lem_134 (n : ℕ) (t : ℝ≥0) (l : ℕ) : aux_sym_5807 (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [aux_sym_5807]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using sum_eq_of_nnreal_lem_20 hn t fun _ => 1
theorem aux_eq_lem_6699 (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem aux_lem_6924 (n i : ℕ) : aux_sym_437 (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, aux_sym_5807 (wt n (i + 1)) l ≤ aux_sym_5807 (wt n i) l + 1 := fun l => by
    rw [aux_eq_lem_6699, aux_lem_8687]
    exact add_le_add le_rfl (le_of_nnreal_lem_134 n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [aux_eq_lem_6699, aux_lem_8687]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := aux_sym_9642 (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [eq_zero_of_nnreal_lem_38 _ h]
      exact zero_le
theorem sum_lem_61 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * aux_decl_156 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, aux_decl_156, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem finset_sum_mem_lem_93 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem sum_le_lem_232 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := finset_sum_mem_lem_93 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)
def AuxStruct302 {σ : Type} [Fintype σ] (R : AuxNs6363) (Z : σ → auxDef_6683) : Prop := (∀ α, ∃ z, R.AuxNs131 (Z α) z) ∧ R.AuxNs1924 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → auxDef_6683}
theorem AuxStruct302.aux_lem_28384 {z} (h : R.AuxNs212 Z z) : AuxStruct302 R Z := ⟨fun α => ⟨_, h.aux_sym_10048 α⟩, h.aux_lem_17768⟩
theorem AuxStruct302.aux_decl_367 (h : AuxStruct302 R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem AuxStruct302.comp (h : AuxStruct302 R Z) (e : τ ↪ σ) : AuxStruct302 R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.aux_decl_367 e⟩
theorem AuxStruct302.aux_sym_4519 [DecidableEq σ] (h : AuxStruct302 R Z) {α γ : σ} (aux_sym_8036 : α ≠ γ) {β χ : auxDef_283} (hβ : R.AuxNs408 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.AuxNs131 (β • Z α + χ • Z γ) z) :
    AuxStruct302 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.aux_sym_4519 h.aux_decl_367 aux_sym_8036 hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem aux_sym_9332 (g : aux_sym_7646) : g • (0 : W.X) = 0 := by
  rw [← AuxNs4291.zero_smul' (0 : W.X), W.nnreal_fld_8, AuxNs4291.zero_smul', AuxNs4291.zero_smul']
theorem dist_eq_lem_145 (g : aux_sym_7646) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_4449, AuxNs4291.aux_sym_4449, W.aux_sym_5245, W.aux_sym_5245, W.aux_sym_5245]
theorem aux_eq_zero_lem_965 (h : AuxStruct302 R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  rw [← hc, c.aux_sym_6338]
theorem aux_eq_lem_10984 (h : AuxStruct302 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  rw [← hc, c.aux_sym_10549]
theorem eq_of_nnreal_lem_186 (h : AuxStruct302 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  rw [← hc, c.aux_sym_9718]
theorem sum_lem_44 (h : AuxStruct302 R Z) (a b) : aux_sym_6129 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  rw [← hc, c.aux_sym_6209, sum_lem_61]
theorem dist_sum_eq_lem_4 (h : AuxStruct302 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  rw [← hc, c.dist_sum_eq_of_nnreal_lem, sum_lem_61]
theorem continuous_lem_10 (h : AuxStruct302 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  exact hc ▸ c.continuous_lem_96
theorem aux_eq_lem_7845 (h : AuxStruct302 R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.aux_sym_3356 Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem aux_eq_lem_13452 {Z' : σ → auxDef_6683} (h : AuxStruct302 R Z) (h' : AuxStruct302 R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra aux_sym_8036
    exact hp ⟨⟨p.1, p.2, aux_sym_8036⟩, rfl⟩
  rw [W.aux_sym_3356 Z i a h.1 h.2 off, W.aux_sym_3356 Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem eq_of_nnreal_lem_26 [DecidableEq σ] (h : AuxStruct302 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.aux_sym_3356 Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem of_nnreal_lem_251 {X Y : auxDef_6683} (h : AuxStruct302 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.aux_eq_lem_10984 h, W.eq_of_nnreal_lem_26 h 0 fun j => a (0, j), W.eq_of_nnreal_lem_26 h 1 fun j => a (1, j)]
  rfl
theorem eq_of_nnreal_lem_96 {X z} (h : R.AuxNs131 X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.eq_of_nnreal_lem_186 (AuxStruct302.aux_lem_28384 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem aux_eq_lem_12457 (h : AuxStruct302 R Z) (a) (α : σ) : aux_sym_6129 (W.K Z a) (W.ζ 1 (Z α)) = aux_sym_127 R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.eq_of_nnreal_lem_26 h α (top R.n 1), W.sum_lem_44 h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := sum_eq_of_nnreal_lem_20 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem eq_of_nnreal_lem_450 {X z} (h : R.AuxNs131 X z) (t : ℝ≥0) : aux_sym_2804 (W.ζ t X) = t * √W.aux_sym_619 := by
  have one : aux_sym_2804 (W.ζ 1 X) ^ 2 = W.aux_sym_619 := by
    rw [AuxNs4291.aux_sym_9005]
    exact (W.aux_eq_lem_12457 (AuxStruct302.aux_lem_28384 h) _ ()).trans ((aux_eq_lem_3538 _ _).trans (one_mul _))
  rw [W.eq_of_nnreal_lem_96 h, AuxNs4291.aux_eq_lem_14871, ← one, Real.sqrt_sq dist_nonneg]
theorem aux_lem_14374 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem aux_lem_13119 : W.D 0 = 0 := by
  rw [← AuxNs4291.zero_smul' (0 : W.X), W.aux_sym_2338, NNReal.coe_zero, zero_mul]
theorem sum_le_lem_60 {z : σ → ℕ → ℝ} (h : ∀ α, R.AuxNs131 (Z α) (z α)) (hi : R.AuxNs1924 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, aux_sym_127 R.n W.κ (fun j => a (α, j)) * R.aux_decl_53 (z α) := by
  classical
  have aux_sym_5944 : AuxStruct302 R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, aux_sym_127 R.n W.κ (fun j => a (α, j)) * R.aux_decl_53 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.aux_eq_zero_lem_965 aux_sym_5944)).trans W.aux_lem_13119).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.aux_eq_lem_10984 aux_sym_5944, W.eq_of_nnreal_lem_26 aux_sym_5944 α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.aux_lem_14374 _ _).trans (add_le_add (W.aux_sym_3358 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem aux_decl_130 {Z' : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.AuxNs2429 Z Z') :
    ∃ g : aux_sym_7646, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.AuxNs131 (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := AuxNs6363.aux_exists_lem_200 l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.aux_sym_9002 _ g a hf]
  exact W.aux_sym_1419 _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (aux_sym_1256.Loc.aux_decl_151 fun α => l' α i).comp (f γ i)) fun γ => AuxNs6363.AuxNs2649.comp hg (f γ)
end AuxStruct239

end aux_sym_4249.AuxNs1028
