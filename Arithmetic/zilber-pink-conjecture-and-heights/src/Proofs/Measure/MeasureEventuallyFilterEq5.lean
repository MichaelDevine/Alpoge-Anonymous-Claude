module

public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Measure.MeasurableMeasureZmod38

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

theorem sum_eq_of_nnreal_lem_20 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩ fun j hj => by
    have : (j : ℕ) + 1 ≠ n := fun e => hj (Fin.ext (by simp; omega))
    simp [top, this]]
  simp [top, Nat.sub_add_cancel hn]

theorem aux_eq_lem_3538 {n : ℕ} (κ : ℝ) (t : ℝ≥0) : aux_sym_127 n κ (top n t) = t * (n * κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aux_sym_127]
  · simp only [aux_sym_127, mul_assoc]
    rw [sum_eq_of_nnreal_lem_20 hn t fun j => ((j : ℝ) + 1) * κ]
    push_cast [Nat.cast_sub hn]
    ring

theorem eq_zero_of_nnreal_lem_38 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : aux_sym_5807 a l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := j.isLt; simp only [ite_eq_right_iff]; omega

theorem aux_sym_9642 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : aux_sym_5807 a l = a l + aux_sym_5807 a (l + 1) := by
  simp only [aux_sym_5807, ← Fintype.sum_ite_eq' l a, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem aux_lem_8687 {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : aux_sym_5807 (a + a') l = aux_sym_5807 a l + aux_sym_5807 a' l := by
  simp only [aux_sym_5807, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_zero]

private theorem le_of_nnreal_lem_109 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : aux_sym_5807 a (l + 1) ≤ aux_sym_5807 a l :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> first | omega | simp

theorem le_of_nnreal_lem_134 (n : ℕ) (t : ℝ≥0) (l : ℕ) : aux_sym_5807 (top n t) l ≤ t := by
  refine (Finset.sum_le_sum fun j _ => (ite_le_sup _ _ _).trans_eq (max_eq_left bot_le)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast (by simpa using sum_eq_of_nnreal_lem_20 hn t 1 : ∑ j : Fin n, (top n t j : ℝ) = t).le

theorem aux_eq_lem_6699 (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j; simp only [wt, top, Pi.add_apply]; split_ifs <;> simp

theorem aux_lem_6924 (n i : ℕ) : aux_sym_437 (wt n (i + 1)) (wt n i) := by
  intro l
  simp only [aux_eq_lem_6699, aux_lem_8687]
  refine ⟨le_self_add, add_le_add le_rfl (le_of_nnreal_lem_134 n 1 l), ?_⟩
  by_cases hl : l + 1 < n
  · have e := aux_sym_9642 (wt n i) ⟨l, by omega⟩
    have h1 : wt n i ⟨l, by omega⟩ = 1 := by simp only [wt, ite_eq_right_iff]; omega
    simp only [h1] at e
    rw [e, add_comm 1]
    exact add_le_add le_rfl (le_of_nnreal_lem_134 n 1 _)
  · rw [eq_zero_of_nnreal_lem_38 (top n 1) (by omega : n ≤ l + 1), add_zero]
    exact le_of_nnreal_lem_109 _ _

theorem sum_lem_61 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * aux_decl_156 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, aux_decl_156, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_right_comm]

theorem finset_sum_mem_lem_93 (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have row (m : ℕ) : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m,
      Finset.sum_add_distrib, ih, row m, Finset.sum_range_succ, min_self]
    simp only [min_comm m, row m]
    push_cast
    ring

theorem sum_le_lem_232 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤
      n ^ 3 / 3 := by
  have hc (j : Fin n) : ((wt n i j : ℝ) - top n i j) = if (j : ℕ) + 1 = n then 0 else 1 := by
    unfold wt top; split_ifs <;> simp
  simp only [hc]
  rcases n with _ | m
  · simp
  have aux_sym_8036 (j : Fin m) : ¬ ((j : ℕ) + 1 = m + 1) := by have := j.isLt; omega
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, aux_sym_8036, ite_false, ite_true,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have key := finset_sum_mem_lem_93 m
  simp only [Finset.sum_range] at key
  rw [key]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm]

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)
def AuxStruct302 {σ : Type} [Fintype σ] (R : AuxNs6363) (Z : σ → auxDef_6683) : Prop :=
  (∀ α, ∃ z, R.AuxNs131 (Z α) z) ∧ R.AuxNs1924 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → auxDef_6683}

theorem AuxStruct302.aux_lem_28384 {z} (h : R.AuxNs212 Z z) : AuxStruct302 R Z :=
  ⟨fun α => ⟨z α, h.aux_sym_10048 α⟩, h.aux_lem_17768⟩

theorem AuxStruct302.aux_decl_367 (h : AuxStruct302 R Z) (α i) : Loc (Z α i) :=
  (h.1 α).choose_spec.1 () i

theorem AuxStruct302.comp (h : AuxStruct302 R Z) (e : τ ↪ σ) : AuxStruct302 R (Z ∘ e) :=
  ⟨fun β => h.1 (e β), h.2.comp h.aux_decl_367 e⟩

theorem AuxStruct302.aux_sym_4519 [DecidableEq σ] (h : AuxStruct302 R Z) {α γ : σ} (aux_sym_8036 : α ≠ γ) {β χ : auxDef_283} (hβ : R.AuxNs408 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.AuxNs131 (β • Z α + χ • Z γ) z) :
    AuxStruct302 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.aux_sym_4519 h.aux_decl_367 aux_sym_8036 hβ h0⟩
  by_cases hδ : δ = α
  · subst hδ
    simpa using hs
  · rw [Function.update_of_ne hδ]
    exact h.1 δ

theorem aux_sym_9332 (g : aux_sym_7646) : g • (0 : W.X) = 0 := by
  simpa [AuxNs4291.zero_smul'] using W.nnreal_fld_8 g 0 0

theorem dist_eq_lem_145 (g : aux_sym_7646) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_4449, AuxNs4291.aux_sym_4449, W.aux_sym_5245, W.aux_sym_5245,
    W.aux_sym_5245]

theorem aux_eq_lem_10984 (h : AuxStruct302 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  exact hc ▸ c.aux_sym_10549 a b

theorem eq_of_nnreal_lem_186 (h : AuxStruct302 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  exact hc ▸ c.aux_sym_9718 t a

theorem aux_eq_zero_lem_965 (h : AuxStruct302 R Z) : W.K Z 0 = 0 := by
  simpa [AuxNs4291.zero_smul'] using W.eq_of_nnreal_lem_186 h 0 0

theorem sum_lem_44 (h : AuxStruct302 R Z) (a b) : aux_sym_6129 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  rw [← hc, c.aux_sym_6209, sum_lem_61]

theorem dist_sum_eq_lem_4 (h : AuxStruct302 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n,
    ∑ j' : Fin R.n,
      ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  rw [← hc, c.dist_sum_eq_of_nnreal_lem, sum_lem_61]

theorem continuous_lem_10 (h : AuxStruct302 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  exact hc ▸ c.continuous_lem_96

theorem aux_eq_lem_7845 (h : AuxStruct302 R Z) (e : τ ≃ σ) (a) :
    W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.aux_sym_3356 Z e.toEmbedding a h.1 h.2 fun p hp => absurd ⟨e.symm p.1, by simp⟩ hp).symm

theorem aux_eq_lem_13452 {Z' : σ → auxDef_6683} (h : AuxStruct302 R Z) (h' : AuxStruct302 R Z') (a)
    (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let ι : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have aux_sym_6589 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : a p = 0 :=
    by_contra fun aux_sym_8036 => hp ⟨⟨p.1, p.2, aux_sym_8036⟩, rfl⟩
  rw [W.aux_sym_3356 Z ι a h.1 h.2 aux_sym_6589, W.aux_sym_3356 Z' ι a h'.1 h'.2 aux_sym_6589,
    show Z ∘ ι = Z' ∘ ι from funext fun α => e α.1 α.2]

theorem eq_of_nnreal_lem_26 [DecidableEq σ] (h : AuxStruct302 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  let ι : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have aux_sym_6589 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : (if p.1 = α then y p.2 else 0) = 0 :=
    ite_eq_right_iff.2 fun hα => absurd ⟨(), hα.symm⟩ hp
  rw [W.aux_sym_3356 Z ι _ h.1 h.2 aux_sym_6589]
  exact congrArg (W.K _) (funext fun p => ite_eq_left_iff.2 fun hα => absurd rfl hα)

theorem of_nnreal_lem_251 {X Y : auxDef_6683} (h : AuxStruct302 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) :=
  by
  have hs : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) +
      fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨i, j⟩; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [W.aux_eq_lem_10984 h, W.eq_of_nnreal_lem_26 h 0 fun j => a (0, j), W.eq_of_nnreal_lem_26 h 1 fun j => a (1, j)]
  rfl

theorem eq_of_nnreal_lem_96 {X z} (h : R.AuxNs131 X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [AuxStruct239.ζ, AuxStruct239.ζ, ← W.eq_of_nnreal_lem_186 (AuxStruct302.aux_lem_28384 (z := fun _ => z) h)]
  congr 1; funext p; simp [top]

theorem aux_eq_lem_12457 (h : AuxStruct302 R Z) (a) (α : σ) :
    aux_sym_6129 (W.K Z a) (W.ζ 1 (Z α)) = aux_sym_127 R.n W.κ fun j => a (α, j) := by
  classical
  rw [AuxStruct239.ζ, ← W.eq_of_nnreal_lem_26 h α (top R.n 1), W.sum_lem_44 h, Fintype.sum_eq_single α fun β hβ => by
    simp [hβ]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < R.n := j.pos
  rw [Fintype.sum_eq_single ⟨R.n - 1, by omega⟩ fun j' hj' => by
    have : (j' : ℕ) + 1 ≠ R.n := fun e => hj' (Fin.ext (by simp; omega))
    simp [top, this]]
  have hm : min (j : ℕ) (R.n - 1) = j := min_eq_left (by omega)
  simp [top, Nat.sub_add_cancel hn, hm, mul_assoc]

theorem eq_of_nnreal_lem_450 {X z} (h : R.AuxNs131 X z) (t : ℝ≥0) : aux_sym_2804 (W.ζ t X) = t * √W.aux_sym_619 := by
  have h2 : aux_sym_2804 (W.ζ 1 X) ^ 2 = W.aux_sym_619 := by
    rw [AuxNs4291.aux_sym_9005]
    have := W.aux_eq_lem_12457 (AuxStruct302.aux_lem_28384 (z := fun _ => z) h) (fun p => top R.n 1 p.2) ()
    simp only [aux_eq_lem_3538, NNReal.coe_one, one_mul] at this
    exact this
  rw [W.eq_of_nnreal_lem_96 h, AuxNs4291.aux_eq_lem_14871, ← h2, Real.sqrt_sq dist_nonneg]

theorem aux_lem_14374 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) Empty.elim (fun e => e.elim) x y (fun e => e.elim)
    (by intro e; exact e.elim)
  simp at this
  linarith

theorem aux_lem_13119 : W.D 0 = 0 := by
  simpa [AuxNs4291.zero_smul'] using W.aux_sym_2338 0 0

theorem sum_le_lem_60 {z : σ → ℕ → ℝ} (h : ∀ α, R.AuxNs131 (Z α) (z α)) (hi : R.AuxNs1924 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, aux_sym_127 R.n W.κ (fun j => a (α, j)) * R.aux_decl_53 (z α) := by
  classical
  have hf : AuxStruct302 R Z := ⟨fun α => ⟨z α, h α⟩, hi⟩
  let b : σ → σ × Fin R.n → ℝ≥0 := fun α p => if p.1 = α then a (α, p.2) else 0
  have hs (s : Finset σ) : W.D (W.K Z (∑ α ∈ s, b α)) ≤ ∑ α ∈ s, W.D (W.K Z (b α)) := by
    refine Finset.induction_on s (by simp [W.aux_eq_zero_lem_965 hf, W.aux_lem_13119]) ?_
    intro β s hβ ih
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, W.aux_eq_lem_10984 hf]
    exact (W.aux_lem_14374 _ _).trans (add_le_add le_rfl ih)
  have ha : a = ∑ α, b α := by
    funext p; simp [b, Finset.sum_apply]
  calc W.D (W.K Z a) = W.D (W.K Z (∑ α, b α)) := by rw [← ha]
    _ ≤ _ := hs _
    _ ≤ _ := Finset.sum_le_sum fun α _ =>
      (congrArg W.D (W.eq_of_nnreal_lem_26 hf α fun j => a (α, j))).trans_le
        (W.aux_sym_3358 (Z α) (z α) (fun j => a (α, j)) (h α))

theorem aux_decl_130 {Z' : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.AuxNs2429 Z Z') :
    ∃ g : aux_sym_7646, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.AuxNs131 (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a =
        W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := AuxNs6363.aux_exists_lem_200 l l' hl
  refine ⟨g, fun f hy a => ?_⟩
  rw [W.aux_sym_9002 _ g a hy]
  refine W.aux_sym_1419 _ _ a (fun γ => ?_) (fun γ i => (aux_sym_1256.Loc.aux_decl_151 (l' · i)).comp (f γ i))
    fun γ => AuxNs6363.AuxNs2649.comp hg (f γ)
  obtain ⟨y, hy⟩ := hy γ
  exact ⟨y, AuxNs6363.AuxNs212.smul hy g⟩

end AuxStruct239

end aux_sym_4249.AuxNs1028
