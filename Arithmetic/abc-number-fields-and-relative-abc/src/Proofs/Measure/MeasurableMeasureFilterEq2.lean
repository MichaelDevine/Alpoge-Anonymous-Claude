module

public import Proofs.Measure.MeasureEventuallyFilterEq2
public import Proofs.Measure.MeasureTendstoEventuallyLe4
import Proofs.Measure.MeasureEventuallyFilterLe9

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxStruct239
open AuxNs6363 MeasureEventuallyNs L2
variable {R : AuxNs6363} (W : AuxStruct239 R)

private theorem aux_lem_7012 {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : AuxNs3236 W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.aux_lem_3221 fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem dist_le_of_nnreal_lem_24 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → auxDef_6683) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), AuxStruct302 R Z ∧ AuxStruct302 R Z' ∧ W.AuxNs259 𝔭 (Set.range (W.K Z)) ∧
      W.AuxNs259 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, aux_sym_2804 (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => aux_sym_6129 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.dist_le_of_option_lem h_step_13091 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', aux_sym_5944, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.aux_lem_7012 aux_sym_5944 a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.aux_lem_7012 hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.aux_eq_lem_10984 aux_sym_5944, W.aux_eq_lem_10984 hZ', ← hb] at this

private def nnrealDef_158 (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem dist_le_lem_142 {X Y : auxDef_6683} {x y} (h : R.AuxNs212 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (nnrealDef_158 R.n r)) (W.ζ r X) ≤ R.n * √W.aux_sym_619 := by
  have hF := AuxStruct302.aux_lem_28384 h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.eq_of_nnreal_lem_26 hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.fld_2002.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.dist_sum_eq_lem_4 hF, mul_pow, Real.sq_sqrt (by unfold aux_sym_619; positivity)]
  simp only [nnrealDef_158, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => sum_le_lem_232 R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, aux_sym_619]
  linarith

private def aux_decl_713 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def nnrealDef_138 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def aux_sym_643 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => nnrealDef_158 n r (α, p.2)) 0

private def aux_decl_373 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem aux_sym_10105 {𝔭 : aux_sym_360} {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, aux_decl_373 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem aux_lem_18444 {𝔭 : aux_sym_360} {𝔖 r z} (hr : 0 < r) (hl : W.auxDef_5240 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    AuxNs5301 W 𝔭 (aux_decl_373 z r m) (aux_sym_643 R.n r m + nnrealDef_138 R.n r l) (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) := by
  have h := aux_lem_19456 (a := aux_sym_643 R.n r m + nnrealDef_138 R.n r l) hl (W.aux_sym_10105 hl m) (aux_decl_713 r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [aux_decl_713, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold aux_decl_713
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold aux_decl_713
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold aux_decl_713
    split_ifs with h₀ h₁
    · simp [aux_sym_643, nnrealDef_138, nnrealDef_158, h₀]
    · simp [aux_sym_643, nnrealDef_138]
    · simp [aux_sym_643, nnrealDef_138, nnrealDef_158, show k = r by omega]

private theorem sum_eq_lem_818 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z) (l l' : Fin m) :
    aux_sym_6129 (W.K Z (nnrealDef_138 R.n r l)) (W.K Z (nnrealDef_138 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.sum_lem_44 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ aux_sym_8036 => by simp [nnrealDef_138, aux_sym_8036]) (by simp)]
  split_ifs with hl <;> simp [nnrealDef_138, hl]

private theorem aux_eq_lem_7187 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z) :
    W.K Z (aux_sym_643 R.n r m) = W.K (Z ∘ .inl) (nnrealDef_158 R.n r) :=
  W.aux_sym_3356 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [aux_sym_643])

private theorem aux_eq_lem_15083 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683} (h : R.AuxNs212 ![Z, Y] ![z 0, z r]) :
    R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (nnrealDef_158 R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] (nnrealDef_158 R.n r)) := by
  have aux_sym_5050 : ∀ m : ℕ, ∃ V : Fin m × Fin r → auxDef_6683, R.AuxNs212 (Sum.elim ![Z, Y] V) (aux_decl_373 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := aux_exists_lem_49 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have aux_sym_6262 : ∀ {m : ℕ} (V : Fin m × Fin r → auxDef_6683),
      aux_sym_4519 (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := aux_sym_5050 1
    exact aux_sym_6262 V ▸ (W.aux_lem_18444 hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.dist_le_of_nnreal_lem_24 h_step_13091 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := aux_sym_5050 (m + 1)
  have hV' := (W.aux_lem_18444 hr hl 0 _ hV).1
  have hF := AuxStruct302.aux_lem_28384 hV
  have hF' := AuxStruct302.aux_lem_28384 hV'
  refine ⟨_, inferInstance, _, _, aux_sym_643 R.n r (m + 1), aux_sym_643 R.n r (m + 1), fun l => nnrealDef_138 R.n r l.succ,
    fun l => nnrealDef_138 R.n r l.succ, hF, hF', hc _ _ hV (W.aux_sym_10105 hl _), hc _ _ hV' (W.aux_sym_10105 hl _),
    W.aux_eq_lem_7187 hF, by rw [W.aux_eq_lem_7187 hF', aux_sym_6262], fun l => W.aux_eq_lem_13452 hF hF' _ ?_, fun l => ?_, fun l l' aux_sym_8036 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [aux_sym_4519]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [AuxNs4291.aux_sym_9005, W.sum_eq_lem_818 hF, ite_eq_left rfl]
  · exact (W.sum_eq_lem_818 hF _ _).trans (ite_eq_right fun e => aux_sym_8036 (Fin.succ_injective _ e))
  · rw [(W.aux_lem_18444 hr hl l.succ _ hV).2, dist_self]

theorem dist_le_lem_11 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.auxDef_5240 𝔭 𝔖 r z)
    {Z Y : auxDef_6683} (h : R.AuxNs212 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.aux_sym_199 ^ r) • Y))) ≤ 2 * R.n * √W.aux_sym_619 := by
  obtain ⟨h', e⟩ := W.aux_eq_lem_15083 h_step_13091 hc hr hl h
  have d := (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (W.dist_le_lem_142 h r)
  have d' := (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (W.dist_le_lem_142 h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.aux_sym_199 ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (nnrealDef_158 R.n r)))]

private theorem of_prod_lem_6 {Z Y : auxDef_6683} (aux_sym_5944 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))) :
    R.AuxNs1655 Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_lem_45 (aux_sym_5944 i)).prodMk (measurable_lem_45 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_lem_45 (hY i))] at this

private theorem aux_lem_4318 {X Y : auxDef_6683} {x y} (hX : R.AuxNs131 X x) (hY : R.AuxNs131 Y y)
    (h : R.AuxNs1655 Y fun _ : Unit => X) : R.AuxNs212 ![X, Y] ![x, y] := by
  have := (AuxNs212.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem dist_le_of_exp_prod_lem {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683}
    (aux_sym_5944 : R.AuxNs131 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.AuxNs1162 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.aux_sym_199 ^ r) • Y))) ≤ 4 * R.n * √W.aux_sym_619 := by
  have small : R.AuxNs1162 ((𝔭.aux_sym_199 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine aux_lem_31464 hb _ ?_
    filter_upwards [exp_le_lem_59 hl r le_rfl, AuxNs594.eventually_filter_lt_lem_3] with i h aux_sym_5952
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (aux_sym_7805 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) aux_sym_5952.le
  have hZ' : R.AuxNs131 (Z + (𝔭.aux_sym_199 ^ r) • Y) (z 0) :=
    (of_exp_lem_12 aux_sym_5944 (fun _ => hY) (of_prod_lem_6 (aux_sym_5944.1 ()) hY hi) (fun i y => (𝔭.aux_sym_199 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.eq_of_nnreal_lem_96 aux_sym_5944, W.eq_of_nnreal_lem_96 hZ', Nat.cast_zero, AuxNs4291.zero_smul', AuxNs4291.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [aux_sym_5944.1 (), hY]
  obtain ⟨T, hT, hind⟩ := aux_sym_2695 l (hl.1 r le_rfl).2
  have hTi := aux_lem_14241 (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_step_35602⟩ := of_exp_lem_12 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.AuxNs212 ![Z, T + Y] ![z 0, z r] :=
    aux_lem_4318 aux_sym_5944 hT' (h_step_35602.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, T] ![z 0, z r] :=
    aux_lem_4318 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.aux_sym_199 ^ r) i * x 1)
  have d₁ := W.dist_le_lem_11 h_step_13091 hc hr hl c₁
  have d₂ := W.dist_le_lem_11 h_step_13091 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.aux_sym_199 ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.aux_sym_199 ^ r) • Y + (𝔭.aux_sym_199 ^ r) • T)))]
end AuxStruct239

end aux_sym_4249.AuxNs1028
