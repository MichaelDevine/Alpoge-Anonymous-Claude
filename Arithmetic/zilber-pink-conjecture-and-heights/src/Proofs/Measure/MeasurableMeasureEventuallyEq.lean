module

public import Proofs.Measure.MeasureEventuallyFilterEq5
public import Proofs.Measure.MeasureTendstoEventuallyLe13
import Proofs.Measure.MeasureEventuallyFilterLe59

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxStruct239
open AuxNs6363 MeasureEventuallyNs L2
variable {R : AuxNs6363} (W : AuxStruct239 R)

private theorem aux_lem_7012 {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) {m : ℕ}
    (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : AuxNs3236 W.X _ Γ),
      Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  obtain ⟨c', hc', hs⟩ := c.aux_lem_3221 fun o : Option (Fin m) => o.elim a b
  refine ⟨_, c', ?_, (hs none).trans (congrFun hc a),
    fun l => (hs (some l)).trans (congrFun hc (b l))⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (congrFun hc _).symm.trans (hc' w).symm⟩
theorem dist_le_of_nnreal_lem_24 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → auxDef_6683) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), AuxStruct302 R Z ∧ AuxStruct302 R Z' ∧ W.AuxNs259 𝔭 (Set.range (W.K Z)) ∧
      W.AuxNs259 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧
      (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, aux_sym_2804 (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => aux_sym_6129 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.dist_le_of_option_lem h_step_13091 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', aux_sym_5944, hZ', hc, hc', rfl, rfl, hb, hN, ho, hd⟩ := h m
  obtain ⟨Γ, c, h_step_13127, hca, hcb⟩ := W.aux_lem_7012 aux_sym_5944 a b
  obtain ⟨Γ', c', h_step_18985, h_step_26302, h_step_44413⟩ := W.aux_lem_7012 hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho, ⟨Γ, Γ', c, c', h_step_13127, h_step_18985, hca, h_step_26302,
    fun l => ⟨hcb l, (h_step_44413 l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  simpa only [W.aux_eq_lem_10984 aux_sym_5944, W.aux_eq_lem_10984 hZ', hb l] using hd l
private def nnrealDef_158 (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem dist_le_lem_142 {X Y : auxDef_6683} {x y} (h : R.AuxNs212 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (nnrealDef_158 R.n r)) (W.ζ r X) ≤ R.n * √W.aux_sym_619 := by
  have hF := AuxStruct302.aux_lem_28384 h
  have := W.fld_2002
  have t₀ := mul_le_mul_of_nonneg_right (sum_le_lem_232 R.n r) W.fld_2002.le
  have t₁ := mul_le_mul_of_nonneg_right (sum_le_lem_232 R.n 0) W.fld_2002.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [show W.ζ r X = _ from (W.eq_of_nnreal_lem_26 hF 0 (top R.n r)).symm, W.dist_sum_eq_lem_4 hF, Fin.sum_univ_two,
    mul_pow, Real.sq_sqrt (by unfold aux_sym_619; positivity), aux_sym_619]
  simp [nnrealDef_158, top, Finset.sum_mul, mul_assoc] at t₀ t₁ ⊢
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg R.n : (0 : ℝ) ≤ R.n) 3) W.fld_2002.le]
private def aux_decl_713 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def nnrealDef_138 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def aux_sym_643 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => nnrealDef_158 n r (α, p.2)) 0

private def aux_decl_373 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem aux_sym_10105 {𝔭 : aux_sym_360} {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, aux_decl_373 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le r)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1
private theorem aux_lem_18444 {𝔭 : aux_sym_360} {𝔖 r z} (hr : 0 < r) (hl : W.auxDef_5240 𝔭 𝔖 r z) {m : ℕ}
    (l : Fin m) :
    AuxNs5301 W 𝔭 (aux_decl_373 z r m) (aux_sym_643 R.n r m + nnrealDef_138 R.n r l) (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have key := MeasureEventuallyNs.aux_lem_19456 (a := aux_sym_643 R.n (k + 1) m + nnrealDef_138 R.n (k + 1) l) hl
    (W.aux_sym_10105 hl m) (aux_decl_713 (k + 1) l) (fun _ _ _ _ e => by
      simp only [aux_decl_713] at e; split_ifs at e <;> (try simp_all [Fin.ext_iff]) <;> omega)
    (fun k' _ => by unfold aux_decl_713; split_ifs <;> simp_all [aux_decl_373] <;> congr 1 <;> omega)
    (fun k' _ => by
      funext j; unfold aux_decl_713; split_ifs <;> simp_all [aux_sym_643, nnrealDef_138, nnrealDef_158] <;> congr 1 <;> omega)
    k k.lt_succ_self
  simpa [aux_decl_713] using key.1
private theorem sum_eq_lem_818 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z) (l l' : Fin m) :
    aux_sym_6129 (W.K Z (nnrealDef_138 R.n r l)) (W.K Z (nnrealDef_138 R.n r l')) =
      if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.sum_lem_44 h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [nnrealDef_138, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
  by_cases hll : l = l'
  · subst hll
    simp
  · simp [hll]
private theorem aux_eq_lem_7187 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z) :
    W.K Z (aux_sym_643 R.n r m) = W.K (Z ∘ .inl) (nnrealDef_158 R.n r) := by
  refine (W.aux_sym_3356 Z Function.Embedding.inl _ h.1 h.2 ?_).trans rfl
  rintro ⟨α | q, j⟩ hp
  · exact absurd ⟨α, rfl⟩ hp
  · rfl
private theorem aux_eq_lem_15083 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683} (h : R.AuxNs212 ![Z, Y] ![z 0, z r]) :
    R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (nnrealDef_158 R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] (nnrealDef_158 R.n r)) := by
  have h_step_45126 {m} (V : Fin m × Fin r → auxDef_6683) :
      MeasureEventuallyNs.aux_sym_4519 (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] V := by
    ext (α | q) : 1
    · fin_cases α <;> simp [MeasureEventuallyNs.aux_sym_4519]
    · simp [MeasureEventuallyNs.aux_sym_4519]
  have build m : ∃ V : Fin (m + 1) × Fin r → auxDef_6683, R.AuxNs212 (Sum.elim ![Z, Y] V) (aux_decl_373 z r _) ∧
      R.AuxNs212 (Sum.elim ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] V) (aux_decl_373 z r (m + 1)) := by
    obtain ⟨V, -, -, hV⟩ := aux_exists_lem_49 h.1 (w := fun q : Fin (m + 1) × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    have hV := hV (fun γ _ x => x γ) ![z 0, z r] h
    exact ⟨V, hV, h_step_45126 V ▸ (W.aux_lem_18444 hr hl (Fin.last m) _ hV).1⟩
  refine ⟨(build 0).choose_spec.2.comp Function.Embedding.inl, dist_le_zero.1 (W.dist_le_of_nnreal_lem_24 h_step_13091 _ _ 0
    √(∑ k : Fin r, ∑ j, ∑ j', (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' *
      ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)⟩
  obtain ⟨V, hV, hV'⟩ := build m
  have hF := AuxStruct302.aux_lem_28384 hV
  have hF' := AuxStruct302.aux_lem_28384 hV'
  refine ⟨_, inferInstance, _, _, _, _, fun l => nnrealDef_138 R.n r l.castSucc, _, hF, hF',
    hc _ _ hV (W.aux_sym_10105 hl _), hc _ _ hV' (W.aux_sym_10105 hl _), W.aux_eq_lem_7187 hF, W.aux_eq_lem_7187 hF',
    fun l => W.aux_eq_lem_13452 hF hF' _ fun α ⟨_, hj⟩ => by cases α; exacts [(hj rfl).elim, rfl],
    fun l => Real.le_sqrt_of_sq_le ((AuxNs4291.aux_sym_9005 _).trans ((W.sum_eq_lem_818 hF _ _).trans
      (if_pos rfl))).le,
    fun l l' hll => (W.sum_eq_lem_818 hF _ _).trans (if_neg ((Fin.castSucc_injective _).ne hll)),
    fun l => ?_⟩
  rw [← h_step_45126 V, (W.aux_lem_18444 hr hl l.castSucc _ hV).2, dist_self]
theorem dist_le_lem_11 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683} (h : R.AuxNs212 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.aux_sym_199 ^ r) • Y))) ≤ 2 * R.n * √W.aux_sym_619 := by
  obtain ⟨h', he⟩ := W.aux_eq_lem_15083 h_step_13091 hc hr hl h
  have := add_le_add ((W.dist_fld_9 𝔭 _ _ h_step_13091).trans ((dist_comm _ _).trans_le (W.dist_le_lem_142 h r)))
    ((W.dist_fld_9 𝔭 _ _ h_step_13091).trans (W.dist_le_lem_142 h' r))
  rw [← he] at this
  exact (dist_triangle _ _ _).trans (this.trans_eq (by ring))
private theorem of_prod_lem_6 {Z Y : auxDef_6683} (aux_sym_5944 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i =>
      aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))) :
    R.AuxNs1655 Z fun _ : Unit => Y := by
  refine AuxNs803.mono hi (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete
      ((measurable_lem_45 (aux_sym_5944 i)).prodMk (measurable_lem_45 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_lem_45 (hY i))] at this
private theorem aux_lem_4318 {X Y : auxDef_6683} {x y} (hX : R.AuxNs131 X x) (hY : R.AuxNs131 Y y)
    (h : R.AuxNs1655 Y fun _ : Unit => X) : R.AuxNs212 ![X, Y] ![x, y] := by
  have c := AuxNs212.option (V := fun _ : Unit => X) hX hY h
  let e : Fin 2 ↪ Option Unit :=
    ⟨![some (), none], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert c.comp e using 1 <;> funext α <;> fin_cases α <;> rfl
theorem dist_le_of_exp_prod_lem {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hl : W.auxDef_5240 𝔭 𝔖 r z)
    {Z Y : auxDef_6683} (aux_sym_5944 : R.AuxNs131 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.AuxNs1162 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.aux_sym_199 ^ r) • Y))) ≤ 4 * R.n * √W.aux_sym_619 := by
  have h_step_37881 i : Loc (Z i) := aux_sym_5944.1 () i
  have h_step_37784 : ∀ᶠ i in (R.U : Filter ℕ),
      |((𝔭.aux_sym_199 ^ r) i : ℝ)| * (Real.exp (z r i) / R.J i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
    filter_upwards [MeasureEventuallyNs.exp_le_lem_59 hl r le_rfl, tendsto_filter_lem_9.eventually_ge_atTop 0]
      with i h₁ aux_sym_5952
    rw [Pi.pow_apply, Int.cast_pow, abs_pow,
      abs_of_nonneg (by exact_mod_cast MeasureEventuallyNs.aux_sym_7805 𝔭 i), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ aux_sym_5952
  have hZ' : R.AuxNs131 (Z + (𝔭.aux_sym_199 ^ r) • Y) (z 0) :=
    (of_exp_lem_12 aux_sym_5944 (V := fun _ : Unit => Y) (fun _ => hY) (of_prod_lem_6 h_step_37881 hY hi)
      (fun i v => (𝔭.aux_sym_199 ^ r) i * v ()) ⟨1, MeasureEventuallyNs.aux_lem_31464 hb _ h_step_37784⟩).1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, W.eq_of_nnreal_lem_96 aux_sym_5944 0, W.eq_of_nnreal_lem_96 hZ' 0, AuxNs4291.zero_smul', dist_self]
    positivity
  have h_step_54298 : ∀ α i, Loc (![Z, Y] α i) := Fin.forall_fin_two.2 ⟨h_step_37881, hY⟩
  obtain ⟨X, hX, h_step_33693⟩ := aux_sym_2695 h_step_54298 (hl.1 r le_rfl).2
  have h_step_5023 : R.AuxNs1655 X ![Z, Y] := aux_lem_14241 (hX.1 ()) h_step_54298 h_step_33693
  obtain ⟨hXY, h_step_103⟩ : R.AuxNs131 (X + Y) (z r) ∧ R.AuxNs1655 (X + Y) ![Z, Y] :=
    of_exp_lem_12 hX h_step_54298 h_step_5023 (fun _ v => v 1) ⟨1, by simpa using hb⟩
  have d₁ := W.dist_le_lem_11 h_step_13091 hc hr hl
    (aux_lem_4318 hZ' hX (h_step_5023.comp (hX.1 ()) h_step_54298 fun _ i v => v 0 + (𝔭.aux_sym_199 ^ r) i * v 1))
  have d₂ := W.dist_le_lem_11 h_step_13091 hc hr hl
    (aux_lem_4318 aux_sym_5944 hXY (h_step_103.comp (hXY.1 ()) h_step_54298 fun _ _ v => v 0))
  rw [smul_add, ← add_assoc, add_right_comm] at d₂
  exact ((dist_triangle_right _ _ _).trans (add_le_add d₂ d₁)).trans_eq (by ring)
end AuxStruct239

end aux_sym_4249.AuxNs1028
