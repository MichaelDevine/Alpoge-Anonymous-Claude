module

public import Proofs.Measure.MeasurableMeasureEventuallyEq
public import Proofs.Measure.MeasureEventuallyFilterLe59

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1524
open AuxNs6363 AuxStruct239 MeasureEventuallyNs L2

variable {R : AuxNs6363} {W : AuxStruct239 R} {w : ℕ → Fin R.n → ℝ≥0}

theorem aux_lem_19456 (hw : ∀ i, aux_sym_437 (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : aux_sym_360} {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z}
    (hl : W.auxDef_5240 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.aux_sym_199 ^ (k + 1)) ∧
      AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.aux_sym_199 ^ (k + 1)) := by
  have step : ∀ j < r, AuxNs5301 W 𝔭 s a (e j) (e (j + 1)) 𝔭.aux_sym_199 ∧
      AuxNs5301 W 𝔭 s a (e j) (e (j + 1)) (-𝔭.aux_sym_199) := fun j hj => by
    have hi := hw (r - (j + 1))
    rw [show r - (j + 1) + 1 = r - j by omega, ← ha j hj.le, ← ha _ hj] at hi
    exact of_eventually_filter_lem_7 hs (he j _ (by omega) hj) (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).1)
      (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).2) hi
  induction k with
  | zero => simpa using step 0 hk
  | succ k ih =>
    obtain ⟨hu, hu'⟩ := ih (by omega)
    obtain ⟨aux_sym_6589, hv'⟩ := step (k + 1) hk
    have h0 := he 0 (k + 1) (by omega) (by omega)
    have h1 := he (k + 1) (k + 2) (by omega) hk
    have h2 := he 0 (k + 2) (by omega) hk
    exact ⟨by simpa [← pow_succ] using AuxNs5301.aux_lem_513 h0 h1 h2 hu hu' aux_sym_6589 hv',
      by simpa [← pow_succ] using AuxNs5301.aux_lem_513 h0 h1 h2 hu hu' hv' (by rwa [neg_neg])⟩

def nnrealDef_158 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 :=
  w (![r, 0] p.1) p.2

private def aux_decl_713 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def nnrealDef_138 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def aux_sym_643 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) :
    ℝ≥0 :=
  p.1.elim (fun α => nnrealDef_158 w r (α, p.2)) 0

private def aux_decl_373 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem aux_sym_10105 {𝔭 : aux_sym_360} {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, aux_decl_373 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le _)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1

private theorem aux_lem_18444 (hw : ∀ i, aux_sym_437 (w (i + 1)) (w i)) {𝔭 : aux_sym_360} {𝔖 r z}
    (hr : 0 < r) (hl : W.auxDef_5240 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    AuxNs5301 W 𝔭 (aux_decl_373 z r m) (aux_sym_643 w r m + nnrealDef_138 w r l) (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) := by
  have he : ∀ k k', k < k' → k' ≤ r → aux_decl_713 r l k ≠ aux_decl_713 r l k' := fun k k' _ _ => by
    unfold aux_decl_713; split_ifs <;> simp <;> omega
  have key := aux_lem_19456 (a := aux_sym_643 w r m + nnrealDef_138 w r l) hw hl (aux_sym_10105 hl m) (aux_decl_713 r l)
    he
    (fun k hk => by unfold aux_decl_713; split_ifs <;> simp [aux_decl_373, *]; congr; omega)
    (fun k hk => by
      funext j; unfold aux_decl_713
      by_cases aux_sym_6142 : k = 0
      · simp [aux_sym_6142, aux_sym_643, nnrealDef_138, nnrealDef_158]
      by_cases h_step_20869 : k < r
      · simp [aux_sym_6142, h_step_20869, aux_sym_643, nnrealDef_138]
      obtain rfl : k = r := by omega
      simp [aux_sym_643, nnrealDef_138, nnrealDef_158, hr.ne'])
    (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr] at key
  simpa [aux_decl_713, hr.ne'] using key.1

private theorem sum_eq_lem_818 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z)
    (l l' : Fin m) : aux_sym_6129 (W.K Z (nnrealDef_138 w r l)) (W.K Z (nnrealDef_138 w r l')) = if l = l' then
      ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
        (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.sum_lem_44 h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [nnrealDef_138, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  split_ifs with hll
  · subst hll
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
      fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hb : b = l
    · subst hb; simp [hll]
    · simp [hb]

private theorem aux_eq_lem_7187 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z) :
    W.K Z (aux_sym_643 w r m) = W.K (Z ∘ .inl) (nnrealDef_158 w r) := by
  rw [W.aux_sym_3356 Z Function.Embedding.inl (aux_sym_643 w r m) h.1 h.2]
  · rfl
  · rintro ⟨α | q, j⟩ hp
    · exact absurd ⟨α, rfl⟩ hp
    · rfl

theorem aux_eq_lem_15083 (hw : ∀ i, aux_sym_437 (w (i + 1)) (w i)) {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖}
    (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683}
    (h : R.AuxNs212 ![Z, Y] ![z 0, z r]) :
    R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (nnrealDef_158 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] (nnrealDef_158 w r)) := by
  have aux_sym_7269 : ∀ m : ℕ, ∃ V : Fin m × Fin r → auxDef_6683,
      R.AuxNs212 (Sum.elim ![Z, Y] V) (aux_decl_373 z r m) ∧
      (R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] ![z 0, z r] →
        R.AuxNs212 (Sum.elim ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] V) (aux_decl_373 z r m)) := by
    intro m
    obtain ⟨V, -, -, hV⟩ := R.aux_exists_lem_49 h.1 (w := fun q : Fin m × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    refine ⟨V, hV (fun γ _ v => v γ) ![z 0, z r] h, fun h' => ?_⟩
    have hf : (fun (γ : Fin 2) i ω => ![Z i ω + 𝔭.aux_sym_199 i ^ r * Y i ω, Y i ω] γ) =
        ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] := by
      funext γ i ω; fin_cases γ <;> simp
    have := hV (fun γ i v => ![v 0 + 𝔭.aux_sym_199 i ^ r * v 1, v 1] γ) ![z 0, z r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hf]; exact h')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [hf] at this
  have h_step_12869 : ∀ {m : ℕ} (V : Fin m × Fin r → auxDef_6683),
      aux_sym_4519 (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] V := by
    intro m V
    funext α
    rcases α with α | q
    · fin_cases α <;> simp [aux_sym_4519, Function.update]
    · simp [aux_sym_4519]
  have h_step_36678 : R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] ![z 0, z r] := by
    obtain ⟨V, hV, -⟩ := aux_sym_7269 1
    have := ((aux_lem_18444 hw hr hl (m := 1) 0) _ hV).1
    rw [h_step_12869] at this
    exact this.comp Function.Embedding.inl
  refine ⟨h_step_36678, dist_le_zero.mp ?_⟩
  refine W.dist_le_of_nnreal_lem_24 h_step_13091 _ _ 0 (√(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_
  obtain ⟨V, hV, hV'⟩ := aux_sym_7269 m
  have hV' := hV' h_step_36678
  have hF := AuxStruct302.aux_lem_28384 hV
  have hF' := AuxStruct302.aux_lem_28384 hV'
  refine ⟨Fin 2 ⊕ Fin m × Fin r, inferInstance, _, _, aux_sym_643 w r m, aux_sym_643 w r m,
    fun l => nnrealDef_138 w r l, fun l => nnrealDef_138 w r l, hF, hF', hc _ _ hV (aux_sym_10105 hl m),
    hc _ _ hV' (aux_sym_10105 hl m), by rw [aux_eq_lem_7187 hF]; rfl, by rw [aux_eq_lem_7187 hF']; rfl, fun l => ?_,
    fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · refine W.aux_eq_lem_13452 hF hF' _ fun α hα => ?_
    rcases α with α | q
    · simp [nnrealDef_138] at hα
    · rfl
  · beta_reduce
    calc aux_sym_2804 (W.K _ (nnrealDef_138 w r l)) = √(aux_sym_2804 (W.K _ (nnrealDef_138 w r l)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ _ := by rw [AuxNs4291.aux_sym_9005, sum_eq_lem_818 hF]; simp
  · simp only [sum_eq_lem_818 hF, hll, ite_false]
  · rw [← h_step_12869, ((aux_lem_18444 hw hr hl l) _ hV).2, dist_self]

theorem of_prod_lem_6 {Z Y : auxDef_6683} (aux_sym_5944 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i =>
      aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))) :
    R.AuxNs1655 Z fun _ : Unit => Y := by
  have aux_sym_8596 : ∀ {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
      (f : aux_sym_1797 → Γ), Loc f → Measurable f := fun f hf => measurable_to_countable' fun x =>
    aux_sym_4249.aux_sym_1256.aux_sym_1069.measurable_lem_141 (hf.comp fun g => g = x)
  unfold AuxNs6363.AuxNs1655
  refine hi.mono (fun i => le_of_measure_lem_10 _ _) fun i => ?_
  have hZ' := aux_sym_8596 _ (aux_sym_5944 i)
  have hY' := aux_sym_8596 _ (hY i)
  have hg : Measurable fun y : ℤ => fun _ : Unit => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have e1 : aux_sym_7730.map (fun ω => (Z i ω, fun _ : Unit => Y i ω)) =
      (aux_sym_7730.map fun ω => (Z i ω, Y i ω)).map (Prod.map id fun y _ => y) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (hZ'.prodMk hY')]; rfl
  have e2 : (aux_sym_7730.map (Z i)).prod (aux_sym_7730.map fun ω (_ : Unit) => Y i ω) =
      ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))).map (Prod.map id fun y _ => y) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, Measure.map_map hg hY']; rfl
  beta_reduce
  rw [e1, e2]
  exact aux_le_lem_1140 _ _ (Prod.map (id : ℤ → ℤ) fun (y : ℤ) (_ : Unit) => y)

theorem aux_lem_4318 {X Y : auxDef_6683} {x y} (hX : R.AuxNs131 X x) (hY : R.AuxNs131 Y y)
    (h : R.AuxNs1655 Y fun _ : Unit => X) : R.AuxNs212 ![X, Y] ![x, y] := by
  have hC := hX.option hY h
  let e : Fin 2 ↪ Option Unit := ⟨![some (), none], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  convert hC.comp e using 1 <;> funext i <;> fin_cases i <;> rfl

end aux_sym_4249.AuxNs1028.AuxNs1524
