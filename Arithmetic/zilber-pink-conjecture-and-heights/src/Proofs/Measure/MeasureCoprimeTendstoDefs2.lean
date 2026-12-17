module
public import Proofs.Measure.MeasurableMeasureZmod38
import Proofs.Measure.MeasurableMeasureCoprime2
import Proofs.Measure.MeasurableMeasureRingHom

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs6363
open AuxNs594 AuxNs1506
variable {R : AuxNs6363} {κ τ : Type} [Fintype κ] [Fintype τ]
structure AuxNs1888 (R : AuxNs6363) (X Y : κ → auxDef_6683) (W : τ → auxDef_6683) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  aux_sym_662 : R.AuxNs212 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  aux_sym_797 : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  aux_sym_7049 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.aux_decl_53 fun i => Real.log (u i)
  fld_1301 : R.AuxNs2477 y
  size : R.AuxNs2477 fun i => x i + Real.log (u i)
variable {X Y : κ → auxDef_6683} {W : τ → auxDef_6683} {x y w u}
private theorem AuxNs1888.tendsto_nhds_lem_286 (h : R.AuxNs1888 X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.fld_1301.2
  refine tendsto_nhds_of_eventually_lem (C := c) ?_
  filter_upwards [h.aux_sym_7049, hc, eventually_filter_le_lem_10 (R := R), eventually_filter_lt_lem_3] with i hu hy hl aux_sym_5952
  have h0 : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u i))
  rw [abs_of_nonneg (div_nonneg h0 aux_sym_5952.le), div_le_iff₀ aux_sym_5952]
  linarith [hu.2]
private theorem AuxNs1888.tendsto_nhds_lem_102 (h : R.AuxNs1888 X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 y)) := by
  have := h.fld_1301.tendsto_nhds_lem_8.add ((tendsto_nhds_lem_64 (R := R)).const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.aux_sym_797] with i hi
  rw [hi, add_div, mul_div_assoc]
private theorem AuxNs1888.tendsto_nhds_lem_4 (h : R.AuxNs1888 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.aux_decl_53 fun i => Real.log (u i))) :=
  (hz.add h.tendsto_nhds_lem_286).congr fun _ => (add_div _ _ _).symm
private theorem AuxNs1888.tendsto_nhds_lem_9 (h : R.AuxNs1888 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.aux_decl_53 fun i => Real.log (u i))) :=
  (hz.sub h.tendsto_nhds_lem_286).congr fun _ => (sub_div _ _ _).symm
private theorem AuxNs1888.aux_decl_217 (h : R.AuxNs1888 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 1 ≤ R.J i ∧
    2 ≤ u i ∧ 0 ≤ Real.log (R.J i) ∧ R.J i * u i ≤ Real.exp (y i) ∧ Real.exp (x i) = Real.exp (y i) * R.J i ^ 2 := by
  filter_upwards [h.aux_sym_7049, h.aux_sym_797, eventually_filter_lt_lem_3, eventually_filter_le_lem_10] with i hu hx aux_sym_5952 hl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h1 := Real.add_one_le_exp (Real.log (R.J i))
  rw [Real.exp_log aux_sym_5952] at h1
  refine ⟨aux_sym_5952, by linarith, hu.1, by linarith, ?_, ?_⟩
  · calc R.J i * u i = Real.exp (Real.log (u i) + Real.log (R.J i)) := by
          rw [Real.exp_add, Real.exp_log hu0, Real.exp_log aux_sym_5952, mul_comm]
      _ ≤ Real.exp (y i) := Real.exp_le_exp.2 hu.2
  · rw [hx, Real.exp_add, show 2 * Real.log (R.J i) = Real.log (R.J i) + Real.log (R.J i) by ring,
      Real.exp_add, Real.exp_log aux_sym_5952, sq]
private theorem AuxNs1888.eventually_filter_le_lem_109 (h : R.AuxNs1888 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.aux_decl_217] with i ⟨aux_sym_5952, hJ1, hu, _, hy, hx⟩
  refine ⟨by omega, hy, ?_⟩
  have hu' : (2 : ℝ) ≤ u i := by exact_mod_cast hu
  rw [hx, Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (u i : ℝ) * R.J i by nlinarith) (Real.exp_pos (y i)).le]
private theorem AuxNs1888.eventually_filter_le_lem_22 (h : R.AuxNs1888 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h1 := h.tendsto_nhds_lem_286.eventually (lt_mem_nhds (half_lt_self h.depth))
  have h2 := (tendsto_nhds_lem_64 (R := R)).eventually (gt_mem_nhds (show (0 : ℝ) < (R.aux_decl_53 fun i => Real.log (u i)) / 6 by
    linarith [h.depth]))
  filter_upwards [h.aux_decl_217, h1, h2] with i ⟨aux_sym_5952, hJ1, hu, hl, hy, hx⟩ h1 h2
  rw [lt_div_iff₀ aux_sym_5952] at h1
  rw [div_lt_iff₀ aux_sym_5952] at h2
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h3 : R.J i ^ 3 ≤ u i := by
    have e : Real.exp (Real.log (R.J i) + Real.log (R.J i) + Real.log (R.J i)) = R.J i ^ 3 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log aux_sym_5952]
      ring
    rw [← e, ← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (y i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx]
    exact hy.trans (le_mul_of_one_le_right this.le (one_le_pow₀ hJ1))
  · rw [hx, Nat.cast_one, one_mul]
    calc R.J i * (Real.exp (y i) * R.J i ^ 2) = R.J i ^ 3 * Real.exp (y i) := by ring
      _ ≤ u i * Real.exp (y i) := mul_le_mul_of_nonneg_right h3 this.le
private theorem AuxNs1888.aux_sym_6024 (h : R.AuxNs1888 X Y W x y w u) : R.AuxNs2477 fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hc'⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.fld_1301.1, h.aux_decl_217] with i hy ⟨_, _, hu, _⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast (by omega : 1 ≤ u i))
    linarith
  · filter_upwards [hc', h.aux_sym_797, h.aux_decl_217] with i h1 h2 ⟨_, _, _, hl, _⟩
    linarith
private theorem aux_eq_lem_14199 (Z : auxDef_6683) : aux_sym_2745 (fun _ => 1) • Z = Z := funext fun _ => funext fun _ => by simp

theorem AuxNs1888.log_lem_16 (h : R.AuxNs1888 X Y W x y w u) (k : κ) :
    R.AuxNs131 (X k + aux_sym_2745 u • Y k) fun i => y i + Real.log (u i) := by
  have := log_of_coprime_eventually_lem h.aux_sym_662 (α := Sum.inr (Sum.inl k)) (γ := Sum.inl k) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventually_filter_le_lem_22 h.aux_sym_6024
  rw [aux_eq_lem_14199, add_comm] at this
  exact this
theorem AuxNs1888.log_lem_7 (h : R.AuxNs1888 X Y W x y w u) (k : κ) :
    R.AuxNs131 (aux_sym_2745 u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := log_of_coprime_eventually_lem h.aux_sym_662 (α := Sum.inl k) (γ := Sum.inr (Sum.inl k)) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventually_filter_le_lem_109 h.size
  rw [aux_eq_lem_14199] at this
  exact this
theorem AuxNs1888.aux_sym_3957 (h : R.AuxNs1888 X Y W x y w u) : R.aux_decl_53 (fun i => Real.log (u i)) ≤ R.aux_decl_53 y ∧ R.aux_decl_53 x = R.aux_decl_53 y ∧
    R.aux_decl_53 (fun i => x i + Real.log (u i)) = R.aux_decl_53 y + R.aux_decl_53 (fun i => Real.log (u i)) ∧
    R.aux_decl_53 (fun i => y i + Real.log (u i)) = R.aux_decl_53 y + R.aux_decl_53 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_nhds_lem_286 h.fld_1301.tendsto_nhds_lem_8 ?_, aux_eq_lem_283 h.tendsto_nhds_lem_102,
    aux_eq_lem_283 (h.tendsto_nhds_lem_4 h.tendsto_nhds_lem_102), aux_eq_lem_283 (h.tendsto_nhds_lem_4 h.fld_1301.tendsto_nhds_lem_8)⟩
  filter_upwards [h.aux_sym_7049, h.aux_decl_217] with i hu ⟨aux_sym_5952, _, _, hl, _⟩
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) aux_sym_5952.le
theorem AuxNs1888.log_lem_23 (h : R.AuxNs1888 X Y W x y w u) :
    R.aux_sym_3254 (Sum.elim (fun k => X k + aux_sym_2745 u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.aux_decl_53 y + R.aux_decl_53 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.aux_decl_53 y - R.aux_decl_53 fun i => Real.log (u i)) fun β => R.aux_decl_53 (w β))) := by
  let e := ((Equiv.sumAssoc κ κ τ).symm.trans ((Equiv.sumComm κ κ).sumCongr (Equiv.refl τ))).trans
    (Equiv.sumAssoc κ κ τ)
  have hc : R.AuxNs212 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    convert h.aux_sym_662.comp e.toEmbedding using 1 <;> funext a <;> rcases a with k | k | β <;> rfl
  have := of_tendsto_eventually_lem_5 hc h.eventually_filter_le_lem_22 (h.tendsto_nhds_lem_4 h.fld_1301.tendsto_nhds_lem_8) (h.tendsto_nhds_lem_9 h.tendsto_nhds_lem_102)
  rw [show (fun k => X k + aux_sym_2745 u • Y k) = fun k => aux_sym_2745 u • Y k + X k from funext fun k => add_comm _ _]
  exact this
theorem AuxNs1888.log_lem_68 (h : R.AuxNs1888 X Y W x y w u) :
    R.aux_sym_3254 (Sum.elim (fun k => aux_sym_2745 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.aux_decl_53 y + R.aux_decl_53 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.aux_decl_53 y - R.aux_decl_53 fun i => Real.log (u i)) fun β => R.aux_decl_53 (w β))) :=
  of_tendsto_eventually_lem_5 h.aux_sym_662 h.eventually_filter_le_lem_109 (h.tendsto_nhds_lem_4 h.tendsto_nhds_lem_102) (h.tendsto_nhds_lem_9 h.fld_1301.tendsto_nhds_lem_8)
theorem eq_of_coprime_eventually_lem {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i))
    (aux_sym_7739 : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.measureDef_13 Z fun α i => ∏ b with c b = aux_sym_7739 α, Q b i) :
    ∃ H : κ → Set aux_sym_7646, AuxNs4920 H ∧ ∀ b, ∀ g ∈ H b, ∀ α, aux_sym_7739 α = c b → R.aux_decl_141 (Q b) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin (κ × σ)).toEmbedding.trans Fin.valEmbedding
  let P : ℕ → Prop := fun i => (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)
  let g : aux_sym_7646 := fun i => if hi : P i then (aux_lem_7012 aux_sym_7739 c (fun α => l α i) hi.1 hi.2 idx).choose else 1
  let I : κ → ℕ → Finset aux_sym_247 := fun b i => {α | aux_sym_7739 α = c b}.toFinset.image fun α => aux_sym_1256.aux_sym_225 (Q b i) (idx (b, α))
  have hI : ∀ i, Pairwise fun a b => Disjoint (I a i) (I b i) := fun i a b hab => by
    refine Finset.disjoint_left.2 fun m ha hb => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨α', -, he⟩ := Finset.mem_image.1 hb
    exact hab (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : aux_sym_4202).1 ω m = ω m}, ⟨g, I, hI, fun _ => rfl⟩, ?_⟩
  intro b h hh α hb
  refine AuxNs803.mono' (AuxNs803.aux_lem_188 hu 2) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hQ] with i hi
  have e : g i = (aux_lem_7012 aux_sym_7739 c (fun α => l α i) hi.1 hi.2 idx).choose := dite_eq_left hi
  refine (aux_lem_7012 aux_sym_7739 c (fun α => l α i) hi.1 hi.2 idx).choose_spec b α hb (h i) fun ω => ?_
  rw [← e]
  exact hh i ω (aux_sym_1256.aux_sym_225 (Q b i) (idx (b, α))) (Finset.mem_image.2 ⟨α, by simpa using hb, rfl⟩)
end AuxNs6363

end aux_sym_4249.AuxNs1028
