module

public import Proofs.Measure.MeasurableMeasureZmod7
import Proofs.Measure.MeasurableMeasureCoprime
import Proofs.Measure.MeasurableMeasureZmod9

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
  refine (AuxNs408.tendsto_filter_lem_8 ⟨c, ?_⟩).1
  filter_upwards [hc, h.aux_sym_7049, eventually_filter_le_lem_10] with i hc hu aux_sym_5952
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem AuxNs1888.tendsto_nhds_lem_102 (h : R.AuxNs1888 X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 y)) := by
  have := h.fld_1301.tendsto_nhds_lem_8.add (tendsto_nhds_lem_64.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.aux_sym_797.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem AuxNs1888.tendsto_nhds_lem_4 (h : R.AuxNs1888 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.aux_decl_53 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendsto_nhds_lem_286

private theorem AuxNs1888.tendsto_nhds_lem_9 (h : R.AuxNs1888 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.aux_decl_53 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendsto_nhds_lem_286

private theorem AuxNs1888.eventually_filter_le_lem_109 (h : R.AuxNs1888 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.aux_sym_797, h.aux_sym_7049, eventually_filter_le_lem_10, eventually_filter_lt_lem_3] with i hx hu hl aux_sym_5952
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log aux_sym_5952, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem AuxNs1888.eventually_filter_le_lem_22 (h : R.AuxNs1888 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendsto_nhds_lem_64 (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.aux_sym_797, h.aux_sym_7049, eventually_filter_le_lem_10, eventually_filter_lt_lem_3, h3.eventually_lt h.tendsto_nhds_lem_286 h.depth]
    with i hx hu hl aux_sym_5952 hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right aux_sym_5952] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log aux_sym_5952, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem AuxNs1888.aux_sym_6024 (h : R.AuxNs1888 X Y W x y w u) : R.AuxNs2477 fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.fld_1301.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.aux_sym_797, eventually_filter_le_lem_10] with i h₁ h₂ h₃
    linarith

private theorem aux_eq_lem_14199 (Z : auxDef_6683) : aux_sym_2745 (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem AuxNs1888.log_lem_16 (h : R.AuxNs1888 X Y W x y w u) (k : κ) :
    R.AuxNs131 (X k + aux_sym_2745 u • Y k) fun i => y i + Real.log (u i) := by
  have := log_of_coprime_eventually_lem h.aux_sym_662 (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.eventually_filter_le_lem_22 h.aux_sym_6024
  rwa [aux_eq_lem_14199, add_comm] at this
theorem AuxNs1888.log_lem_7 (h : R.AuxNs1888 X Y W x y w u) (k : κ) :
    R.AuxNs131 (aux_sym_2745 u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := log_of_coprime_eventually_lem h.aux_sym_662 (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.eventually_filter_le_lem_109 h.size
  rwa [aux_eq_lem_14199] at this
theorem AuxNs1888.aux_sym_3957 (h : R.AuxNs1888 X Y W x y w u) : R.aux_decl_53 (fun i => Real.log (u i)) ≤ R.aux_decl_53 y ∧ R.aux_decl_53 x = R.aux_decl_53 y ∧
    R.aux_decl_53 (fun i => x i + Real.log (u i)) = R.aux_decl_53 y + R.aux_decl_53 (fun i => Real.log (u i)) ∧
    R.aux_decl_53 (fun i => y i + Real.log (u i)) = R.aux_decl_53 y + R.aux_decl_53 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_nhds_lem_286 h.fld_1301.tendsto_nhds_lem_8 ?_, aux_eq_lem_283 h.tendsto_nhds_lem_102,
    aux_eq_lem_283 (h.tendsto_nhds_lem_4 h.tendsto_nhds_lem_102), aux_eq_lem_283 (h.tendsto_nhds_lem_4 h.fld_1301.tendsto_nhds_lem_8)⟩
  filter_upwards [h.aux_sym_7049, eventually_filter_le_lem_10, eventually_filter_lt_lem_3] with i hu hl aux_sym_5952
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) aux_sym_5952.le
theorem AuxNs1888.log_lem_23 (h : R.AuxNs1888 X Y W x y w u) :
    R.aux_sym_3254 (Sum.elim (fun k => X k + aux_sym_2745 u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.aux_decl_53 y + R.aux_decl_53 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.aux_decl_53 y - R.aux_decl_53 fun i => Real.log (u i)) fun β => R.aux_decl_53 (w β))) := by
  have hswap : R.AuxNs212 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.aux_sym_662.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    of_tendsto_eventually_lem_5 hswap h.eventually_filter_le_lem_22 (h.tendsto_nhds_lem_4 h.fld_1301.tendsto_nhds_lem_8) (h.tendsto_nhds_lem_9 h.tendsto_nhds_lem_102)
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
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset aux_sym_247 := fun b i => Finset.univ.image fun α => aux_sym_1256.aux_sym_225 (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    aux_lem_7012 aux_sym_7739 c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (AuxNs803.aux_lem_188 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end AuxNs6363

end aux_sym_4249.AuxNs1028
