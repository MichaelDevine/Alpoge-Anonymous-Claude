module
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero32
public import Proofs.Measure.MeasureIntegralGalois14
public import Proofs.Matrix.MatrixDetIdealLe5
public import Proofs.Measure.MeasurableMeasureIntegrable129
public import Proofs.Measure.MeasurableMeasureIntegrable140
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
  {aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014} {F : Finset (𝓞 L)} {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}

private theorem log_le_lem_171 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ aux_sym_9572
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos aux_sym_4786
  push_cast at h3
  nlinarith

private theorem aux_le_lem_579 {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have h_step_21241 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

private theorem dist_sum_eq_zero_of_number_field_lem (aux_sym_3096 : NumberFieldDistExpStruct aux_sym_7877 F) (hc : 1000 ≤ c) (h_step_4520 : w.AuxNs3444 c sc g) (S : AuxNs2966 w.toAuxStruct6 cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (aux_sym_7877.τ • ul v)) (h_step_39784 : ∀ v v', aux_sym_7877.τ • ul v ≠ ((aux_sym_3096.cN v' : ℤ) : 𝓞 L))
    (h_step_18390 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_step_3873 : ∀ v, aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 aux_sym_7877.X (fun o => ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o)) o ≠
      w.algHomDef_175 1 aux_sym_7877.X o + ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_step_38957 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_step_3053 : aux_sym_7877.AuxNs6111 lo hi)
    (h_step_28292 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ h_step_15948 F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      S.res.auxDef_6224 T₀ ⊞₂ S.res.auxDef_6224 h_step_15948 = 0 ∧
      (∀ v, S.res.auxDef_6224 F₁ ⊞₂ S.res.auxDef_6224 (F₂ v) = S.res.auxDef_6224 T₀) ∧
      AuxNs2652 y (auxDef_5197 sc g) ∧ (∀ v, AuxNs2652 (x v) (auxDef_5197 sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ aux_sym_3096.D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y (auxDef_5197 sc g) - aux_sym_3096.D.aux_sym_228.aux_sym_92 ∧
      (∀ v, α₂ ≤ aux_sym_3096.D.aux_sym_228.matrixDef_241 (toF !![(1 : 𝓞 L), -(aux_sym_7877.τ • ul v); 0, 1]) (x v) (auxDef_5197 sc g)) ∧
      -b ≤ ∑ w', aux_sym_6129 (aux_sym_3096.D.z w') h_step_15948 ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (aux_sym_3096.err / 3) ≤ (5 + 3 * sc.T) * aux_sym_3096.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_step_49283, -⟩ := h_step_4520.1.2
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45916 : (0 : ℝ) < g.β := by linarith
  have h_step_11548 : 1 ≤ lo := le_trans h_step_10953 h_step_38957
  have h_step_54627 : 0 < lo := by linarith
  have h_step_4282 : 1 ≤ hi := le_trans h_step_11548 hlh
  have h_step_21650 : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have h_step_1806 := aux_sym_3096.aux_sym_4207
  obtain ⟨hX, h_step_26140, -⟩ := aux_sym_3104.1 aux_sym_7877.aux_sym_4795
  obtain ⟨-, h_step_16399, -⟩ := aux_sym_3104.1 h_step_26140
  have h_step_7917 : auxDef_10189 (w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j))) aux_sym_7877.T₁ := fun o o' h => by
    simp only [AuxNs1686.algHomDef_175]; rw [aux_sym_7877.fld_1194 aux_sym_7877.j o o' h]
  obtain ⟨aux_sym_8534, h_step_6099, h_step_34827, aux_sym_9408⟩ := eq_zero_of_exp_log_lem_2 w S aux_sym_7877.X aux_sym_7877.T₀ aux_sym_7877.T₁ aux_sym_7877.aux_sym_4795 aux_sym_7877.log_card_fld_4.2 aux_sym_7877.exp_card_fld aux_sym_7877.aux_sym_6761
    (w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j))) h_step_7917
  have aux_sym_4200 : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : h_step_39495 → 𝓞 L := fun t => if h : ∃ o, aux_sym_7877.T₁ o = t then w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) h.choose else 0
  have hf : ∀ o, f (aux_sym_7877.T₁ o) = w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o := by
    intro o
    have h : ∃ o', aux_sym_7877.T₁ o' = aux_sym_7877.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact h_step_7917 _ _ h.choose_spec
  have hκ₁ : aux_sym_297 (fun o => f (aux_sym_7877.T₁ o) ≠ aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [AuxNs325.aux_eq_zero_lem_490 (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase aux_sym_7877.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have h_step_23075 : Sum.inr aux_sym_7877.j ∉ A₁ := by simp [hA₁]
  have h_step_19657 : Sum.inr aux_sym_7877.j ∉ A₂ := by simp [hA₂]
  have h_step_4214 : ∀ γ ∈ A₁, auxDef_10189 (aux_sym_7877.U γ) aux_sym_7877.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact aux_sym_7877.fld_1194 b'
  obtain ⟨y, hyI, h_step_33282, hyc⟩ := aux_sym_3096.fld_2706 hi h_step_4282 hhi h_step_39495 (aux_sym_7877.aux_sym_6761.trans aux_sym_4200) aux_sym_7877.T₁ h_step_16399 f hκ₁ A₁ h_step_23075 h_step_4214
  let aux_sym_8101 : C → aux_sym_1797 → aux_sym_8728 w.D N × h_step_41925 := fun v o =>
    (w.auxDef_6287 1 aux_sym_7877.X (fun o => ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) o, aux_sym_7877.T₀ o)
  have hcard : (Fintype.card (aux_sym_8728 w.D N × h_step_41925) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_step_3918 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos aux_sym_6804 _), Real.log_pow]
      exact Real.exp_le_exp.2 aux_sym_7877.log_card_fld_4.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_step_3918 aux_sym_7877.exp_card_fld (by positivity) (Real.exp_pos _).le
  have h_step_9445 : ∀ v, ∃ aux_sym_1878 : w.W.M.F, AuxNs2652 aux_sym_1878 (auxDef_5197 sc g) ∧
      dist aux_sym_1878 (lo.toNNReal • aux_sym_9505 w.W (aux_sym_8101 v)) ≤ 3 ∧
      aux_sym_3096.k * aux_sym_7877.aux_decl_973 lo A₂ - 2 * aux_sym_3096.err ≤
        aux_sym_3096.D.aux_sym_228.matrixDef_241 (toF (auxDef_653 (aux_sym_7877.τ • ul v))) aux_sym_1878 (auxDef_5197 sc g) := by
    intro v
    have h_step_18853 : AuxNs2909 (aux_sym_8101 v) := ((aux_sym_9408 (ul v)).1)
    have aux_sym_5417 : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      log_le_lem_171 hT (NumberField.house_nonneg _) (h_step_18390 v)
    have hκ₂ : aux_sym_297 (fun o => (fun z : aux_sym_8728 w.D N × h_step_41925 => aux_sym_1850 (w.aux_decl_33 1) z.1) (aux_sym_8101 v o) ≠
        aux_sym_7877.V none o + ul v * aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := h_step_3873 v
    have h_step_15398 : ∀ γ ∈ A₂, auxDef_10189 (aux_sym_7877.U γ) (aux_sym_8101 v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact aux_sym_7877.fld_1426 a' o o' (congrArg Prod.snd h)
    exact aux_sym_3096.number_field_log_fld_2 (ul v) (fun v' => h_step_39784 v v') aux_sym_5417 lo h_step_11548 h_step_21650 (aux_sym_8728 w.D N × h_step_41925) hcard (aux_sym_8101 v) h_step_18853
      (fun z : aux_sym_8728 w.D N × h_step_41925 => aux_sym_1850 (w.aux_decl_33 1) z.1) hκ₂ A₂
      h_step_19657 h_step_15398
  choose x hxI hxd hxc using h_step_9445
  have hneg := aux_sym_3096.neg aux_sym_8534 h_step_6099
  have h_step_42243 := AuxNs795.finset_le_lem_11 aux_sym_7877 (lt_of_lt_of_le h_step_45916 aux_sym_7877.fld_529) h_step_54627 hlh h_step_3053
  have aux_sym_4448 := aux_sym_3096.aux_sym_4155
  have h_step_22640 : 0 ≤ hi / lo := div_nonneg (by linarith) h_step_54627.le
  have h_step_17569 : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := h_step_28292
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have aux_sym_6142 : (0 : ℝ) ≤ aux_sym_3096.k := by positivity
  have h_step_6004 : hi * (aux_sym_3096.err / (g.β * sc.T ^ 2)) ≤ aux_sym_3096.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi h_step_1806 |>.trans_eq (by ring)
  refine ⟨aux_sym_8534.top w.W, aux_sym_8534.aux_sym_191 w.W, aux_sym_9505 w.W aux_sym_7877.T₁, fun v => aux_sym_9505 w.W (aux_sym_8101 v), y, x,
    aux_sym_3096.k * aux_sym_7877.aux_decl_973 hi A₁ - 2 * aux_sym_3096.err - (aux_sym_3096.k * aux_sym_7877.D₁ + aux_sym_3096.err), aux_sym_3096.k * aux_sym_7877.aux_decl_973 lo A₂ - 2 * aux_sym_3096.err,
    aux_sym_3096.k * nnrealSumDef_11 sc.n aux_sym_7877.b + aux_sym_3096.err / (g.β * sc.T ^ 2), h_step_34827, fun v => (aux_sym_9408 (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using h_step_33282
  · linarith
  · intro v
    have := hxc v
    simpa [auxDef_653] using this
  · linarith
  · have hk : aux_sym_3096.k * (hi * nnrealSumDef_11 sc.n aux_sym_7877.b) ≤
        aux_sym_3096.k * (aux_sym_7877.aux_decl_973 hi A₁ - aux_sym_7877.D₁ + hi / lo * aux_sym_7877.aux_decl_973 lo A₂) := mul_le_mul_of_nonneg_left h_step_42243 aux_sym_6142
    have aux_sym_7858 : (1 + hi / lo) * 3 * (aux_sym_3096.err / 3) = (1 + hi / lo) * aux_sym_3096.err := by ring
    rw [aux_sym_7858]
    have h_step_10896 : hi / lo * aux_sym_3096.err ≤ sc.T * aux_sym_3096.err := mul_le_mul_of_nonneg_right h_step_17569 h_step_1806
    nlinarith [hk, h_step_6004, h_step_10896]

theorem le_of_number_field_card_lem (aux_sym_3096 : NumberFieldDistExpStruct aux_sym_7877 F) (hc : 1000 ≤ c) (h_step_4520 : w.AuxNs3444 c sc g) (S : AuxNs2966 w.toAuxStruct6 cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (aux_sym_7877.τ • ul v)) (h_step_39784 : ∀ v v', aux_sym_7877.τ • ul v ≠ ((aux_sym_3096.cN v' : ℤ) : 𝓞 L))
    (h_step_18390 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_step_3873 : ∀ v, aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 aux_sym_7877.X (fun o => ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o)) o ≠
      w.algHomDef_175 1 aux_sym_7877.X o + ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_step_38957 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_step_3053 : aux_sym_7877.AuxNs6111 lo hi)
    (h_step_28292 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    S.res.aux_sym_83 aux_sym_3096.D.aux_sym_228 (p.1.ι (aux_sym_7877.τ • ul v) : OnePoint (aux_sym_7243 p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_step_49283, -⟩ := h_step_4520.1.2
  have h_step_45916 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos aux_sym_4786 _) h_step_49283
  have h_step_54627 : 0 < lo := lt_of_lt_of_le h_step_45916 h_step_38957
  obtain ⟨T₀, h_step_15948, F₁, F₂, y, x, α₁, α₂, b, h_step_23329, hF, hy, hx, h_step_33282, hxd, h₁, h₂, hb, hE⟩ :=
    dist_sum_eq_zero_of_number_field_lem aux_sym_3096 hc h_step_4520 S hC ul hul h_step_39784 h_step_18390 h_step_3873 h_step_38957 hlh hhi h_step_3053 h_step_28292
  have h_step_50089 : 0 < lo.toNNReal := Real.toNNReal_pos.2 h_step_54627
  have h_step_26881 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_step_37396 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
  have h_step_30203 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have h_step_37746 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627.le
  have h_step_42872 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [h_step_30203, h_step_37746]; exact h_step_28292
  have hr : aux_sym_2804 (aux_sym_3096.D.aux_sym_228.aux_sym_347 (0, 1)) ≤ aux_sym_3096.err / 3 := by linarith [aux_sym_3096.aux_sym_7458]
  set q₁ := max q (2 * auxDef_5197 sc g) with hq₁
  have hq : 2 * auxDef_5197 sc g ≤ q₁ := le_max_right _ _
  have key := aux_sym_5890.aux_lem_9884 S.res aux_sym_3096.D h_step_50089 h_step_26881 hθ h_step_37396 (fun v => aux_sym_7877.τ • ul v) hul h_step_42872 F₂ h_step_23329 hF hq
    x hy hx h_step_33282 hxd h₁ h₂ hb hr v
  rw [h_step_30203, h_step_37746] at key
  have hmono := aux_sym_5890.aux_mono_lem_40 S.res aux_sym_3096.D.aux_sym_228 (p.1.ι (aux_sym_7877.τ • ul v) : OnePoint (aux_sym_7243 p.1.P))
    (le_max_left q (2 * auxDef_5197 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (aux_sym_3096.err / 3)) 0 ≤ (5 + 3 * sc.T) * aux_sym_3096.err :=
    max_le hE (by have := aux_sym_3096.aux_sym_4207; positivity)
  have h_step_53592 : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * aux_sym_3096.err) := by
      rw [h_step_53592]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := aux_le_lem_579 hT aux_sym_3096.aux_sym_4207 aux_sym_3096.aux_sym_6813

theorem sum_le_of_number_field_card_lem (aux_sym_3096 : NumberFieldDistExpStruct aux_sym_7877 F) (hc : 1000 ≤ c) (h_step_4520 : w.AuxNs3444 c sc g) (S : AuxNs2966 w.toAuxStruct6 cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (aux_sym_7877.τ • ul v)) (h_step_39784 : ∀ v v', aux_sym_7877.τ • ul v ≠ ((aux_sym_3096.cN v' : ℤ) : 𝓞 L))
    (h_step_18390 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_step_3873 : ∀ v, aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 aux_sym_7877.X (fun o => ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o)) o ≠
      w.algHomDef_175 1 aux_sym_7877.X o + ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_step_38957 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_step_3053 : aux_sym_7877.AuxNs6111 lo hi)
    (h_step_28292 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (q : ℕ) :
    ∑ v, S.res.aux_sym_83 aux_sym_3096.D.aux_sym_228 (p.1.ι (aux_sym_7877.τ • ul v) : OnePoint (aux_sym_7243 p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_step_49283, -⟩ := h_step_4520.1.2
  have h_step_45916 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos aux_sym_4786 _) h_step_49283
  have h_step_54627 : 0 < lo := lt_of_lt_of_le h_step_45916 h_step_38957
  obtain ⟨T₀, h_step_15948, F₁, F₂, y, x, α₁, α₂, b, h_step_23329, hF, hy, hx, h_step_33282, hxd, h₁, h₂, hb, hE⟩ :=
    dist_sum_eq_zero_of_number_field_lem aux_sym_3096 hc h_step_4520 S hC ul hul h_step_39784 h_step_18390 h_step_3873 h_step_38957 hlh hhi h_step_3053 h_step_28292
  have h_step_50089 : 0 < lo.toNNReal := Real.toNNReal_pos.2 h_step_54627
  have h_step_26881 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_step_37396 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
  have h_step_30203 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have h_step_37746 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627.le
  have h_step_42872 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [h_step_30203, h_step_37746]; exact h_step_28292
  have hr : aux_sym_2804 (aux_sym_3096.D.aux_sym_228.aux_sym_347 (0, 1)) ≤ aux_sym_3096.err / 3 := by linarith [aux_sym_3096.aux_sym_7458]
  set q₁ := max q (2 * auxDef_5197 sc g) with hq₁
  have hq : 2 * auxDef_5197 sc g ≤ q₁ := le_max_right _ _
  have key := aux_sym_5890.sum_le_of_dist_nnreal_lem S.res aux_sym_3096.D h_step_50089 h_step_26881 hθ h_step_37396 (fun v => aux_sym_7877.τ • ul v) hul h_step_42872 F₂ h_step_23329 hF
    hq x hy hx h_step_33282 hxd h₁ h₂ hb hr
  rw [h_step_30203, h_step_37746] at key
  have hmono : ∑ v, S.res.aux_sym_83 aux_sym_3096.D.aux_sym_228 (p.1.ι (aux_sym_7877.τ • ul v) : OnePoint (aux_sym_7243 p.1.P)) q ≤
      ∑ v, S.res.aux_sym_83 aux_sym_3096.D.aux_sym_228 (p.1.ι (aux_sym_7877.τ • ul v) : OnePoint (aux_sym_7243 p.1.P)) q₁ :=
    Finset.sum_le_sum fun v _ => aux_sym_5890.aux_mono_lem_40 S.res aux_sym_3096.D.aux_sym_228 _ (le_max_left q (2 * auxDef_5197 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (aux_sym_3096.err / 3)) 0 ≤ (5 + 3 * sc.T) * aux_sym_3096.err :=
    max_le hE (by have := aux_sym_3096.aux_sym_4207; positivity)
  have h_step_53592 : 1 / (1 / sc.T) = sc.T := one_div_one_div _
  have hnum := aux_le_lem_579 hT aux_sym_3096.aux_sym_4207 aux_sym_3096.aux_sym_6813
  have hpos : 0 ≤ (5 + 3 * sc.T) * aux_sym_3096.err := by have := aux_sym_3096.aux_sym_4207; positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ sc.T * ((5 + 3 * sc.T) * aux_sym_3096.err) := by
      rw [h_step_53592]; exact mul_le_mul_of_nonneg_left hmax aux_sym_4786.le
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * aux_sym_3096.err) := by nlinarith
    _ ≤ g.β ^ 2 * sc.T ^ 40 := hnum

end aux_sym_10207.AuxNs316
