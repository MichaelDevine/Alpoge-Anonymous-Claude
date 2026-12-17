module

public import Proofs.Measure.MeasurePolyTendstoExists
import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs2858
open AuxStruct315 aux_sym_8690
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_15392 (Λ : AuxNs1460 K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [AuxNs1460.Q, pow_succ']

theorem aux_lt_lem_595 (Λ : AuxNs1460 K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.aux_lt_lem_1298 f

theorem det_ne_zero_lem (s : OnePoint K) : (aux_sym_439 s).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero

theorem aux_eq_lem_834 (𝔟 : AuxNs4727 M) (f : ℕ) : (𝔟.pull Λ).aux_sym_92 / Λ.Q (f + 1) = 𝔟.aux_sym_92 / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.aux_lem_3952 Λ).2.2, aux_eq_lem_15392, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem aux_eq_lem_12390 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).auxDef_6051 Λ (f + 1) s z = 𝔟.auxDef_6051 Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, aux_eq_lem_15392, mul_smul, AuxNs4727.aux_lem_31313, AuxNs1460.aux_eq_lem_14833, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem aux_lem_477 {f g : ℕ} {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.aux_sym_92 / Λ.Q g = 𝔟.aux_sym_92 / Λ.Q f ∧ ∀ s z, 𝔠.auxDef_6051 Λ g s z = 𝔟.auxDef_6051 Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (aux_lem_31100 _ hc).trans e, (aux_eq_lem_834 𝔠 _).trans deg,
      fun s z => (aux_eq_lem_12390 𝔠 _ s z).trans (con s z)⟩

theorem aux_iff_lem_1611 {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {ε : ℝ} :
    aux_sym_7087 Λ x.1 f 𝔟 ε ↔ aux_decl_247 x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (aux_iff_lem_1894 x (gen Λ f 𝔟 h) ε).symm

theorem aux_eq_lem_1703 (S : M.Sub Unit) : aux_sym_2745 Λ S = gen Λ 0 (AuxNs4727.const S) (AuxNs4727.aux_eq_zero_lem_212 S).1 :=
  aux_sym_8690.ext fun _ => (AuxNs4727.aux_eq_lem_3140 S _).symm

def ennrealNnrealIInfDef (x : aux_sym_8690 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : AuxNs4727 M) (_ : aux_sym_7087 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f)

omit [Infinite K] in
theorem aux_sym_7060 (x : aux_sym_8690 Λ M) : aux_sym_92 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), ennrealNnrealIInfDef x ε := rfl

theorem ennreal_le_lem_26 {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} {h : 𝔟.AuxNs586} {ε : ℝ} (aux_sym_3679 : aux_decl_247 x (gen Λ f 𝔟 h) ≤ ε) :
    ennrealNnrealIInfDef x ε ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((aux_iff_lem_1611 h).2 aux_sym_3679) le_rfl))

theorem ennreal_le_lem_5 (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : aux_sym_92 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) :=
  iSup₂_le fun _ hε => ennreal_le_lem_26 (h := h) ((aux_sym_5233 _).trans_le hε.le)

theorem aux_lem_14106 (x : aux_sym_8690 Λ M) (hx : aux_sym_92 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, aux_decl_247 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.aux_sym_92 / Λ.Q g ≤ (aux_sym_92 x).toReal + ε := by
  have lt : ennrealNnrealIInfDef x ε < ENNReal.ofReal ((aux_sym_92 x).toReal + ε) :=
    calc ennrealNnrealIInfDef x ε ≤ aux_sym_92 x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (aux_sym_92 x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [ennrealNnrealIInfDef, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, aux_sym_3679, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, aux_sym_10888, -⟩ := aux_lem_477 (Λ := Λ) aux_sym_3679.1 hg
  exact ⟨𝔠, hc, e ▸ (aux_iff_lem_1611 aux_sym_3679.1).1 aux_sym_3679,
    aux_sym_10888 ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem ennreal_le_lem_15 {x : aux_sym_8690 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, aux_decl_247 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.aux_sym_92 / Λ.Q f ≤ c + ε) : aux_sym_92 x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, aux_sym_3679, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc ennrealNnrealIInfDef x ε ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) := ennreal_le_lem_26 (aux_sym_3679.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem aux_sym_10317 (x : ℕ → aux_sym_8690 Λ M) (y : aux_sym_8690 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => aux_decl_247 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, aux_sym_92 (x i) ≤ c) : aux_sym_92 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (ennreal_le_lem_15 fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, aux_sym_3679, deg⟩ := (aux_lem_14106 (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [aux_le_lem_7107 y (x i) (gen Λ f 𝔟 hb), aux_eq_lem_10867 y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem ennreal_le_lem_16 {u v : aux_sym_8690 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, aux_decl_247 u (gen Λ f 𝔞 ha) ≤ ε ∧ aux_decl_247 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.aux_sym_92 / Λ.Q f + 𝔟.aux_sym_92 / Λ.Q f + r ≤ c + ε) : aux_sym_92 u + aux_sym_92 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [aux_sym_7060, aux_sym_7060, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, aux_sym_8261, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have aux_sym_2510 := div_nonneg 𝔞.aux_le_lem_6648 (aux_lt_lem_595 Λ f).le
  have h_step_1602 := div_nonneg 𝔟.aux_le_lem_6648 (aux_lt_lem_595 Λ f).le
  calc ennrealNnrealIInfDef v ε' + (ennrealNnrealIInfDef u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) + (ENNReal.ofReal (𝔞.aux_sym_92 / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (ennreal_le_lem_26 (aux_sym_8261.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (ennreal_le_lem_26 (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f + (𝔞.aux_sym_92 / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add h_step_1602 (add_nonneg aux_sym_2510 hr), ENNReal.ofReal_add aux_sym_2510 hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem aux_le_lem_9983 {x y : aux_sym_8690 Λ M} {f : ℕ} {𝔞 𝔟 : AuxNs4727 M} {ha : 𝔞.AuxNs586} {hb : 𝔟.AuxNs586} {η : ℝ}
    (aux_sym_8270 : aux_decl_247 x (gen Λ f 𝔞 ha) ≤ η) (ny : aux_decl_247 y (gen Λ f 𝔟 hb) ≤ η) :
    aux_decl_247 (x ⊔ y) (gen Λ f _ (ha.aux_decl_351 hb)) ≤ 2 * η ∧ aux_decl_247 (x ⊓ y) (gen Λ f _ (ha.aux_decl_208 hb)) ≤ 2 * η := by
  have := aux_le_lem_4938 x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← aux_eq_lem_9138, ← aux_eq_lem_1029] at this
  constructor <;> linarith [aux_le_lem_7355 (x ⊔ y) (gen Λ f _ (ha.aux_decl_351 hb)), aux_le_lem_7355 (x ⊓ y) (gen Λ f _ (ha.aux_decl_208 hb))]

omit [Infinite K] in
private theorem ennreal_eq_of_nnreal_lem {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem aux_le_lem_3440 (x y : aux_sym_8690 Λ M) : aux_sym_92 (x ⊔ y) + aux_sym_92 (x ⊓ y) ≤ aux_sym_92 x + aux_sym_92 y := by
  rcases eq_or_ne (aux_sym_92 x + aux_sym_92 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← ennreal_eq_of_nnreal_lem hx hy, ← add_zero (aux_sym_92 (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine ennreal_le_lem_16 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, aux_sym_8270, aux_sym_3501⟩, 𝔟, hb, ny, aux_sym_8322⟩ :=
    ((aux_lem_14106 x hx (half_pos hε)).and (aux_lem_14106 y hy (half_pos hε))).exists
  obtain ⟨aux_sym_9867, aux_sym_7974⟩ := aux_le_lem_9983 aux_sym_8270 ny
  have drop := div_le_div_of_nonneg_right (AuxNs4727.drop ha hb ∅) (aux_lt_lem_595 Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem aux_le_lem_1228 (x y : aux_sym_8690 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (aux_sym_4922 s _).ge.trans (aux_sym_5520 ((ev s).monotone.map_inf_le x y))

theorem drop (x y : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) (T : Finset (OnePoint K)) :
    aux_sym_92 (x ⊔ y) + aux_sym_92 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ aux_sym_92 x + aux_sym_92 y := by
  rcases eq_or_ne (aux_sym_92 x + aux_sym_92 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (aux_le_lem_1228 x y s)
  rw [← ennreal_eq_of_nnreal_lem hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine ennreal_le_lem_16 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, aux_sym_8270, aux_sym_3501⟩, 𝔟, hb, ny, aux_sym_8322⟩ := ((aux_lem_14106 x hx hη).and (aux_lem_14106 y hy hη)).exists
  obtain ⟨aux_sym_9867, aux_sym_7974⟩ := aux_le_lem_9983 aux_sym_8270 ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (aux_sym_3844.aux_sym_6360 (M := M) (𝔞.aux_sym_347 (aux_sym_283 s) ⊓ 𝔟.aux_sym_347 (aux_sym_283 s)) - (𝔞.aux_decl_208 𝔟).aux_sym_332) + 4 * η := fun s _ => by
    have h₁ := (aux_iff_lem_1894 ..).1 aux_sym_8270 s
    have h₂ := (aux_iff_lem_1894 ..).1 ny s
    simp only [gen, AuxNs4727.at, AuxNs1460.aux_eq_lem_8916] at h₁ h₂
    have h₃ := aux_le_lem_4938 (x.1 s) (𝔞.aux_sym_347 (aux_sym_283 s)) (y.1 s) (𝔟.aux_sym_347 (aux_sym_283 s))
    have h₄ := (abs_le.1 (aux_le_lem_3476 (x.1 s ⊓ y.1 s) (𝔞.aux_sym_347 (aux_sym_283 s) ⊓ 𝔟.aux_sym_347 (aux_sym_283 s)))).2
    have h₅ := (abs_le.1 ((aux_le_lem_3476 _ _).trans aux_sym_7974)).1
    rw [aux_eq_lem_5225] at h₅
    rw [← aux_sym_3844.aux_eq_lem_4150]
    linarith [aux_le_lem_7355 (x.1 s ⊔ y.1 s) (𝔞.aux_sym_347 (aux_sym_283 s) ⊔ 𝔟.aux_sym_347 (aux_sym_283 s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, aux_sym_9867.trans (by linarith), aux_sym_7974.trans (by linarith), ?_⟩
  simp only [AuxNs1460.aux_eq_lem_15753, NNReal.coe_one, div_one] at aux_sym_3501 aux_sym_8322 ⊢
  linarith [AuxNs4727.drop ha hb T]

end AuxNs2858
end aux_sym_10033
end aux_sym_4249
