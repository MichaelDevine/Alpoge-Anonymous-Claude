module
public import Proofs.Measure.MeasurePolyTendstoExists2
import Proofs.General.AuxLeLemmas180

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
  rw [AuxNs1460.Q, AuxNs1460.Q, pow_succ', Nat.cast_mul]

theorem aux_lt_lem_595 (Λ : AuxNs1460 K) (f : ℕ) : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.aux_lt_lem_1298 f)

theorem det_ne_zero_lem (s : OnePoint K) : (aux_sym_439 s).det ≠ 0 := by
  rw [det_eq_lem_43]; exact one_ne_zero

theorem aux_eq_lem_834 (𝔟 : AuxNs4727 M) (f : ℕ) : (𝔟.pull Λ).aux_sym_92 / Λ.Q (f + 1) = 𝔟.aux_sym_92 / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.aux_lem_3952 Λ).2.2, aux_eq_lem_15392, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem aux_eq_lem_12390 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).auxDef_6051 Λ (f + 1) s z = 𝔟.auxDef_6051 Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, aux_eq_lem_15392, mul_smul, AuxNs4727.aux_lem_31313, Λ.aux_eq_lem_14833, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem ennreal_eq_of_nnreal_lem {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem aux_lem_477 {f g : ℕ} {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.aux_sym_92 / Λ.Q g = 𝔟.aux_sym_92 / Λ.Q f ∧ ∀ s z, 𝔠.auxDef_6051 Λ g s z = 𝔟.auxDef_6051 Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.aux_lem_3952 Λ).2.1.2 hc, (aux_lem_31100 g hc).trans e, (aux_eq_lem_834 𝔠 g).trans d,
      fun s z => (aux_eq_lem_12390 𝔠 g s z).trans (c s z)⟩

theorem aux_iff_lem_1611 {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {ε : ℝ} :
    aux_sym_7087 Λ x.1 f 𝔟 ε ↔ aux_decl_247 x (gen Λ f 𝔟 h) ≤ ε := by
  rw [aux_sym_8690.aux_iff_lem_1894]; exact and_iff_right h

theorem aux_eq_lem_1703 (S : M.Sub Unit) : aux_sym_2745 Λ S = gen Λ 0 (AuxNs4727.const S) (AuxNs4727.aux_eq_zero_lem_212 S).1 :=
    aux_sym_8690.ext fun _ => (AuxNs4727.aux_eq_lem_3140 S _).symm

def ennrealNnrealIInfDef (x : aux_sym_8690 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : AuxNs4727 M) (_ : aux_sym_7087 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f)

omit [Infinite K] in
theorem aux_sym_7060 (x : aux_sym_8690 Λ M) : aux_sym_92 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), ennrealNnrealIInfDef x ε := rfl

theorem ennreal_le_lem_26 {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} {h : 𝔟.AuxNs586} {ε : ℝ} (aux_sym_3679 : aux_decl_247 x (gen Λ f 𝔟 h) ≤ ε) :
    ennrealNnrealIInfDef x ε ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) := by
  unfold ennrealNnrealIInfDef; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((aux_iff_lem_1611 h).2 aux_sym_3679) le_rfl)

theorem ennreal_le_lem_5 (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : aux_sym_92 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) := by
  rw [aux_sym_7060]; exact iSup₂_le fun ε hε => ennreal_le_lem_26 ((aux_sym_5233 _).le.trans (le_of_lt hε))

theorem aux_lem_14106 (x : aux_sym_8690 Λ M) (hx : aux_sym_92 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, aux_decl_247 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.aux_sym_92 / Λ.Q g ≤ (aux_sym_92 x).toReal + ε := by
  have le : ennrealNnrealIInfDef x ε ≤ aux_sym_92 x := by rw [aux_sym_7060]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : ennrealNnrealIInfDef x ε < ENNReal.ofReal ((aux_sym_92 x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [ennrealNnrealIInfDef, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := aux_lem_477 n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (aux_iff_lem_1611 n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

theorem ennreal_le_lem_15 {x : aux_sym_8690 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, aux_decl_247 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.aux_sym_92 / Λ.Q f ≤ c + ε) : aux_sym_92 x ≤ ENNReal.ofReal c := by
  rw [aux_sym_7060]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc ennrealNnrealIInfDef x ε ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) := ennreal_le_lem_26 (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem aux_sym_10317 (x : ℕ → aux_sym_8690 Λ M) (y : aux_sym_8690 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => aux_decl_247 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, aux_sym_92 (x i) ≤ c) : aux_sym_92 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine ennreal_le_lem_15 fun ε hε => ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (aux_lem_14106 (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [aux_le_lem_7107 y (x i) (gen Λ f 𝔟 hb), aux_eq_lem_10867 y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

theorem ennreal_le_lem_16 {u v : aux_sym_8690 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, aux_decl_247 u (gen Λ f 𝔞 ha) ≤ ε ∧ aux_decl_247 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.aux_sym_92 / Λ.Q f + 𝔟.aux_sym_92 / Λ.Q f + r ≤ c + ε) : aux_sym_92 u + aux_sym_92 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ δ ∈ Set.Ioi (0 : ℝ),
      ennrealNnrealIInfDef u ε + ENNReal.ofReal r + ennrealNnrealIInfDef v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, aux_sym_8261, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.aux_le_lem_6648 (aux_lt_lem_595 Λ f).le
    have aux_sym_3389 := div_nonneg 𝔟.aux_le_lem_6648 (aux_lt_lem_595 Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.aux_sym_92 / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) := by
          gcongr
          exacts [ennreal_le_lem_26 (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            ennreal_le_lem_26 (aux_sym_8261.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.aux_sym_92 / Λ.Q f + 𝔟.aux_sym_92 / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) aux_sym_3389,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [aux_sym_7060, aux_sym_7060, add_right_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi key

theorem aux_le_lem_9983 {x y : aux_sym_8690 Λ M} {f : ℕ} {𝔞 𝔟 : AuxNs4727 M} {ha : 𝔞.AuxNs586} {hb : 𝔟.AuxNs586} {η : ℝ}
    (aux_sym_8270 : aux_decl_247 x (gen Λ f 𝔞 ha) ≤ η) (ny : aux_decl_247 y (gen Λ f 𝔟 hb) ≤ η) :
    aux_decl_247 (x ⊔ y) (gen Λ f _ (ha.aux_decl_351 hb)) ≤ 2 * η ∧ aux_decl_247 (x ⊓ y) (gen Λ f _ (ha.aux_decl_208 hb)) ≤ 2 * η := by
  rw [aux_eq_lem_9138 f ha hb, aux_eq_lem_1029 f ha hb]
  have h1 : aux_decl_247 (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + aux_decl_247 (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      aux_decl_247 x (gen Λ f 𝔞 ha) + aux_decl_247 y (gen Λ f 𝔟 hb) := aux_le_lem_4938 _ _ _ _
  have h2 : aux_decl_247 x (gen Λ f 𝔞 ha) + aux_decl_247 y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add aux_sym_8270 ny
  exact ⟨(le_add_of_nonneg_right (aux_le_lem_7355 _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (aux_le_lem_7355 _ _)).trans (h1.trans h2)⟩

theorem aux_le_lem_3440 (x y : aux_sym_8690 Λ M) : aux_sym_92 (x ⊔ y) + aux_sym_92 (x ⊓ y) ≤ aux_sym_92 x + aux_sym_92 y := by
  rcases eq_or_ne (aux_sym_92 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (aux_sym_92 y) ∞ with hy | hy; · simp [hy]
  suffices H : aux_sym_92 (x ⊔ y) + aux_sym_92 (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((aux_sym_92 x).toReal + (aux_sym_92 y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, ennreal_eq_of_nnreal_lem hx hy] at H
  refine ennreal_le_lem_16 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, aux_sym_2268, aux_sym_572⟩, 𝔟, hb, nb, aux_sym_3338⟩ :=
    ((aux_lem_14106 x hx (half_pos hε)).and (aux_lem_14106 y hy (half_pos hε))).exists
  have hd : (𝔞.aux_decl_351 𝔟).aux_sym_92 + (𝔞.aux_decl_208 𝔟).aux_sym_92 ≤ 𝔞.aux_sym_92 + 𝔟.aux_sym_92 := by simpa using AuxNs4727.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (aux_lt_lem_595 Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.aux_decl_351 hb, ha.aux_decl_208 hb, ?_, ?_, by linarith⟩
  · linarith [(aux_le_lem_9983 aux_sym_2268 nb).1]
  · linarith [(aux_le_lem_9983 aux_sym_2268 nb).2]

theorem aux_le_lem_1228 (x y : aux_sym_8690 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) := by
  rw [← aux_sym_4922 s (x ⊓ y)]
  exact aux_sym_5520 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))

theorem drop (x y : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) (T : Finset (OnePoint K)) :
    aux_sym_92 (x ⊔ y) + aux_sym_92 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ aux_sym_92 x + aux_sym_92 y := by
  rcases eq_or_ne (aux_sym_92 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (aux_sym_92 y) ∞ with hy | hy; · simp [hy]
  have aux_sym_6612 : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) :=
    fun s _ => sub_nonneg.2 (aux_le_lem_1228 x y s)
  rw [← ENNReal.ofReal_sum_of_nonneg aux_sym_6612, ← ennreal_eq_of_nnreal_lem hx hy]
  refine ennreal_le_lem_16 (Finset.sum_nonneg aux_sym_6612) fun ε hε => ?_
  have hε' : (4 * (T.card : ℝ) + 2) * (ε / (4 * T.card + 2)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  set δ := ε / (4 * (T.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have h2 : 2 * δ ≤ ε := by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  obtain ⟨f, ⟨𝔞, ha, aux_sym_2268, aux_sym_572⟩, 𝔟, hb, nb, aux_sym_3338⟩ :=
    ((aux_lem_14106 x hx hδ).and (aux_lem_14106 y hy hδ)).exists
  have hj := aux_le_lem_9983 aux_sym_2268 nb
  have hs : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (aux_sym_3844.aux_sym_6360 (𝔞.aux_sym_347 (aux_sym_283 s) ⊓ 𝔟.aux_sym_347 (aux_sym_283 s)) - (𝔞.aux_decl_208 𝔟).aux_sym_332) + 4 * δ := by
    intro s _
    have e1 := (aux_sym_8690.aux_iff_lem_1894 _ _ _).1 aux_sym_2268 s
    have e2 := (aux_sym_8690.aux_iff_lem_1894 _ _ _).1 nb s
    change aux_decl_247 (x.1 s) (𝔞.aux_sym_347 (aux_sym_283 ((AuxNs1460.aux_sym_62 K).aux_sym_196 f s))) ≤ δ at e1
    change aux_decl_247 (y.1 s) (𝔟.aux_sym_347 (aux_sym_283 ((AuxNs1460.aux_sym_62 K).aux_sym_196 f s))) ≤ δ at e2
    rw [AuxNs1460.aux_eq_lem_8916] at e1 e2
    have aux_sym_7858 := aux_le_lem_4938 (x.1 s) (𝔞.aux_sym_347 (aux_sym_283 s)) (y.1 s) (𝔟.aux_sym_347 (aux_sym_283 s))
    have aux_sym_755 := abs_le.1 (aux_le_lem_3476 (x.1 s ⊓ y.1 s) (𝔞.aux_sym_347 (aux_sym_283 s) ⊓ 𝔟.aux_sym_347 (aux_sym_283 s)))
    have aux_sym_6595 := abs_le.1 (aux_le_lem_3476 (x ⊓ y) (gen (AuxNs1460.aux_sym_62 K) f _ (ha.aux_decl_208 hb)))
    have aux_sym_8197 := aux_le_lem_7355 (x.1 s ⊔ y.1 s) (𝔞.aux_sym_347 (aux_sym_283 s) ⊔ 𝔟.aux_sym_347 (aux_sym_283 s))
    rw [aux_eq_lem_5225] at aux_sym_6595
    change _ ≤ val (𝔞.aux_sym_347 (aux_sym_283 s) ⊓ 𝔟.aux_sym_347 (aux_sym_283 s)) - _ + _
    linarith [hj.2]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hd := AuxNs4727.drop ha hb T
  simp only [AuxNs1460.aux_eq_lem_15753, NNReal.coe_one, div_one] at aux_sym_572 aux_sym_3338 ⊢
  exact ⟨f, _, _, ha.aux_decl_351 hb, ha.aux_decl_208 hb, hj.1.trans h2, hj.2.trans h2, by linarith⟩

end AuxNs2858
end aux_sym_10033
end aux_sym_4249
