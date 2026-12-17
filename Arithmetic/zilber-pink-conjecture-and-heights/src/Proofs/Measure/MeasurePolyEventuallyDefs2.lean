module
public import Proofs.Measure.MeasureIntegrableIntegral95

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs6356

structure aux_sym_8606 (x : aux_sym_8690 Λ M) (f : ℕ) (𝔟 : AuxNs4727 M) (ε : ℝ) : Prop where
  fin : 𝔟.AuxNs586
  aux_sym_3679 : aux_decl_247 x (aux_sym_8690.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.aux_sym_92 / Λ.Q f ≤ x.aux_sym_92.toReal + ε

theorem aux_sym_8606.mono {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} {ε ε' : ℝ} (h : aux_sym_8606 x f 𝔟 ε) (le : ε ≤ ε') :
    aux_sym_8606 x f 𝔟 ε' :=
  ⟨h.fin, h.aux_sym_3679.trans le, by linarith [h.dg]⟩

theorem aux_sym_8606.pull {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_8606 x f 𝔟 ε) :
    aux_sym_8606 x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.aux_lem_3952 Λ).2.1.2 h.fin, by rw [aux_sym_8690.aux_lem_31100]; exact h.aux_sym_3679, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.aux_lem_3952 Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [AuxNs1460.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem aux_iff_lem_2043 {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {ε : ℝ} :
    aux_decl_247 x (aux_sym_8690.gen Λ f 𝔟 h) ≤ ε ↔ aux_sym_7087 Λ x.1 f 𝔟 ε :=
  (aux_sym_8690.aux_iff_lem_1894 _ _ ε).trans ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem eventually_lem_15 {x : aux_sym_8690 Λ M} (hx : x.aux_sym_92 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, aux_sym_8606 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := aux_sym_8690.aux_lem_14106 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (aux_iff_lem_2043 hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem aux_eq_lem_14373 (f : ℕ) (S : M.Sub Unit) (h) : (aux_sym_8690.gen Λ f (AuxNs4727.const S) h).1 = fun _ => S :=
  funext fun _ => AuxNs4727.aux_eq_lem_3140 S _

theorem aux_lem_28707 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    aux_sym_8606 (aux_sym_8690.aux_sym_2745 Λ S) f (AuxNs4727.const S) ε := by
  refine ⟨(AuxNs4727.aux_eq_zero_lem_212 S).1, ?_, ?_⟩
  · rw [show aux_sym_8690.gen Λ f _ _ = aux_sym_8690.aux_sym_2745 Λ S from aux_sym_8690.ext fun s => congrFun (aux_eq_lem_14373 f S _) s, aux_sym_5233]
    exact hε
  · rw [(AuxNs4727.aux_eq_zero_lem_212 S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

theorem aux_le_lem_321 {x : aux_sym_8690 Λ M} (hx : x.aux_sym_92 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.AuxNs586),
    aux_decl_247 x (aux_sym_8690.gen Λ f 𝔡 h) ≤ η → x.aux_sym_92.toReal - ε ≤ 𝔡.aux_sym_92 / Λ.Q f := by
  by_cases h0 : x.aux_sym_92.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h0.trans (div_nonneg 𝔡.aux_le_lem_6648 (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.aux_sym_92.toReal - ε) < x.aux_sym_92 := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [aux_sym_8690.aux_sym_92, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd => ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((aux_iff_lem_2043 h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem aux_le_lem_1665 {L : Type*} [Lattice L] [AuxStruct315 L] (a b c d : L) : aux_decl_247 (a ⊓ b) (c ⊓ d) ≤
    aux_decl_247 a c + aux_decl_247 b d := by
  have h := aux_le_lem_9678 b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (aux_le_lem_7107 _ (c ⊓ b) _).trans (add_le_add (aux_le_lem_9678 a c b) h)

private theorem aux_le_lem_1762 {L : Type*} [Lattice L] [AuxStruct315 L] (a b c d : L) : aux_decl_247 (a ⊔ b) (c ⊔ d) ≤
    aux_decl_247 a c + aux_decl_247 b d := by
  have h := aux_le_lem_9554 b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (aux_le_lem_7107 _ (c ⊔ b) _).trans (add_le_add (aux_le_lem_9554 a c b) h)

theorem aux_lem_131 {x y : aux_sym_8690 Λ M} (le : y ≤ x) (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, aux_sym_8606 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, aux_sym_8606 y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := aux_le_lem_321 hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (eventually_lem_15 hy hδ).mono fun f ⟨h_step_41261, h₀⟩ 𝔠
      hc => ⟨h_step_41261.aux_decl_208 𝔠, AuxNs4727.aux_iff_lem_16.2 fun e => inf_le_right,
    h₀.fin.aux_decl_208 hc.fin, ?_, ?_⟩⟩
  · have h := aux_le_lem_1665 y x (aux_sym_8690.gen Λ f h_step_41261 h₀.fin) (aux_sym_8690.gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← aux_sym_8690.aux_eq_lem_1029 f h₀.fin hc.fin] at h
    linarith [h₀.aux_sym_3679, hc.aux_sym_3679]
  have join : aux_decl_247 x (aux_sym_8690.gen Λ f (h_step_41261.aux_decl_351 𝔠) (h₀.fin.aux_decl_351 hc.fin)) ≤ η := by
    have h := aux_le_lem_1762 y x (aux_sym_8690.gen Λ f h_step_41261 h₀.fin) (aux_sym_8690.gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← aux_sym_8690.aux_eq_lem_9138 f h₀.fin hc.fin] at h
    linarith [h₀.aux_sym_3679, hc.aux_sym_3679]
  have aux_sym_8177 := AuxNs4727.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at aux_sym_8177
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.aux_lt_lem_1298 f
  have key : (h_step_41261.aux_decl_208 𝔠).aux_sym_92 / Λ.Q f ≤ h_step_41261.aux_sym_92 / Λ.Q f + 𝔠.aux_sym_92 / Λ.Q f - (h_step_41261.aux_decl_351 𝔠).aux_sym_92 / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem aux_lem_249 (s : Finset (aux_sym_8690 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (aux_sym_8690 Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, aux_sym_2099⟩ := s.exists_min_image aux_sym_8690.aux_sym_332 hs
  exact ⟨m, hm, fun z hz => (chain.total hm hz).elim id fun h => h.eq_or_lt.elim
      (fun e => e.symm.le)
    fun lt => absurd (aux_sym_8690.aux_lem_25534 lt) (not_lt.2 (aux_sym_2099 z hz))⟩

theorem eventually_filter_mem_of_finset_lem (s : Finset (aux_sym_8690 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (aux_sym_8690 Λ M)))
    (hs : ∀ x ∈ s, x.aux_sym_92 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : aux_sym_8690 Λ M → AuxNs4727 M, MonotoneOn F s ∧
        ∀ x ∈ s, aux_sym_8606 x f (F x) ε := by
  classical
  induction s using Finset.strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact .of_forall
      fun _ => ⟨fun _ => AuxNs4727.const ⊥, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨y, hy, h_step_35517⟩ := aux_lem_249 s chain aux_sym_8036
  have tsub : s.erase y ⊂ s := Finset.erase_ssubset hy
  have h_step_13015 : IsChain (· ≤ ·) ((s.erase y : Finset _) : Set (aux_sym_8690 Λ M)) :=
    chain.mono (Finset.coe_subset.2 (Finset.erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.aux_sym_92 ≠ ∞ := fun x hx => hs x (Finset.mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with aux_sym_7413 | aux_sym_2396
  · refine (eventually_lem_15 (hs y hy) hε).mono fun f
      ⟨𝔟, h_step_1602⟩ => ⟨fun _ => 𝔟, fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
    obtain rfl : x = y := by_contra fun e => by simpa [aux_sym_7413] using Finset.mem_erase.2 ⟨e, hx⟩
    exact h_step_1602
  obtain ⟨m, hm, h_step_6689⟩ := aux_lem_249 _ h_step_13015 aux_sym_2396
  obtain ⟨δ, hδ, ext⟩ := aux_lem_131 (h_step_35517 m (Finset.mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub h_step_13015 ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, h_step_33289⟩, E⟩ => ?_
  obtain ⟨𝔟, h_step_46276, h_step_1602⟩ := E (F m) ((h_step_33289 m hm).mono (min_le_right _ _))
  refine ⟨fun z => if z = y then 𝔟 else F z, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact h_step_46276.trans
        (Fmono hm (Finset.mem_erase.2 ⟨hby, hb⟩) (h_step_6689 b (Finset.mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (h_step_35517 a ha)) ay
    · exact Fmono (Finset.mem_erase.2 ⟨ay, ha⟩) (Finset.mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact h_step_1602
    · simp only [e, ite_false]; exact (h_step_33289 x (Finset.mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

omit [Infinite K] in
theorem aux_le_lem_9291 (𝔟 : AuxNs4727 M) : 𝔟 ≤ AuxNs4727.const ⊤ :=
  AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_15885]; exact le_top
omit [Infinite K] in
theorem aux_le_lem_10657 (𝔟 : AuxNs4727 M) : AuxNs4727.const ⊥ ≤ 𝔟 :=
  AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_1469]; exact bot_le

theorem eventually_filter_eq_of_finset_lem (s : Finset (aux_sym_8690 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (aux_sym_8690 Λ M)))
    (hs : ∀ x ∈ s, x.aux_sym_92 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : aux_sym_8690 Λ M →
        AuxNs4727 M, MonotoneOn F s ∧
      (∀ x ∈ s, aux_sym_8606 x f (F x) ε) ∧ F ⊤ = AuxNs4727.const ⊤ ∧ F ⊥ = AuxNs4727.const ⊥ := by
  classical
  have tb : (⊤ : aux_sym_8690 Λ M) = ⊥ → AuxNs4727.const (⊤ : M.Sub Unit) = AuxNs4727.const ⊥ :=
      fun e => congrArg AuxNs4727.const (by
    rw [← aux_sym_8690.aux_eq_lem_975 (Λ := Λ) OnePoint.infty, e, aux_sym_8690.aux_eq_lem_6889])
  refine (eventually_filter_mem_of_finset_lem s chain hs hε).mono fun f ⟨F, Fmono, h_step_33289⟩ =>
    ⟨fun z => if z = ⊤ then AuxNs4727.const ⊤ else if z =
        ⊥ then AuxNs4727.const ⊥ else F z, fun a ha b hb hab => ?_,
      fun x hx => ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact aux_le_lem_9291 _ | exact aux_le_lem_10657 _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with aux_sym_6249 aux_sym_7898
    · rw [aux_sym_6249, ← aux_sym_8690.aux_eq_lem_1504]; exact aux_lem_28707 f ⊤ hε.le
    · rw [aux_sym_7898, ← aux_sym_8690.aux_eq_lem_16445]; exact aux_lem_28707 f ⊥ hε.le
    · exact h_step_33289 x hx
  · by_cases h : (⊥ : aux_sym_8690 Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

end AuxNs6356
end aux_sym_10033
end aux_sym_4249
