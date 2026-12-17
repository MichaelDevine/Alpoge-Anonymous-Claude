import Proofs.Measure.MeasurableMeasureIntegral20
noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexOrder
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701.aux_sym_3740
theorem aux_decl_10 {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : AuxNs1780 S} {P₀ : AuxNs1780 S₀}
    (a : P.AuxNs6412) (a₀ : P₀.AuxNs6412) {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (i : P.ComplexStruct P₀ e e') (aux_sym_1545 : AuxNs1780.AuxNs3220 P₀.d (aux_decl_454 e e' P.L - P₀.L))
    {v : S} (aux_sym_6589 : P.d v = 0) (k : ℕ) : P.Q v ((P.L ^ k) v) = P₀.Q (e v) ((P₀.L ^ k) (e v)) := by
  obtain ⟨w, hw⟩ := aux_sym_1545
  have h : P.d ((P.L ^ k) v) = 0 ∧ ∃ u, e ((P.L ^ k) v) = (P₀.L ^ k) (e v) + P₀.d u := by
    induction k with
    | zero => exact ⟨aux_sym_6589, 0, by simp⟩
    | succ k ih =>
      obtain ⟨c, u, hu⟩ := ih
      have h1 : P.L (P.d ((P.L ^ k) v)) = P.d (P.L ((P.L ^ k) v)) := LinearMap.congr_fun a.aux_sym_5268.eq _
      have h2 : P₀.L (P₀.d u) = P₀.d (P₀.L u) := LinearMap.congr_fun a₀.aux_sym_5268.eq _
      have h3 : e (P.L (e' (e ((P.L ^ k) v)))) - P₀.L (e ((P.L ^ k) v)) = P₀.d (w (e ((P.L ^ k) v))) + w (P₀.d (e ((P.L ^ k) v))) :=
        LinearMap.congr_fun hw _
      rw [i.left, ← i.d, c, map_zero, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      refine ⟨by rw [← h1, c, map_zero], P₀.L u + w (e ((P.L ^ k) v)), ?_⟩
      rw [h3, map_add P₀.d, ← h2, ← add_assoc, ← map_add, ← hu]
  obtain ⟨-, u, hu⟩ := h
  have s := a₀.aux_sym_9194 (e v) u
  rw [← i.d, aux_sym_6589, map_zero, AuxNs1780.Q, inner_zero_left, zero_eq_neg, AuxNs1780.Q] at s
  rw [← i.Q, hu, AuxNs1780.Q, AuxNs1780.Q, map_add, inner_add_right, s, add_zero]

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : AuxNs3443 n V}
theorem nz (H : AuxStruct51) (G : AuxNs3443 n V) : ∃ k, G.q G.aux_sym_9180 ((G.L 1 ^ k) G.aux_sym_9180) ≠ 0 := by
  by_contra! z
  obtain ⟨-, -, d0, -, hN, hh, -⟩ := H.aux_sym_8878 n V G
  obtain ⟨sl, aux_sym_1545, -⟩ := H.aux_sym_2249 n V G 1 Matrix.PosDef.one
  have v0 : G.aux_sym_9180 ≠ 0 := fun e => by simpa [e] using G.aux_sym_2998
  let W := Submodule.span ℂ (Set.range fun k => (G.L 1 ^ k) G.aux_sym_9180)
  have st : ∀ X : V →L[ℂ] V, (∀ k, X ((G.L 1 ^ k) G.aux_sym_9180) ∈ W) → ∀ u ∈ W, X u ∈ W := fun X h =>
    (Submodule.span_le (p := W.comap X.toLinearMap)).2 (Set.range_subset_iff.2 h)
  have m : ∀ k, (G.L 1 ^ k) G.aux_sym_9180 ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have aux_sym_6886 : ∀ k, (G.L 1 ^ (k + 1)) G.aux_sym_9180 = G.L 1 ((G.L 1 ^ k) G.aux_sym_9180) := fun k => by rw [pow_succ']; rfl
  have aux_sym_829 := st (G.L 1) fun k => aux_sym_6886 k ▸ m (k + 1)
  have aux_sym_1581 := st G.N fun k => by
    have : G.N ((G.L 1 ^ k) G.aux_sym_9180) = (G.L 1 ^ k) (G.N G.aux_sym_9180) := ContinuousLinearMap.ext_iff.1 (aux_sym_1545.pow_right k).eq _
    rw [this, hN, ContinuousLinearMap.smul_apply, d0, smul_zero, map_zero]
    exact zero_mem _
  have sh := st G.h fun k => by
    induction k with
    | zero =>
      rw [hh, ContinuousLinearMap.sub_apply]
      exact sub_mem ((d0 _).symm ▸ zero_mem _ : G.aux_sym_1508 _ G.aux_sym_9180 ∈ W) (W.smul_mem _ (m 0))
    | succ k ih =>
      have : G.h (G.L 1 ((G.L 1 ^ k) G.aux_sym_9180)) - G.L 1 (G.h ((G.L 1 ^ k) G.aux_sym_9180)) = (2 : ℂ) • G.L 1 ((G.L 1 ^ k) G.aux_sym_9180) :=
        ContinuousLinearMap.ext_iff.1 sl.hL _
      rw [aux_sym_6886, sub_eq_iff_eq_add.1 this]
      exact add_mem (W.smul_mem _ (aux_sym_829 _ (m k))) (aux_sym_829 _ ih)
  have h_step_5747 := st (G.Λ 1) fun k => by
    induction k with
    | zero => simp [AuxNs3443.Λ, AuxNs3443.a', AuxNs3443.aux_sym_1850, G.fld_1982]
    | succ k ih =>
      have : G.L 1 (G.Λ 1 ((G.L 1 ^ k) G.aux_sym_9180)) - G.Λ 1 (G.L 1 ((G.L 1 ^ k) G.aux_sym_9180)) = G.h ((G.L 1 ^ k) G.aux_sym_9180) :=
        ContinuousLinearMap.ext_iff.1 sl.aux_sym_10223 _
      rw [aux_sym_6886, ← sub_eq_iff_comm.1 this]
      exact sub_mem (aux_sym_829 _ ih) (sh _ (m k))
  have h_step_34083 : ∀ j, (G.T 1 ^ j) G.aux_sym_9180 ∈ W := fun j => by
    induction j with
    | zero => exact m 0
    | succ j ih =>
      rw [pow_succ']
      exact add_mem (aux_sym_1581 _ ih) (W.smul_mem _ (sub_mem (aux_sym_829 _ ih) (h_step_5747 _ ih)))
  have sp : ∀ p : Polynomial ℂ, Polynomial.aeval (G.T 1) p G.aux_sym_9180 ∈ W := fun p => by
    rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (h_step_34083 j)
  have sσ : G.σ 1 G.aux_sym_9180 ∈ W := by
    rw [AuxNs3443.σ, aux_sym_178, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (sp _)
  have : G.q G.aux_sym_9180 (G.σ 1 G.aux_sym_9180) = 0 := (Submodule.span_le (p := LinearMap.ker (G.q G.aux_sym_9180).toLinearMap)).2 (Set.range_subset_iff.2 z) sσ
  simpa [this] using (H.aux_sym_6404 n V G 1 Matrix.PosDef.one).2.2.1 _ v0
theorem aux_sym_283 (H : AuxStruct51) {g : aux_sym_5046 n} (hg : g.PosDef) (k : ℕ) : G.q G.aux_sym_9180 ((G.L g ^ k) G.aux_sym_9180) / g.det = G.q G.aux_sym_9180 ((G.L 1 ^ k) G.aux_sym_9180) := by
  obtain ⟨-, -, A, -, aux_sym_966, -, -, -, dA, rfl⟩ := (H.aux_sym_4746 n).2.1 g hg
  obtain ⟨-, d, l, -⟩ := (H.aux_sym_2249 n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A aux_sym_966 dA.ne'
  have e : G.Γ A ((G.L 1 ^ k) G.aux_sym_9180) = (G.L (pull A 1) ^ k) (G.Γ A G.aux_sym_9180) := ContinuousLinearMap.ext_iff.1 (SemiconjBy.pow_right l k) _
  have q := (H.G2 n V G).2.2.2.2.1 A G.aux_sym_9180 ((G.L 1 ^ k) G.aux_sym_9180)
  rw [e, G.fld_1771] at q
  rw [q, d, Matrix.det_one, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 dA.ne')]
theorem aux_sym_303 (H : AuxStruct12) {Z : AuxNs6851 n} (K : AuxNs400 G Z) : ∃ v : K.S, (K.ι v = fun _ => G.aux_sym_9180) ∧ K.P.d v = 0 ∧
    ∀ k, K.P.Q v ((K.P.L ^ k) v) = K.μ.real Set.univ • G.q G.aux_sym_9180 ((G.L 1 ^ k) G.aux_sym_9180) := by
  have r : ∀ c : AuxStruct121 n Z.M, G.rep (fun _ => G.aux_sym_9180) c = fun _ => G.aux_sym_9180 := fun c => funext fun y => G.fld_1771 _
  obtain ⟨v, aux_sym_6589⟩ := (K.range fun _ => G.aux_sym_9180).2 fun x => ⟨_, Z.aux_sym_5811 x, mem_chart_source _ x, .of_forall fun y => r _ ▸ contDiffAt_const⟩
  obtain ⟨aux_sym_9003, -, -, -, -, -, -, aux_sym_6212, -⟩ := H.AuxNs4719 n V G Z K
  have aux_sym_10696 : K.aux_decl_536 K.P.L fun x => G.L (Z.g x) := aux_sym_9003 _ ((H.aux_sym_753 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  refine ⟨v, aux_sym_6589, K.inj ((K.d_eq v).trans (funext fun x => ?_)), fun k => ?_⟩
  · simp [aux_sym_6589, AuxNs3443.aux_sym_1133, r, AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11]
  · have a : ∀ x, K.ι ((K.P.L ^ k) v) x = (G.L (Z.g x) ^ k) G.aux_sym_9180 := fun x => by
      induction k with
      | zero => exact congrFun aux_sym_6589 x
      | succ k ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, aux_sym_10696, ih, ContinuousLinearMap.mul_apply]
    simp only [aux_sym_6212, a, aux_sym_6589, aux_sym_283 H.toAuxStruct51 (Z.pos _), integral_const]
theorem aux_decl_21 (H : AuxStruct228) {Z₀ Z : AuxNs6851 n} (K₀ : AuxNs400 G Z₀) (K : AuxNs400 G Z) (Φ : Z₀.M ≃ₜ Z.M) (d : auxDef_11905 Φ) (c : auxDef_3789 Φ) :
    K₀.μ.real Set.univ = K.μ.real Set.univ := by
  obtain ⟨e, he, -⟩ := H.aux_sym_3199 n V G Z K Z₀ K₀ Φ d
  obtain ⟨e', aux_sym_7719, -⟩ := H.aux_sym_3199 n V G Z₀ K₀ Z K Φ.symm ((H.aux_sym_918 n Z₀ Z Φ).1 d).1
  obtain ⟨v, v1, v2, v3⟩ := aux_sym_303 H.toAuxStruct12 K
  obtain ⟨v₀, aux_sym_3055, -, aux_sym_9490⟩ := aux_sym_303 H.toAuxStruct12 K₀
  obtain ⟨k, hk⟩ := nz H.toAuxStruct12.toAuxStruct51 G
  have ev : e v = v₀ := K₀.inj (funext fun x => by
    have := he _ ((H.D1 n Z).1 _ (Z.aux_sym_5811 (Φ x))).1 v (aux_decl_16 Φ (chartAt (E n) (Φ x)) x) (mem_chart_target _ (Φ x))
    rw [(((H.D2 n V G Z₀).1 (K₀.ι (e v)) x).2 _ (d (Φ x)) ⟨trivial, mem_chart_source _ (Φ x)⟩).1, this, v1, aux_sym_3055, AuxNs3443.rep, G.fld_1771, G.fld_1771])
  have := aux_decl_10 ((H.aux_sym_3143 n V G Z).2 K).1.1 ((H.aux_sym_3143 n V G Z₀).2 K₀).1.1 (H.aux_sym_7320 n V G Z K Z₀ K₀ Φ d e e' he aux_sym_7719).1
    (H.aux_sym_2948 n V G Z K Z₀ K₀ Φ d e e' he aux_sym_7719 c) v2 k
  rw [ev, v3, aux_sym_9490] at this
  exact (smul_left_injective ℝ hk this).symm
end aux_sym_7646.aux_sym_8701.aux_sym_3740
