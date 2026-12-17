module
public import Proofs.Measure.MeasurePolyPrimeNeZero2
import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1811
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => AuxNs1460.aux_decl_111 K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → aux_sym_6424 M) (s : OnePoint K)

private theorem aux_lem_22724 (f : ℕ) : auxDef_8179 Λ nd y s f =
    ((Λ).Q f)⁻¹ • auxDef_7108 (nd.trans (auxDef_6540 Λ f)) (fun v => (Λ).Q f • y v) (f * (Λ).q ^ f) ((Λ).aux_sym_196 f s) := rfl

private theorem eq_of_tendsto_nhds_lem_13 {x : aux_sym_6424 M} (h : Tendsto (auxDef_8179 Λ nd y s) atTop (𝓝 x)) : filterDef_3 p nd y s = x :=
  tendsto_nhds_unique (tendsto_nhds_lem_207 p nd y s) h

theorem aux_eq_lem_1419 {R : ℕ} (h : ∀ v, AuxNs2652 (y v) R) : filterDef_3 p nd y s = auxDef_7108 nd y R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [AuxNs1460.Q]
  have hr : ∀ t, (Λ).aux_sym_196 0 t = t := fun t => by simp [AuxNs1460.aux_sym_196]
  rw [aux_eq_lem_12847 nd s (f := 0) fun v => by rw [hQ, one_smul]; exact h v]
  simp only [aux_sym_1319, hQ, hr, inv_one, one_smul, show nd.trans (auxDef_6540 Λ 0) = nd from Function.Embedding.ext fun v => hr _]

theorem aux_eq_lem_16645 {aux_sym_3183 : Fin k' ↪ OnePoint K} {y' : Fin k' → aux_sym_6424 M} (e : Fin k ↪ Fin k') (hn : ∀ v, aux_sym_3183 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : filterDef_3 p aux_sym_3183 y' s = filterDef_3 p nd y s := by
  refine eq_of_tendsto_nhds_lem_13 p aux_sym_3183 y' s ((tendsto_nhds_lem_207 p nd y s).congr fun f => ?_)
  rw [aux_lem_22724, aux_lem_22724, aux_eq_lem_15247 (nd.trans (auxDef_6540 Λ f)) (fun v => (Λ).Q f • y v) _ _ e
    (y' := fun v => (Λ).Q f • y' v) (fun v => by simp [hn]) (fun v => by simp [hy]) fun w hw => by simp [h0 w hw]]

theorem sum_le_lem_398 (u : aux_sym_6424 M) : ∑ v, aux_sym_6129 (y v) u ≤ aux_sym_6129 (filterDef_3 p nd y s) u := by
  have hip : ∀ {x : ℕ → aux_sym_6424 M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => aux_sym_6129 (x f) u) atTop (𝓝 (aux_sym_6129 x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((aux_sym_10020.continuous_lem_125 (X := aux_sym_6424 M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (tendsto_nhds_lem_99 p (y v)))
    (hip (tendsto_nhds_lem_207 p nd y s)) fun f => ?_
  simp only [aux_lem_22724, aux_sym_5829, aux_sym_1725, ← Finset.mul_sum]
  gcongr
  exact sum_le_lem_376 _ _ _ _ u

theorem sum_eq_lem_700 : (filterDef_3 p nd y s).aux_sym_181 = ∑ v, (y v).aux_sym_181 := by
  refine tendsto_nhds_unique ((aux_sym_6440.continuous_lem_94.tendsto _).comp (tendsto_nhds_lem_207 p nd y s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (aux_sym_6440.continuous_lem_94.tendsto _).comp (tendsto_nhds_lem_99 p (y v))).congr fun f => ?_
  simp only [Function.comp_apply, aux_lem_22724, aux_sym_5829, aux_sym_6440.aux_sym_1080, sum_eq_lem_110, Finset.mul_sum]

theorem aux_eq_lem_10761 (s' : OnePoint K) : (filterDef_3 p nd y s).aux_decl_3 = (filterDef_3 p nd y s').aux_decl_3 :=
  aux_sym_6440.eq_of_tendsto_nhds_lem_11 (tendsto_nhds_lem_207 p nd y s) (tendsto_nhds_lem_207 p nd y s') fun f a => by
    rw [aux_lem_22724, aux_lem_22724, aux_sym_6440.aux_sym_10291 (inv_ne_zero (aux_sym_4877 _ f)), aux_sym_6440.aux_sym_10291 (inv_ne_zero (aux_sym_4877 _ f)),
      aux_eq_lem_5141]

theorem aux_le_lem_9121 (h : ∀ v, y v ≤ y' v) : filterDef_3 p nd y s ≤ filterDef_3 p nd y' s :=
  aux_sym_6440.aux_sym_320.mem_of_tendsto ((tendsto_nhds_lem_207 p nd y s).prodMk_nhds (tendsto_nhds_lem_207 p nd y' s)) <|
    .of_forall fun f => by
      simp only [Set.mem_ofPred_eq, aux_lem_22724]
      exact aux_sym_6440.le_of_nnreal_lem_161 _ (aux_le_lem_4426 _ _ _ _ _ fun v => aux_sym_6440.le_of_nnreal_lem_161 _ (h v))

omit [Infinite K] in
private theorem aux_eq_lem_8400 {x : aux_sym_6424 M} {R R' : ℕ} (h : AuxNs2652 x R) (hR : R ≤ R') : aux_decl_664 R' x = x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, NNReal.coe_natCast, sub_zero, div_one, one_mul, zero_add]
  rw [h.1 a]
  split_ifs with h1 h2
  · have : (R : ℝ) ≤ R' := mod_cast hR
    exact (top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith)))).symm
  · rfl
  · have : (R' : ℤ) < ⌈a⌉ := by exact_mod_cast not_le.1 h2
    exact (le_bot_iff.1 ((x.anti (by exact_mod_cast (by omega : (R : ℤ) + 1 ≤ ⌈a⌉))).trans h.2.2.le)).symm

omit [Infinite K] in
private theorem aux_lem_21366 {x : aux_sym_6424 M} {R R' : ℕ} (h : AuxNs2652 x R) (q : ℤ) (hR : R + q.natAbs ≤ R') :
    AuxNs2652 (x.aux_sym_366 q) R' := by
  have hq : (R : ℝ) + |(q : ℝ)| ≤ R' := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [aux_sym_6440.aux_sym_3903]
  · rw [h.1, Int.ceil_sub_intCast, Int.cast_sub]
  · exact top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith [neg_abs_le (q : ℝ)])))
  · exact le_bot_iff.1 ((x.anti (by linarith [le_abs_self (q : ℝ)])).trans h.2.2.le)

theorem sum_eq_lem_870 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (q : Fin k → ℤ) :
    filterDef_3 p nd (fun v => (w v).aux_sym_366 (q v / (Λ).Q f)) s = (filterDef_3 p nd w s).aux_sym_366 (∑ v, q v / (Λ).Q f) := by
  have hQ := aux_sym_4877 Λ f
  have sh : ∀ v, (Λ).Q f • (w v).aux_sym_366 (q v / (Λ).Q f) = ((Λ).Q f • w v).aux_sym_366 (q v) := fun v => by
    rw [aux_sym_6440.eq_of_nnreal_lem_78 hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, AuxNs2652 ((Λ).Q f • (w v).aux_sym_366 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact aux_lem_21366 (h v) _
      (by simpa using Finset.single_le_sum (fun v _ => (q v).natAbs.zero_le) (Finset.mem_univ v))
  have key := sum_eq_lem_53 (nd.trans (auxDef_6540 Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).aux_sym_366 (q v / (Λ).Q f)) R _ ((Λ).aux_sym_196 f s) q fun v => by
      rw [aux_eq_lem_8400 (h v) le_rfl, aux_eq_lem_8400 (hl v) le_rfl, sh]
  rw [aux_eq_lem_12847 nd s h, aux_eq_lem_12847 nd s (w := fun v => (w v).aux_sym_366 _) hl, aux_sym_1319, aux_sym_1319, key,
    aux_sym_6440.eq_of_nnreal_lem_78 (inv_ne_zero hQ)]
  simp [Finset.mul_sum, div_eq_inv_mul]

private theorem tendsto_nhds_lem_49 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have A : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    exact Int.floor_le _

theorem sum_eq_lem_380 (c : Fin k → ℝ) :
    filterDef_3 p nd (fun v => (y v).aux_sym_366 (c v)) s = (filterDef_3 p nd y s).aux_sym_366 (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (tendsto_nhds_lem_49 (c v)).comp (tendsto_filter_lem_15 p)
  refine tendsto_nhds_unique (tendsto_nhds_of_filter_lem_12 p nd s fun v => aux_sym_6440.tendsto_nhds_of_filter_lem_10 (tendsto_nhds_lem_99 p (y v)) (hc v)) ?_
  refine (aux_sym_6440.tendsto_nhds_of_filter_lem_10 (tendsto_nhds_of_filter_lem_12 p nd s fun v => tendsto_nhds_lem_99 p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (sum_eq_lem_870 p nd s (aux_lem_25212 _ f y) _).symm

theorem aux_eq_lem_12717 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → aux_sym_6424 M) : filterDef_3 p nd y s = y 0 ⊞₂ y 1 :=
  eq_of_tendsto_nhds_lem_13 p nd y s <| ((continuous_lem_69.tendsto _).comp
    ((tendsto_nhds_lem_99 p (y 0)).prodMk_nhds (tendsto_nhds_lem_99 p (y 1)))).congr fun f => by
      simp only [Function.comp_apply, aux_lem_22724, aux_eq_lem_7169, aux_sym_7451, aux_sym_5829]

theorem aux_eq_lem_12139 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → aux_sym_6424 M) : filterDef_3 p nd y s = y 0 :=
  eq_of_tendsto_nhds_lem_13 p nd y s <| (tendsto_nhds_lem_99 p (y 0)).congr fun f => by rw [aux_lem_22724, aux_eq_lem_14503]; rfl

theorem aux_eq_zero_lem_1996 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → aux_sym_6424 M) : filterDef_3 p nd y s = 0 :=
  eq_of_tendsto_nhds_lem_13 p nd y s <| tendsto_const_nhds.congr fun f => by rw [aux_lem_22724, aux_eq_zero_lem_465, aux_sym_10020.eq_zero_of_nnreal_lem]

theorem aux_eq_lem_7763 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (e : ℕ) :
    filterDef_3 p (nd.trans (auxDef_6540 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).aux_sym_196 e s) = (Λ).Q e • filterDef_3 p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, aux_lem_21617, mul_comm]
  have hnd : (nd.trans (auxDef_6540 Λ e)).trans (auxDef_6540 Λ f) = nd.trans (auxDef_6540 Λ (f + e)) :=
    Function.Embedding.ext fun v => (aux_eq_lem_6713 _ f e _).symm
  rw [aux_eq_lem_12847 _ _ (R := p ^ e * R) fun v => by rw [hQ]; exact h.lift e v, aux_eq_lem_12847 nd s h,
    ← aux_eq_lem_8126 nd s h e]
  simp only [aux_sym_1319, hQ, hnd, ← aux_eq_lem_6713, smul_smul, aux_lem_21617, mul_inv, ← mul_assoc, mul_inv_cancel₀ (aux_sym_4877 _ e), one_mul]

theorem aux_eq_lem_16330 (e : ℕ) :
    filterDef_3 p (nd.trans (auxDef_6540 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).aux_sym_196 e s) = (Λ).Q e • filterDef_3 p nd y s := by
  have hs : ∀ {x : ℕ → aux_sym_6424 M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (aux_sym_10020.continuous_lem_7.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (tendsto_nhds_of_filter_lem_12 p _ _ fun v => hs (tendsto_nhds_lem_99 p (y v))) ?_
  exact (hs (tendsto_nhds_of_filter_lem_12 p nd s fun v => tendsto_nhds_lem_99 p (y v))).congr fun f =>
    (aux_eq_lem_7763 p nd s (aux_lem_25212 _ f y) e).symm

omit [Infinite K] in
theorem ring_hom_eq_lem_49 (f : ℕ) : (Λ).aux_sym_196 f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := rfl

theorem aux_eq_lem_14796 [DecidableEq K] (γ : GL (Fin 2) K) {aux_sym_3183 : Fin k ↪ OnePoint K} (h : ∀ v, aux_sym_3183 v = γ • nd v) :
    filterDef_3 p aux_sym_3183 y (γ • s) = filterDef_3 p nd y s := by
  have hr : ∀ f t, (Λ).aux_sym_196 f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).aux_sym_196 f t := fun f t => by
    rw [ring_hom_eq_lem_49, OnePoint.map_smul]
  refine eq_of_tendsto_nhds_lem_13 p aux_sym_3183 y (γ • s) ((tendsto_nhds_lem_207 p nd y s).congr fun f => ?_)
  rw [aux_lem_22724, aux_lem_22724, hr, aux_eq_lem_4303 (nd.trans (auxDef_6540 Λ f)) _ _ _ _ (aux_sym_3183 := aux_sym_3183.trans (auxDef_6540 Λ f)) fun v => by
    change (Λ).aux_sym_196 f (aux_sym_3183 v) = _ • (Λ).aux_sym_196 f (nd v); rw [h, hr]]

theorem aux_eq_lem_9474 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    filterDef_3 p nd (fun v => aux_sym_3844.aux_decl_926 φ hφ (y v)) s = aux_sym_3844.aux_decl_926 φ hφ (filterDef_3 p nd y s) :=
  eq_of_tendsto_nhds_lem_13 p nd _ s <| ((aux_sym_3844.aux_lem_16599 φ hφ).continuous.tendsto _ |>.comp (tendsto_nhds_lem_207 p nd y s)).congr
    fun f => by simp only [Function.comp_apply, aux_lem_22724, aux_sym_3844.aux_sym_10195, ← aux_eq_lem_12128]

end aux_sym_4249.aux_sym_1256.AuxNs1811
