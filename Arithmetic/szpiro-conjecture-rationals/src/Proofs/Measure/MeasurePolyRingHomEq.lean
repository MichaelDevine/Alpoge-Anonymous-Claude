module

public import Proofs.Measure.MeasurePolyPrimeNeZero
import Proofs.Measure.MeasureIntegrableIntegralDefs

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

theorem aux_eq_lem_1419 {R : ℕ} (h : ∀ v, AuxNs2652 (y v) R) : filterDef_3 p nd y s = auxDef_7108 nd y R s := by
  have aux_sym_9284 : (Λ).Q 0 = 1 := by rw [nnreal_eq_lem_26, pow_zero]
  rw [aux_eq_lem_12847 (p := p) (f := 0) (R := R) nd s (by simpa [aux_sym_6503, aux_sym_9284] using h), aux_sym_1319, aux_sym_9284, inv_one, one_smul,
    AuxNs1460.aux_eq_lem_237]
  exact aux_eq_lem_15247 _ _ _ _ (.refl _) (fun v => AuxNs1460.aux_eq_lem_237 _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem aux_eq_lem_16645 {aux_sym_3183 : Fin k' ↪ OnePoint K} {y' : Fin k' → aux_sym_6424 M} (e : Fin k ↪ Fin k') (hn : ∀ v, aux_sym_3183 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : filterDef_3 p aux_sym_3183 y' s = filterDef_3 p nd y s := by
  have level : auxDef_8179 Λ aux_sym_3183 y' s = auxDef_8179 Λ nd y s := funext fun f => congrArg _ <|
    aux_eq_lem_15247 _ _ _ _ e (fun v => congrArg ((Λ).aux_sym_196 f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, aux_sym_10020.eq_zero_of_nnreal_lem]
  rw [filterDef_3, level, filterDef_3]

theorem sum_le_lem_398 (u : aux_sym_6424 M) : ∑ v, aux_sym_6129 (y v) u ≤ aux_sym_6129 (filterDef_3 p nd y s) u := by
  have cont : Continuous fun x : aux_sym_6424 M => aux_sym_6129 x u := continuous_lem_125.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendsto_nhds_lem_99 p (y v)))
    ((cont.tendsto _).comp (tendsto_nhds_lem_207 p nd y s)) fun f => ?_
  simp only [Function.comp_apply, aux_sym_5829, auxDef_8179, aux_sym_1319, aux_sym_1725, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_lem_376 ..) (by positivity)

theorem sum_eq_lem_700 : (filterDef_3 p nd y s).aux_sym_181 = ∑ v, (y v).aux_sym_181 := by
  refine tendsto_nhds_unique ((aux_sym_6440.continuous_lem_94.tendsto _).comp (tendsto_nhds_lem_207 p nd y s))
    ((tendsto_finsetSum _ fun v _ => (aux_sym_6440.continuous_lem_94.tendsto _).comp (tendsto_nhds_lem_99 p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, aux_sym_5829, auxDef_8179, aux_sym_1319, aux_sym_6440.aux_sym_1080, sum_eq_lem_110, Finset.mul_sum]

theorem aux_eq_lem_10761 (s' : OnePoint K) : (filterDef_3 p nd y s).aux_decl_3 = (filterDef_3 p nd y s').aux_decl_3 :=
  aux_sym_6440.eq_of_tendsto_nhds_lem_11 (tendsto_nhds_lem_207 p nd y s) (tendsto_nhds_lem_207 p nd y s') fun f a => by
    simp only [auxDef_8179, aux_sym_1319, aux_sym_6440.aux_sym_10291 (inv_ne_zero (aux_sym_4877 Λ f))]
    exact aux_eq_lem_5141 ..

theorem aux_le_lem_9121 (h : ∀ v, y v ≤ y' v) : filterDef_3 p nd y s ≤ filterDef_3 p nd y' s :=
  aux_sym_6440.aux_sym_320.mem_of_tendsto ((tendsto_nhds_lem_207 p nd y s).prodMk_nhds (tendsto_nhds_lem_207 p nd y' s))
    (.of_forall fun _ => aux_sym_6440.le_of_nnreal_lem_161 _ (aux_le_lem_4426 _ _ _ _ _ fun v => aux_sym_6440.le_of_nnreal_lem_161 _ (h v)))

theorem sum_eq_lem_870 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (q : Fin k → ℤ) :
    filterDef_3 p nd (fun v => (w v).aux_sym_366 (q v / (Λ).Q f)) s = (filterDef_3 p nd w s).aux_sym_366 (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (aux_sym_4877 Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).aux_sym_366 (q v / (Λ).Q f) = ((Λ).Q f • w v).aux_sym_366 (q v) := fun v => by
    rw [aux_sym_6440.eq_of_nnreal_lem_78 (aux_sym_4877 Λ f), mul_div_cancel₀ _ ne]
  have aux_sym_7090 : aux_sym_6503 Λ f (fun v => (w v).aux_sym_366 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).aux_sym_366 (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [aux_eq_lem_12847 nd s aux_sym_7090, aux_eq_lem_12847 nd s h, aux_sym_1319, aux_sym_1319, sum_eq_lem_53 _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(aux_sym_7090 v).aux_decl_664, (h v).aux_decl_664, scale], aux_sym_6440.eq_of_nnreal_lem_78 (inv_ne_zero (aux_sym_4877 Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem tendsto_nhds_lem_49 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem sum_eq_lem_380 (c : Fin k → ℝ) :
    filterDef_3 p nd (fun v => (y v).aux_sym_366 (c v)) s = (filterDef_3 p nd y s).aux_sym_366 (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (tendsto_nhds_lem_49 (c v)).comp (tendsto_filter_lem_15 p)
  refine tendsto_nhds_unique
    (tendsto_nhds_of_filter_lem_12 p nd s fun v => aux_sym_6440.tendsto_nhds_of_filter_lem_10 (tendsto_nhds_lem_99 p (y v)) (lim v))
    ((aux_sym_6440.tendsto_nhds_of_filter_lem_10 (tendsto_nhds_of_filter_lem_12 p nd s fun v => tendsto_nhds_lem_99 p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (sum_eq_lem_870 p nd s (aux_lem_25212 Λ f y) _).symm

theorem aux_eq_lem_12717 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → aux_sym_6424 M) : filterDef_3 p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (tendsto_nhds_lem_207 p nd y s) (((continuous_lem_69.tendsto (y 0, y 1)).comp
    ((tendsto_nhds_lem_99 p (y 0)).prodMk_nhds (tendsto_nhds_lem_99 p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, aux_sym_5829, auxDef_8179, aux_sym_1319, aux_eq_lem_7169, aux_sym_7451]

theorem aux_eq_lem_12139 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → aux_sym_6424 M) : filterDef_3 p nd y s = y 0 :=
  tendsto_nhds_unique (tendsto_nhds_lem_207 p nd y s) ((tendsto_nhds_lem_99 p (y 0)).congr fun f => by
    simp only [aux_sym_5829, auxDef_8179, aux_sym_1319, aux_eq_lem_14503])

theorem aux_eq_zero_lem_1996 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → aux_sym_6424 M) : filterDef_3 p nd y s = 0 := by
  rw [aux_eq_lem_1419 p nd y s (R := 0) (fun v => v.elim0), aux_eq_zero_lem_465]

theorem aux_eq_lem_7763 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (e : ℕ) :
    filterDef_3 p (nd.trans (auxDef_6540 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).aux_sym_196 e s) = (Λ).Q e • filterDef_3 p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, aux_lem_21617]
  have aux_sym_7090 : aux_sym_6503 Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [aux_eq_lem_12847 _ _ aux_sym_7090, aux_eq_lem_12847 nd s h, ← aux_eq_lem_8126 nd s h e, aux_sym_1319, aux_sym_1319, aux_lem_21617, mul_inv, mul_smul, aux_eq_lem_14941,
    ← aux_eq_lem_6713]
  exact congrArg _ (aux_eq_lem_15247 _ _ _ _ (.refl _) (fun v => (aux_eq_lem_6713 Λ f e _).symm)
    (fun v => (scale v).trans (by rw [aux_lem_21617])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem aux_eq_lem_16330 (e : ℕ) :
    filterDef_3 p (nd.trans (auxDef_6540 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).aux_sym_196 e s) = (Λ).Q e • filterDef_3 p nd y s := by
  have cont : Continuous fun x : aux_sym_6424 M => (Λ).Q e • x :=
    aux_sym_10020.continuous_lem_7.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendsto_nhds_of_filter_lem_12 p _ _ fun v => (cont.tendsto _).comp (tendsto_nhds_lem_99 p (y v)))
    (((cont.tendsto _).comp (tendsto_nhds_of_filter_lem_12 p nd s fun v => tendsto_nhds_lem_99 p (y v))).congr fun f =>
      (aux_eq_lem_7763 p nd s (aux_lem_25212 Λ f y) e).symm)

omit [Infinite K] in
theorem ring_hom_eq_lem_49 (f : ℕ) : (Λ).aux_sym_196 f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [AuxNs1460.aux_sym_196, RingHom.coe_pow]
  rfl

theorem aux_eq_lem_14796 [DecidableEq K] (γ : GL (Fin 2) K) {aux_sym_3183 : Fin k ↪ OnePoint K} (h : ∀ v, aux_sym_3183 v = γ • nd v) :
    filterDef_3 p aux_sym_3183 y (γ • s) = filterDef_3 p nd y s := by
  have level : auxDef_8179 Λ aux_sym_3183 y (γ • s) = auxDef_8179 Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).aux_sym_196 f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).aux_sym_196 f t := fun t => by
      rw [ring_hom_eq_lem_49, OnePoint.map_smul]
    rw [auxDef_8179, auxDef_8179, aux_sym_1319, aux_sym_1319, root, aux_eq_lem_4303 (nd.trans (auxDef_6540 Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).aux_sym_196 f) (h v)).trans (root _)]
  rw [filterDef_3, level, filterDef_3]

theorem aux_eq_lem_9474 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    filterDef_3 p nd (fun v => aux_sym_3844.aux_decl_926 φ hφ (y v)) s = aux_sym_3844.aux_decl_926 φ hφ (filterDef_3 p nd y s) := by
  refine tendsto_nhds_unique (tendsto_nhds_lem_207 p nd _ s)
    ((((aux_sym_3844.aux_lem_16599 φ hφ).continuous.tendsto _).comp (tendsto_nhds_lem_207 p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, auxDef_8179, aux_sym_1319, aux_sym_3844.aux_sym_10195, ← aux_eq_lem_12128]

end aux_sym_4249.aux_sym_1256.AuxNs1811
