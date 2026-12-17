module
public import Proofs.Measure.MeasurePolyMatrixNeZero2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1811
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

section AuxNs1832
variable (Λ : AuxNs1460 K)

theorem aux_sym_4877 (f : ℕ) : Λ.Q f ≠ 0 := (Λ.aux_lt_lem_1298 f).ne'
theorem aux_lem_21617 (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  simp only [AuxNs1460.Q, pow_add, Nat.cast_mul, mul_comm]
theorem aux_eq_lem_14941 (f : ℕ) (x : aux_sym_6424 M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (aux_sym_4877 Λ f) x
theorem aux_eq_lem_15708 (f : ℕ) (x : aux_sym_6424 M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := inv_smul_smul₀ (aux_sym_4877 Λ f) x

theorem aux_eq_lem_6713 (f e : ℕ) (s : OnePoint K) : Λ.aux_sym_196 (f + e) s = Λ.aux_sym_196 f (Λ.aux_sym_196 e s) := by
  simp [AuxNs1460.aux_sym_196, Function.iterate_add, OnePoint.map_comp]

theorem aux_eq_lem_10693 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.aux_sym_196 (f + e) s) = Λ.aux_sym_196 f s := by
  rw [add_comm, aux_eq_lem_6713, AuxNs1460.aux_eq_lem_7907]

def auxDef_6540 (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.aux_sym_196 f, Function.LeftInverse.injective (Λ.aux_eq_lem_7907
    f)⟩

def aux_sym_5829 (f : ℕ) (x : aux_sym_6424 M) : aux_sym_6424 M := (Λ.Q f)⁻¹ • aux_decl_664 (f * Λ.q ^ f) (Λ.Q f • x)

def aux_sym_6503 (f : ℕ) (w : Fin k → aux_sym_6424 M) (R : ℕ) : Prop := ∀ v, AuxNs2652 (Λ.Q f • w v) R

theorem aux_lem_25212 (f : ℕ) (y : Fin k → aux_sym_6424 M) : aux_sym_6503 Λ f (fun v => aux_sym_5829 Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [aux_sym_5829, aux_eq_lem_14941] using aux_lem_6400 (f * Λ.q ^ f) (Λ.Q f • y v)

variable {Λ} in
theorem aux_sym_6503.lift {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (e : ℕ) : aux_sym_6503 Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [aux_lem_21617, mul_smul]
  exact (h v).smul (Λ.q ^ e)

theorem dist_le_lem_128 (f : ℕ) (x : aux_sym_6424 M) : dist x (aux_sym_5829 Λ f x) ≤ √M.aux_sym_127 / Λ.Q f + dist x (x.aux_decl_133 f) := by
  have hQ := aux_sym_4877 Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [AuxNs1460.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.aux_decl_133 f) _).trans (add_le_add le_rfl ?_)
  rw [aux_sym_5829, aux_decl_664, hc, aux_sym_6440.eq_of_nnreal_lem_516 hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.aux_decl_133 f)]
  rw [aux_sym_10020.aux_sym_9889, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (aux_sym_6440.dist_le_lem_299 one_pos _).trans_eq (one_mul _)

variable [Infinite K]

def aux_sym_1319 (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → aux_sym_6424 M) (R : ℕ) (s : OnePoint K) : aux_sym_6424 M :=
  (Λ.Q f)⁻¹ • auxDef_7108 (nd.trans (auxDef_6540 Λ f)) (fun v => Λ.Q f • w v) R (Λ.aux_sym_196 f s)

def auxDef_8179 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (s : OnePoint K) (f : ℕ) : aux_sym_6424 M :=
  aux_sym_1319 Λ f nd y (f * Λ.q ^ f) s

theorem aux_eq_lem_3758 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (s : OnePoint K) (f : ℕ) :
    auxDef_8179 Λ nd y s f = aux_sym_1319 Λ f nd (fun v => aux_sym_5829 Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [auxDef_8179, aux_sym_1319]
  rw [← aux_eq_lem_12281 _ _ _ _ (aux_sym_10990 _ (fun v => Λ.Q f • aux_sym_5829 Λ f (y v)) _) (aux_eq_zero_lem_91 _ _ _)]
  · rfl
  intro v
  simpa only [aux_sym_10990, aux_sym_5829, aux_eq_lem_14941] using (aux_lem_6400 _ (Λ.Q f • y v)).aux_decl_664

variable {Λ} in
theorem dist_sum_le_lem_24 {f R R' : ℕ} {w w' : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (h' : aux_sym_6503 Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (aux_sym_1319 Λ f nd w R s) (aux_sym_1319 Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [aux_sym_1319]
  rw [aux_sym_10020.aux_sym_9889, NNReal.coe_inv]
  grw [dist_sum_le_lem_10]
  apply le_of_eq
  simp only [Finset.mul_sum, (h _).aux_decl_664, (h' _).aux_decl_664, aux_sym_10020.aux_sym_9889, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (aux_sym_4877 Λ f)), one_mul]
end AuxNs1832

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => AuxNs1460.aux_decl_111 K p

omit [Infinite K] in
theorem nnreal_eq_lem_26 (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [AuxNs1460.Q, AuxNs1460.aux_decl_111]

omit [Infinite K] in
theorem tendsto_filter_lem_15 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [nnreal_eq_lem_26, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_nhds_lem_99 (x : aux_sym_6424 M) : Tendsto (fun f => aux_sym_5829 Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => (dist_comm _ _).trans_le (dist_le_lem_128 _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.aux_sym_127)).div_atTop (tendsto_filter_lem_15 (K := K) p)
    |>.add (aux_sym_6440.tendsto_nhds_lem_263 x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → aux_sym_6424 M) (s : OnePoint K)
variable {p}

theorem aux_eq_lem_8126 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (e : ℕ) :
    aux_sym_1319 Λ (f + e) nd w (p ^ e * R) s = aux_sym_1319 Λ f nd w R s := by
  have hQ : (Λ).Q e = (p : ℝ≥0) ^ e := nnreal_eq_lem_26 p e
  simp only [aux_sym_1319]
  rw [nnreal_eq_lem_31 (p := p) (e := e) (nd := nd.trans (auxDef_6540 Λ f)) (y := fun v => (Λ).Q f • w v) (R := R)
      (aux_sym_3183 := nd.trans (auxDef_6540 Λ (f + e))) (h := fun v => (aux_eq_lem_10693 _ f e (nd v)).symm),
    aux_eq_lem_10693, aux_lem_21617, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (aux_sym_4877 _ e),
    mul_one]
  intro v
  rw [(h v).aux_decl_664, aux_lem_21617, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).aux_decl_664

theorem dist_sum_le_lem_15 {f f' R R' : ℕ} {w w' : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (h' : aux_sym_6503 Λ f' w' R') :
    dist (aux_sym_1319 Λ f nd w R s) (aux_sym_1319 Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← aux_eq_lem_8126 nd s h f', ← aux_eq_lem_8126 nd s h' f, add_comm f' f]
  exact dist_sum_le_lem_24 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_sum_le_lem_3 (f f' : ℕ) :
    dist (auxDef_8179 Λ nd y s f) (auxDef_8179 Λ nd y' s f') ≤ ∑ v, dist (aux_sym_5829 Λ f (y v)) (aux_sym_5829 Λ f' (y' v)) := by
  rw [aux_eq_lem_3758, aux_eq_lem_3758]
  exact dist_sum_le_lem_15 nd s (aux_lem_25212 _ f y) (aux_lem_25212 _ f' y')

theorem aux_lem_25301 : CauchySeq (auxDef_8179 Λ nd y s) := by
  have hu := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_iff_dist_tendsto_zero.1 (tendsto_nhds_lem_99 p (y v))
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn => (dist_sum_le_lem_3 nd y y s n N).trans_lt ?_⟩
  refine (Finset.sum_le_sum fun v _ => dist_triangle_right _ _ (y v)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

variable (p) in
def filterDef_3 : aux_sym_6424 M :=
  haveI : Nonempty (aux_sym_6424 M) := ⟨0⟩
  limUnder atTop (auxDef_8179 Λ nd y s)

variable (p) in
theorem tendsto_nhds_lem_207 : Tendsto (auxDef_8179 Λ nd y s) atTop (𝓝 (filterDef_3 p nd y s)) :=
  (aux_lem_25301 nd y s).tendsto_limUnder

theorem dist_sum_le_lem_28 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) :
    dist (filterDef_3 p nd y s) (aux_sym_1319 Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) := by
  refine le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_207 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_nhds_lem_99 p (y v)).dist tendsto_const_nhds) fun g => ?_
  rw [aux_eq_lem_3758]
  exact dist_sum_le_lem_15 nd s (aux_lem_25212 _ g y) h

theorem aux_eq_lem_12847 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w
    R) : filterDef_3 p nd w s = aux_sym_1319 Λ f nd w R s :=
  dist_le_zero.1 ((dist_sum_le_lem_28 nd w s h).trans_eq (by simp))

variable (p)

theorem dist_sum_le_lem_36 : dist (filterDef_3 p nd y s) (filterDef_3 p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_207 p nd y s).dist (tendsto_nhds_lem_207 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_nhds_lem_99 p (y v)).dist (tendsto_nhds_lem_99 p (y' v)))
    fun f => dist_sum_le_lem_3 nd y y' s f f

theorem tendsto_nhds_of_filter_lem_12 {α : Type*} {l : Filter α} {w : α → Fin k → aux_sym_6424 M} {y : Fin k → aux_sym_6424 M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => filterDef_3 p nd (w n) s) l (𝓝 (filterDef_3 p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_sum_le_lem_36 p nd (w n) y s) ?_
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end aux_sym_4249.aux_sym_1256.AuxNs1811
