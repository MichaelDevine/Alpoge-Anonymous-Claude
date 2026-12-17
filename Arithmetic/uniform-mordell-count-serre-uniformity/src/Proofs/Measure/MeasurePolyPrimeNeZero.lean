module

public import Proofs.Measure.MeasurePolyMatrixNe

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
theorem aux_lem_21617 (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [AuxNs1460.Q, pow_add, mul_comm]
theorem aux_eq_lem_14941 (f : ℕ) (x : aux_sym_6424 M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (aux_sym_4877 Λ f), one_smul]
theorem aux_eq_lem_15708 (f : ℕ) (x : aux_sym_6424 M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (aux_sym_4877 Λ f), one_smul]

theorem aux_eq_lem_6713 (f e : ℕ) (s : OnePoint K) : Λ.aux_sym_196 (f + e) s = Λ.aux_sym_196 f (Λ.aux_sym_196 e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem aux_eq_lem_10693 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.aux_sym_196 (f + e) s) = Λ.aux_sym_196 f s := by
  rw [add_comm, aux_eq_lem_6713, Λ.aux_eq_lem_7907]

def auxDef_6540 (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.aux_sym_196 f, Function.LeftInverse.injective (Λ.aux_eq_lem_7907 f)⟩

def aux_sym_5829 (f : ℕ) (x : aux_sym_6424 M) : aux_sym_6424 M := (Λ.Q f)⁻¹ • aux_decl_664 (f * Λ.q ^ f) (Λ.Q f • x)

def aux_sym_6503 (f : ℕ) (w : Fin k → aux_sym_6424 M) (R : ℕ) : Prop := ∀ v, AuxNs2652 (Λ.Q f • w v) R

theorem aux_lem_25212 (f : ℕ) (y : Fin k → aux_sym_6424 M) : aux_sym_6503 Λ f (fun v => aux_sym_5829 Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [aux_sym_5829, aux_eq_lem_14941]
  exact aux_lem_6400 _ _

variable {Λ} in
theorem aux_sym_6503.lift {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (e : ℕ) : aux_sym_6503 Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [aux_lem_21617, mul_smul]
    exact (h v).smul _

theorem dist_le_lem_128 (f : ℕ) (x : aux_sym_6424 M) : dist x (aux_sym_5829 Λ f x) ≤ √M.aux_sym_127 / Λ.Q f + dist x (x.aux_decl_133 f) := by
  have clip : (Λ.Q f • x).aux_decl_133 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.aux_decl_133 f := by
    rw [← aux_sym_6440.eq_of_nnreal_lem_516 (aux_sym_4877 Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.aux_decl_133 f) (aux_sym_5829 Λ f x) ≤ √M.aux_sym_127 / Λ.Q f := by
    rw [← aux_eq_lem_15708 Λ f (x.aux_decl_133 f), aux_sym_5829, aux_sym_10020.dist_eq_of_nnreal_lem, aux_decl_664, clip, NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((aux_sym_6440.dist_le_lem_299 one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.aux_decl_133 f) (aux_sym_5829 Λ f x)]

variable [Infinite K]

def aux_sym_1319 (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → aux_sym_6424 M) (R : ℕ) (s : OnePoint K) : aux_sym_6424 M :=
  (Λ.Q f)⁻¹ • auxDef_7108 (nd.trans (auxDef_6540 Λ f)) (fun v => Λ.Q f • w v) R (Λ.aux_sym_196 f s)

def auxDef_8179 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (s : OnePoint K) (f : ℕ) : aux_sym_6424 M :=
  aux_sym_1319 Λ f nd y (f * Λ.q ^ f) s

theorem aux_eq_lem_3758 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (s : OnePoint K) (f : ℕ) :
    auxDef_8179 Λ nd y s f = aux_sym_1319 Λ f nd (fun v => aux_sym_5829 Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [auxDef_8179, aux_sym_1319, aux_sym_1319, auxDef_7108, aux_eq_lem_12281 _ _ _ _ _ (aux_eq_zero_lem_91 _ _ _) fun v => ?_]
  rw [aux_sym_5829, aux_eq_lem_14941, (aux_lem_6400 _ _).aux_decl_664]
  rfl

variable {Λ} in
theorem dist_sum_le_lem_24 {f R R' : ℕ} {w w' : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (h' : aux_sym_6503 Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (aux_sym_1319 Λ f nd w R s) (aux_sym_1319 Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [aux_sym_1319, aux_sym_1319, aux_sym_10020.dist_eq_of_nnreal_lem]
  refine (mul_le_mul_of_nonneg_left (dist_sum_le_lem_10 ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).aux_decl_664, (h' v).aux_decl_664, ← aux_sym_10020.dist_eq_of_nnreal_lem, aux_eq_lem_15708, aux_eq_lem_15708]
end AuxNs1832

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => AuxNs1460.aux_decl_111 K p

omit [Infinite K] in
theorem nnreal_eq_lem_26 (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem tendsto_filter_lem_15 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [nnreal_eq_lem_26, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_nhds_lem_99 (x : aux_sym_6424 M) : Tendsto (fun f => aux_sym_5829 Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (dist_le_lem_128 Λ f x)) ?_)
  simpa using ((tendsto_filter_lem_15 (K := K) p).const_div_atTop √M.aux_sym_127).add (aux_sym_6440.tendsto_nhds_lem_263 x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → aux_sym_6424 M) (s : OnePoint K)
variable {p}

theorem aux_eq_lem_8126 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (e : ℕ) :
    aux_sym_1319 Λ (f + e) nd w (p ^ e * R) s = aux_sym_1319 Λ f nd w R s := by
  rw [aux_sym_1319, aux_sym_1319, nnreal_eq_lem_31 (nd.trans (auxDef_6540 Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (aux_sym_3183 := nd.trans (auxDef_6540 Λ (f + e))) (fun v => (aux_eq_lem_10693 Λ f e _).symm) fun v => ?_, aux_eq_lem_10693,
    ← nnreal_eq_lem_26 (K := K), aux_lem_21617, mul_inv_rev, mul_smul, aux_eq_lem_15708]
  rw [(h v).aux_decl_664, ← nnreal_eq_lem_26 (K := K), ← mul_smul, ← aux_lem_21617]
  exact (h.lift e v).aux_decl_664

theorem dist_sum_le_lem_15 {f f' R R' : ℕ} {w w' : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) (h' : aux_sym_6503 Λ f' w' R') :
    dist (aux_sym_1319 Λ f nd w R s) (aux_sym_1319 Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← aux_eq_lem_8126 nd s h f', ← aux_eq_lem_8126 nd s h' f, add_comm f' f]
  exact dist_sum_le_lem_24 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_sum_le_lem_3 (f f' : ℕ) :
    dist (auxDef_8179 Λ nd y s f) (auxDef_8179 Λ nd y' s f') ≤ ∑ v, dist (aux_sym_5829 Λ f (y v)) (aux_sym_5829 Λ f' (y' v)) := by
  rw [aux_eq_lem_3758, aux_eq_lem_3758]
  exact dist_sum_le_lem_15 nd s (aux_lem_25212 Λ f y) (aux_lem_25212 Λ f' y')

theorem aux_lem_25301 : CauchySeq (auxDef_8179 Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_sum_le_lem_3 nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((tendsto_nhds_lem_99 p (y v)).comp tendsto_fst).dist ((tendsto_nhds_lem_99 p (y v)).comp tendsto_snd)

variable (p) in
def filterDef_3 : aux_sym_6424 M :=
  haveI : Nonempty (aux_sym_6424 M) := ⟨0⟩
  limUnder atTop (auxDef_8179 Λ nd y s)

variable (p) in
theorem tendsto_nhds_lem_207 : Tendsto (auxDef_8179 Λ nd y s) atTop (𝓝 (filterDef_3 p nd y s)) :=
  haveI := aux_sym_6440.aux_lem_277 (L := AuxNs420 M)
  (aux_lem_25301 nd y s).tendsto_limUnder

theorem dist_sum_le_lem_28 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) :
    dist (filterDef_3 p nd y s) (aux_sym_1319 Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_207 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_nhds_lem_99 p (y v)).dist tendsto_const_nhds) fun n => by
      rw [aux_eq_lem_3758]
      exact dist_sum_le_lem_15 nd s (aux_lem_25212 Λ n y) h

theorem aux_eq_lem_12847 {f R : ℕ} {w : Fin k → aux_sym_6424 M} (h : aux_sym_6503 Λ f w R) : filterDef_3 p nd w s = aux_sym_1319 Λ f nd w R s :=
  dist_le_zero.1 (by simpa using dist_sum_le_lem_28 nd w s h)

variable (p)

theorem dist_sum_le_lem_36 : dist (filterDef_3 p nd y s) (filterDef_3 p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_207 p nd y s).dist (tendsto_nhds_lem_207 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_nhds_lem_99 p (y v)).dist (tendsto_nhds_lem_99 p (y' v))) fun n =>
      dist_sum_le_lem_3 nd y y' s n n

theorem tendsto_nhds_of_filter_lem_12 {α : Type*} {l : Filter α} {w : α → Fin k → aux_sym_6424 M} {y : Fin k → aux_sym_6424 M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => filterDef_3 p nd (w n) s) l (𝓝 (filterDef_3 p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_sum_le_lem_36 p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end aux_sym_4249.aux_sym_1256.AuxNs1811
