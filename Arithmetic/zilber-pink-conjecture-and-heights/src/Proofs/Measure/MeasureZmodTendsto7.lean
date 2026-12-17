module
public import Proofs.Measure.MeasureTendstoEventually25
public import Proofs.Measure.MeasureZmodTendstoExists2
public import Proofs.Metric.ZmodPrimeDistEq15
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs647
open aux_sym_10020
variable {R : AuxNs6363} {S : AuxStruct10 R} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem of_eventually_dist_lem_2 {w w' : S.aux_sym_122} {e : ℕ × Nat.Primes →
    ℝ} (he : e =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterComapDef, dist (w p) (w' p) ≤ e p) : S.aux_sym_7087 w w' := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h, isLittleO_iff.1 he hc] with p hp hp'
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans ((Real.le_norm_self _).trans hp')

theorem aux_lem_14911 {w₁ w₂ v₁ v₂ : S.aux_sym_122} (h : S.aux_sym_7087 w₁ w₂) (h' : S.aux_sym_7087 v₁ v₂) :
    S.aux_sym_7087 (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  of_eventually_dist_lem_2 (IsLittleO.add h h') (.of_forall fun _ => dist_lem_19 _ _ _ _)

theorem aux_lem_7922 {Z : Unit → auxDef_6683} {E E'} (h : R.aux_sym_7357 Z E) (h' : R.aux_sym_7357 Z E') (a) :
    S.aux_sym_7087 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have lim := ((tendsto_nhds_lem_218 h h').sqrt.const_mul (4 * ∑ j, (a ((), j) : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at lim
  refine of_eventually_dist_lem_2 (((isLittleO_one_iff ℝ).2 lim).mul_isBigO (isBigO_refl (fun p => (S.lam p.1 :
      ℝ)) _)
    |>.congr_right fun _ => one_mul _) ?_
  filter_upwards [S.aux_sym_9699, h.1, h'.1] with p hz u u'
  refine (hz.mod (E p ()) (E' p ()) a (aux_lem_29076 u) (aux_lem_29076 u')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_nhds_of_eventually_lem_14 (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => aux_sym_10020.aux_sym_6129 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n S.κ x y * b y)) := by
  have sum (κ : ℝ) : ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n 1 x y * b y) * κ := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [aux_lem_5700 σ R.n κ x y]
    ring
  rw [sum S.κ]
  refine ((S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3).const_mul _).congr' ?_
  filter_upwards [S.aux_sym_9699, hE] with p hz u
  rw [Function.comp_apply, hz.gram _ a b u, sum (S.aux_sym_4428 p.1), mul_div_assoc]

theorem aux_sym_9855 : ∀ᶠ p in R.filterComapDef, (0 : ℝ) < S.lam p.1 :=
  ((AuxNs2793.aux_sym_9372 S).comp R.tendsto_filter_lem_3).eventually_gt_atTop 0

theorem eventually_le_lem_13 (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterComapDef, aux_sym_10020.aux_sym_2804 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  set L := ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n S.κ x y * a y
  refine ⟨√(L + 1), ?_⟩
  filter_upwards [(tendsto_nhds_of_eventually_lem_14 hE a a).eventually (gt_mem_nhds (lt_add_one L)), aux_sym_9855 (S :=
      S)]
    with p hp pos
  rw [div_lt_iff₀ (pow_pos pos 2), aux_sym_10020.aux_sym_6129, dist_self] at hp
  have one : 0 ≤ L + 1 := by nlinarith [sq_nonneg (aux_sym_10020.aux_sym_2804 (S.ζ p (E p) a)), pow_pos pos 2]
  refine (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt one]
  linarith

theorem aux_lem_28258 {y : ℕ → S.A.M.F} (adm : S.aux_sym_7570 y) (hE : ∀ᶠ p in R.filterComapDef,
    AuxNs2909 fun ω α => E p α ω) {a}
    (aux_sym_3679 : S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X,
        S.aux_sym_96 y x.1 := by
  obtain ⟨c, hc⟩ := eventually_le_lem_13 (S := S) hE a
  have close (ε : ℝ) (hε : 0 < ε) := aux_lem_476 (hc.and ((isLittleO_iff.1 aux_sym_3679 hε).and
    ((aux_sym_9855 (S := S)).and (S.aux_sym_9699.and hE))))
  obtain ⟨x, rep⟩ := adm.aux_lem_93 ⟨c + 1, (close 1 one_pos).mono fun i ⟨P, hn, hd, _⟩ => by
    rw [← aux_sym_279.aux_eq_lem_7953 P, add_mul, one_mul]
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hd
    exact (dist_triangle _ (S.ζ (i, P) (E (i, P)) a) 0).trans (by unfold aux_sym_10020.aux_sym_2804 at hn; linarith)⟩
  refine ⟨⟨x, rep.aux_sym_939 fun ε hε => ?_⟩, rep⟩
  set A : ℝ≥0 := (4 * c ^ 2 / ε).toNNReal + 1
  have hA : (0 : ℝ) < A := by positivity
  have aux_sym_7269 : 2 * c ^ 2 / A ≤ ε / 2 := by
    have : 4 * c ^ 2 / ε ≤ A := by
      simp only [A, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
      linarith [le_max_left (4 * c ^ 2 / ε) 0]
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  refine ⟨A, (close (ε / 4) (by positivity)).mono fun i ⟨P, hn, hd, pos, hz, u⟩ => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg pos.le] at hd
  rw [aux_sym_6440.dist_eq_of_nnreal_lem_11 (aux_sym_279.aux_eq_lem_15277 P (y i)).symm]
  have tail := dist_le_of_nnreal_lem_78 hz u a (A := A) (t :=
      S.lam i) (by exact_mod_cast hA) (by exact_mod_cast pos)
    (by rw [NNReal.coe_natCast]; exact hn)
  rw [NNReal.coe_natCast] at tail
  have := mul_le_mul_of_nonneg_right aux_sym_7269 pos.le
  linarith [dist_le_of_nnreal_lem_15 (S.A.auxDef_6224 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)]

end aux_sym_4249.AuxNs1028.AuxNs647
