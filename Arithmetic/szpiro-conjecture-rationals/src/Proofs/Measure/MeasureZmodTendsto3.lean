module

public import Proofs.Measure.MeasureTendstoEventually8
public import Proofs.Measure.MeasureZmodTendstoExists
public import Proofs.Metric.ZmodPrimeDistEq3
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Measure.MeasureIntegrableIntegral28

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs647
open aux_sym_10020
variable {R : AuxNs6363} {S : AuxStruct10 R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_lem_14911 {w₁ w₂ v₁ v₂ : S.aux_sym_122} (h : S.aux_sym_7087 w₁ w₂) (h' : S.aux_sym_7087 v₁ v₂) :
    S.aux_sym_7087 (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((aux_sym_10020.dist_lem_19 _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem aux_lem_7922 {Z : Unit → auxDef_6683} {E E'} (h : R.aux_sym_7357 Z E) (h' : R.aux_sym_7357 Z E') (a) :
    S.aux_sym_7087 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(aux_sym_1256.H fun ω => E p () ω - E' p () ω)) =o[R.filterComapDef] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendsto_nhds_lem_218 h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.filterComapDef).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.aux_sym_9699, h.1, h'.1] with p hζ hE h_step_42058
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (aux_lem_29076 hE) (aux_lem_29076 h_step_42058)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_nhds_of_eventually_lem_14 (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => aux_sym_10020.aux_sym_6129 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, aux_lem_5700 σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3).const_mul _).congr' ?_
  filter_upwards [S.aux_sym_9699, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.aux_sym_4428 p.1), mul_div_assoc, Function.comp_apply]

theorem aux_sym_9855 : ∀ᶠ p in R.filterComapDef, (0 : ℝ) < S.lam p.1 :=
  (R.tendsto_filter_lem_3.eventually (AuxNs2793.aux_le_lem_6335 S)).mono fun _ h => one_pos.trans_le h

theorem eventually_le_lem_13 (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterComapDef, aux_sym_10020.aux_sym_2804 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendsto_nhds_of_eventually_lem_14 hE a a).eventually_le_const (lt_add_one _), aux_sym_9855 (S := S)] with p hp pos
  rw [aux_sym_10020.aux_sym_2604, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem aux_lem_28258 {y : ℕ → S.A.M.F} (adm : S.aux_sym_7570 y) (hE : ∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) {a}
    (aux_sym_3679 : S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.aux_sym_96 y x.1 := by
  obtain ⟨c, hc⟩ := eventually_le_lem_13 (S := S) hE a
  obtain ⟨x, rep⟩ := adm.aux_lem_93 ⟨1 + c, by
    filter_upwards [aux_lem_476 (hc.and (aux_sym_3679.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← aux_sym_279.aux_eq_lem_7953 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.aux_sym_939 fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [aux_lem_476 ((S.aux_sym_9699.and hE).and
    ((hc.and (aux_sym_3679.def (show 0 < ε / 3 by positivity))).and (aux_sym_9855 (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := dist_le_of_nnreal_lem_78 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := dist_le_of_nnreal_lem_15 (S.A.auxDef_6224 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [aux_sym_6440.dist_eq_of_nnreal_lem_11 (aux_sym_279.aux_eq_lem_15277 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end aux_sym_4249.AuxNs1028.AuxNs647
