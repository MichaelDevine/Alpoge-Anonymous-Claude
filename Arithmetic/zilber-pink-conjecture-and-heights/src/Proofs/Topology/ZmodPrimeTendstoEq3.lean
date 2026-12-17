module
public import Proofs.Measure.MeasureMvpolyPoly20
public import Proofs.Measure.MeasurePolyFilterEq4
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Matrix.MatrixDetZmodEq23
import Proofs.Measure.MeasureIntegrableIntegralEq60
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs968
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
private theorem nnreal_eq_lem_66 (f : ℕ) : (AuxNs1460.aux_decl_111 K p).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

theorem sum_eq_of_finset_lem_149 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (s : OnePoint K) : aux_sym_6129 (aux_sym_10283 p N z s) n' = ∑ v ∈ N, aux_sym_6129 (z v) n' := by
  have hh := (hn.aux_sym_6701 _).1 (aux_lem_9654 p N z s hn hk)
  have hsum : ∑ v ∈ N, aux_sym_6129 (z v) n' = -∑ v ∈ N, aux_sym_6129 (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v aux_sym_6589 => by linarith [(hn.aux_sym_6701 _).1 (hk v aux_sym_6589)]
  linarith [sum_le_lem_121 p N z s n, sum_le_lem_121 p N z s n']
theorem eq_of_nnreal_finset_lem_14 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p N z s ⊞₂ a • n') ^ 2 = aux_sym_2804 (aux_sym_10283 p N z s' ⊞₂ a • n') ^ 2 := by
  rw [aux_eq_lem_15214, aux_eq_lem_15214, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, sum_eq_of_finset_lem_149 hn hk,
    sum_eq_of_finset_lem_149 hn hk, aux_eq_lem_14450 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem continuous_of_dist_finset_lem {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => h z z₀) ?_
  simpa using tendsto_finsetSum N fun v _ =>
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X => dist (z v) (z₀ v)) z₀
theorem continuous_lem_159 {X : Type*} [MetricSpace X] [aux_sym_10020 X] : Continuous fun x : X => aux_sym_2804 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem continuous_of_finset_lem_3 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => aux_sym_48 p N z :=
  continuous_of_dist_finset_lem N fun z z' => (aux_lem_17755 p N z).aux_le_lem_87 (aux_lem_17755 p N z')
theorem continuous_lem_212 (s : OnePoint K) : Continuous fun ξ : aux_sym_3096 p M => ξ.aux_sym_347 s :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using AuxNs4528.dist_le_lem_139 ξ η s : LipschitzWith 1 fun ξ : aux_sym_3096 p M => ξ.aux_sym_347 s).continuous
theorem continuous_lem_140 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) : Continuous fun ξ : aux_sym_3096 p M => ξ.auxDef_6872 f s c :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using AuxNs4528.dist_le_lem_126 ξ η f s c : LipschitzWith 1 fun ξ : aux_sym_3096 p M => ξ.auxDef_6872 f s c).continuous
theorem continuous_of_finset_lem_2 (N : Finset (OnePoint K)) (s : OnePoint K) : Continuous fun z : OnePoint K → M.F => aux_sym_10283 p N z s :=
  continuous_of_dist_finset_lem N fun z z' => dist_sum_le_lem_6 p N z z' s
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuous_of_zmod_lem [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => zmodDef_95 p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]
def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_238 z₀ z j)) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_60 z a b)) ^ 2 -
    p * (aux_sym_2804 z₀ ^ 2 + ∑ j, ∑ a, aux_sym_2804 (z j a) ^ 2)
def aux_sym_4181 (f : ℕ) (c : AuxNs66 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_238 (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z) z j)).auxDef_6872 f OnePoint.infty c
def rhs (f : ℕ) (c : AuxNs66 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  aux_sym_2804 (aux_sym_10283 p (zmodFinsetDef_31 p K) (zmodDef_95 p (aux_sym_4181 f c z)) s ⊞₂ (p : ℝ≥0) • ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z') ^ 2
theorem zmod_continuous_lem (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_238 z₀ z j) := by
  refine (continuous_of_finset_lem_3 (p := p) _).comp (continuous_of_zmod_lem
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim z₀ (z j)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (continuous_apply a).comp (continuous_apply j)
theorem zmod_continuous_lem_2 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_60 z a b) := by
  refine (continuous_of_finset_lem_3 (p := p) _).comp (continuous_of_zmod_lem
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim (z OnePoint.infty b) fun s : ZMod p => z s (a + s * b)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact (continuous_apply b).comp (continuous_apply _)
  | coe s => exact (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))
theorem continuous_lem_61 (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuous_lem_159.comp (zmod_continuous_lem z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_lem_159.comp (zmod_continuous_lem_2 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun a _ => continuous_lem_159.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem continuous_lem_34 (f : ℕ) (c : AuxNs66 M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => aux_sym_4181 (K := K) f c z j :=
    (continuous_lem_140 f OnePoint.infty c).comp (zmod_continuous_lem _ j)
  have hg : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => aux_sym_10283 p (zmodFinsetDef_31 p K) (zmodDef_95 p (aux_sym_4181 f c z)) s :=
    (continuous_of_finset_lem_2 _ s).comp (continuous_of_zmod_lem (y := aux_sym_4181 f c) hj)
  have := (continuous_lem_159 (X := aux_sym_6424 M)).comp ((continuous_lem_69 (X := aux_sym_6424 M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z'))))
  exact this
theorem eq_of_zmod_lem_312 (f : ℕ) (c : AuxNs66 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := eq_of_nnreal_finset_lem_14 (c.aux_sym_2786.smul _) (fun _ _ => c.aux_sym_2786.of_nnreal_lem_149 (AuxNs4528.aux_lem_4314 _ _ _ _) _) _ s s'

section AuxNs3783
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, AuxNs2652 (y t) R) (e : ℕ)
include hy
theorem aux_lem_19408 (s : OnePoint K) : aux_sym_10283 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) s =
    ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p y) R (aux_sym_196 p e s) := by
  have hQ : (AuxNs1460.aux_decl_111 K p).Q e ≠ 0 := (AuxNs1460.aux_lt_lem_1298 _ e).ne'
  have h1 : aux_sym_10283 p (zmodFinsetDef_31 p K) (fun v => (p : ℝ≥0) ^ e • zmodDef_95 p (fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) v)
      (aux_sym_196 p e s) = (p : ℝ≥0) ^ e • aux_sym_10283 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) s :=
    nnreal_of_zmod_finset_lem p _ s Finset.univ e
  have h2 : (fun v => (p : ℝ≥0) ^ e • zmodDef_95 p (fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) v) = zmodDef_95 p y := by
    funext v; simp only [zmodDef_95, smul_smul, ← nnreal_eq_lem_66 (K := K) e, mul_inv_cancel₀ hQ, one_smul]
  rw [h2, aux_eq_lem_4451 p (zmodFinsetDef_31 p K) (zmodDef_95 p y) _ fun v _ => hy _] at h1
  rw [h1, ← nnreal_eq_lem_66 (K := K) e, smul_smul, inv_mul_cancel₀ hQ, one_smul]
theorem aux_lem_20401 : aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) =
    ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R).aux_sym_228.auxDef_782 (AuxNs1460.aux_decl_111 K p) e := by
  refine AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_
  rw [aux_eq_lem_14502, AuxNs4528.aux_eq_lem_6979, AuxStruct209.aux_eq_lem_3806, aux_lem_19408 hy e s]
  rfl
theorem aux_lem_19646 : aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t)) =
    ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ * aux_sym_2804 (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p y) R OnePoint.infty) := by
  rw [aux_eq_lem_12179 p _ _ OnePoint.infty, aux_lem_19408 hy e, aux_eq_lem_14871]
  rfl
end AuxNs3783
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem nnreal_eq_lem_64 (Λ : AuxNs1460 K) (i : ℕ) (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [AuxNs1460.Q, smul_smul, pow_succ, mul_comm]
omit [Algebra (ZMod p) K] in
theorem aux_eq_lem_511 {Λ : AuxNs1460 K} (ξ : AuxNs4528 Λ M) (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (i : ℕ) (c' : AuxNs66 M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.auxDef_6872 (f + i) s c' = ξ.auxDef_6872 f s c := by
  induction i generalizing c' with
  | zero =>
    exact ξ.aux_eq_lem_9110 f s c c' 0 (by simp [hz, AuxNs1460.Q, aux_sym_6440.aux_eq_lem_6083]) (by simp [hz', AuxNs1460.Q, aux_sym_6440.aux_eq_lem_6083])
  | succ i ih =>
    rw [← add_assoc, ξ.aux_eq_lem_9110 (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, nnreal_eq_lem_64, Int.cast_zero, aux_sym_6440.aux_eq_lem_6083]; rfl)
      (by rw [hz', nnreal_eq_lem_64, Int.cast_zero, neg_zero, aux_sym_6440.aux_eq_lem_6083]; rfl),
      ξ.aux_eq_lem_16104, ih _ rfl rfl]
omit [Infinite K] [Algebra (ZMod p) K] in
private theorem aux_eq_lem_15708 (f i : ℕ) (x : M.F) :
    ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • x = ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • (AuxNs1460.aux_decl_111 K p).Q i • x := by
  have hi : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [smul_smul, nnreal_eq_lem_66, nnreal_eq_lem_66, nnreal_eq_lem_66, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem eq_of_zmod_nnreal_lem_36 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    zmodDef_238 (t • z₀) (fun j a => t • z j a) j = zmodDef_95 p fun u => t • u.elim z₀ (z j) := by
  unfold zmodDef_238; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem eq_of_zmod_nnreal_lem_58 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    zmodDef_60 (fun j a => t • z j a) a b = zmodDef_95 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) := by
  unfold zmodDef_60; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem of_zmod_lem_97 (P : AuxNs1909 p M) (j t : OnePoint (ZMod p)) : AuxNs2652 (t.elim P.c.z (P.z j)) P.c.R := by
  cases t using OnePoint.rec <;> first | exact P.c.int | exact P.int j _
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem of_zmod_lem_32 (P : AuxNs1909 p M) (a b : ZMod p) (t : OnePoint (ZMod p)) :
    AuxNs2652 (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
  cases t using OnePoint.rec <;> exact P.int _ _
omit [Infinite K] in
private theorem aux_lem_28554 {f i : ℕ} {c : AuxNs66 M} {P : AuxNs1909 p M} (hz : P.c.z = (AuxNs1460.aux_decl_111 K p).Q i • c.z) (j) :
    zmodDef_238 (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z) (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) j =
      zmodDef_95 p fun u => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • u.elim P.c.z (P.z j) := by
  rw [aux_eq_lem_15708 f i c.z, ← hz, eq_of_zmod_nnreal_lem_36]
section AuxNs1909
variable {f i : ℕ} {c : AuxNs66 M} {P : AuxNs1909 p M} (hz : P.c.z = (AuxNs1460.aux_decl_111 K p).Q i • c.z)
  (hz' : P.c.z' = (AuxNs1460.aux_decl_111 K p).Q i • c.z')
include hz in
theorem nnreal_sum_lem_7 : lhs (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z) (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) =
    (((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, aux_sym_2804 (P.aux_sym_477 j) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (P.aux_sym_5603 a b) ^ 2 -
      p * (aux_sym_2804 P.c.z ^ 2 + ∑ j, ∑ a, aux_sym_2804 (P.z j a) ^ 2)) := by
  have hs (j : OnePoint (ZMod p)) : aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_238 (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z)
      (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) j)) = ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ * aux_sym_2804 (P.aux_sym_477 j) := by
    rw [aux_lem_28554 hz j]; exact aux_lem_19646 (of_zmod_lem_97 P j) (f + i)
  have ho (a b : ZMod p) : aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_60 (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) a b)) =
      ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ * aux_sym_2804 (P.aux_sym_5603 a b) := by
    rw [eq_of_zmod_nnreal_lem_58]; exact aux_lem_19646 (of_zmod_lem_32 P a b) (f + i)
  have h0 : aux_sym_2804 (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z) = ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ * aux_sym_2804 P.c.z := by
    rw [aux_eq_lem_15708 f i c.z, ← hz, aux_eq_lem_14871]
  unfold lhs
  simp only [hs, ho, h0, aux_eq_lem_14871, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
include hz hz' in
theorem of_zmod_lem_151 (j : OnePoint (ZMod p)) : aux_sym_4181 f c (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.H j := by
  unfold aux_sym_4181; rw [aux_lem_28554 hz j, aux_lem_20401 (of_zmod_lem_97 P j) (f + i),
    ← aux_eq_lem_511 _ f OnePoint.infty c i P.c hz hz', AuxNs4528.eq_of_nnreal_lem_428, AuxStruct209.aux_lem_27681]; rfl
include hz hz' in
theorem nnreal_lem_11 (hH : ∀ j, AuxNs2652 (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * aux_sym_2804 P.aux_sym_318 ^ 2 := by
  have hc : (p : ℝ≥0) • ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z' = ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • (p : ℝ≥0) • P.c.z' := by
    rw [aux_eq_lem_15708 f i c.z', ← hz', smul_smul, smul_smul, mul_comm]
  unfold rhs; rw [funext (of_zmod_lem_151 (f := f) hz hz'), aux_lem_19408 hH (f + i), hc, ← aux_sym_7451, aux_eq_lem_14871, mul_pow]; rfl
end AuxNs1909

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_nhds_lem_124 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ •
    aux_decl_664 (p ^ (f + i) * (A + i)) ((AuxNs1460.aux_decl_111 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have hle (i : ℕ) : dist (((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • aux_decl_664 (p ^ (f + i) * (A + i)) ((AuxNs1460.aux_decl_111 K p).Q (f + i) • x)) x
      ≤ ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ * √(aux_sym_127 (AuxNs420 M)) + dist (x.aux_decl_133 ((A : ℝ≥0) + i)) x := by
    have hQ : (AuxNs1460.aux_decl_111 K p).Q (f + i) ≠ 0 := (AuxNs1460.aux_lt_lem_1298 _ _).ne'
    have hR : ((p ^ (f + i) * (A + i) : ℕ) : ℝ≥0) = (AuxNs1460.aux_decl_111 K p).Q (f + i) * ((A : ℝ≥0) + i) := by
      rw [nnreal_eq_lem_66]
      push_cast
      ring
    rw [aux_decl_664, hR, aux_sym_6440.eq_of_nnreal_lem_516 hQ]
    set q := (AuxNs1460.aux_decl_111 K p).Q (f + i)
    set w := x.aux_decl_133 ((A : ℝ≥0) + i)
    have hr : dist (q⁻¹ • (q • w).aux_decl_82 1 0 one_pos) w ≤ q⁻¹ * √(aux_sym_127 (AuxNs420 M)) := calc
      _ = dist (q⁻¹ • (q • w).aux_decl_82 1 0 one_pos) (q⁻¹ • q • w) := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
      _ ≤ _ := by
        rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
        gcongr
        exact (aux_sym_6440.dist_le_lem_299 one_pos _).trans (one_mul _).le
    exact (dist_triangle _ w x).trans (by linarith)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_step_40429 : Tendsto (fun i : ℕ => ((((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [nnreal_eq_lem_66, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_left i f) tendsto_id))
  have hc : Tendsto (fun i : ℕ => dist (x.aux_decl_133 ((A : ℝ≥0) + i)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((aux_sym_6440.tendsto_nhds_lem_256 x).comp
      (tendsto_atTop_mono (fun i => le_add_self) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  simpa using (h_step_40429.mul_const √(aux_sym_127 (AuxNs420 M))).add hc
def approx (f : ℕ) (c : AuxNs66 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : AuxNs1909 p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).aux_sym_2786,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := aux_decl_664 (p ^ (f + i) * (c.R + i)) ((AuxNs1460.aux_decl_111 K p).Q (f + i) • z j a)
  int _ _ := aux_lem_6400 _ _
theorem le_of_zmod_sum_lem (count : ∀ P : AuxNs1909 p M, ∑ j, aux_sym_2804 (P.aux_sym_477 j) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (P.aux_sym_5603 a b) ^ 2 -
      p * (aux_sym_2804 P.c.z ^ 2 + ∑ j, ∑ a, aux_sym_2804 (P.z j a) ^ 2) ≤ aux_sym_2804 P.aux_sym_318 ^ 2)
    (hH : ∀ (P : AuxNs1909 p M) j, AuxNs2652 (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : AuxNs66 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have hle (i : ℕ) : lhs (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z) (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • (approx f c z i).z j a)
      ≤ rhs f c (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) OnePoint.infty := by
    rw [nnreal_sum_lem_7 (P := approx f c z i) rfl, nnreal_lem_11 rfl rfl (hH _)]; exact mul_le_mul_of_nonneg_left (count _) (by positivity)
  have hw : Tendsto (fun i j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_nhds_lem_124 f c.R (z j a)
  rw [eq_of_zmod_lem_312 f c z s OnePoint.infty]; exact le_of_tendsto_of_tendsto' (((continuous_lem_61 _).tendsto z).comp hw)
    (((continuous_lem_34 f c OnePoint.infty).tendsto z).comp hw) hle
end AuxNs968
end aux_sym_4249.aux_sym_1256
