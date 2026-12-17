module

public import Proofs.Measure.MeasureMvpolyPoly3
public import Proofs.Measure.MeasurePolyFilterEq
public import Proofs.Measure.MeasurePolyPrime2
public import Proofs.Matrix.MatrixDetZmodEq5
import Proofs.Measure.MeasureIntegrableIntegral28

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs968
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem sum_eq_of_finset_lem_149 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (s : OnePoint K) : aux_sym_6129 (aux_sym_10283 p N z s) n' = ∑ v ∈ N, aux_sym_6129 (z v) n' := by
  have sum : ∑ v ∈ N, aux_sym_6129 (z v) n + ∑ v ∈ N, aux_sym_6129 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v aux_sym_6589 => (hn.aux_sym_6701 _).1 (hk v aux_sym_6589)
  linarith [sum_le_lem_121 p N z s n, sum_le_lem_121 p N z s n', hn.aux_le_lem_6218 (aux_sym_10283 p N z s)]

theorem eq_of_nnreal_finset_lem_14 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p N z s ⊞₂ a • n') ^ 2 = aux_sym_2804 (aux_sym_10283 p N z s' ⊞₂ a • n') ^ 2 := by
  rw [aux_eq_lem_15214, aux_eq_lem_15214, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, sum_eq_of_finset_lem_149 hn hk, sum_eq_of_finset_lem_149 hn hk,
    aux_eq_lem_14450 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem continuous_lem_159 {X : Type*} [MetricSpace X] [aux_sym_10020 X] : Continuous fun x : X => aux_sym_2804 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem continuous_of_finset_lem_3 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => aux_sym_48 p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (aux_lem_17755 p N z').aux_le_lem_87 (aux_lem_17755 p N z)) ?_
  simpa using lim.tendsto z

theorem continuous_lem_212 (s : OnePoint K) : Continuous fun ξ : aux_sym_3096 p M => ξ.aux_sym_347 s :=
  (LipschitzWith.mk_one fun ξ η => AuxNs4528.dist_le_lem_139 ξ η s).continuous

theorem continuous_lem_140 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) : Continuous fun ξ : aux_sym_3096 p M => ξ.auxDef_6872 f s c :=
  (LipschitzWith.mk_one fun ξ η => AuxNs4528.dist_le_lem_126 ξ η f s c).continuous

theorem continuous_of_finset_lem_2 (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => aux_sym_10283 p N z s := by
  simp only [← aux_eq_lem_14502]
  exact (continuous_lem_212 s).comp (continuous_of_finset_lem_3 N)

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
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_238 z₀ z j) :=
  (continuous_of_finset_lem_3 _).comp (continuous_of_zmod_lem fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem zmod_continuous_lem_2 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_60 z a b) :=
  (continuous_of_finset_lem_3 _).comp (continuous_of_zmod_lem fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem continuous_lem_61 (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuous_lem_159.comp (zmod_continuous_lem z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_lem_159.comp (zmod_continuous_lem_2 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      continuous_lem_159.comp (continuous_apply_apply j a))))

theorem continuous_lem_34 (f : ℕ) (c : AuxNs66 M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => aux_sym_10283 p (zmodFinsetDef_31 p K) (zmodDef_95 p (aux_sym_4181 f c z)) s := (continuous_of_finset_lem_2 _ s).comp
    (continuous_of_zmod_lem fun j => (continuous_lem_140 f _ c).comp (zmod_continuous_lem _ j))
  have box := continuous_lem_69.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z')))
  exact continuous_lem_159.comp box

theorem eq_of_zmod_lem_312 (f : ℕ) (c : AuxNs66 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact eq_of_nnreal_finset_lem_14 c.aux_sym_2786 (fun v _ => AuxNs4528.aux_lem_4314 _ f _ c) _ s s'

section AuxNs3783
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, AuxNs2652 (y t) R) (e : ℕ)
include hy

theorem aux_lem_19408 (s : OnePoint K) : aux_sym_10283 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) s =
    ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p y) R (aux_sym_196 p e s) := by
  have hQ : (AuxNs1460.aux_decl_111 K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((AuxNs1460.aux_decl_111 K p).aux_lt_lem_1298 e).ne'
  have fr := nnreal_of_zmod_finset_lem p (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, zmodDef_95, smul_inv_smul₀ ne] at fr
  rw [← aux_eq_lem_4451 p _ (zmodDef_95 p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem aux_lem_20401 : aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t) =
    ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R).aux_sym_228.auxDef_782 (AuxNs1460.aux_decl_111 K p) e :=
  AuxNs4528.aux_eq_lem_763 _ _ fun s => by rw [aux_eq_lem_14502, aux_lem_19408 hy, AuxNs4528.aux_eq_lem_6979]; rfl

theorem aux_lem_19646 : aux_sym_2804 (aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ • y t)) =
    ((AuxNs1460.aux_decl_111 K p).Q e)⁻¹ * aux_sym_2804 (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p y) R OnePoint.infty) := by
  rw [aux_eq_lem_12179 p _ _ OnePoint.infty, aux_lem_19408 hy, aux_eq_lem_14871]
  rfl
end AuxNs3783

omit [Algebra (ZMod p) K] in
theorem aux_eq_lem_511 {Λ : AuxNs1460 K} (ξ : AuxNs4528 Λ M) (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (i : ℕ) (c' : AuxNs66 M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.auxDef_6872 (f + i) s c' = ξ.auxDef_6872 f s c := by
  induction i generalizing c' with
  | zero => exact ξ.aux_eq_lem_9110 f s c c' 0 (by simpa [AuxNs1460.Q] using hz) (by simpa [AuxNs1460.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, AuxNs1460.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.aux_eq_lem_16104 (f + i)]
    refine ξ.aux_eq_lem_9110 _ s _ c' 0 ?_ ?_
    · simpa [AuxNs66.smul, step] using hz
    · simpa [AuxNs66.smul, step] using hz'

section AuxNs1909
variable {f i : ℕ} {c : AuxNs66 M} {P : AuxNs1909 p M} (hz : P.c.z = (AuxNs1460.aux_decl_111 K p).Q i • c.z)
  (hz' : P.c.z' = (AuxNs1460.aux_decl_111 K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem aux_eq_lem_15708 (f i : ℕ) (x : M.F) :
    ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • x = ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • (AuxNs1460.aux_decl_111 K p).Q i • x := by
  rw [smul_smul, show (AuxNs1460.aux_decl_111 K p).Q (f + i) = (AuxNs1460.aux_decl_111 K p).Q f * (AuxNs1460.aux_decl_111 K p).Q i by
    simp [AuxNs1460.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((AuxNs1460.aux_decl_111 K p).aux_lt_lem_1298 i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem eq_of_zmod_nnreal_lem_36 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    zmodDef_238 (t • z₀) (fun j a => t • z j a) j = zmodDef_95 p fun u => t • u.elim z₀ (z j) :=
  congrArg (zmodDef_95 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem eq_of_zmod_nnreal_lem_58 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    zmodDef_60 (fun j a => t • z j a) a b = zmodDef_95 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (zmodDef_95 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem of_zmod_lem_97 (P : AuxNs1909 p M) (j t : OnePoint (ZMod p)) : AuxNs2652 (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem nnreal_sum_lem_7 : lhs (((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • c.z) (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) =
    (((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, aux_sym_2804 (P.aux_sym_477 j) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (P.aux_sym_5603 a b) ^ 2 -
      p * (aux_sym_2804 P.c.z ^ 2 + ∑ j, ∑ a, aux_sym_2804 (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (aux_sym_2804 <| aux_sym_48 p (zmodFinsetDef_31 p K) ·) (eq_of_zmod_nnreal_lem_36 _ P.c.z P.z j)).trans
    (aux_lem_19646 (of_zmod_lem_97 P j) (f + i))
  have off := fun a b => (congrArg (aux_sym_2804 <| aux_sym_48 p (zmodFinsetDef_31 p K) ·) (eq_of_zmod_nnreal_lem_58 _ P.z a b)).trans
    (aux_lem_19646 (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [aux_eq_lem_15708 f i, ← hz, lhs]
  simp only [star, off, aux_eq_lem_14871, mul_pow, ← Finset.mul_sum, AuxNs1909.aux_sym_477, AuxNs1909.aux_sym_5603]
  simp only [zmodDef_238, zmodDef_60, NNReal.coe_inv]
  ring

include hz hz' in
theorem of_zmod_lem_151 (j : OnePoint (ZMod p)) : aux_sym_4181 f c (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.H j := by
  rw [aux_sym_4181, aux_eq_lem_15708 f i, ← hz, eq_of_zmod_nnreal_lem_36, aux_lem_20401 (of_zmod_lem_97 P j), AuxNs4528.eq_of_nnreal_lem_428,
    ← aux_eq_lem_511 _ f _ c i P.c hz hz', AuxStruct209.aux_lem_27681]
  rfl

include hz hz' in
theorem nnreal_lem_11 (hH : ∀ j, AuxNs2652 (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * aux_sym_2804 P.aux_sym_318 ^ 2 := by
  rw [rhs, funext (of_zmod_lem_151 hz hz'), aux_lem_19408 hH, aux_eq_lem_15708 f i, ← hz', smul_comm, ← aux_sym_7451, aux_eq_lem_14871, mul_pow]
  rfl
end AuxNs1909

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_nhds_lem_124 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ •
    aux_decl_664 (p ^ (f + i) * (A + i)) ((AuxNs1460.aux_decl_111 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.aux_decl_133 (A + i : ℕ))) atTop (𝓝 0) :=
    (aux_sym_6440.tendsto_nhds_lem_263 x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have aux_sym_5647 : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.aux_sym_127) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.aux_sym_127
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using aux_sym_5647.add clip))
  have ne := ((AuxNs1460.aux_decl_111 K p).aux_lt_lem_1298 (f + i)).ne'
  have round := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos ((AuxNs1460.aux_decl_111 K p).Q (f + i) • x.aux_decl_133 (A + i : ℕ))
  refine (dist_triangle _ (x.aux_decl_133 (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [aux_decl_664, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (AuxNs1460.aux_decl_111 K p).Q (f + i) from rfl, aux_sym_6440.eq_of_nnreal_lem_516 ne,
    ← inv_smul_smul₀ ne (x.aux_decl_133 (A + i : ℕ)), aux_sym_10020.dist_eq_of_nnreal_lem, inv_smul_smul₀ ne, dist_comm]
  simp only [AuxNs1460.Q, AuxNs1460.aux_decl_111, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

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
  have lim : Tendsto (fun i j a => ((AuxNs1460.aux_decl_111 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_nhds_lem_124 f c.R (z j a)
  rw [eq_of_zmod_lem_312 f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((continuous_lem_61 _).tendsto z).comp lim)
    (((continuous_lem_34 f c _).tendsto z).comp lim) fun i => ?_
  refine ((nnreal_sum_lem_7 (P := approx f c z i) rfl).trans_le ?_).trans_eq (nnreal_lem_11 rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end AuxNs968
end aux_sym_4249.aux_sym_1256
