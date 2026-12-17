module

public import Proofs.Measure.MeasurableMeasureIntegrable32

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1557
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

section auxDef_5037
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem eq_of_zmod_lem_215 (v : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v) = v :=
  Function.leftInverse_invFun (aux_sym_138 p).injective v
theorem aux_eq_lem_16612 (h : ∀ v ∈ C, z v = z' v) : aux_sym_312 p C z s = aux_sym_312 p C z' s :=
  aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [eq_of_zmod_lem_215, h w hw]
theorem dist_sum_le_lem_34 : dist (aux_sym_312 p C z s) (aux_sym_312 p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (dist_sum_le_lem_6 p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, eq_of_zmod_lem_215]
theorem sum_le_lem_237 (u : M.F) : ∑ v ∈ C, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p C z s) u := by
  refine (sum_le_lem_121 p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, eq_of_zmod_lem_215]
private theorem aux_mem_lem_1211 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) :
    ∀ v ∈ C.map (aux_sym_138 p), aux_sym_6440.AuxNs5301 n n' (z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) := fun v aux_sym_6589 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [eq_of_zmod_lem_215]
  exact (aux_sym_6440.aux_sym_9799.aux_sym_6701 hn _).2 (hk w hw)
theorem aux_lem_31573 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) :
    aux_sym_10020.aux_sym_5591 n n' (aux_sym_312 p C z s) :=
  (aux_sym_6440.aux_sym_9799.aux_sym_6701 hn _).1 (aux_lem_9654 p _ _ _ hn (aux_mem_lem_1211 C hn hk))
theorem card_eq_of_nnreal_lem_2 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) (c : ℝ≥0) :
    aux_sym_312 p C (fun v => z v ⊞₂ c • n) s = aux_sym_312 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (sum_eq_of_nnreal_lem_13 p _ _ _ hn (aux_mem_lem_1211 C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end auxDef_5037

structure AuxNs21 (n₀ n₀' n₁ n₁' : M.F) : Prop where
  fld_1496 : n₀ ⊞₂ n₀' = 0
  aux_sym_6252 : n₁ ⊞₂ n₁' = 0
  keep : aux_sym_10020.aux_sym_5591 n₀ n₀' n₁
def AuxNs4553 (n₀ n₀' n₁ n₁' x : M.F) : Prop := aux_sym_10020.aux_sym_5591 n₀ n₀' x ∧ aux_sym_10020.aux_sym_5591 n₁ n₁' x

namespace AuxNs21
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : AuxNs21 n₀ n₀' n₁ n₁')
include T
theorem aux_lem_12636 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) : AuxNs4553 n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.fld_1496 hx.1 hy.1, .box T.aux_sym_6252 hx.2 hy.2⟩
theorem of_zmod_finset_lem_22 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, AuxNs4553 n₀ n₀' n₁ n₁' (z v)) (s) : AuxNs4553 n₀ n₀' n₁ n₁' (aux_sym_312 p C z s) :=
  ⟨aux_lem_31573 C s T.fld_1496 fun v aux_sym_6589 => (hz v aux_sym_6589).1, aux_lem_31573 C s T.aux_sym_6252 fun v aux_sym_6589 => (hz v aux_sym_6589).2⟩
private theorem of_nnreal_lem_465 (hx : aux_sym_10020.aux_sym_5591 n₀ n₀' x) (c : ℝ≥0) : aux_sym_10020.aux_sym_5591 n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.fld_1496 hx (T.keep.smul c)
theorem shift (hx : aux_sym_10020.aux_sym_5591 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [aux_sym_7451, aux_sym_7494 (c • n₀), aux_sym_5591.aux_lem_58 (aux_lem_20007 T.fld_1496 c) (hx.aux_lem_238 c) ((T.keep.smul c).aux_lem_238 c)]
theorem aux_lem_58 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.aux_lem_12636 hx hy).1, T.shift hy.1, aux_sym_5591.aux_lem_58 (aux_lem_20007 T.aux_sym_6252 c) (hx.2.aux_lem_238 c) (hy.2.aux_lem_238 c),
    aux_sym_5591.aux_lem_58 (aux_lem_20007 T.fld_1496 c) (hx.1.aux_lem_238 c) ((T.of_nnreal_lem_465 hy.1 c).aux_lem_238 c)]
theorem dist_lem_19 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    aux_sym_5591.dist_lem_19 (aux_lem_20007 T.fld_1496 c) ((T.of_nnreal_lem_465 hx.1 c).aux_lem_238 c) ((T.of_nnreal_lem_465 hy.1 c).aux_lem_238 c),
    aux_sym_5591.dist_lem_19 (aux_lem_20007 T.aux_sym_6252 c) (hx.2.aux_lem_238 c) (hy.2.aux_lem_238 c)]
theorem aux_eq_lem_11881 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.aux_lem_12636 hx hy).1, aux_sym_5591.aux_lem_58 (aux_lem_20007 T.aux_sym_6252 c) (hx.2.aux_lem_238 c) (hy.2.aux_lem_238 c),
    aux_sym_7494 x (y ⊞₂ c • n₁),
    aux_sym_5591.aux_lem_58 (aux_lem_20007 T.fld_1496 c) ((T.of_nnreal_lem_465 hy.1 c).aux_lem_238 c) (hx.1.aux_lem_238 c), aux_sym_7494 (c • n₀) x,
    aux_sym_7494 (c • n₁) y, aux_sym_7494]
theorem aux_lem_18995 (hx : aux_sym_10020.aux_sym_5591 n₀ n₀' x) : aux_sym_6129 x (n₀ ⊞₂ n₁) = aux_sym_6129 x n₀ + aux_sym_6129 x n₁ := by
  rw [aux_sym_7494, aux_sym_5591.aux_lem_27896 T.fld_1496 T.keep hx, add_comm]
theorem nnreal_card_eq_of_zmod_lem_4 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, AuxNs4553 n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    aux_sym_312 p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = aux_sym_312 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [aux_eq_lem_16612 C s fun v aux_sym_6589 => T.shift (hz v aux_sym_6589).1 c, card_eq_of_nnreal_lem_2 C s T.fld_1496 fun v aux_sym_6589 => T.of_nnreal_lem_465 (hz v aux_sym_6589).1 c,
    card_eq_of_nnreal_lem_2 C s T.aux_sym_6252 fun v aux_sym_6589 => (hz v aux_sym_6589).2, T.shift (T.of_zmod_finset_lem_22 hz s).1]
end AuxNs21

theorem eq_zero_of_zmod_finset_lem_3 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, aux_sym_6129 (z v) n = 0 ∧ aux_sym_6129 (z v) n' = 0) (s) : aux_sym_6129 (aux_sym_312 p C z s) n = 0 := by
  have a := sum_le_lem_237 (z := z) C s n
  have b := sum_le_lem_237 (z := z) C s n'
  rw [Finset.sum_eq_zero fun v aux_sym_6589 => (h v aux_sym_6589).1] at a
  rw [Finset.sum_eq_zero fun v aux_sym_6589 => (h v aux_sym_6589).2] at b
  linarith [aux_le_lem_7342 hn (aux_sym_312 p C z s)]

theorem aux_lem_25878 : aux_sym_5666 p 0 := aux_sym_5666.const 0
theorem aux_sym_75 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨aux_sym_8596, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp aux_sym_8596).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section AuxNs857
variable (B : AuxNs857 p M) {d d' : auxDef_270 p} {a b a' b' : ℝ → ℝ≥0}
theorem aux_sym_7334 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.aux_sym_3689 aux_lem_25878 0 hd
theorem dist_eq_lem_139 (ha : aux_sym_5666 p a) (ha' : aux_sym_5666 p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : aux_sym_5666 p a) (hb : aux_sym_5666 p b) => aux_sym_75 B.aux_eq_zero_lem_292 ha hb
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, B.aux_eq_lem_7142 ha ha hd, B.aux_eq_lem_7142 ha' ha' hd, B.aux_eq_lem_7142 ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem aux_eq_lem_14483 (hd : d ≠ 0) : AuxNs5943 {x | ∃ a, aux_sym_5666 p a ∧ B.F a d = x} where
  zero := ⟨0, aux_lem_25878, aux_sym_7334 B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.aux_sym_3689 ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.aux_sym_8892 ha hb hd⟩
theorem dist_of_lin_indep_zmod_lem (hd : LinearIndependent (ZMod p) ![d, d']) (ha : aux_sym_5666 p a) (hb : aux_sym_5666 p b)
    (ha' : aux_sym_5666 p a') (hb' : aux_sym_5666 p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (dist_eq_lem_35 (aux_eq_lem_14483 B (hd.ne_zero 0)) (aux_eq_lem_14483 B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.aux_sym_2729 ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end AuxNs857

end aux_sym_4249.aux_sym_1256.AuxNs1557
