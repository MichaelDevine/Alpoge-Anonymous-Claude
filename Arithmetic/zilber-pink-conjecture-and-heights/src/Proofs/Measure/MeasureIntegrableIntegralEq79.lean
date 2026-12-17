module

public import Proofs.Measure.MeasurableMeasureIntegrable176

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs5229 AuxNs781 AuxNs5943 aux_sym_48 aux_eq_lem_12947 sum_eq_of_nnreal_lem_13)
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_9654 dist_sum_le_lem_6 sum_le_lem_121 eq_of_zmod_lem_284 aux_sym_138)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

private theorem eq_of_zmod_lem_284 (u : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 p : OnePoint (ZMod p) ↪ OnePoint (aux_sym_7932 p)) (aux_sym_138 p u) = u :=
  Function.leftInverse_invFun (aux_sym_138 p).injective u

private theorem eq_of_zmod_lem_215 (v : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v) = v :=
  Function.leftInverse_invFun (aux_sym_138 p).injective v

section auxDef_5037

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

private theorem aux_mem_lem_1211 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) :
    ∀ v ∈ C.map (aux_sym_138 p), aux_sym_6440.AuxNs5301 n n' (z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) := by
  intro v aux_sym_6589
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [eq_of_zmod_lem_215]
  exact (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 hn).2 (hk u hu)

theorem aux_eq_lem_16612 (h : ∀ v ∈ C, z v = z' v) : aux_sym_312 p C z s = aux_sym_312 p C z' s := by
  unfold aux_sym_312
  exact aux_eq_lem_12947 _ _ _ _ _ fun v aux_sym_6589 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589; rw [eq_of_zmod_lem_284]; exact h u hu

theorem dist_sum_le_lem_34 : dist (aux_sym_312 p C z s) (aux_sym_312 p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  unfold aux_sym_312
  refine (dist_sum_le_lem_6 _ _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, eq_of_zmod_lem_284]

theorem sum_le_lem_237 (u : M.F) : ∑ v ∈ C, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p C z s) u := by
  unfold aux_sym_312
  refine le_of_eq_of_le ?_ (sum_le_lem_121 _ _ _ _ u)
  simp only [Finset.sum_map, eq_of_zmod_lem_284]

theorem aux_lem_31573 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) :
    aux_sym_10020.aux_sym_5591 n n' (aux_sym_312 p C z s) := by
  unfold aux_sym_312
  refine (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 hn).1 (aux_lem_9654 _ _ _ _ hn fun v aux_sym_6589 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [eq_of_zmod_lem_284]; exact (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 hn).2 (hk u hu)

theorem card_eq_of_nnreal_lem_2 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) (c : ℝ≥0) :
    aux_sym_312 p C (fun v => z v ⊞₂ c • n) s = aux_sym_312 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold aux_sym_312
  have := sum_eq_of_nnreal_lem_13 p _ (fun v => z (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) hn (fun v aux_sym_6589 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [eq_of_zmod_lem_284]; exact (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 hn).2 (hk u hu)) (fun _ => c)
  simpa [Finset.sum_const, Finset.card_map, nsmul_eq_mul] using this

end auxDef_5037

structure AuxNs21 (n₀ n₀' n₁ n₁' : M.F) : Prop where
  fld_1496 : n₀ ⊞₂ n₀' = 0
  aux_sym_6252 : n₁ ⊞₂ n₁' = 0
  keep : aux_sym_10020.aux_sym_5591 n₀ n₀' n₁

def AuxNs4553 (n₀ n₀' n₁ n₁' x : M.F) : Prop := aux_sym_10020.aux_sym_5591 n₀ n₀' x ∧ aux_sym_10020.aux_sym_5591 n₁ n₁' x

namespace AuxNs21

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : AuxNs21 n₀ n₀' n₁ n₁')

include T

private theorem of_nnreal_lem_465 (hx : aux_sym_10020.aux_sym_5591 n₀ n₀' x) (c : ℝ≥0) : aux_sym_10020.aux_sym_5591 n₀ n₀' (x ⊞₂ c • n₁) :=
  aux_sym_5591.box T.fld_1496 hx (T.keep.smul c)

theorem aux_lem_12636 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) : AuxNs4553 n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨aux_sym_5591.box T.fld_1496 hx.1 hy.1, aux_sym_5591.box T.aux_sym_6252 hx.2 hy.2⟩

theorem of_zmod_finset_lem_22 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, AuxNs4553 n₀ n₀' n₁ n₁' (z v)) (s) : AuxNs4553 n₀ n₀' n₁ n₁' (aux_sym_312 p C z s) := by
  exact ⟨aux_lem_31573 C s T.fld_1496 fun v aux_sym_6589 => (hz v aux_sym_6589).1, aux_lem_31573 C s T.aux_sym_6252 fun v aux_sym_6589 => (hz v aux_sym_6589).2⟩

theorem shift (hx : aux_sym_10020.aux_sym_5591 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [aux_sym_7451, aux_sym_7494 (c • n₀), (aux_sym_5591.aux_lem_58 (aux_lem_20007 T.fld_1496 c) (hx.aux_lem_238 c) ((T.keep.smul c).aux_lem_238 c)).symm]

theorem aux_lem_58 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (aux_sym_5591.box T.fld_1496 hx.1 hy.1), T.shift hy.1, aux_sym_5591.aux_lem_58 (aux_lem_20007 T.aux_sym_6252 c) (hx.2.aux_lem_238 c)
    (hy.2.aux_lem_238 c), aux_sym_5591.aux_lem_58 (aux_lem_20007 T.fld_1496 c) (hx.1.aux_lem_238 c)
    ((aux_sym_5591.box T.fld_1496 hy.1 (T.keep.smul c)).aux_lem_238 c)]

theorem dist_lem_19 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, aux_sym_5591.dist_lem_19 (aux_lem_20007 T.fld_1496 c) ((aux_sym_5591.box T.fld_1496 hx.1 (T.keep.smul c)).aux_lem_238 c)
    ((aux_sym_5591.box T.fld_1496 hy.1 (T.keep.smul c)).aux_lem_238 c), aux_sym_5591.dist_lem_19 (aux_lem_20007 T.aux_sym_6252 c) (hx.2.aux_lem_238 c)
    (hy.2.aux_lem_238 c)]

theorem aux_eq_lem_11881 (hx : AuxNs4553 n₀ n₀' n₁ n₁' x) (hy : AuxNs4553 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (aux_sym_5591.box T.fld_1496 hx.1 hy.1), aux_sym_7494 (c • n₀) x, aux_sym_7494 (c • n₁) y, aux_sym_7494 (x ⊞₂ c • n₀),
    ← aux_sym_5591.aux_lem_58 (aux_lem_20007 T.fld_1496 c) ((aux_sym_5591.box T.fld_1496 hy.1 (T.keep.smul c)).aux_lem_238 c) (hx.1.aux_lem_238 c),
    aux_sym_7494 (y ⊞₂ c • n₁) x, ← aux_sym_5591.aux_lem_58 (aux_lem_20007 T.aux_sym_6252 c) (hx.2.aux_lem_238 c) (hy.2.aux_lem_238 c)]

theorem aux_lem_18995 (hx : aux_sym_10020.aux_sym_5591 n₀ n₀' x) : aux_sym_6129 x (n₀ ⊞₂ n₁) = aux_sym_6129 x n₀ + aux_sym_6129 x n₁ := by
  rw [aux_sym_7494, aux_sym_5591.aux_lem_27896 T.fld_1496 T.keep hx, add_comm]

theorem nnreal_card_eq_of_zmod_lem_4 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, AuxNs4553 n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    aux_sym_312 p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = aux_sym_312 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [aux_eq_lem_16612 (z' := fun v => z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v aux_sym_6589 => T.shift (hz v aux_sym_6589).1 c]
  have h1 := card_eq_of_nnreal_lem_2 (z := fun v => z v ⊞₂ c • n₁) C s T.fld_1496
    (fun v aux_sym_6589 => aux_sym_5591.box T.fld_1496 (hz v aux_sym_6589).1 (T.keep.smul c)) c
  have h2 := card_eq_of_nnreal_lem_2 (z := z) C s T.aux_sym_6252 (fun v aux_sym_6589 => (hz v aux_sym_6589).2) c
  rw [h1, h2, ← T.shift (T.of_zmod_finset_lem_22 hz s).1]

end AuxNs21

theorem eq_zero_of_zmod_finset_lem_3 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, aux_sym_6129 (z v) n = 0 ∧ aux_sym_6129 (z v) n' = 0) (s) : aux_sym_6129 (aux_sym_312 p C z s) n = 0 := by
  have h1 := sum_le_lem_237 C s n (z := z)
  have h2 := sum_le_lem_237 C s n' (z := z)
  rw [Finset.sum_eq_zero fun v aux_sym_6589 => (h v aux_sym_6589).1] at h1
  rw [Finset.sum_eq_zero fun v aux_sym_6589 => (h v aux_sym_6589).2] at h2
  have h3 := aux_lem_31573 C s hn fun v aux_sym_6589 => (by simp [aux_sym_10020.aux_sym_5591, (h v aux_sym_6589).1, (h v aux_sym_6589).2] : aux_sym_10020.aux_sym_5591 n n' (z v))
  unfold aux_sym_10020.aux_sym_5591 at h3; linarith

theorem aux_lem_25878 : aux_sym_5666 p 0 := by
  exact aux_sym_5666.const 0

theorem aux_sym_75 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have : (γ * γ') μ ≤ C := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

private theorem eq_of_lin_indep_zmod_lem_2 {d d' : auxDef_270 p} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → AuxNs781 p, (∀ α, AuxNs5229 p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : auxDef_270 p →ₗ[ZMod p] auxDef_270 p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ => Finsupp.filter_add,
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β => (Finsupp.filter_eq_self_iff _ _).2 fun n hn =>
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α => LinearMap.exists_extend (b.coord α)
  have aux_sym_6589 : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β => by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α => g α ∘ₗ π, fun α => ⟨fun h0 => ?_, ?_⟩, fun α β => by simp [hπ, aux_sym_6589]⟩
  · simpa [hπ, aux_sym_6589] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section AuxNs857

variable (B : AuxNs857 p M) {d d' : auxDef_270 p} {a b a' b' : ℝ → ℝ≥0}

theorem aux_sym_7334 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.aux_sym_3689 aux_lem_25878 0 hd

private theorem aux_eq_lem_14483 (hd : d ≠ 0) : AuxNs5943 {x | ∃ a, aux_sym_5666 p a ∧ B.F a d = x} := by
  refine ⟨⟨0, aux_lem_25878, aux_sym_7334 B hd⟩, ?_, ?_⟩
  · rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, ha.smul c, B.aux_sym_3689 ha c hd⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, B.aux_sym_8892 ha hb hd⟩

theorem dist_eq_lem_139 (ha : aux_sym_5666 p a) (ha' : aux_sym_5666 p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, aux_sym_5666 p g → aux_sym_5666 p g' → Integrable (fun μ => (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' => aux_sym_75 B.aux_eq_zero_lem_292 hg hg'
  rw [aux_sym_10020.dist_lem, ← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604, B.aux_eq_lem_7142 ha ha hd, B.aux_eq_lem_7142 ha' ha' hd, B.aux_eq_lem_7142 ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

theorem dist_of_lin_indep_zmod_lem (hd : LinearIndependent (ZMod p) ![d, d']) (ha : aux_sym_5666 p a) (hb : aux_sym_5666 p b)
    (ha' : aux_sym_5666 p a') (hb' : aux_sym_5666 p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, h_step_42809⟩ := eq_of_lin_indep_zmod_lem_2 hd
  obtain ⟨K, hK, hm, -⟩ := B.aux_lem_3432 ![d, d'] φ hφ h_step_42809
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → aux_sym_6129 (x ⊞₂ y) z = aux_sym_6129 x z + aux_sym_6129 y z := @fun x y z hx hy hz => by
    rw [aux_sym_876, hK.add _ hx _ hy _ hz, aux_sym_876 z x, aux_sym_876 z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → aux_sym_6129 z (x ⊞₂ y) = aux_sym_6129 z x + aux_sym_6129 z y := fun hx hy hz => hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have aux_sym_7858 := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at aux_sym_7858
  simp only [aux_sym_10020.dist_lem, ← aux_sym_10020.aux_sym_2604]
  rw [e1, e2, aux_sym_7858]
  linarith [B.aux_sym_2729 ha hb hd, B.aux_sym_2729 ha hb' hd, B.aux_sym_2729 ha' hb hd, B.aux_sym_2729 ha' hb' hd, aux_sym_876 (B.F b d') (B.F a d),
    aux_sym_876 (B.F b' d') (B.F a' d), aux_sym_876 (B.F b d') (B.F a' d), aux_sym_876 (B.F a' d) (B.F a d), aux_sym_876 (B.F b' d') (B.F b d')]

end AuxNs857

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
