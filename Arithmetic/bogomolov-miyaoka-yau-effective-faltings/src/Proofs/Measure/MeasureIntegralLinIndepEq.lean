module

public import Proofs.Measure.MeasurableMeasureIntegral5
public import Proofs.General.NnrealSum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5099
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

section AuxNs6255
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem eq_of_zmod_lem_284 (v : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v) = v :=
  Function.leftInverse_invFun (aux_sym_138 p).injective v
theorem aux_eq_lem_16612 (h : ∀ v ∈ N, z v = z' v) : aux_sym_312 p N z s = aux_sym_312 p N z' s :=
  aux_eq_lem_12947 p _ _ _ _ (Finset.forall_mem_map.2 fun v aux_sym_6589 => by simpa using h v aux_sym_6589)
theorem dist_sum_le_lem_34 : dist (aux_sym_312 p N z s) (aux_sym_312 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (dist_sum_le_lem_6 p _ _ _ _).trans_eq (by simp)
theorem aux_eq_zero_lem_2115 : aux_sym_312 p N (fun _ => (0 : M.F)) s = 0 := aux_eq_zero_lem_1539 p _ _
theorem aux_eq_lem_11808 (s') : aux_sym_2804 (aux_sym_312 p N z s) = aux_sym_2804 (aux_sym_312 p N z s') := aux_eq_lem_14450 p _ _ _ _
variable {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_5591 n n' (z v))
include hn hk
theorem aux_lem_31573 : aux_sym_5591 n n' (aux_sym_312 p N z s) :=
  (hn.aux_sym_6701 _).1 (aux_lem_9654 p _ _ _ hn (Finset.forall_mem_map.2 fun v aux_sym_6589 => by
    simpa using (hn.aux_sym_6701 _).2 (hk v aux_sym_6589)))
theorem card_eq_of_nnreal_lem_2 (c : ℝ≥0) : aux_sym_312 p N (fun v => z v ⊞₂ c • n) s = aux_sym_312 p N z s ⊞₂ (N.card * c) • n := by
  have := sum_eq_of_nnreal_lem_13 p (N.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) hn
    (Finset.forall_mem_map.2 fun v aux_sym_6589 => by simpa using (hn.aux_sym_6701 _).2 (hk v aux_sym_6589)) fun _ => c
  simpa [aux_sym_312] using this
end AuxNs6255

section auxDef_12235
variable {s t : OnePoint (ZMod p)}
theorem eq_zero_of_zmod_lem_12 (s : OnePoint (ZMod p)) : auxDef_13650 s (zmodDef_275 s) = 0 := iff_of_zmod_lem_13.2 rfl
theorem aux_ne_zero_lem_268 (h : s ≠ t) : auxDef_13650 s (zmodDef_275 t) ≠ 0 := mt iff_of_zmod_lem_13.1 h
theorem lin_indep_zmod_lem_14 (h : s ≠ t) : LinearIndependent (ZMod p) ![zmodDef_275 s, zmodDef_275 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (auxDef_13650 s) e
    have h₂ := congrArg (auxDef_13650 t) e
    simp only [map_add, _root_.map_smul, eq_zero_of_zmod_lem_12, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (aux_ne_zero_lem_268 h.symm), (mul_eq_zero.1 h₁).resolve_right (aux_ne_zero_lem_268 h)⟩
theorem lin_indep_zmod_lem_13 (h : s ≠ t) : LinearIndependent (ZMod p) ![auxDef_13650 s, auxDef_13650 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (zmodDef_275 s)
    have h₂ := LinearMap.congr_fun e (zmodDef_275 t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, eq_zero_of_zmod_lem_12, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (aux_ne_zero_lem_268 h), (mul_eq_zero.1 h₁).resolve_right (aux_ne_zero_lem_268 h.symm)⟩
end auxDef_12235

variable (B : AuxNs857 p M)
abbrev aux_sym_378 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (zmodDef_275 s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (auxDef_13650 s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (finsuppDef_53 p 0) ⊞₂ B.H γ (finsuppDef_53 p 1)
def aux_sym_9018 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (aux_sym_378 B γ s ⊞₂ hyp B γ s)
abbrev aux_sym_6128 (x : B.M₀.F) : M.F := aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) x
include B in
theorem aux_sym_1852 : M.aux_sym_127 = 1 := by
  rw [← B.mass, aux_sym_3844.aux_sym_127, aux_sym_3844.aux_sym_127, ← B.aux_sym_6360 Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem aux_lem_25490 (d) : B.F γ d = aux_sym_6128 B ((B.B.aux_sym_8338 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem aux_sym_7207 (φ) : B.H γ φ = aux_sym_6128 B ((B.B.aux_sym_8338 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem aux_eq_lem_8122 : V B γ = aux_sym_6128 B (B.B.aux_sym_8338 ⟨γ, hγ⟩).V := by rw [V, aux_lem_25490 B hγ, aux_lem_25490 B hγ, ← aux_sym_1736]; rfl
theorem aux_eq_lem_6087 : V' B γ = aux_sym_6128 B (B.B.aux_sym_8338 ⟨γ, hγ⟩).V' := by rw [V', aux_sym_7207 B hγ, aux_sym_7207 B hγ, ← aux_sym_1736]; rfl
theorem aux_eq_lem_3196 (s) : aux_sym_9018 B γ s = aux_sym_6128 B ((B.B.aux_sym_8338 ⟨γ, hγ⟩).aux_sym_9018 s) := by
  rw [aux_sym_9018, aux_sym_378, hyp, aux_lem_25490 B hγ, aux_sym_7207 B hγ, ← aux_sym_1736, ← aux_sym_10195]; rfl
theorem aux_lem_27520 : aux_sym_6440.aux_sym_9799 (V B γ) (V' B γ) := by
  rw [aux_eq_lem_8122 B hγ, aux_eq_lem_6087 B hγ]
  exact (aux_lem_8935 _ _).2 (AuxNs112.aux_lem_27520 _)
theorem aux_lem_10419 (h : s ≠ t) : aux_sym_6440.aux_sym_9799 (aux_sym_9018 B γ s) (aux_sym_9018 B γ t) := by
  rw [aux_eq_lem_3196 B hγ, aux_eq_lem_3196 B hγ]
  exact (aux_lem_8935 _ _).2 (AuxNs112.aux_lem_15396 _ h)
theorem nnreal_eq_lem_35 (s) : aux_sym_9018 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = aux_sym_378 B γ s ∧
    aux_sym_9018 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [aux_eq_lem_3196 B hγ, aux_eq_lem_8122 B hγ, aux_eq_lem_6087 B hγ, aux_sym_378, hyp, aux_lem_25490 B hγ, aux_sym_7207 B hγ, ← aux_sym_10195, ← aux_sym_10195, ← aux_sym_1736,
    ← aux_sym_1736, (AuxNs112.nnreal_eq_lem_35 _ s).1, (AuxNs112.nnreal_eq_lem_35 _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem aux_lem_25996 (s) : aux_sym_5591 (V B γ) (V' B γ) (aux_sym_9018 B γ' s) ∧ aux_sym_5591 (V B γ) (V' B γ) (aux_sym_378 B γ' s) ∧
    aux_sym_5591 (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.aux_sym_258 ⟨γ', hγ'⟩ ⟨γ, hγ⟩).aux_lem_11901 s
  simp only [aux_sym_5591, ← (aux_lem_27520 B hγ).aux_sym_6701]
  rw [aux_eq_lem_8122 B hγ, aux_eq_lem_6087 B hγ, aux_eq_lem_3196 B hγ', aux_sym_378, hyp, aux_lem_25490 B hγ', aux_sym_7207 B hγ']
  exact ⟨(aux_lem_13510 _ _).2 h.1, (aux_lem_13510 _ _).2 h.2.1, (aux_lem_13510 _ _).2 h.2.2⟩
theorem aux_eq_lem_14929 (h : s ≠ t) : V B γ = aux_sym_378 B γ s ⊞₂ aux_sym_378 B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := aux_lem_27520 B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (aux_sym_7494 _ _).trans o
  have aux_sym_10363 : aux_sym_9018 B γ s ⊞₂ aux_sym_9018 B γ t = 0 := aux_lem_10419 B hγ h
  have aux_sym_1211 := (aux_lem_25996 B hγ hγ s).1
  have kt := (aux_lem_25996 B hγ hγ t).1
  rw [← (nnreal_eq_lem_35 B hγ s).1, ← (nnreal_eq_lem_35 B hγ t).1, ← (nnreal_eq_lem_35 B hγ s).2, ← (nnreal_eq_lem_35 B hγ t).2,
    eq_of_nnreal_lem_160 _ _ _ (aux_sym_5591.aux_eq_lem_12972 o aux_sym_1211 kt), eq_of_nnreal_lem_160 _ _ _ (aux_sym_5591.aux_eq_lem_12972 o' aux_sym_1211.symm kt.symm), aux_sym_10363]
  norm_num

section Products
open Classical
include hγ'
theorem integral_eq_lem_20 (s t) :
    aux_sym_6129 (aux_sym_378 B γ s) (aux_sym_378 B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.aux_eq_lem_7142 hγ hγ' (ne_zero_of_zmod_lem_21 s), B.aux_sym_2729 hγ hγ' (lin_indep_zmod_lem_14 h)]
theorem integral_eq_lem_23 (s t) :
    aux_sym_6129 (aux_sym_378 B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.aux_eq_zero_lem_1381 hγ hγ' (of_zmod_lem_49 t) (ne_zero_of_zmod_lem_21 s) (iff_of_zmod_lem_13.2 h.symm),
    B.aux_lem_32212 hγ hγ' (of_zmod_lem_49 t) (aux_ne_zero_lem_268 (Ne.symm h))]
theorem integral_eq_lem_10 (s t) :
    aux_sym_6129 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.aux_eq_lem_5502 hγ hγ' (of_zmod_lem_49 s),
    B.eq_zero_of_lin_indep_zmod_lem hγ hγ' (of_zmod_lem_49 s) (of_zmod_lem_49 t) (lin_indep_zmod_lem_13 h)]
theorem aux_eq_zero_lem_982 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : aux_sym_6129 (aux_sym_378 B γ s) (aux_sym_378 B γ' t) = 0 ∧
    aux_sym_6129 (aux_sym_378 B γ s) (hyp B γ' t) = 0 ∧ aux_sym_6129 (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [integral_eq_lem_20 B hγ hγ', integral_eq_lem_23 B hγ hγ', integral_eq_lem_10 B hγ hγ', this]
end Products

omit hγ in
def AuxNs11 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ aux_sym_6129 y (aux_sym_378 B γ s) ∧ 0 ≤ aux_sym_6129 y (hyp B γ s)
variable {B} {y y' : M.F}
theorem aux_lem_18311 (h : B.AuxNs3975 y) : AuxNs11 B γ y := fun s =>
  ⟨((h.aux_sym_8338 hγ).1 _ (ne_zero_of_zmod_lem_21 s)).ge, ((h.aux_sym_8338 hγ).2.1 _ (of_zmod_lem_49 s)).ge⟩
include hγ' in
theorem aux_lem_15040 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : AuxNs11 B γ' (aux_sym_378 B γ s) := fun t =>
  ⟨(aux_eq_zero_lem_982 B hγ hγ' h0 s t).1.ge, (aux_eq_zero_lem_982 B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem AuxNs11.box (h : AuxNs11 B γ y) (h' : AuxNs11 B γ y') : AuxNs11 B γ (y ⊞₂ y') := fun s => by
  simp only [aux_sym_876 (y ⊞₂ y')]
  exact ⟨aux_le_lem_7823 (aux_sym_876 y _ ▸ (h s).1) (aux_sym_876 y' _ ▸ (h' s).1),
    aux_le_lem_7823 (aux_sym_876 y _ ▸ (h s).2) (aux_sym_876 y' _ ▸ (h' s).2)⟩
theorem AuxNs11.aux_lem_25996 (h : AuxNs11 B γ y) : aux_sym_5591 (V B γ) (V' B γ) y := by
  have pair := aux_eq_lem_14929 B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine aux_lem_19767 (aux_lem_27520 B hγ) ?_ ?_
  · rw [pair.1]; exact aux_le_lem_7823 (h _).1 (h _).1
  · rw [pair.2]; exact aux_le_lem_7823 (h _).2 (h _).2
theorem AuxNs11.aux_lem_6949 (h : AuxNs11 B γ y) (hst : t ≠ s) : aux_sym_5591 (aux_sym_378 B γ s) (hyp B γ t) y :=
  aux_lem_19767 (B.aux_sym_2786 hγ (of_zmod_lem_49 t) (aux_ne_zero_lem_268 hst)) (h s).1 (h t).2
theorem AuxNs11.aux_lem_26387 (h : AuxNs11 B γ y) (hst : s ≠ t) : aux_sym_6440.AuxNs5301 (aux_sym_9018 B γ s) (aux_sym_9018 B γ t) y := by
  have pos : ∀ u, 0 ≤ aux_sym_6129 y (aux_sym_9018 B γ u) := fun u => by
    rw [aux_sym_9018, eq_of_nnreal_lem_359]
    exact mul_nonneg (NNReal.coe_nonneg _) (aux_le_lem_7823 (h u).1 (h u).2)
  exact ((aux_lem_10419 B hγ hst).aux_sym_6701 y).2 (aux_lem_19767 (aux_lem_10419 B hγ hst) (pos s) (pos t))

theorem aux_sym_10049 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    AuxNs1729 p fun v => aux_sym_9018 B γ (Function.invFun (aux_sym_138 p) v) where
  aux_sym_2786 s s' h := by simpa only [eq_of_zmod_lem_284] using aux_lem_10419 B hγ h
  aux_sym_4357 s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.indicator_fld I ⟨γ, hγ⟩ (congrFun hI)).aux_sym_162 B.mass T card s
    simp only [eq_of_zmod_lem_284, aux_eq_lem_3196 B hγ]
    rw [aux_eq_lem_12801, ← three]
    congr 2
    ext v
    simp [T, aux_sym_138]
theorem AuxNs11.aux_lem_32852 (h : AuxNs11 B γ y) : auxDef_1809 (fun v => aux_sym_9018 B γ (Function.invFun (aux_sym_138 p) v)) y := by
  have h₀ : ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = aux_sym_138 p (0 : ZMod p) := by simp [aux_sym_138]
  have h₁ : ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = aux_sym_138 p (1 : ZMod p) := by simp [aux_sym_138]
  have h₂ : (OnePoint.infty : OnePoint (aux_sym_7932 p)) = aux_sym_138 p OnePoint.infty := by simp [aux_sym_138]
  simp only [auxDef_1809, h₀, h₁]
  rw [h₂]
  simp only [eq_of_zmod_lem_284]
  exact ⟨h.aux_lem_26387 hγ (by simp), h.aux_lem_26387 hγ (by simp), h.aux_lem_26387 hγ (by simp)⟩

omit hγ in
theorem eq_of_nnreal_lem_48 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hy : aux_sym_5591 n n' y) (hy' : aux_sym_5591 n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [aux_sym_7494 _ y', aux_sym_7494 y y', aux_sym_5591.aux_lem_58 (aux_lem_20007 hn c) (hy'.aux_lem_238 c) (hy.aux_lem_238 c)]

theorem card_of_zmod_nnreal_lem_3 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, AuxNs11 B γ (y v)) (s) :
    aux_sym_312 p N (fun v => ω • aux_sym_378 B γ v ⊞₂ y v) s =
      ((N.card * ω - aux_sym_10664 N ω) / 2) • V B γ ⊞₂ aux_sym_10664 N ω • aux_sym_378 B γ (aux_decl_26 N ω s) ⊞₂ aux_sym_312 p N y s := by
  have o := aux_lem_27520 B hγ
  have h_step_24209 := fun v => (aux_lem_25996 B hγ hγ v).1
  have aux_sym_10871 := fun v aux_sym_6589 => (hy v aux_sym_6589).aux_lem_25996 hγ
  have split : ∀ (c : ℝ≥0) v, c • aux_sym_378 B γ v = c • aux_sym_9018 B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (nnreal_eq_lem_35 B hγ v).1, aux_sym_7451, ← mul_smul, mul_one_div]
  have aux_sym_4169 : ∀ v ∈ N, ω • aux_sym_378 B γ v ⊞₂ y v = ω • aux_sym_9018 B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v aux_sym_6589 => by
    rw [split, eq_of_nnreal_lem_48 o ((h_step_24209 v).smul ω) (aux_sym_10871 v aux_sym_6589)]
  have S : aux_sym_312 p N (fun v => ω • aux_sym_9018 B γ v ⊞₂ y v) s = aux_sym_10664 N ω • aux_sym_9018 B γ (aux_decl_26 N ω s) ⊞₂ aux_sym_312 p N y s := by
    have := of_zmod_nnreal_lem_34 p (aux_sym_1852 B) (aux_sym_10049 hγ hI) N (fun v => y (Function.invFun (aux_sym_138 p) v))
      (fun v aux_sym_6589 => by simpa using (hy v aux_sym_6589).aux_lem_32852 hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [eq_of_zmod_lem_284, aux_sym_312] using this
  have weights : aux_sym_10664 N ω / 2 + (N.card * ω - aux_sym_10664 N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using sum_le_lem_209 N fun _ => ω), mul_div_assoc]
  rw [aux_eq_lem_16612 N s aux_sym_4169, card_eq_of_nnreal_lem_2 N s o fun v aux_sym_6589 => aux_sym_5591.box o ((h_step_24209 v).smul ω) (aux_sym_10871 v aux_sym_6589), S,
    ← eq_of_nnreal_lem_48 o ((h_step_24209 _).smul _) (aux_lem_31573 N s o aux_sym_10871), split, aux_sym_7494 (_ • V B γ), eq_of_nnreal_lem_262, weights]

end aux_sym_4249.aux_sym_1256.AuxNs5099
