module

public import Proofs.Measure.MeasurableMeasureIntegral75

public import Proofs.General.Nnreal45

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs5099

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

section AuxNs6255

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem eq_of_zmod_lem_284 (v : OnePoint (ZMod p)) :
    Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v) = v :=
  Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective v

theorem aux_eq_lem_16612 (h : ∀ v ∈ N, z v = z' v) : aux_sym_312 p N z s = aux_sym_312 p N z' s := by
  unfold aux_sym_312
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  simpa only [eq_of_zmod_lem_284] using h u hu

theorem dist_sum_le_lem_34 : dist (aux_sym_312 p N z s) (aux_sym_312 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold aux_sym_312; refine (dist_sum_le_lem_6 p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, eq_of_zmod_lem_284]

theorem aux_eq_zero_lem_2115 : aux_sym_312 p N (fun _ => (0 : M.F)) s = 0 := by unfold aux_sym_312; exact aux_eq_zero_lem_1539 p _ _

theorem aux_eq_lem_11808 (s') : aux_sym_2804 (aux_sym_312 p N z s) = aux_sym_2804 (aux_sym_312 p N z s') := by unfold aux_sym_312; exact aux_eq_lem_14450 p _ _ _ _

variable {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_5591 n n' (z v))

include hn hk

theorem aux_lem_31573 : aux_sym_5591 n n' (aux_sym_312 p N z s) := by
  refine (hn.aux_sym_6701 _).1 (aux_lem_9654 p _ _ _ hn fun v aux_sym_6589 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [eq_of_zmod_lem_284]; exact (hn.aux_sym_6701 _).2 (hk u hu)

theorem card_eq_of_nnreal_lem_2 (c : ℝ≥0) :
    aux_sym_312 p N (fun v => z v ⊞₂ c • n) s = aux_sym_312 p N z s ⊞₂ (N.card * c) • n := by
  unfold aux_sym_312
  rw [sum_eq_of_nnreal_lem_13 p _ _ _ hn (fun v aux_sym_6589 => ?_) (fun _ => c), Finset.sum_const, Finset.card_map,
    nsmul_eq_mul]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [eq_of_zmod_lem_284]; exact (hn.aux_sym_6701 _).2 (hk u hu)

end AuxNs6255

section auxDef_12235

variable {s t : OnePoint (ZMod p)}

theorem eq_zero_of_zmod_lem_12 (s : OnePoint (ZMod p)) : auxDef_13650 s (zmodDef_275 s) = 0 := by
  cases s <;> simp [auxDef_13650, zmodDef_275, aux_sym_928]

theorem aux_ne_zero_lem_268 (h : s ≠ t) : auxDef_13650 s (zmodDef_275 t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [auxDef_13650, zmodDef_275, aux_sym_928, sub_eq_zero, eq_comm]

theorem lin_indep_zmod_lem_14 (h : s ≠ t) : LinearIndependent (ZMod p) ![zmodDef_275 s, zmodDef_275 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [eq_zero_of_zmod_lem_12, aux_ne_zero_lem_268 h.symm] using congrArg (auxDef_13650 t) hab
  · simpa [eq_zero_of_zmod_lem_12, aux_ne_zero_lem_268 h] using congrArg (auxDef_13650 s) hab

theorem lin_indep_zmod_lem_13 (h : s ≠ t) : LinearIndependent (ZMod p) ![auxDef_13650 s, auxDef_13650 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [eq_zero_of_zmod_lem_12, aux_ne_zero_lem_268 h] using LinearMap.congr_fun hab (zmodDef_275 t)
  · simpa [eq_zero_of_zmod_lem_12, aux_ne_zero_lem_268 h.symm] using LinearMap.congr_fun hab (zmodDef_275 s)

end auxDef_12235

private theorem aux_lem_19767 {n n' y : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (h1 : 0 ≤ aux_sym_6129 y n)
    (h2 : 0 ≤ aux_sym_6129 y n') : aux_sym_5591 n n' y := by
  have := hn.aux_le_lem_6218 y; unfold aux_sym_5591; linarith

variable (B : AuxNs857 p M)

abbrev aux_sym_378 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (zmodDef_275 s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (auxDef_13650 s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (finsuppDef_53 p 0) ⊞₂ B.H γ (finsuppDef_53 p 1)

def aux_sym_9018 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (aux_sym_378 B γ s ⊞₂ hyp B γ s)

abbrev aux_sym_6128 (x : B.M₀.F) : M.F := aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) x

private theorem aux_eq_lem_1234 (x y : B.M₀.F) : aux_sym_6128 B (x ⊞₂ y) = aux_sym_6128 B x ⊞₂ aux_sym_6128 B y :=
  aux_sym_3844.aux_sym_1736 _ _ x y

private theorem eq_of_nnreal_lem_466 (t : ℝ≥0) (x : B.M₀.F) : aux_sym_6128 B (t • x) = t • aux_sym_6128 B x :=
  aux_sym_3844.aux_sym_10195 _ _ t x

include B in
theorem aux_sym_1852 : M.aux_sym_127 = 1 := AuxNs857.aux_sym_10508 B

variable {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem aux_lem_25490 (d) : B.F γ d = aux_sym_6128 B ((B.B.aux_sym_8338 ⟨γ, hγ⟩).F d) := by
  unfold AuxNs857.F; exact dite_eq_left hγ

theorem aux_sym_7207 (φ) : B.H γ φ = aux_sym_6128 B ((B.B.aux_sym_8338 ⟨γ, hγ⟩).H φ) := by
  unfold AuxNs857.H; exact dite_eq_left hγ

theorem aux_eq_lem_8122 : V B γ = aux_sym_6128 B (B.B.aux_sym_8338 ⟨γ, hγ⟩).V := by
  rw [V, aux_lem_25490 B hγ, aux_lem_25490 B hγ, ← aux_eq_lem_1234]; rfl

theorem aux_eq_lem_6087 : V' B γ = aux_sym_6128 B (B.B.aux_sym_8338 ⟨γ, hγ⟩).V' := by
  rw [V', aux_sym_7207 B hγ, aux_sym_7207 B hγ, ← aux_eq_lem_1234]; rfl

theorem aux_eq_lem_3196 (s) : aux_sym_9018 B γ s = aux_sym_6128 B ((B.B.aux_sym_8338 ⟨γ, hγ⟩).aux_sym_9018 s) := by
  rw [aux_sym_9018, AuxNs112.aux_sym_9018, eq_of_nnreal_lem_466, aux_eq_lem_1234, ← aux_lem_25490 B hγ, ← aux_sym_7207 B hγ]

theorem aux_lem_27520 : aux_sym_6440.aux_sym_9799 (V B γ) (V' B γ) := by
  rw [aux_eq_lem_8122 B hγ, aux_eq_lem_6087 B hγ]; exact aux_sym_3844.aux_lem_8935 _ _ (AuxNs112.aux_lem_27520 _)

theorem aux_lem_10419 (h : s ≠ t) : aux_sym_6440.aux_sym_9799 (aux_sym_9018 B γ s) (aux_sym_9018 B γ t) := by
  rw [aux_eq_lem_3196 B hγ, aux_eq_lem_3196 B hγ]; exact aux_sym_3844.aux_lem_8935 _ _ (AuxNs112.aux_lem_15396 _ h)

theorem nnreal_eq_lem_35 (s) : aux_sym_9018 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = aux_sym_378 B γ s ∧
    aux_sym_9018 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [aux_eq_lem_3196 B hγ, aux_eq_lem_8122 B hγ, aux_eq_lem_6087 B hγ, aux_sym_378, hyp, aux_lem_25490 B hγ, aux_sym_7207 B hγ, ← eq_of_nnreal_lem_466, ← aux_eq_lem_1234,
    ← eq_of_nnreal_lem_466, ← aux_eq_lem_1234, (AuxNs112.nnreal_eq_lem_35 _ s).1, (AuxNs112.nnreal_eq_lem_35 _ s).2]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem aux_lem_25996 (s) : aux_sym_5591 (V B γ) (V' B γ) (aux_sym_9018 B γ' s) ∧ aux_sym_5591 (V B γ) (V' B γ) (aux_sym_378 B γ' s) ∧
    aux_sym_5591 (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.aux_sym_258 ⟨γ', hγ'⟩ ⟨γ, hγ⟩).aux_lem_11901 s
  have k : ∀ {a}, aux_sym_6440.AuxNs5301 (B.B.aux_sym_8338 ⟨γ, hγ⟩).V (B.B.aux_sym_8338 ⟨γ, hγ⟩).V' a →
      aux_sym_5591 (V B γ) (V' B γ) (aux_sym_6128 B a) := fun h => ((aux_lem_27520 B hγ).aux_sym_6701 _).1 <| by
    rw [aux_eq_lem_8122 B hγ, aux_eq_lem_6087 B hγ]; exact (aux_lem_13510 B.φ (B.aux_sym_6360 Unit)).2 h
  rw [aux_eq_lem_3196 B hγ', aux_sym_378, hyp, aux_lem_25490 B hγ', aux_sym_7207 B hγ']
  exact ⟨k h1, k h2, k h3⟩

theorem aux_eq_lem_14929 (h : s ≠ t) :
    V B γ = aux_sym_378 B γ s ⊞₂ aux_sym_378 B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (aux_lem_25996 B hγ hγ u).1
  have hz : aux_sym_9018 B γ s ⊞₂ aux_sym_9018 B γ t = 0 := aux_lem_10419 B hγ h
  constructor
  · rw [← (nnreal_eq_lem_35 B hγ s).1, ← (nnreal_eq_lem_35 B hγ t).1, eq_of_nnreal_lem_160 (V B γ) _ _
      (aux_sym_5591.aux_eq_lem_12972 (aux_lem_27520 B hγ) (pr s) (pr t)), hz, aux_sym_3680, add_halves, one_smul]
  · rw [← (nnreal_eq_lem_35 B hγ s).2, ← (nnreal_eq_lem_35 B hγ t).2, eq_of_nnreal_lem_160 (V' B γ) _ _
      (aux_sym_5591.aux_eq_lem_12972 ((aux_sym_7494 _ _).trans (aux_lem_27520 B hγ)) (pr s).symm (pr t).symm), hz,
      aux_sym_3680, add_halves, one_smul]

section Products

open Classical

include hγ'

theorem integral_eq_lem_20 (s t) :
    aux_sym_6129 (aux_sym_378 B γ s) (aux_sym_378 B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact AuxNs857.aux_eq_lem_7142 B hγ hγ' (ne_zero_of_zmod_lem_21 s)
  · exact AuxNs857.aux_sym_2729 B hγ hγ' (lin_indep_zmod_lem_14 hst)

theorem integral_eq_lem_23 (s t) :
    aux_sym_6129 (aux_sym_378 B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact AuxNs857.aux_eq_zero_lem_1381 B hγ hγ' (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_21 s) (eq_zero_of_zmod_lem_12 s)
  · exact AuxNs857.aux_lem_32212 B hγ hγ' (of_zmod_lem_49 t) (aux_ne_zero_lem_268 (Ne.symm hst))

theorem integral_eq_lem_10 (s t) :
    aux_sym_6129 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact AuxNs857.aux_eq_lem_5502 B hγ hγ' (of_zmod_lem_49 s)
  · exact AuxNs857.eq_zero_of_lin_indep_zmod_lem B hγ hγ' (of_zmod_lem_49 s) (of_zmod_lem_49 t) (lin_indep_zmod_lem_13 hst)

theorem aux_eq_zero_lem_982 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : aux_sym_6129 (aux_sym_378 B γ s) (aux_sym_378 B γ' t) = 0 ∧
    aux_sym_6129 (aux_sym_378 B γ s) (hyp B γ' t) = 0 ∧ aux_sym_6129 (hyp B γ s) (hyp B γ' t) = 0 := by
  have hint : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, h0]
  rw [integral_eq_lem_20 B hγ hγ', integral_eq_lem_23 B hγ hγ', integral_eq_lem_10 B hγ hγ', hint, neg_zero]
  exact ⟨ite_self 0, ite_self 0, ite_self 0⟩

end Products

omit hγ in
def AuxNs11 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ aux_sym_6129 y (aux_sym_378 B γ s) ∧ 0 ≤ aux_sym_6129 y (hyp B γ s)

variable {B} {y y' : M.F}

theorem aux_lem_18311 (h : B.AuxNs3975 y) : AuxNs11 B γ y := fun s =>
  ⟨le_of_eq ((AuxNs857.AuxNs3975.aux_sym_8338 h hγ).1 _ (ne_zero_of_zmod_lem_21 s)).symm,
    le_of_eq ((AuxNs857.AuxNs3975.aux_sym_8338 h hγ).2.1 _ (of_zmod_lem_49 s)).symm⟩

include hγ' in
theorem aux_lem_15040 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : AuxNs11 B γ' (aux_sym_378 B γ s) := fun t =>
  ⟨le_of_eq (aux_eq_zero_lem_982 B hγ hγ' h0 s t).1.symm,
    le_of_eq (aux_eq_zero_lem_982 B hγ hγ' h0 s t).2.1.symm⟩

omit hγ in
theorem AuxNs11.box (h : AuxNs11 B γ y) (h' : AuxNs11 B γ y') : AuxNs11 B γ (y ⊞₂ y') := fun s => by
  rw [aux_sym_876, aux_sym_876 _ (hyp B γ s)]
  exact ⟨aux_le_lem_7823 (by rw [aux_sym_876]; exact (h s).1) (by rw [aux_sym_876]; exact (h' s).1),
    aux_le_lem_7823 (by rw [aux_sym_876]; exact (h s).2) (by rw [aux_sym_876]; exact (h' s).2)⟩

omit hγ in
private theorem le_of_zmod_lem_46 (h : AuxNs11 B γ y) (s : OnePoint (ZMod p)) : 0 ≤ aux_sym_6129 y (aux_sym_9018 B γ s) := by
  rw [aux_sym_9018, eq_of_nnreal_lem_359]; exact mul_nonneg (by positivity) (aux_le_lem_7823 (h s).1 (h s).2)

omit hγ in
private theorem aux_lem_17498 :
    aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [aux_sym_138]

omit hγ in
private theorem zmod_eq_lem_54 :
    aux_sym_138 (K := aux_sym_7932 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [aux_sym_138]

omit hγ in
private theorem aux_eq_lem_5437 :
    aux_sym_138 (K := aux_sym_7932 p) p OnePoint.infty = (OnePoint.infty : OnePoint (aux_sym_7932 p)) := rfl

theorem AuxNs11.aux_lem_25996 (h : AuxNs11 B γ y) : aux_sym_5591 (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := aux_eq_lem_14929 B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine aux_lem_19767 (aux_lem_27520 B hγ) ?_ ?_
  · rw [hV]; exact aux_le_lem_7823 (h _).1 (h _).1
  · rw [hV']; exact aux_le_lem_7823 (h _).2 (h _).2

theorem AuxNs11.aux_lem_6949 (h : AuxNs11 B γ y) (hst : t ≠ s) : aux_sym_5591 (aux_sym_378 B γ s) (hyp B γ t) y :=
  aux_lem_19767 (AuxNs857.aux_sym_2786 B hγ (of_zmod_lem_49 t) (aux_ne_zero_lem_268 hst)) (h s).1 (h t).2

theorem AuxNs11.aux_lem_26387 (h : AuxNs11 B γ y) (hst : s ≠ t) : aux_sym_6440.AuxNs5301 (aux_sym_9018 B γ s) (aux_sym_9018 B γ t) y :=
  (aux_lem_10419 B hγ hst).aux_iff_lem_232.2
    (aux_lem_19767 (aux_lem_10419 B hγ hst) (le_of_zmod_lem_46 h s) (le_of_zmod_lem_46 h t))

open Classical in
theorem aux_sym_10049 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    AuxNs1729 p fun v => aux_sym_9018 B γ (Function.invFun (aux_sym_138 p) v) := by
  refine ⟨fun s s' h => by simpa only [eq_of_zmod_lem_284] using aux_lem_10419 B hγ h, fun s => ?_⟩
  have hT : ({((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), OnePoint.infty} :
      Finset (OnePoint (aux_sym_7932 p))) = Finset.map (aux_sym_138 p)
        {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
          OnePoint.infty} := by
    simp [aux_sym_138]
  have h3 := AuxNs112.AuxNs5483.aux_sym_162 B.mass (B.B.indicator_fld I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  rw [hT, eq_of_zmod_lem_284, aux_eq_lem_3196 B hγ, ← h3]
  simp only [aux_eq_lem_3196 B hγ]
  exact aux_eq_lem_12801 p _ _ _ B.φ (B.aux_sym_6360 Unit)

theorem AuxNs11.aux_lem_32852 (h : AuxNs11 B γ y) : auxDef_1809 (fun v => aux_sym_9018 B γ (Function.invFun (aux_sym_138 p) v)) y := by
  have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
    fun e => zero_ne_one (OnePoint.coe_injective e)
  simp only [auxDef_1809, ← aux_lem_17498, ← zmod_eq_lem_54, ← aux_eq_lem_5437, eq_of_zmod_lem_284]
  exact ⟨h.aux_lem_26387 hγ aux_sym_3145, h.aux_lem_26387 hγ (OnePoint.coe_ne_infty 0),
    h.aux_lem_26387 hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem eq_of_nnreal_lem_48 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hy : aux_sym_5591 n n' y) (hy' : aux_sym_5591 n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [aux_sym_7494 y y', aux_sym_5591.aux_lem_58 (aux_lem_20007 hn c) (hy'.aux_lem_238 c) (hy.aux_lem_238 c), aux_sym_7494 y']

theorem card_of_zmod_nnreal_lem_3 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (N : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, AuxNs11 B γ (y v))
    (s) : aux_sym_312 p N (fun v => ω • aux_sym_378 B γ v ⊞₂ y v) s =
      ((N.card * ω - aux_sym_10664 N ω) / 2) • V B γ ⊞₂ aux_sym_10664 N ω • aux_sym_378 B γ (aux_decl_26 N ω s) ⊞₂ aux_sym_312 p N y s := by
  have aux_sym_2786 := aux_lem_27520 B hγ
  have aux_sym_1102 := fun v => (aux_lem_25996 B hγ hγ v).1
  have aux_sym_6716 : ∀ v ∈ N, ω • aux_sym_378 B γ v ⊞₂ y v = (ω • aux_sym_9018 B γ v ⊞₂ y v) ⊞₂ (ω * (1 / 2)) • V B γ :=
    fun v aux_sym_6589 => by
      rw [← (nnreal_eq_lem_35 B hγ v).1, aux_sym_7451, smul_smul]
      exact eq_of_nnreal_lem_48 aux_sym_2786 ((aux_sym_1102 v).smul ω) ((hy v aux_sym_6589).aux_lem_25996 hγ) _
  have aux_sym_7381 : aux_sym_312 p N (fun v => ω • aux_sym_9018 B γ v ⊞₂ y v) s =
      aux_sym_10664 N ω • aux_sym_9018 B γ (aux_decl_26 N ω s) ⊞₂ aux_sym_312 p N y s := by
    have := of_zmod_nnreal_lem_34 p (aux_sym_1852 B) (aux_sym_10049 hγ hI) N
      (fun v => y (Function.invFun (aux_sym_138 p) v))
      (fun v aux_sym_6589 => by rw [eq_of_zmod_lem_284]; exact (hy v aux_sym_6589).aux_lem_32852 hγ) (fun _ => ω) (fun _ => ω)
      (fun _ _ => rfl) s
    rwa [eq_of_zmod_lem_284] at this
  have hd : aux_sym_10664 N ω ≤ N.card * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using sum_le_lem_209 N (fun _ => ω)
  have hk : aux_sym_10664 N ω * (1 / 2) + (N.card * ω - aux_sym_10664 N ω) / 2 = N.card * (ω * (1 / 2)) := by
    apply NNReal.eq; push_cast [NNReal.coe_sub hd]; ring
  rw [aux_eq_lem_16612 N s aux_sym_6716,
    card_eq_of_nnreal_lem_2 N s aux_sym_2786 (fun v aux_sym_6589 => aux_sym_5591.box aux_sym_2786 ((aux_sym_1102 v).smul ω) ((hy v aux_sym_6589).aux_lem_25996 hγ)), aux_sym_7381,
    ← (nnreal_eq_lem_35 B hγ _).1, aux_sym_7451, smul_smul, aux_sym_7494 _ (_ • aux_sym_9018 B γ _ ⊞₂ _),
    (((aux_sym_1102 _).smul _).eq_of_nnreal_lem_505 aux_sym_2786 _ _).1, hk,
    eq_of_nnreal_lem_48 aux_sym_2786 ((aux_sym_1102 _).smul _) (aux_lem_31573 N s aux_sym_2786 fun v aux_sym_6589 => (hy v aux_sym_6589).aux_lem_25996 hγ)]

end aux_sym_4249.aux_sym_1256.AuxNs5099
