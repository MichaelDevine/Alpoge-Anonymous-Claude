module
public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55

public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55
public import Proofs.Measure.MeasureZmodPrimeEq44
public import Proofs.Measure.MeasureZmodPrimeEq37
public import Proofs.Measure.MeasureZmodPrime133
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurePrimeNnrealEq2
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasureMatrixSubmoduleEq4
public import Proofs.ZMod.ZmodPrimeNnrealMem
public import Proofs.Measure.MeasureIntegrableIntegralEq40
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Submodule.SubmoduleLinIndepZmod2
public import Proofs.Measure.MeasureZmodPrime121
public import Proofs.ZMod.ZmodPrimeNnreal35
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDistLe16
public import Proofs.Measure.MeasurableMeasureIntegrable74

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1062
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}

private theorem aux_le_lem_6791 (a b : aux_decl_584 r) : 0 ≤ primeSumDef p 1 a b := by
  unfold primeSumDef aux_sym_9833.Cone.aux_decl_156 integralPrimeNnrealDef
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun μ => ?_
  positivity

private theorem aux_eq_lem_7163 {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (ι : ℕ ↪ ℕ) (w : AuxNs269) :
    aux_sym_2804 (zmodDef_159 S 1 a (zmodDef_278 ι r) w) ^ 2 = primeSumDef p 1 a a := by
  have hU : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704 (ι := ι)
  rw [← aux_sym_2604]
  exact aux_eq_lem_2989 S ha ha hU w

private theorem of_zmod_nnreal_lem_43 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → AuxNs269} (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v)
    {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : AuxNs269) {y : W.M.F}
    (hy : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W y) :
    auxDef_1809 (zmodNnrealDef_26 S U lam ι r ℓ) (zmodDef_159 S 1 a (zmodDef_278 ι r) w ⊞₂ y) ∧
      aux_sym_6440.AuxNs5301 (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)))
        (zmodDef_159 S 1 a (zmodDef_278 ι r) w ⊞₂ y) := by
  refine ⟨?_, AuxNs4995.aux_lem_29127 (S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)).1.symm
    (aux_lem_19206 S hW hUo hUI h_step_6258 ha haU w) (aux_lem_1709 S hW hUo hUI h_step_6258 hy)⟩
  have h1 := aux_lem_12695 S (ι := ι) hW hUo hUI h_step_6258 hℓ ha haU w
  have h2 := aux_lem_1194 S (ι := ι) (r := r) hW hUo hUI h_step_6258 hℓ hy
  have hT := aux_lem_33065 S (ι := ι) (r := r) hW hUo hUI h_step_6258 hℓ
  rw [AuxNs5076.zmod_iff_lem_15 (p := p)] at h1 h2 ⊢
  have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    intro h
    exact zero_ne_one (OnePoint.coe_injective h)
  have h_step_45449 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h_step_36359 : ((1 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  exact ⟨AuxNs4995.aux_lem_29127 (hT.aux_sym_2786 _ _ aux_sym_3145) h1.1 h2.1, AuxNs4995.aux_lem_29127 (hT.aux_sym_2786 _ _ h_step_45449) h1.2.1 h2.2.1,
    AuxNs4995.aux_lem_29127 (hT.aux_sym_2786 _ _ h_step_36359) h1.2.2 h2.2.2⟩

private theorem le_of_zmod_lem_61 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → AuxNs269} (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {a : aux_decl_584 r} (ha : auxDef_3059 1 a)
    (aux_sym_8343 : AuxNs3837 p a) (w v : OnePoint (ZMod p)) :
    0 ≤ aux_sym_6129 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ w)) (zmodDef_159 S 1 a (zmodDef_278 ι r) (ℓ v)) := by
  have hU : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704 (ι := ι)
  have hUT := AuxNs1876.aux_lem_3949 (r := r) hW hUo hUI
  by_cases hwv : w = v
  · subst hwv
    rw [aux_eq_lem_2989 S hUT ha hU]
    exact aux_le_lem_6791 _ _
  · have hc : AuxNs269.aux_sym_205 p (ℓ v) ≠ AuxNs269.aux_sym_205 p (ℓ w) := by rw [hℓ, hℓ]; exact Ne.symm hwv
    rw [aux_eq_lem_16596 S hUT ha AuxNs1876.aux_lem_26106.1                             aux_sym_8343 hU hc]
    exact aux_le_lem_6791 _ _

private theorem aux_sym_243 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → AuxNs269} (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v)
    (N : Finset (OnePoint (ZMod p))) {aux_sym_5108 : OnePoint (ZMod p) → aux_decl_584 r} (hr : ∀ v, auxDef_3059 1 (aux_sym_5108 v))
    (h_step_11437 : ∀ v, ∀ i j, ∀ μ ∈ U, aux_sym_5108 v i j μ = 0) (hrf : ∀ v, AuxNs3837 p (aux_sym_5108 v))
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W (y v))
    (δ σ : ℝ≥0) (w s : OnePoint (ZMod p)) :
    aux_sym_6129 (zmodDef_159 S 1 (nnrealDef_10 r U δ σ) (zmodDef_278 ι r) (ℓ w))
      (aux_sym_312 p N (fun v => zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) = 0 := by
  set x : OnePoint (ZMod p) → W.M.F := fun v => zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v with h_step_5469
  set Y := aux_sym_312 p N x s with h_step_47949
  set aux_sym_10777 := S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) with h_step_52117
  set h_step_50721 := S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) with h_step_22874
  have hU : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704 (ι := ι)
  obtain ⟨h_step_19063, h_step_45970, h_step_25519⟩ := S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)
  have h_step_45742 : AuxNs6681 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)) aux_sym_10777 := MeasureSubmoduleNs3.aux_lem_9831 S h_step_6258.pf le_rfl
  have h_step_46842 : AuxNs3846 aux_sym_10777 := by
    rw [h_step_52117, MeasureSubmoduleNs3.finset_lem_34 S h_step_6258.pf]
    exact (MeasureSubmoduleNs3.finset_lem_12 (fun l => MeasureSubmoduleNs3.aux_lem_6546 S h_step_6258.pf (MeasureSubmoduleNs3.aux_lem_19671 l)) (r + 1)).1
  have aux_sym_9255 : aux_sym_10777 ⊞₂ h_step_50721 = 0 := h_step_19063
  have h_step_39707 : h_step_50721 ⊞₂ aux_sym_10777 = 0 := by rw [aux_sym_7494]; exact aux_sym_9255
  have h_step_21305 : ∀ v ∈ N, aux_sym_6129 (x v) aux_sym_10777 = 0 ∧ aux_sym_6129 (x v) h_step_50721 = 0 := by
    intro v aux_sym_6589
    obtain ⟨-, h_step_16070, hyz⟩ := aux_eq_zero_lem_1848 (AuxNs2796.aux_lem_10851 h_step_19063) ⟨h_step_45970, AuxNs2796.iff_of_finset_lem_6.2 h_step_25519⟩
      ⟨h_step_46842, AuxNs2796.iff_of_finset_lem_6.2 h_step_45742⟩ (hy v aux_sym_6589)
    have t1 := aux_sym_10207.MeasureMatrixNs10.aux_le_lem_6731 S (ι := ι) h_step_6258 (hr v) (h_step_11437 v) (ℓ v)
    have t2 := aux_sym_10207.MeasureMatrixNs10.aux_le_lem_1890 S (ι := ι) h_step_6258 (hr v) (h_step_11437 v) (ℓ v)
    change 0 ≤ aux_sym_6129 (zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v)) aux_sym_10777 at t1
    change 0 ≤ aux_sym_6129 (zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v)) h_step_50721 at t2
    have aux_sym_8407 := aux_lem_27896 aux_sym_10777 (zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v)) (y v)
    have aux_sym_6691 := aux_lem_27896 h_step_50721 (zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v)) (y v)
    have o := aux_le_lem_7342 aux_sym_9255 (x v)
    rw [aux_sym_876 aux_sym_10777, aux_sym_876 aux_sym_10777, aux_sym_876 aux_sym_10777] at aux_sym_8407
    rw [aux_sym_876 h_step_50721, aux_sym_876 h_step_50721, aux_sym_876 h_step_50721] at aux_sym_6691
    rw [aux_sym_876] at h_step_16070 hyz
    constructor <;> linarith
  have h_step_27161 : aux_sym_6129 Y aux_sym_10777 = 0 := AuxNs1557.eq_zero_of_zmod_finset_lem_3 aux_sym_9255 h_step_21305 s
  have h_step_29079 : aux_sym_6129 Y h_step_50721 = 0 := AuxNs1557.eq_zero_of_zmod_finset_lem_3 h_step_39707 (fun v aux_sym_6589 => (h_step_21305 v aux_sym_6589).symm) s
  obtain ⟨w', hw'⟩ : ∃ w' : OnePoint (ZMod p), w' ≠ w := by
    by_cases hs : w = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, Ne.symm hs⟩
  have aux_sym_2202 : ∀ u : OnePoint (ZMod p), ∀ v ∈ N, 0 ≤ aux_sym_6129 (x v) (AuxNs1876.aux_sym_283 S U lam ι r (ℓ u)) := by
    intro u v aux_sym_6589
    have e1 := le_of_zmod_lem_61 S hW hUo hUI ι hℓ (hr v) (hrf v) u v
    have e2 : aux_sym_6129 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ u)) (y v) = 0 :=
      aux_sym_9868 (aux_lem_11483 S (AuxNs1876.aux_lem_3949 hW hUo hUI) hU _) (MeasurableMeasureNs63.aux_lem_3490 S (AuxNs1876.aux_lem_3949 hW hUo hUI) ι _)
        (hy v aux_sym_6589)
    have aux_sym_8407 := aux_lem_27896 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ u)) (zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v)) (y v)
    have aux_sym_6691 := aux_lem_27896 (x v) (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ u)) (((r : ℝ≥0) / 2) • h_step_50721)
    rw [eq_of_nnreal_lem_359, (h_step_21305 v aux_sym_6589).2, mul_zero] at aux_sym_6691
    rw [aux_sym_876 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ u)) (x v)] at aux_sym_8407
    change _ ≤ aux_sym_6129 (x v) (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_step_50721) at aux_sym_6691
    have : aux_sym_6129 (x v) (AuxNs1876.aux_sym_283 S U lam ι r (ℓ u)) =
        aux_sym_6129 (x v) (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_step_50721) := rfl
    linarith
  have h_step_22216 : AuxNs269.aux_sym_205 p (ℓ w) ≠ AuxNs269.aux_sym_205 p (ℓ w') := by rw [hℓ, hℓ]; exact Ne.symm hw'
  have h_step_48206 : AuxNs1876.aux_sym_283 S U lam ι r (ℓ w) ⊞₂ AuxNs1876.aux_sym_283 S U lam ι r (ℓ w') = 0 :=
    AuxNs1876.aux_lem_28620 S hW hUo hUI h_step_6258 h_step_22216
  have h_step_29990 : aux_sym_6129 Y (AuxNs1876.aux_sym_283 S U lam ι r (ℓ w)) = 0 := by
    refine AuxNs1557.eq_zero_of_zmod_finset_lem_3 h_step_48206 (fun v aux_sym_6589 => ?_) s
    have a1 := aux_sym_2202 w v aux_sym_6589
    have a2 := aux_sym_2202 w' v aux_sym_6589
    have o := aux_le_lem_7342 h_step_48206 (x v)
    constructor <;> linarith
  have h_step_11743 : aux_sym_5591 h_step_50721 aux_sym_10777 Y := by
    have hk := aux_lem_1503 (C := N) (z := x) (aux_sym_6440.aux_sym_9799.symm h_step_19063)
      (fun v aux_sym_6589 => (of_zmod_nnreal_lem_43 S hW hUo hUI h_step_6258 ι hℓ (hr v) (h_step_11437 v) (ℓ v) (hy v aux_sym_6589)).2) s
    exact (aux_sym_6440.aux_sym_9799.aux_sym_6701 (aux_sym_6440.aux_sym_9799.symm h_step_19063) Y).1 hk
  have h_step_40288 : aux_sym_5591 h_step_50721 aux_sym_10777 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ w)) :=
    (aux_sym_6440.aux_sym_9799.aux_sym_6701 (aux_sym_6440.aux_sym_9799.symm h_step_19063) _).1 (AuxNs1876.aux_lem_14290 S hW hUo hUI h_step_6258 (ℓ w))
  have h_step_6808 : aux_sym_6129 Y (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ w)) = 0 := by
    have h := aux_sym_5591.aux_lem_27896 (aux_lem_20007 h_step_39707 ((r : ℝ≥0) / 2)) (h_step_40288.aux_lem_238 _) (h_step_11743.aux_lem_238 _)
    have e : aux_sym_6129 Y (AuxNs1876.aux_sym_283 S U lam ι r (ℓ w)) =
        aux_sym_6129 Y (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ w) ⊞₂ ((r : ℝ≥0) / 2) • h_step_50721) := rfl
    rw [← e, h_step_29990, eq_of_nnreal_lem_359, h_step_29079, mul_zero, add_zero] at h
    exact h.symm
  rw [MeasurableMeasureNs63.nnreal_lem_4 S hW hUo hUI h_step_6258 ι δ σ (ℓ w), aux_sym_876]
  have h := aux_sym_5591.aux_lem_27896 (aux_lem_20007 aux_sym_9255 (σ - δ * (r : ℝ≥0) / 2)) ((h_step_40288.symm.smul δ).aux_lem_238 _)
    (h_step_11743.symm.aux_lem_238 _)
  rw [h, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h_step_6808, h_step_27161, mul_zero, mul_zero, add_zero]

theorem sum_le_of_zmod_nnreal_lem_10 (hW : aux_sym_9833.auxDef_5356) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ aux_decl_165 p ∧ ∃ lam : ℝ≥0, AuxNs149 p (aux_sym_9676 (U k)) lam)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p)))
    (a b : OnePoint (ZMod p) → κ → ℝ≥0) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v)
    {Δ : Type} {Z' : aux_sym_1797 → Δ} (hZ' : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).auxDef_7216 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k)))
            (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, b v k • aux_sym_9676 (U k)))) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k)))
        (fun v => aux_sym_9833.Cone.auxDef_5939 1 (∑ k, b v k • aux_sym_9676 (U k))) 0 + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  classical
  have hUo : ∀ k, IsOpen (U k) ∧ U k ⊆ aux_decl_165 p := fun k => ⟨(hU k).1, (hU k).2.1⟩
  have hoff : ∀ v ∈ N, (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W (y v) := fun v aux_sym_6589 => aux_sym_34.aux_sym_90 (hy v aux_sym_6589) hZ'
  have h_step_44532 : ∀ (c : κ → ℝ≥0) (T : Finset κ), Measurable (∑ k ∈ T, c k • aux_sym_9676 (U k)) ∧
      ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, c k • aux_sym_9676 (U k)) μ ≤ B := fun c T => MeasurableMeasureNs63.measurable_nnreal_le_of_finset_lem U hUo c T
  have aux_sym_9572 : ∀ (v : OnePoint (ZMod p)) (T : Finset κ),
      auxDef_3059 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ T, a v k • aux_sym_9676 (U k))) (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ T, b v k • aux_sym_9676 (U k)))) :=
    fun v T => MeasurableMeasureNs63.of_nnreal_lem_192 (h_step_44532 (a v) T).1 (h_step_44532 (b v) T).1 (h_step_44532 (a v) T).2 (h_step_44532 (b v) T).2
  have key : ∀ T : Finset κ,
      aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ T, a v k • aux_sym_9676 (U k)))
        (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ T, b v k • aux_sym_9676 (U k)))) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 =
      ∑ k ∈ T, primeSumDef p 1 (nnrealDef_10 r (U k) (aux_sym_3839 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (nnrealDef_10 r (U k) (aux_sym_3839 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hU' : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704 (ι := ι)
      have e0 : ∀ v ∈ N, zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ (∅ : Finset κ), a v k • aux_sym_9676 (U k)))
          (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ (∅ : Finset κ), b v k • aux_sym_9676 (U k)))) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v = y v := by
        intro v _
        have ht : aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ (∅ : Finset κ), a v k • aux_sym_9676 (U k)))
            (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ (∅ : Finset κ), b v k • aux_sym_9676 (U k))) =
            (0 : ℝ≥0) • aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ (∅ : Finset κ), a v k • aux_sym_9676 (U k)))
              (aux_sym_9833.Cone.auxDef_5939 1 (∑ k ∈ (∅ : Finset κ), b v k • aux_sym_9676 (U k))) := by
          funext i j μ
          simp [aux_sym_709, aux_sym_9833.Cone.auxDef_5939]
        rw [ht, eq_of_nnreal_lem_439 S (aux_sym_9572 v ∅) 0 hU', aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_7494, aux_sym_4274]
      rw [aux_eq_lem_16612 e0 s]
      simp
    | insert k T hk ih =>
      obtain ⟨lam, h_step_6258⟩ := (hU k).2.2
      set aux_sym_5108 : OnePoint (ZMod p) → aux_decl_584 r := fun v => aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ j ∈ T, a v j • aux_sym_9676 (U j)))
        (aux_sym_9833.Cone.auxDef_5939 1 (∑ j ∈ T, b v j • aux_sym_9676 (U j))) with h_step_12352
      have hr : ∀ v, auxDef_3059 1 (aux_sym_5108 v) := fun v => aux_sym_9572 v T
      have h_step_11437 : ∀ v, ∀ i j, ∀ μ ∈ U k, aux_sym_5108 v i j μ = 0 := by
        intro v i j μ hμ
        simp only [h_step_12352, aux_sym_709, aux_sym_9833.Cone.auxDef_5939]
        split_ifs
        · simp only [Pi.add_apply, Pi.smul_apply, MeasurableMeasureNs63.sum_eq_zero_of_nnreal_finset_lem_3 U hdisj (a v) hk μ hμ,
            MeasurableMeasureNs63.sum_eq_zero_of_nnreal_finset_lem_3 U hdisj (b v) hk μ hμ, add_zero]
          exact smul_zero _
        · simp
      have hrf : ∀ v, AuxNs3837 p (aux_sym_5108 v) := fun v => MeasurableMeasureNs63.of_nnreal_lem_279 _ _
      set x : OnePoint (ZMod p) → W.M.F := fun v => zmodDef_159 S 1 (aux_sym_5108 v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v with hx
      have h_step_13455 : ∀ v, auxDef_3059 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (a v k • aux_sym_9676 (U k))) (aux_sym_9833.Cone.auxDef_5939 1 (b v k • aux_sym_9676 (U k)))) := by
        intro v
        have h := aux_sym_9572 v {k}
        simpa using h
      have e1 : ∀ v ∈ N, zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ j ∈ insert k T, a v j • aux_sym_9676 (U j)))
          (aux_sym_9833.Cone.auxDef_5939 1 (∑ j ∈ insert k T, b v j • aux_sym_9676 (U j)))) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v =
          zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 ((fun v => a v k) v • aux_sym_9676 (U k)))
            (aux_sym_9833.Cone.auxDef_5939 1 ((fun v => b v k) v • aux_sym_9676 (U k)))) (zmodDef_278 ι r) (ℓ v) ⊞₂ x v := by
        intro v aux_sym_6589
        rw [Finset.sum_insert hk, Finset.sum_insert hk, MeasurableMeasureNs63.of_nnreal_lem_321]
        exact MeasurableMeasureNs63.aux_sym_2044 S (h_step_13455 v) (hr v) ι (ℓ v) (hoff v aux_sym_6589)
      have hkx : ∀ v ∈ N, auxDef_1809 (zmodNnrealDef_26 S (U k) lam ι r ℓ) (x v) := fun v aux_sym_6589 =>
        (of_zmod_nnreal_lem_43 S hW (hU k).1 (hU k).2.1 h_step_6258 ι hℓ (hr v) (h_step_11437 v) (ℓ v) (hoff v aux_sym_6589)).1
      have aux_sym_8910 : ∀ v ∈ N, aux_sym_6440.AuxNs5301 (S.finsetDef_187 (aux_sym_9676 (U k)) lam ι 0 (r + 1)) (S.aux_sym_10777 (aux_sym_9676 (U k)) ι (low p 0 (r + 1))) (x v) :=
        fun v aux_sym_6589 => (of_zmod_nnreal_lem_43 S hW (hU k).1 (hU k).2.1 h_step_6258 ι hℓ (hr v) (h_step_11437 v) (ℓ v) (hoff v aux_sym_6589)).2
      rw [aux_eq_lem_16612 e1 s, nnreal_sum_mem_of_zmod_lem S hW (hU k).1 (hU k).2.1 h_step_6258 hℓ N (fun v => a v k) (fun v => b v k) hkx aux_sym_8910 s,
        aux_eq_lem_15214, aux_sym_243 S hW (hU k).1 (hU k).2.1 h_step_6258 ι hℓ N hr h_step_11437 hrf hoff _ _ _ s, ih,
        aux_eq_lem_7163 S (MeasurableMeasureNs63.of_nnreal_lem_340 hW (hU k).1 (hU k).2.1 _ _) ι, Finset.sum_insert hk]
      ring
  have h := key Finset.univ
  have h2 := MeasurableMeasureNs63.nnreal_sum_le_of_zmod_lem_2 (r := r) U hUo hdisj N a b
  linarith

end aux_sym_10207.AuxNs829.AuxNs1062
