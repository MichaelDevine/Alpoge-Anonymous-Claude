module
public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureZmodLe2
public import Proofs.Measure.MeasurableMeasureZmodEq6
public import Proofs.Measure.MeasureZmodPrimeEqZero2
public import Proofs.Measure.MeasureSubmoduleZmodEq8
public import Proofs.Submodule.SubmodulePrimeNnreal4
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasureFilterDistLe16
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1062
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → AuxNs269}

private theorem eq_of_nnreal_lem_376 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    aux_sym_9833.Cone.auxDef_5939 1 (t • γ) = t • aux_sym_9833.Cone.auxDef_5939 1 γ := by
  funext j μ
  simp only [aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply]
  split_ifs <;> simp

private theorem aux_lem_27491 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) :
    aux_sym_9833.Cone.aux_decl_413 S 1 (fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) (zmodDef_278 ι r) =
      S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
  have hcg : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by
    simpa using aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 (p := p) hUI (1 : ℝ≥0)
  rw [MeasureSubmoduleNs3.aux_eq_lem_11951, S.aux_eq_lem_9565 h_step_6258.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold aux_sym_9833.Cone.aux_decl_413 aux_sym_4249.AuxNs4096.aux_sym_10109.aux_sym_6809
  refine congrArg (aux_sym_4518 Finset.univ) (funext fun l => ?_)
  rw [AuxNs1518.aux_lem_32901]
  exact (aux_sym_9833.Cone.eq_of_measurable_nnreal_lem_4 S (aux_sym_9833.MeasurableMeasureNs77.measurable_lem_83 hUo.measurableSet)
    ⟨p, aux_sym_9833.Cone.AuxNs6610.aux_sym_2097 hW hUI⟩ le_rfl
    (MeasureSubmoduleNs3.aux_lem_19671 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0))) hcg)

private theorem of_nnreal_lem_224 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    {T : aux_decl_584 r} (a b : ℝ≥0)
    (hT : T = a • auxDef_280 r 1 (aux_sym_9676 U) + fun _ => aux_sym_9833.Cone.auxDef_5939 1 (b • aux_sym_9676 U)) (u : AuxNs269) :
    zmodDef_159 S 1 T (zmodDef_278 ι r) u =
      a • zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) u ⊞₂ b • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
  have hst : aux_sym_9833.AuxNs5949 1 (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) :=
    aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have aux_sym_5944 : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704
  have hUT : auxDef_3059 1 (auxDef_280 r 1 (aux_sym_9676 U)) := AuxNs1876.aux_lem_3949 hW hUo hUI
  have hC : auxDef_3059 1 (fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) := fun _ => hst
  have h_step_22780 : auxDef_3059 1 (a • auxDef_280 r 1 (aux_sym_9676 U)) := fun i => aux_sym_9833.AuxNs2231.of_nnreal_lem_350 a (hUT i)
  have hb : (fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (b • aux_sym_9676 U)) =
      b • fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) := by
    funext i
    rw [eq_of_nnreal_lem_376]
    rfl
  have h_step_6004 : auxDef_3059 1 (b • fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) :=
    fun i => aux_sym_9833.AuxNs2231.of_nnreal_lem_350 b (hC i)
  rw [hT, hb, aux_eq_lem_12746 S h_step_22780 h_step_6004 aux_sym_5944, eq_of_nnreal_lem_439 S hUT a aux_sym_5944, eq_of_nnreal_lem_439 S hC b aux_sym_5944,
    aux_eq_lem_16253 S hC (fun _ => rfl) aux_sym_5944, aux_lem_27491 S hW hUo hUI h_step_6258]

theorem nnreal_sum_mem_of_zmod_lem (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0)
    {x : OnePoint (ZMod p) → W.M.F} (hx : ∀ v ∈ N, auxDef_1809 (zmodNnrealDef_26 S U lam ι r ℓ) (x v))
    (hxl : ∀ v ∈ N, aux_sym_6440.AuxNs5301 (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (x v))
    (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (a v • aux_sym_9676 U)) (aux_sym_9833.Cone.auxDef_5939 1 (b v • aux_sym_9676 U)))
        (zmodDef_278 ι r) (ℓ v) ⊞₂ x v) s =
      zmodDef_159 S 1 (nnrealDef_10 r U (aux_sym_3839 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (zmodDef_278 ι r) (ℓ (zmodNnrealFinsetDef_21 N a s)) ⊞₂
        aux_sym_312 p N x s := by
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) :=
    (S.aux_lem_12406 h_step_6258 0 (r + 1)).1
  have h_step_45072 : S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) ⊞₂ S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) = 0 := h_step_19063
  have h_step_25364 : S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) ⊞₂ S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) = 0 := by
    rw [AuxNs3948.aux_sym_7494]; exact h_step_45072
  have hP : ∀ u : AuxNs269, aux_sym_10020.aux_sym_5591 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1))
      (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) u) := fun u =>
    (AuxNs2796.aux_lem_2137 h_step_19063.symm (AuxNs1876.aux_lem_14290 S hW hUo hUI h_step_6258 (r := r) (ι := ι) u)).symm
  have aux_sym_2202 : ∀ u : AuxNs269, aux_sym_10020.aux_sym_5591 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1))
      (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) :=
    fun u => aux_sym_5591.box h_step_45072 (hP u) ((aux_lem_7677 h_step_25364).symm.smul _)
  have hUT : ∀ u : AuxNs269, zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) u =
      (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) ⊞₂
        ((r : ℝ≥0) / 2) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) :=
    fun u => (aux_sym_5591.aux_lem_114 (aux_lem_20007 h_step_25364 _) ((hP u).symm.aux_lem_238 _)).symm
  have hxp : ∀ v ∈ N, aux_sym_10020.aux_sym_5591 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) (x v) :=
    fun v aux_sym_6589 => (AuxNs2796.aux_lem_2137 h_step_19063.symm (hxl v aux_sym_6589)).symm
  have hmul : ∀ (t c : ℝ≥0) (u : AuxNs269),
      t • zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) u ⊞₂ c • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) =
        t • (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) ⊞₂
          (t * ((r : ℝ≥0) / 2) + c) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
    intro t c u
    conv_lhs => rw [hUT u]
    rw [AuxNs3948.aux_sym_7451, smul_smul, AuxNs3948.eq_of_nnreal_lem_413]
  have hA : ∀ v ∈ N,
      zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (a v • aux_sym_9676 U)) (aux_sym_9833.Cone.auxDef_5939 1 (b v • aux_sym_9676 U))) (zmodDef_278 ι r) (ℓ v) ⊞₂
          x v =
        (a v • (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ v) ⊞₂ ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) ⊞₂
          x v) ⊞₂ (a v * ((r : ℝ≥0) / 2) + b v) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
    intro v aux_sym_6589
    rw [of_nnreal_lem_224 S hW hUo hUI h_step_6258 (T := aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (a v • aux_sym_9676 U)) (aux_sym_9833.Cone.auxDef_5939 1 (b v • aux_sym_9676 U)))
      (a v) (b v) ?_ (ℓ v), hmul]
    · exact AuxNs5099.eq_of_nnreal_lem_48 h_step_19063 ((aux_sym_2202 _).smul _) (hxp v aux_sym_6589) _
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [aux_sym_709, auxDef_280, aux_sym_9833.Cone.auxDef_5939, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have h_step_35581 : aux_sym_312 p N (fun v => a v • (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ v) ⊞₂
        ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) ⊞₂ x v) s =
      aux_sym_3839 N a • (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ (zmodNnrealFinsetDef_21 N a s)) ⊞₂
        ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) ⊞₂ aux_sym_312 p N x s := by
    have h := of_zmod_nnreal_lem_34 p W.mass (aux_lem_33065 S hW hUo hUI h_step_6258 hℓ) N
      (fun u => x (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) u)) (fun v aux_sym_6589 => by simpa using hx v aux_sym_6589) a
      (fun u => a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) u)) (fun v _ => by simp) s
    unfold aux_sym_312
    simp only [zmodNnrealDef_26, AuxNs5099.eq_of_zmod_lem_284] at h
    exact h
  have hle : aux_sym_3839 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
    calc aux_sym_3839 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by
          gcongr
          exact sum_le_lem_209 N a
      _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self
  have hT : zmodDef_159 S 1 (nnrealDef_10 r U (aux_sym_3839 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (zmodDef_278 ι r)
      (ℓ (zmodNnrealFinsetDef_21 N a s)) =
        aux_sym_3839 N a • (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ (zmodNnrealFinsetDef_21 N a s)) ⊞₂
          ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) ⊞₂
        (∑ v ∈ N, (a v * ((r : ℝ≥0) / 2) + b v)) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
    rw [of_nnreal_lem_224 S hW hUo hUI h_step_6258 (T := nnrealDef_10 r U (aux_sym_3839 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2)))
      (aux_sym_3839 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) - aux_sym_3839 N a * (r : ℝ≥0) / 2) ?_ _, hmul]
    · congr 2
      have e : aux_sym_3839 N a * ((r : ℝ≥0) / 2) = aux_sym_3839 N a * (r : ℝ≥0) / 2 := by ring
      rw [e, add_tsub_cancel_of_le hle]
      exact Finset.sum_congr rfl fun v _ => by ring
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [nnrealDef_10, auxDef_280, aux_sym_9833.Cone.auxDef_5939, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
  rw [AuxNs5099.aux_eq_lem_16612 N s hA,
    aux_sym_9833.Cone.AuxNs4040.sum_eq_of_zmod_nnreal_lem_2 h_step_19063 (fun v aux_sym_6589 => aux_sym_5591.box h_step_45072 ((aux_sym_2202 _).smul _) (hxp v aux_sym_6589))
      (fun v => a v * ((r : ℝ≥0) / 2) + b v) s, h_step_35581, hT,
    AuxNs5099.eq_of_nnreal_lem_48 h_step_19063 ((aux_sym_2202 _).smul _) (AuxNs5099.aux_lem_31573 N s h_step_19063 hxp) _]

end aux_sym_10207.AuxNs829.AuxNs1062
