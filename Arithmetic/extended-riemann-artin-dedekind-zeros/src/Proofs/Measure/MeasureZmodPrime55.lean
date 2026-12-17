module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.Measure.MeasurePolyZmodDefs2
public import Proofs.Measure.MeasureZmodPrime135
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasurePrimeNnrealEq3
public import Proofs.Measure.MeasurePrimeNnrealEq2
public import Proofs.Measure.MeasurePrimeNnrealEq5
public import Proofs.Measure.MeasurePrimeNnreal6
public import Proofs.Measure.MeasurePrimeNnreal7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}

def zmodDef_278 (ι : ℕ ↪ ℕ) (r : ℕ) : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0) ω

def zmodNnrealDef_26 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (s : OnePoint (aux_sym_7932 p)) : W.M.F :=
  zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) (ℓ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) s)) ⊞₂
    ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → AuxNs269}

omit [W.IsDense] in
theorem aux_lem_17498 : aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [aux_sym_138]

omit [W.IsDense] in
theorem zmod_eq_lem_54 : aux_sym_138 (K := aux_sym_7932 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [aux_sym_138]

omit [W.IsDense] in
theorem aux_eq_lem_5437 : aux_sym_138 (K := aux_sym_7932 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl

omit [W.IsDense] in
theorem eq_of_zmod_lem_359 (s : OnePoint (ZMod p)) :
    zmodNnrealDef_26 S U lam ι r ℓ (aux_sym_138 (K := aux_sym_7932 p) p s) = AuxNs1876.aux_sym_283 S U lam ι r (ℓ s) := by
  unfold zmodNnrealDef_26
  rw [Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective s]
  rfl

theorem aux_lem_33065 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) : AuxNs1729 p (zmodNnrealDef_26 S U lam ι r ℓ) := by
  classical
  have hb := AuxNs1876.aux_lem_3949 (r := r) hW hUo hUI
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · rw [eq_of_zmod_lem_359, eq_of_zmod_lem_359]
    exact AuxNs1876.aux_lem_28620 S hW hUo hUI h_step_6258 (by rw [hℓ, hℓ]; exact h)
  · have hN : ({((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), OnePoint.infty} :
          Finset (OnePoint (aux_sym_7932 p))) =
        ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
          Finset (OnePoint (ZMod p))).map (aux_sym_138 (K := aux_sym_7932 p) p) := by
      simp [Finset.map_insert, aux_lem_17498, zmod_eq_lem_54, aux_eq_lem_5437]
    rw [hN, eq_of_zmod_lem_359]
    rw [aux_eq_lem_12947 (p := p) (z := zmodNnrealDef_26 S U lam ι r ℓ)
      (z' := fun w => AuxNs1876.aux_sym_283 S U lam ι r (ℓ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w)))
      (h := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
        rw [eq_of_zmod_lem_359, Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective v])]
    have h_step_19063 := (S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)).1.symm
    have e := sum_eq_of_nnreal_lem_13 (p := p)
      (N := ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).map (aux_sym_138 (K := aux_sym_7932 p) p))
      (z := fun w => zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (AuxNs1876.aux_sym_225 ι r) (ℓ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w)))
      (s := aux_sym_138 (K := aux_sym_7932 p) p s) h_step_19063 (fun w _ => AuxNs1876.aux_lem_14290 S hW hUo hUI h_step_6258 _)
      (fun _ => (r : ℝ≥0) / 2)
    refine e.trans ?_
    have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
    have h0 : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h1 : ((1 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h2 := nnreal_card_of_zmod_lem_2 S hW le_rfl (AuxNs1876.aux_lem_29704 (ι := ι)) hUo hUI h_step_6258 hb AuxNs1876.aux_lem_26106
      AuxNs1876.aux_lem_24261 AuxNs1876.aux_eq_zero_lem_2017 aux_sym_3145 h0 h1 ℓ hℓ s
    have aux_sym_3877 : zmodDef_126 S U (auxDef_280 r 1 (aux_sym_9676 U)) (AuxNs1876.aux_sym_225 ι r) ((0 : ZMod p) : OnePoint (ZMod p))
        ((1 : ZMod p) : OnePoint (ZMod p)) ℓ = fun v => zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (AuxNs1876.aux_sym_225 ι r) (ℓ v) := by
      funext v; unfold zmodDef_126; split_ifs <;> rfl
    rw [aux_sym_3877] at h2
    have hc : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
    show aux_sym_312 p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
      (fun v => zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (AuxNs1876.aux_sym_225 ι r) (ℓ v)) s ⊞₂ _ = _
    rw [h2, Finset.card_singleton, Nat.cast_one, one_smul]
    simp only [Finset.sum_const, Finset.card_map, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact AuxNs1876.aux_eq_lem_8339 S hW hUo hUI h_step_6258 _

theorem sum_eq_of_zmod_lem_9 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (zmodNnrealDef_26 S U lam ι r ℓ (aux_sym_138 (K := aux_sym_7932 p) p s)) ^ 2 = (∑ i, aux_sym_7793 r i ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  rw [eq_of_zmod_lem_359]
  exact AuxNs1876.aux_sym_1218 S hW hUo hUI h_step_6258 _

theorem of_zmod_lem_110 (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {y : W.M.F}
    (hk : ∀ u v : OnePoint (ZMod p), u ≠ v →
      aux_sym_6440.AuxNs5301 (AuxNs1876.aux_sym_283 S U lam ι r (ℓ u)) (AuxNs1876.aux_sym_283 S U lam ι r (ℓ v)) y) :
    auxDef_1809 (zmodNnrealDef_26 S U lam ι r ℓ) y := by
  unfold auxDef_1809
  rw [← aux_lem_17498, ← zmod_eq_lem_54, ← aux_eq_lem_5437, eq_of_zmod_lem_359, eq_of_zmod_lem_359, eq_of_zmod_lem_359]
  exact ⟨hk _ _ (by simp), hk _ _ (by simp), hk _ _ (by simp)⟩

theorem aux_lem_12695 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0)
    (v : AuxNs269) : auxDef_1809 (zmodNnrealDef_26 S U lam ι r ℓ) (zmodDef_159 S 1 a (zmodDef_278 ι r) v) :=
  of_zmod_lem_110 S hℓ fun u w h =>
    AuxNs1876.aux_lem_13658 S hW hUo hUI h_step_6258 (by rw [hℓ, hℓ]; exact h) ha haU v

theorem aux_lem_1194 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {y : W.M.F} (hy : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W y) :
    auxDef_1809 (zmodNnrealDef_26 S U lam ι r ℓ) y :=
  of_zmod_lem_110 S hℓ fun u w h =>
    AuxNs1876.aux_lem_1993 S hW hUo hUI h_step_6258 (by rw [hℓ, hℓ]; exact h) hy

end aux_sym_10207.AuxNs829
