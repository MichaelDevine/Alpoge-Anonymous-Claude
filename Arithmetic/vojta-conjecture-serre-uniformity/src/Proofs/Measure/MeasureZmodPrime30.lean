module

public import Proofs.Measure.MeasureLinearMapZmodEqZero
public import Proofs.WittVector.MeasureWittSubmodule2
import Proofs.Measure.MeasureSubmoduleLinearMap5

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

abbrev AuxNs54 (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → aux_sym_7932 p) →₀ aux_sym_7019 p m
def aux_sym_98 (𝔴 : AuxNs2790 p m ι) : AuxNs54 p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def aux_sym_197 (x : AuxNs54 p m ι) : AuxNs2790 p m ι := x.support.toList.map fun t => (x t, t)
def aux_sym_10448 (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) : AuxNs54 p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem aux_eq_lem_10573 (x : AuxNs54 p m ι) : aux_sym_98 (aux_sym_197 x) = x := by
  rw [aux_sym_98, aux_sym_197, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem aux_eq_lem_8079 (𝔴 h_step_54797 : AuxNs2790 p m ι) : aux_sym_98 (𝔴 ++ h_step_54797) = aux_sym_98 𝔴 + aux_sym_98 h_step_54797 := by simp [aux_sym_98]
theorem aux_lem_6893 (χ χ' : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) : aux_sym_10448 (χ + χ') w = aux_sym_10448 χ w + aux_sym_10448 χ' w := by
  ext1 t
  simp [aux_sym_10448, add_smul]
theorem aux_eq_lem_9727 (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) : aux_sym_10448 (-χ) w = -aux_sym_10448 χ w := by
  ext1 t
  simp [aux_sym_10448]
theorem aux_lem_18898 (w : aux_sym_7019 p m) : aux_sym_10448 (0 : aux_sym_3974 (ι → aux_sym_7932 p)) w = 0 := by simp [aux_sym_10448]
theorem finsupp_eq_lem_105 (z : ℤ) (t : ι → aux_sym_7932 p) (w : aux_sym_7019 p m) : aux_sym_10448 (z • aux_sym_1028 t) w = Finsupp.single t (z • w) := by
  simp [aux_sym_10448, aux_sym_1028]
theorem finsupp_eq_lem_88 (l : aux_sym_7019 p m × (ι → aux_sym_7932 p)) (𝔴 : AuxNs2790 p m ι) : aux_sym_98 (l :: 𝔴) = Finsupp.single l.2 l.1 + aux_sym_98 𝔴 := by
  simp [aux_sym_98]
theorem coeff_eq_lem_30 (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) (t : ι → aux_sym_7932 p) : aux_sym_10448 χ w t = χ.coeff t • w := rfl
theorem aux_eq_lem_10487 (s : ι → aux_sym_7932 p) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) :
    aux_sym_10448 (aux_sym_1028 s * χ) w = (aux_sym_10448 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [aux_lem_18898]
  | add χ χ' h h' => rw [mul_add, aux_lem_6893, aux_lem_6893, Finsupp.mapDomain_add, h, h']
  | single t z => simp [aux_sym_10448, aux_sym_1028, MonoidAlgebra.single_mul_single]
theorem aux_eq_lem_574 {x : AuxNs54 p m ι} {l : aux_sym_7019 p m × (ι → aux_sym_7932 p)} (h : l ∈ aux_sym_197 x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem aux_eq_zero_lem_321 {a b : ℕ} (hab : a ≠ b) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) {y : AuxNs54 p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → aux_sym_7932 p) : (aux_sym_10448 χ (aux_sym_253 b) + y : AuxNs54 p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, coeff_eq_lem_30, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem aux_eq_lem_15443 (s : ι → aux_sym_7932 p) (𝔴 : AuxNs2790 p m ι) :
    aux_sym_98 (𝔴.map fun l => (l.1, s * l.2)) = (aux_sym_98 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [aux_sym_98]
  | cons l 𝔴 ih => rw [List.map_cons, finsupp_eq_lem_88, finsupp_eq_lem_88, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def aux_sym_1814 (a b : ℕ) : AuxNs54 p m ι →+ AuxNs54 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (aux_sym_253 b : aux_sym_7019 p m)).toAddMonoidHom
private theorem aux_eq_lem_15226 (a b : ℕ) (x : AuxNs54 p m ι) (t : ι → aux_sym_7932 p) : aux_sym_1814 a b x t = x t a • aux_sym_253 b := rfl
private theorem aux_lem_27224 (a b : ℕ) (s : ι → aux_sym_7932 p) (𝔴 : AuxNs2790 p m ι) :
    aux_sym_98 (𝔴.flatMap fun l => [l, (l.1 a • aux_sym_253 b, s * l.2)]) = aux_sym_98 𝔴 + (aux_sym_1814 a b (aux_sym_98 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [aux_sym_98]
  | cons l 𝔴 ih =>
    have h : aux_sym_1814 a b (Finsupp.single l.2 l.1 : AuxNs54 p m ι) = Finsupp.single l.2 (l.1 a • aux_sym_253 b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, aux_eq_lem_8079, ih, finsupp_eq_lem_88, finsupp_eq_lem_88, finsupp_eq_lem_88, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show aux_sym_98 ([] : AuxNs2790 p m ι) = 0 from rfl]
    abel

namespace AuxNs2134
private theorem aux_lem_21071 (x : AuxNs54 p m ι) (t : ι → aux_sym_7932 p) :
    AuxNs2139 p (X.aux_decl_298 (aux_sym_197 x)) (X.aux_decl_298 ((x t, t) :: aux_sym_197 (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine AuxNs2139.aux_lem_439 fun D i => ?_
    rw [aux_eq_lem_4039, ht, aux_eq_lem_1235, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : aux_sym_197 (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [aux_sym_197, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, aux_sym_197]
    refine X.aux_lem_8836 (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem aux_lem_6722 (𝔴 : AuxNs2790 p m ι) : AuxNs2139 p (X.aux_decl_298 𝔴) (X.aux_decl_298 (aux_sym_197 (aux_sym_98 𝔴))) := by
  induction 𝔴 with
  | nil => exact AuxNs2139.aux_lem_439 fun D i => by simp [aux_sym_98, aux_sym_197]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.aux_lem_21071 (aux_sym_98 𝔴) l.2)).smul fun D i => X.aux_sym_9676 0 l.1 D (l.2 i)
    refine ((AuxNs2139.aux_lem_439 fun D i => X.aux_eq_lem_4039 l 𝔴 D i).trans h).trans
      ((AuxNs2139.aux_lem_439 fun D i => ?_).trans (X.aux_lem_21071 (aux_sym_98 (l :: 𝔴)) l.2).symm)
    rw [finsupp_eq_lem_88, aux_eq_lem_4039, aux_eq_lem_4039, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, aux_eq_lem_3737, mul_smul]
theorem aux_lem_30971 {𝔴 h_step_54797 : AuxNs2790 p m ι} (h : aux_sym_98 𝔴 = aux_sym_98 h_step_54797) : AuxNs2139 p (X.aux_decl_298 𝔴) (X.aux_decl_298 h_step_54797) :=
  (X.aux_lem_6722 𝔴).trans (h ▸ (X.aux_lem_6722 h_step_54797).symm)
def aux_sym_5889 (x : AuxNs54 p m ι) : ℕ → ι → AuxNs723 (Ω.Sub Unit) := X.aux_sym_4045 (aux_sym_197 x)
def aux_sym_3843 (x : AuxNs54 p m ι) : ℕ → ι → Ω.F := X.aux_decl_298 (aux_sym_197 x)
theorem aux_lem_13772 (𝔴 : AuxNs2790 p m ι) : AuxNs2139 p (X.aux_decl_298 𝔴) (X.aux_sym_3843 (aux_sym_98 𝔴)) := X.aux_lem_30971 (aux_eq_lem_10573 _).symm
theorem aux_eq_lem_6391 (D : ℕ) (i : ι) : X.aux_sym_3843 (0 : AuxNs54 p m ι) D i = X.ζ (aux_sym_251 (aux_sym_253 0)) := by
  simp [aux_sym_3843, aux_sym_197, aux_eq_lem_10802]
theorem aux_lem_12272 (𝔴 : AuxNs2790 p m ι) (x : AuxNs54 p m ι) : AuxNs2139 p (fun D i => X.aux_sym_4045 𝔴 D i • X.aux_sym_3843 x D i) (X.aux_sym_3843 (aux_sym_98 𝔴 + x)) :=
  (AuxNs2139.aux_lem_439 fun D i => (X.aux_eq_lem_9883 𝔴 (aux_sym_197 x) D i).symm).trans (X.aux_lem_30971 (by rw [aux_eq_lem_8079, aux_eq_lem_10573, aux_eq_lem_10573]))
theorem aux_lem_10928 (x y : AuxNs54 p m ι) : AuxNs2139 p (fun D i => X.aux_sym_5889 x D i • X.aux_sym_3843 y D i) (X.aux_sym_3843 (x + y)) := by
  simpa only [aux_eq_lem_10573, aux_sym_5889] using X.aux_lem_12272 (aux_sym_197 x) y
theorem aux_eq_lem_16052 (x : AuxNs54 p m ι) (D : ℕ) (i : ι) {N : aux_sym_10453 p m} (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) :
    X.aux_sym_5889 x D i • X.ζ N = X.ζ N := by
  rw [aux_sym_5889]
  induction aux_sym_197 x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [aux_eq_lem_3639, mul_smul, ih, X.aux_eq_lem_10232 0 _ D _ h hN]
theorem finsupp_lem_59 (w : aux_sym_7019 p m) : AuxNs2139 p (X.aux_sym_3843 (Finsupp.single (1 : ι → aux_sym_7932 p) w)) fun _ _ => (X.aux_sym_326 w).up := by
  have h : aux_sym_98 [(w, (1 : ι → aux_sym_7932 p))] = Finsupp.single 1 w := by simp [aux_sym_98]
  refine (h ▸ (X.aux_lem_13772 [(w, 1)]).symm).trans (AuxNs2139.aux_lem_439 fun D i => ?_)
  have h1 : Units.mk0 (1 : aux_sym_7932 p) one_ne_zero = 1 := Units.ext rfl
  rw [aux_eq_lem_4039, aux_eq_lem_10802]
  change X.aux_sym_9676 0 w D 1 • _ = _
  rw [aux_sym_9676, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.aux_eq_lem_3935 _ (aux_lem_27813 _), aux_eq_lem_11027, aux_eq_lem_14912, Finsupp.single_eq_same, one_smul]
  rfl
theorem aux_lem_12785 {𝒩 : Set (aux_sym_10453 p m)} {W : aux_sym_10453 p m} (hW : ∀ u ∈ W, aux_sym_251 (aux_sym_253 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : AuxNs54 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.aux_sym_3843 x D i) := by
  refine X.of_list_lem_5 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact aux_eq_lem_574 hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) {y : AuxNs54 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem aux_lem_23318 (r : ι → (aux_sym_7932 p)ˣ) : AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i)) • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + y) D i)
    (X.aux_sym_3843 (aux_sym_10448 (aux_sym_1028 (fun i => (r i : aux_sym_7932 p)) * χ) (aux_sym_253 a) + y)) := by
  have c₁ : ∀ D i, AuxNs5976 (X.aux_decl_439 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.aux_sym_5889 (aux_sym_10448 χ (aux_sym_253 a)) D i) :=
    X.aux_lem_11928 fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [aux_eq_lem_574 hx, coeff_eq_lem_30, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, AuxNs5976 (X.aux_sym_1545 a) (X.aux_sym_5889 y D i) := X.aux_lem_11928 fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [aux_eq_lem_574 hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : AuxNs3780 (X.aux_sym_1545 0) p (X.aux_sym_3843 y) := X.aux_lem_19074 _
  have h_step_319 : AuxNs3780 (X.aux_sym_1545 a) p (X.aux_sym_3843 y) :=
    (AuxNs3780.aux_lem_19617 fun _ _ => X.aux_lem_28082 (aux_lem_27813 (aux_sym_253 0)) (aux_lem_12418 _ 0)).aux_lem_16395 c₂
  have fix : ∀ D i, auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i)) • X.aux_sym_3843 y D i = X.aux_sym_3843 y D i := fun D i => by
    rw [aux_sym_3843, aux_eq_lem_12996, ← mul_smul, ← aux_sym_5889, ← (c₂ D i).aux_eq_lem_9241, mul_smul, aux_sym_1545, aux_eq_lem_14959]
  have q₀ := (X.aux_lem_19074 (aux_sym_197 (aux_sym_10448 χ (aux_sym_253 a) + y))).aux_sym_947 (X.aux_lem_10928 _ y).symm
  have h_step_17001 := aux_lem_9764 ((aux_lem_9764 y₀ h_step_319).aux_lem_16395 c₁) (aux_lem_18005 q₀)
  rw [add_neg_cancel_comm] at h_step_17001
  have s₁ := ((aux_lem_31312 q₀ h_step_17001 r).smul fun D i => auxDef_4375 ((X.aux_sym_1545 0).tor p D (r i))⁻¹).symm
  have s₂ := (aux_lem_31312 y₀ h_step_319 r).smul fun D i => auxDef_4375 ((X.aux_sym_1545 0).tor p D (r i))⁻¹ * X.aux_sym_5889 (aux_sym_10448 χ (aux_sym_253 a)) D i
  have s₃ := X.aux_lem_12272 ((aux_sym_197 (aux_sym_10448 χ (aux_sym_253 a))).map fun x => (x.1, (fun i => (r i : aux_sym_7932 p)) * x.2)) y
  rw [aux_eq_lem_15443, aux_eq_lem_10573, ← aux_eq_lem_10487] at s₃
  refine ((X.aux_lem_10928 _ y).symm.smul _).trans (((AuxNs2139.aux_lem_439 fun D i => ?_).trans s₁).trans
    (((AuxNs2139.aux_lem_439 fun D i => ?_).trans s₂).trans ((AuxNs2139.aux_lem_439 fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.aux_sym_5889 _ D i), ← (c₁ D i).aux_eq_lem_9241, mul_smul]
  · rw [map_mul, mul_smul (auxDef_4375 _) (auxDef_4375 _), ← X.aux_lem_2051, mul_smul _ (auxDef_4375 _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem aux_lem_9817 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → aux_sym_7932 p) :
    AuxNs2139 p (fun D i => X.aux_sym_9676 a (aux_sym_253 b) D (s i) • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + y) D i)
      (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + (aux_sym_10448 (aux_sym_1028 s * χ) (aux_sym_253 b) + y))) := by
  classical
  let r : ι → (aux_sym_7932 p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → aux_sym_7932 p := fun i => if s i = 0 then 0 else 1
  let g : ι → AuxNs723 (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (aux_sym_6009 a (aux_sym_253 b))
  have hs : aux_sym_1028 ε * aux_sym_1028 (fun i => (r i : aux_sym_7932 p)) = aux_sym_1028 s := by
    rw [aux_sym_1028, aux_sym_1028, MonoidAlgebra.single_mul_single, one_mul, aux_sym_1028]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.aux_sym_9676 a (aux_sym_253 b) D (s i) =
      (auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i)))⁻¹ * g i * auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [aux_sym_9676, r, g, h]
  have hy' := aux_eq_zero_lem_321 hab (aux_sym_1028 s * χ) hy
  set χ' := aux_sym_1028 (fun i => (r i : aux_sym_7932 p)) * χ with hχ'
  have hc : aux_sym_1814 a b (aux_sym_10448 χ' (aux_sym_253 a) + y) = aux_sym_10448 χ' (aux_sym_253 b) := by
    ext1 t
    rw [aux_eq_lem_15226, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, coeff_eq_lem_30, coeff_eq_lem_30, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.aux_lem_23318 ha χ hy r).smul fun _ i => g i
  have s₂ := X.aux_lem_13772 ((aux_sym_197 (aux_sym_10448 χ' (aux_sym_253 a) + y)).flatMap fun l => [l, (l.1 a • aux_sym_253 b, ε * l.2)])
  rw [aux_lem_27224, aux_eq_lem_10573, hc, ← aux_eq_lem_10487, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((AuxNs2139.aux_lem_439 fun D i => X.aux_eq_zero_lem_1493 ha hb hab s _ D i).trans s₂)).trans (X.aux_lem_23318 ha χ hy' r).symm
  refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans ((s₃.smul fun D i => (auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i)))⁻¹).trans
    (AuxNs2139.aux_lem_439 fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem aux_lem_25605 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → aux_sym_7932 p) :
    AuxNs2139 p (fun D i => (X.aux_sym_9676 a (aux_sym_253 b) D (s i))⁻¹ • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + y) D i)
      (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + (aux_sym_10448 (-(aux_sym_1028 s * χ)) (aux_sym_253 b) + y))) := by
  have hy' := aux_eq_zero_lem_321 hab (-(aux_sym_1028 s * χ)) hy
  have h := X.aux_lem_9817 ha χ hy' hb hab s
  rw [aux_eq_lem_9727, add_neg_cancel_left, ← aux_eq_lem_9727] at h
  exact (h.smul fun D i => (X.aux_sym_9676 a (aux_sym_253 b) D (s i))⁻¹).symm.trans (AuxNs2139.aux_lem_439 fun D i => inv_smul_smul _ _)
end AuxNs2134

end aux_sym_4249.AuxNs4096
