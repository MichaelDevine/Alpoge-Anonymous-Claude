module

public import Proofs.Measure.MeasureLinearMapZmodEqZero3
public import Proofs.WittVector.MeasureWittSubmodule4
import Proofs.Measure.MeasureSubmoduleLinearMap15
import Proofs.Measure.MeasureSubmoduleLinearMapEq3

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
  simp only [aux_sym_98, aux_sym_197, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem aux_eq_lem_8079 (𝔴 h_step_54797 : AuxNs2790 p m ι) : aux_sym_98 (𝔴 ++ h_step_54797) = aux_sym_98 𝔴 + aux_sym_98 h_step_54797 := by simp [aux_sym_98]
theorem aux_lem_6893 (χ χ' : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) : aux_sym_10448 (χ + χ') w = aux_sym_10448 χ w + aux_sym_10448 χ' w := by
  ext; simp [aux_sym_10448, add_smul]
theorem aux_eq_lem_9727 (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) : aux_sym_10448 (-χ) w = -aux_sym_10448 χ w := by
  ext; simp [aux_sym_10448, neg_smul]
theorem aux_lem_18898 (w : aux_sym_7019 p m) : aux_sym_10448 (0 : aux_sym_3974 (ι → aux_sym_7932 p)) w = 0 := by simp [aux_sym_10448]
theorem finsupp_eq_lem_105 (z : ℤ) (t : ι → aux_sym_7932 p) (w : aux_sym_7019 p m) :
    aux_sym_10448 (z • aux_sym_1028 t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [aux_sym_10448, aux_sym_1028, Finsupp.single_apply, h]
theorem finsupp_eq_lem_88 (l : aux_sym_7019 p m × (ι → aux_sym_7932 p)) (𝔴 : AuxNs2790 p m ι) :
    aux_sym_98 (l :: 𝔴) = Finsupp.single l.2 l.1 + aux_sym_98 𝔴 := by simp [aux_sym_98]
theorem coeff_eq_lem_30 (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) (t : ι → aux_sym_7932 p) :
    aux_sym_10448 χ w t = χ.coeff t • w := rfl
theorem aux_eq_lem_10487 (s : ι → aux_sym_7932 p) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (w : aux_sym_7019 p m) :
    aux_sym_10448 (aux_sym_1028 s * χ) w = (aux_sym_10448 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [aux_sym_10448]
  | add f g hf hg => rw [mul_add, aux_lem_6893, aux_lem_6893, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [aux_sym_10448, aux_sym_1028, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem aux_eq_lem_574 {x : AuxNs54 p m ι} {l : aux_sym_7019 p m × (ι → aux_sym_7932 p)} (h : l ∈ aux_sym_197 x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem aux_eq_zero_lem_321 {a b : ℕ} (hab : a ≠ b) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) {y : AuxNs54 p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → aux_sym_7932 p) : (aux_sym_10448 χ (aux_sym_253 b) + y : AuxNs54 p m ι) t a = 0 := by
  simp [coeff_eq_lem_30, hy, Finsupp.single_eq_of_ne hab]
private theorem aux_eq_lem_15443 (s : ι → aux_sym_7932 p) (𝔴 : AuxNs2790 p m ι) :
    aux_sym_98 (𝔴.map fun l => (l.1, s * l.2)) = (aux_sym_98 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [aux_sym_98]
  | cons l 𝔴 ih =>
    rw [List.map_cons, finsupp_eq_lem_88, finsupp_eq_lem_88, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def aux_sym_1814 (a b : ℕ) : AuxNs54 p m ι →+ AuxNs54 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (aux_sym_253 b : aux_sym_7019 p m)).toAddMonoidHom
private theorem aux_eq_lem_15226 (a b : ℕ) (x : AuxNs54 p m ι) (t : ι → aux_sym_7932 p) :
    aux_sym_1814 a b x t = x t a • aux_sym_253 b := rfl
private theorem aux_lem_27224 (a b : ℕ) (s : ι → aux_sym_7932 p) (𝔴 : AuxNs2790 p m ι) :
    aux_sym_98 (𝔴.flatMap fun l => [l, (l.1 a • aux_sym_253 b, s * l.2)]) =
      aux_sym_98 𝔴 + (aux_sym_1814 a b (aux_sym_98 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [aux_sym_98]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, aux_eq_lem_8079, ih, finsupp_eq_lem_88, finsupp_eq_lem_88, finsupp_eq_lem_88, map_add, Finsupp.mapDomain_add]
    simp [aux_sym_98, aux_sym_1814, Finsupp.mapDomain_single]
    abel

namespace AuxNs2134
private theorem aux_lem_21071 (x : AuxNs54 p m ι) (t : ι → aux_sym_7932 p) :
    AuxNs2139 p (X.aux_decl_298 (aux_sym_197 x)) (X.aux_decl_298 ((x t, t) :: aux_sym_197 (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact AuxNs2139.aux_lem_439 fun D i => by
      rw [aux_eq_lem_4039, ht, aux_eq_lem_1235, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : aux_sym_197 (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [aux_sym_197, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.aux_lem_8836 ?_
  rw [e, aux_sym_197]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def aux_sym_5889 (x : AuxNs54 p m ι) : ℕ → ι → AuxNs723 (Ω.Sub Unit) := X.aux_sym_4045 (aux_sym_197 x)
def aux_sym_3843 (x : AuxNs54 p m ι) : ℕ → ι → Ω.F := X.aux_decl_298 (aux_sym_197 x)
theorem aux_lem_13772 (𝔴 : AuxNs2790 p m ι) : AuxNs2139 p (X.aux_decl_298 𝔴) (X.aux_sym_3843 (aux_sym_98 𝔴)) := by
  induction 𝔴 with
  | nil => exact AuxNs2139.aux_lem_439 fun D i => by simp [aux_sym_3843, aux_sym_98, aux_sym_197]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [finsupp_eq_lem_88]
    refine (AuxNs2139.aux_lem_439 fun D i => X.aux_eq_lem_4039 _ _ D i).trans <|
      (ih.smul fun D i => X.aux_sym_9676 0 w D (t i)).trans <|
      ((X.aux_lem_21071 _ t).smul fun D i => X.aux_sym_9676 0 w D (t i)).trans <|
      (AuxNs2139.aux_lem_439 fun D i => ?_).trans (X.aux_lem_21071 _ t).symm
    simp [aux_eq_lem_4039, ← mul_smul, ← aux_eq_lem_3737, Finsupp.erase_add]
theorem aux_eq_lem_6391 (D : ℕ) (i : ι) : X.aux_sym_3843 (0 : AuxNs54 p m ι) D i = X.ζ (aux_sym_251 (aux_sym_253 0)) := by
  simp [aux_sym_3843, aux_sym_197, aux_eq_lem_10802]
theorem aux_lem_12272 (𝔴 : AuxNs2790 p m ι) (x : AuxNs54 p m ι) :
    AuxNs2139 p (fun D i => X.aux_sym_4045 𝔴 D i • X.aux_sym_3843 x D i) (X.aux_sym_3843 (aux_sym_98 𝔴 + x)) := by
  have h := X.aux_lem_13772 (𝔴 ++ aux_sym_197 x)
  rw [aux_eq_lem_8079, aux_eq_lem_10573] at h
  exact (AuxNs2139.aux_lem_439 fun D i => (X.aux_eq_lem_9883 𝔴 (aux_sym_197 x) D i).symm).trans h
theorem aux_lem_10928 (x y : AuxNs54 p m ι) : AuxNs2139 p (fun D i => X.aux_sym_5889 x D i • X.aux_sym_3843 y D i) (X.aux_sym_3843 (x + y)) := by
  have h := X.aux_lem_12272 (aux_sym_197 x) y
  rw [aux_eq_lem_10573] at h
  exact h
theorem aux_eq_lem_16052 (x : AuxNs54 p m ι) (D : ℕ) (i : ι) {N : aux_sym_10453 p m} (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) :
    X.aux_sym_5889 x D i • X.ζ N = X.ζ N := by
  simp only [aux_sym_5889, aux_sym_4045, aux_sym_10449]
  generalize (aux_sym_197 x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.aux_eq_lem_10232 0 _ D _ h hN]
theorem finsupp_lem_59 (w : aux_sym_7019 p m) :
    AuxNs2139 p (X.aux_sym_3843 (Finsupp.single (1 : ι → aux_sym_7932 p) w)) fun _ _ => (X.aux_sym_326 w).up := by
  have h := (X.aux_lem_13772 [(w, (1 : ι → aux_sym_7932 p))]).symm
  rw [show aux_sym_98 [(w, (1 : ι → aux_sym_7932 p))] = Finsupp.single 1 w by simp [aux_sym_98]] at h
  refine h.trans (AuxNs2139.aux_lem_439 fun D i => ?_)
  simp [aux_eq_lem_4039, aux_eq_lem_10802, aux_sym_9676, aux_eq_lem_14715]
theorem aux_lem_12785 {𝒩 : Set (aux_sym_10453 p m)} {W : aux_sym_10453 p m} (hW : ∀ u ∈ W, aux_sym_251 (aux_sym_253 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : AuxNs54 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.aux_sym_3843 x D i) := by
  show X.Over 𝒩 (X.aux_sym_9569 D ((aux_sym_197 x).at i))
  refine X.of_list_lem_5 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [aux_eq_lem_574 hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) {y : AuxNs54 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem aux_lem_23318 (r : ι → (aux_sym_7932 p)ˣ) :
    AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i)) • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + y) D i)
    (X.aux_sym_3843 (aux_sym_10448 (aux_sym_1028 (fun i => (r i : aux_sym_7932 p)) * χ) (aux_sym_253 a) + y)) := by
  have c₁ : ∀ D i, AuxNs5976 (X.aux_decl_439 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.aux_sym_5889 (aux_sym_10448 χ (aux_sym_253 a)) D i) :=
    X.aux_lem_11928 fun z hz l hl h => by
      rw [aux_eq_lem_574 hz, coeff_eq_lem_30] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, AuxNs5976 (X.aux_decl_439 (Finsupp.single a 1)) (X.aux_sym_5889 y D i) :=
    X.aux_lem_11928 fun z hz l hl h => by
      rw [aux_eq_lem_574 hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have h_step_15993 : AuxNs3780 (X.aux_sym_1545 0) p (X.aux_sym_3843 y) := X.aux_lem_19074 _
  have hay : AuxNs3780 (X.aux_decl_439 (Finsupp.single a 1)) p (X.aux_sym_3843 y) :=
    (AuxNs3780.aux_lem_19617 (y := fun _ _ => X.ζ (aux_sym_251 (aux_sym_253 0))) fun _ _ =>
      X.aux_lem_28082 (aux_lem_27813 _) (aux_lem_12418 _ 0)).aux_lem_16395 c₂
  have h0q : AuxNs3780 (X.aux_sym_1545 0) p fun D i => X.aux_sym_5889 (aux_sym_10448 χ (aux_sym_253 a)) D i • X.aux_sym_3843 y D i :=
    funext₂ (X.aux_eq_lem_9883 (aux_sym_197 (aux_sym_10448 χ (aux_sym_253 a))) (aux_sym_197 y)) ▸ X.aux_lem_19074 _
  have haq : AuxNs3780 (X.aux_decl_439 (Finsupp.single a 1)) p fun D i => X.aux_sym_5889 (aux_sym_10448 χ (aux_sym_253 a)) D i • X.aux_sym_3843 y D i := by
    have := X.aux_lem_9764 ((X.aux_lem_9764 h_step_15993 hay).aux_lem_16395 c₁) (X.aux_lem_18005 h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, auxDef_4375 ((X.aux_decl_439 (Finsupp.single a 1)).tor p D (r i)) • X.aux_sym_3843 y D i = X.aux_sym_3843 y D i :=
    fun D i => by
      show _ • (X.aux_sym_5889 y D i • X.ζ (aux_sym_251 (aux_sym_253 0))) = X.aux_sym_5889 y D i • X.ζ (aux_sym_251 (aux_sym_253 0))
      rw [← mul_smul, ← (c₂ D i).aux_eq_lem_9241, mul_smul]
      exact congrArg (X.aux_sym_5889 y D i • ·) (X.aux_eq_lem_14959 _ 0 D _)
  refine ((X.aux_lem_10928 _ y).symm.smul fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i))).trans ?_
  refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans
    (((X.aux_lem_31312 h0q haq r).smul fun D i =>
      (auxDef_4375 ((X.aux_decl_439 (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, aux_sym_1545]
  refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans
    (((X.aux_lem_31312 h_step_15993 hay r).smul fun D i =>
      (auxDef_4375 ((X.aux_decl_439 (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.aux_sym_5889 (aux_sym_10448 χ (aux_sym_253 a)) D i).trans ?_)
  · rw [← mul_smul (auxDef_4375 _) (X.aux_sym_5889 _ D i), ← (c₁ D i).aux_eq_lem_9241]
    simp only [mul_smul]
  refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans ((X.aux_lem_12272 ((aux_sym_197 (aux_sym_10448 χ (aux_sym_253 a))).map fun l =>
    (l.1, (fun i => (r i : aux_sym_7932 p)) * l.2)) y).trans (AuxNs2139.aux_lem_439 fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.aux_lem_2051, map_inv, mul_smul, mul_smul]
    rfl
  · rw [aux_eq_lem_15443, aux_eq_lem_10573, aux_eq_lem_10487]
theorem aux_lem_9817 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → aux_sym_7932 p) :
    AuxNs2139 p (fun D i => X.aux_sym_9676 a (aux_sym_253 b) D (s i) • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + y) D i)
      (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + (aux_sym_10448 (aux_sym_1028 s * χ) (aux_sym_253 b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (aux_sym_7932 p)ˣ, ∀ i, s i ≠ 0 → (r i : aux_sym_7932 p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : aux_sym_7932 p) else 1) * (fun i => (r i : aux_sym_7932 p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have h_step_6688 : aux_sym_1814 a b (aux_sym_10448 (aux_sym_1028 (fun i => (r i : aux_sym_7932 p)) * χ) (aux_sym_253 a) + y) =
      aux_sym_10448 (aux_sym_1028 (fun i => (r i : aux_sym_7932 p)) * χ) (aux_sym_253 b) := by
    ext t : 1
    simp [aux_eq_lem_15226, coeff_eq_lem_30, hy]
  let S := fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (r i))
  refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans <|
    ((X.aux_lem_23318 ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (aux_sym_6009 a (aux_sym_253 b))).trans <|
    (AuxNs2139.aux_lem_439 fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.aux_eq_zero_lem_1493 ha hb hab s _ D i))).trans <|
    ((X.aux_lem_13772 _).smul fun D i => (S D i)⁻¹).trans <|
    (AuxNs2139.aux_lem_439 fun D i => ?_).trans <|
    ((X.aux_lem_23318 ha χ (aux_eq_zero_lem_321 hab (aux_sym_1028 s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    AuxNs2139.aux_lem_439 fun D i => inv_smul_smul _ _
  · unfold aux_sym_9676
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [aux_lem_27224, aux_eq_lem_10573, h_step_6688, ← aux_eq_lem_10487, ← mul_assoc, ← aux_eq_lem_9531, hs, add_comm (aux_sym_10448 _ (aux_sym_253 b)),
      add_assoc]
theorem aux_lem_25605 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → aux_sym_7932 p) :
    AuxNs2139 p (fun D i => (X.aux_sym_9676 a (aux_sym_253 b) D (s i))⁻¹ • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + y) D i)
      (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + (aux_sym_10448 (-(aux_sym_1028 s * χ)) (aux_sym_253 b) + y))) := by
  have h := X.aux_lem_9817 ha χ (aux_eq_zero_lem_321 hab (-(aux_sym_1028 s * χ)) hy) hb hab s
  refine ((h.trans (AuxNs2139.aux_lem_439 fun D i => by rw [aux_eq_lem_9727, add_neg_cancel_left])).smul fun D i =>
    (X.aux_sym_9676 a (aux_sym_253 b) D (s i))⁻¹).symm.trans (AuxNs2139.aux_lem_439 fun D i => inv_smul_smul _ _)
end AuxNs2134

end aux_sym_4249.AuxNs4096
