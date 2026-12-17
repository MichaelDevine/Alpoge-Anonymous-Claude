module

public import Proofs.Measure.MeasurePrimeFilter14
public import Proofs.Measure.MeasureTendstoNhds14
import Proofs.Measure.MeasureSubmoduleLinearMapEq3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
open Classical in
def aux_sym_18 (D : ℕ) : aux_sym_7019 p m → List (aux_sym_7019 p m × aux_sym_7932 p) → (aux_sym_340 Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then aux_sym_18 D v 𝔴 else
      ((X.aux_sym_326 v).tor p D (Units.mk0 _ h))⁻¹ * (X.aux_sym_326 (v + l.1)).tor p D (Units.mk0 _ h) *
        aux_sym_18 D (v + l.1) 𝔴
open Classical in
def _root_.aux_sym_4249.AuxNs4096.aux_decl_350 (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) : aux_sym_7019 p m :=
  (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem eq_of_list_lem_53 (D : ℕ) (v : aux_sym_7019 p m) {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 = 0)
    (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_18 D v (l :: 𝔴) = X.aux_sym_18 D v 𝔴 := by
  rw [aux_sym_18]; exact dite_eq_left h
private theorem of_list_lem_26 (D : ℕ) (v : aux_sym_7019 p m) {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 ≠ 0)
    (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_18 D v (l :: 𝔴) =
      ((X.aux_sym_326 v).tor p D (Units.mk0 _ h))⁻¹ * (X.aux_sym_326 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.aux_sym_18 D (v + l.1) 𝔴 := by
  rw [aux_sym_18]; exact dite_eq_right h
private theorem eq_of_list_lem_13 {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 = 0) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_decl_350 (l :: 𝔴) = aux_decl_350 𝔴 := by
  simp [aux_decl_350, h]
private theorem eq_of_list_lem_42 {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 ≠ 0) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_decl_350 (l :: 𝔴) = l.1 + aux_decl_350 𝔴 := by
  simp [aux_decl_350, h]

private theorem aux_lem_18918 (D : ℕ) (v w : aux_sym_7019 p m) {t : aux_sym_7932 p} (h : t ≠ 0) :
    X.a (aux_sym_6009 0 v) * X.aux_sym_9676 0 w D t =
      auxDef_4375 (((X.aux_sym_326 v).tor p D (Units.mk0 _ h))⁻¹ * (X.aux_sym_326 (v + w)).tor p D (Units.mk0 _ h)) *
        X.a (aux_sym_6009 0 (v + w)) := by
  have e := eq_mul_inv_of_mul_eq (X.aux_eq_lem_7418 (aux_sym_6009 0 v) (X.aux_sym_1545 0) D (Units.mk0 _ h)).symm
  have e' := eq_mul_inv_of_mul_eq (X.aux_eq_lem_7418 (aux_sym_6009 0 (v + w)) (X.aux_sym_1545 0) D (Units.mk0 _ h)).symm
  rw [aux_eq_lem_16536] at e e'
  rw [aux_sym_9676, dite_eq_right h, map_mul, map_inv, map_inv, e, e', aux_eq_lem_789, map_mul]
  group

theorem eq_of_list_lem_135 (D : ℕ) (v : aux_sym_7019 p m) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.a (aux_sym_6009 0 v) • X.aux_sym_9569 D 𝔴 = auxDef_4375 (X.aux_sym_18 D v 𝔴) • (X.aux_sym_326 (v + aux_decl_350 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil => simp [aux_sym_9569, aux_sym_10449, aux_decl_350, aux_sym_18, aux_eq_lem_14715]
  | cons l 𝔴 ih =>
    have e : X.aux_sym_9569 D (l :: 𝔴) = X.aux_sym_9676 0 l.1 D l.2 • X.aux_sym_9569 D 𝔴 := by
      simp only [aux_sym_9569, aux_sym_10449, List.map_cons, List.prod_cons, mul_smul]
    rw [e]
    by_cases h : l.2 = 0
    · rw [X.eq_of_list_lem_53 D v h, eq_of_list_lem_13 h, h, aux_sym_10530, one_smul, ih]
    · rw [X.of_list_lem_26 D v h, eq_of_list_lem_42 h, ← mul_smul, X.aux_lem_18918 D v l.1 h, mul_smul, ih,
        ← mul_smul, ← map_mul, add_assoc]

private theorem aux_lem_15979 (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_9569 D 𝔴 = auxDef_4375 (X.aux_sym_18 D 0 𝔴) • (X.aux_sym_326 (aux_decl_350 𝔴)).up := by
  simpa [aux_eq_lem_4014] using X.eq_of_list_lem_135 D 0 𝔴

private theorem of_list_lem_39 {𝒩 : Set (aux_sym_10453 p m)} {W : aux_sym_10453 p m} (hW : ∀ u ∈ W, aux_sym_251 (aux_sym_253 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : aux_sym_7019 p m}
    (aux_sym_6589 : v ∈ W) :
    X.AuxNs5588 𝒩 (X.aux_sym_18 D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.AuxNs5588 𝒩 ((X.aux_sym_326 u).tor p D t).1 := fun u hu t => by
    rw [AuxNs5727.aux_eq_lem_13575]; exact AuxNs5588.aux_sym_262 (N := X.aux_sym_326 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => rw [aux_sym_18]; exact AuxNs5588.aux_sym_62
  | cons l 𝔴 ih =>
    have h' : ∀ l' ∈ 𝔴, l'.1 ∈ W := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 = 0
    · rw [X.eq_of_list_lem_53 D v hl]; exact ih h' aux_sym_6589
    · have hw : v + l.1 ∈ W := W.add_mem aux_sym_6589 (h l List.mem_cons_self)
      rw [X.of_list_lem_26 D v hl]
      exact ((tor v aux_sym_6589 _).aux_decl_130.mul (tor _ hw _)).mul (ih h' hw)

theorem of_list_lem_5 {𝒩 : Set (aux_sym_10453 p m)} {W : aux_sym_10453 p m} (hW : ∀ u ∈ W, aux_sym_251 (aux_sym_253 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.aux_sym_9569 D 𝔴) := by
  rw [aux_lem_15979]
  refine Over.aux_sym_303 (X.of_list_lem_39 hW hH D h W.zero_mem)
    (Over.zeta (hW _ (list_sum_mem fun x hx => ?_)))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [W.zero_mem, h l hl]

section AuxStruct101
variable {π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m}

private theorem eq_of_list_lem_139 (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_decl_350 (𝔴.map fun l => (π l.1, l.2)) = π (aux_decl_350 𝔴) := by
  simp only [aux_decl_350, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by
    simp only [Function.comp_apply]; split_ifs <;> simp

private theorem of_list_lem_52 (hπ : AuxNs3818 π) (D : ℕ) (v : aux_sym_7019 p m) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    (X.auxDef_9634 hπ).AuxNs4993 (X.aux_sym_18 D v 𝔴) (X.aux_sym_18 D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => rw [List.map_nil, aux_sym_18, aux_sym_18]; exact .aux_sym_62
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases hl : l.2 = 0
    · rw [X.eq_of_list_lem_53 D v hl, X.eq_of_list_lem_53 D (π v) (l := (π l.1, l.2)) hl]; exact ih v
    · rw [X.of_list_lem_26 D v hl, X.of_list_lem_26 D (π v) (l := (π l.1, l.2)) hl, ← map_add π v l.1]
      exact ((X.aux_lem_16834 hπ v D _).aux_decl_130.mul (X.aux_lem_16834 hπ (v + l.1) D _)).mul (ih (v + l.1))

private theorem of_list_lem_15 (hπ : AuxNs3818 π) (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    (X.auxDef_9634 hπ).AuxNs5841 (X.aux_sym_9569 D 𝔴) (X.aux_sym_9569 D (𝔴.map fun l => (π l.1, l.2))) := by
  have c := X.of_list_lem_52 hπ D 0 𝔴
  rw [map_zero] at c
  rw [aux_lem_15979, aux_lem_15979, eq_of_list_lem_139]
  exact .aux_sym_303 c.1 c.2 (X.aux_lem_29646 hπ _)

private def aux_decl_51 (z : List ((aux_sym_7019 p m × (ι → aux_sym_7932 p)) × ℕ)) : List (ℕ × (ι → aux_sym_7932 p)) :=
  z.map fun q => (q.2, q.1.2)

private theorem of_list_lem_64 (hπ : AuxNs3818 π) {z : List ((aux_sym_7019 p m × (ι → aux_sym_7932 p)) × ℕ)}
    (hz : ∀ q ∈ z, π (aux_sym_253 q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.auxDef_9634 hπ).AuxNs5841 (X.aux_decl_298 (primeListDef_4 p m (aux_decl_51 z)) D i) (X.aux_decl_298 (z.map Prod.fst) D i) := by
  have e : ((primeListDef_4 p m (aux_decl_51 z)).at i).map (fun l => (π l.1, l.2)) =
      (AuxNs2790.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [primeListDef_4, aux_decl_51, AuxNs2790.at, List.map_map]
    exact List.map_congr_left fun q hq => by simp [hz q hq]
  have c := X.of_list_lem_15 hπ D ((primeListDef_4 p m (aux_decl_51 z)).at i)
  rw [e, X.eq_of_list_lem_26] at c
  exact c
end AuxStruct101

private theorem ne_zero_of_list_lem_3 {z : List ((aux_sym_7019 p m × (ι → aux_sym_7932 p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) :
    ∀ l ∈ aux_decl_51 z, l.1 ≠ 0 := fun l hl => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem aux_lem_8836 {𝔴 h_step_54797 : AuxNs2790 p m ι} (h : 𝔴.Perm h_step_54797) : AuxNs2139 p (X.aux_decl_298 𝔴) (X.aux_decl_298 h_step_54797) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := linear_map_zmod_ne_zero_lem 𝔴
  obtain ⟨z', h_step_45611, rfl⟩ := list_eq_lem_28 Prod.fst h z rfl
  have aux_sym_3183 : ((aux_decl_51 z).map Prod.fst).Nodup := by simpa [aux_decl_51, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.aux_lem_3188 aux_sym_3183 (ne_zero_of_list_lem_3 fun q hq => (hz q hq).1) (h_step_45611.map _)
  have hz' : ∀ q ∈ z', π (aux_sym_253 q.2) = q.1.1.erase 0 := fun q hq => (hz q (h_step_45611.mem_iff.2 hq)).2
  exact ⟨c, hc.mono fun D hD i => AuxNs5727.aux_lem_16293 (X.of_list_lem_64 hπ (fun q hq => (hz q hq).2) D i)
    (X.of_list_lem_64 hπ hz' D i) (hD i)⟩

theorem aux_lem_19074 (𝔴 : AuxNs2790 p m ι) : AuxNs3780 (X.aux_sym_1545 0) p (X.aux_decl_298 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := linear_map_zmod_ne_zero_lem 𝔴
  have aux_sym_3183 : ((aux_decl_51 z).map Prod.fst).Nodup := by simpa [aux_decl_51, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.aux_lem_28669 aux_sym_3183 (ne_zero_of_list_lem_3 fun q hq => (hz q hq).1)
  have cp := X.of_list_lem_64 hπ fun q hq => (hz q hq).2
  refine ⟨c, hc.mono fun D hD i f hf hper => ?_⟩
  have cf := X.aux_lem_1207 hπ 0 f
  rw [map_zero, X.aux_eq_lem_9714] at cf
  exact AuxNs5727.aux_lem_18903 cf (cp D i) (cp D i) (hD i f hf hper)
end AuxNs2134

end aux_sym_4249.AuxNs4096
