module

public import Proofs.Measure.MeasurePrimeFilter3
public import Proofs.Measure.MeasureTendstoNhds7
import Proofs.Measure.MeasureSubmoduleLinearMapEq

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
      ((X.aux_sym_326 v).tor p D (Units.mk0 _ h))⁻¹ * (X.aux_sym_326 (v + l.1)).tor p D (Units.mk0 _ h) * aux_sym_18 D (v + l.1) 𝔴
open Classical in
def _root_.aux_sym_4249.AuxNs4096.aux_decl_350 (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) : aux_sym_7019 p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem eq_of_list_lem_53 (D : ℕ) (v : aux_sym_7019 p m) {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 = 0) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_18 D v (l :: 𝔴) = X.aux_sym_18 D v 𝔴 := dite_eq_left h
private theorem of_list_lem_26 (D : ℕ) (v : aux_sym_7019 p m) {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 ≠ 0) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_18 D v (l :: 𝔴) = ((X.aux_sym_326 v).tor p D (Units.mk0 _ h))⁻¹ * (X.aux_sym_326 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.aux_sym_18 D (v + l.1) 𝔴 := dite_eq_right h
private theorem eq_of_list_lem_13 {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 = 0) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_decl_350 (l :: 𝔴) = aux_decl_350 𝔴 := by simp [aux_decl_350, h]
private theorem eq_of_list_lem_42 {l : aux_sym_7019 p m × aux_sym_7932 p} (h : l.2 ≠ 0) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_decl_350 (l :: 𝔴) = l.1 + aux_decl_350 𝔴 := by simp [aux_decl_350, h]
private theorem eq_of_list_lem_66 (D : ℕ) (l : aux_sym_7019 p m × aux_sym_7932 p) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_9569 D (l :: 𝔴) = X.aux_sym_9676 0 l.1 D l.2 • X.aux_sym_9569 D 𝔴 := by
  rw [aux_sym_9569, aux_sym_9569, ← mul_smul, aux_sym_10449, aux_sym_10449, List.map_cons, List.prod_cons]

private theorem aux_lem_18918 (D : ℕ) (v w : aux_sym_7019 p m) {t : aux_sym_7932 p} (h : t ≠ 0) : X.a (aux_sym_6009 0 v) * X.aux_sym_9676 0 w D t =
    auxDef_4375 (((X.aux_sym_326 v).tor p D (Units.mk0 _ h))⁻¹ * (X.aux_sym_326 (v + w)).tor p D (Units.mk0 _ h)) * X.a (aux_sym_6009 0 (v + w)) := by
  rw [aux_sym_9676, dite_eq_right h, ← map_inv ((X.aux_sym_1545 0).tor p D), ← mul_assoc, ← mul_assoc, X.aux_eq_lem_7418,
    mul_assoc _ (X.a (aux_sym_6009 0 v)), ← map_mul X.a, ← aux_eq_lem_789, mul_assoc, X.aux_eq_lem_7418, aux_eq_lem_16536, aux_eq_lem_16536, map_inv,
    map_mul auxDef_4375, mul_assoc]

theorem eq_of_list_lem_135 (D : ℕ) (v : aux_sym_7019 p m) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.a (aux_sym_6009 0 v) • X.aux_sym_9569 D 𝔴 = auxDef_4375 (X.aux_sym_18 D v 𝔴) • (X.aux_sym_326 (v + aux_decl_350 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (aux_sym_6009 0 v) • (1 : AuxNs723 _) • X.ζ (aux_sym_251 (aux_sym_253 0)) = auxDef_4375 1 • (X.aux_sym_326 (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, aux_eq_lem_14715]
  | cons l 𝔴 ih =>
    rw [eq_of_list_lem_66]
    by_cases h : l.2 = 0
    · rw [eq_of_list_lem_53 X D v h, eq_of_list_lem_13 h, h, aux_sym_10530, one_smul, ih]
    · rw [of_list_lem_26 X D v h, eq_of_list_lem_42 h, ← mul_smul, aux_lem_18918 X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem aux_lem_15979 (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_9569 D 𝔴 = auxDef_4375 (X.aux_sym_18 D 0 𝔴) • (X.aux_sym_326 (aux_decl_350 𝔴)).up := by
  have h := X.eq_of_list_lem_135 D 0 𝔴
  rwa [aux_eq_lem_4014, map_one, one_smul, zero_add] at h

private theorem mem_of_list_lem_16 {W : aux_sym_10453 p m} {𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : aux_decl_350 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem of_list_lem_39 {𝒩 : Set (aux_sym_10453 p m)} {W : aux_sym_10453 p m} (hW : ∀ u ∈ W, aux_sym_251 (aux_sym_253 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : aux_sym_7019 p m} (aux_sym_6589 : v ∈ W) :
    X.AuxNs5588 𝒩 (X.aux_sym_18 D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.AuxNs5588 𝒩 ((X.aux_sym_326 u).tor p D t).1 := fun u hu t =>
    AuxNs5588.aux_sym_262 (N := X.aux_sym_326 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact AuxNs5588.aux_sym_62
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem aux_sym_6589 (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [eq_of_list_lem_53 X D v h0]; exact ih aux_sym_6589
    · rw [of_list_lem_26 X D v h0]; exact ((tor v aux_sym_6589 _).aux_decl_130.mul (tor _ hl _)).mul (ih hl)

theorem of_list_lem_5 {𝒩 : Set (aux_sym_10453 p m)} {W : aux_sym_10453 p m} (hW : ∀ u ∈ W, aux_sym_251 (aux_sym_253 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.aux_sym_9569 D 𝔴) := by
  rw [aux_lem_15979]
  exact Over.aux_sym_303 (of_list_lem_39 X hW hH D h (zero_mem _)) (Over.zeta (hW _ (mem_of_list_lem_16 h)))

section AuxStruct101
variable {π : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m}

private theorem eq_of_list_lem_139 (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) : aux_decl_350 (𝔴.map fun l => (π l.1, l.2)) = π (aux_decl_350 𝔴) := by
  rw [aux_decl_350, aux_decl_350, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem of_list_lem_52 (hπ : AuxNs3818 π) (D : ℕ) (v : aux_sym_7019 p m) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    (X.auxDef_9634 hπ).AuxNs4993 (X.aux_sym_18 D v 𝔴) (X.aux_sym_18 D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .aux_sym_62
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [eq_of_list_lem_53 X D v h, eq_of_list_lem_53 X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [of_list_lem_26 X D v h, of_list_lem_26 X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.aux_lem_16834 hπ v D _).aux_decl_130.mul (X.aux_lem_16834 hπ _ D _)).mul (ih _)

private theorem of_list_lem_15 (hπ : AuxNs3818 π) (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    (X.auxDef_9634 hπ).AuxNs5841 (X.aux_sym_9569 D 𝔴) (X.aux_sym_9569 D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := of_list_lem_52 X hπ D 0 𝔴
  rw [map_zero] at h
  rw [aux_lem_15979, aux_lem_15979, eq_of_list_lem_139]
  exact .aux_sym_303 h.1 h.2 (X.aux_lem_29646 hπ _)

private def aux_decl_51 (z : List ((aux_sym_7019 p m × (ι → aux_sym_7932 p)) × ℕ)) : List (ℕ × (ι → aux_sym_7932 p)) := z.map fun q => (q.2, q.1.2)

private theorem of_list_lem_64 (hπ : AuxNs3818 π) {z : List ((aux_sym_7019 p m × (ι → aux_sym_7932 p)) × ℕ)}
    (hz : ∀ q ∈ z, π (aux_sym_253 q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.auxDef_9634 hπ).AuxNs5841 (X.aux_decl_298 (primeListDef_4 p m (aux_decl_51 z)) D i) (X.aux_decl_298 (z.map Prod.fst) D i) := by
  have e : ((primeListDef_4 p m (aux_decl_51 z)).at i).map (fun l => (π l.1, l.2)) =
      (AuxNs2790.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [AuxNs2790.at, primeListDef_4, aux_decl_51, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := of_list_lem_15 X hπ D ((primeListDef_4 p m (aux_decl_51 z)).at i)
  rwa [e, eq_of_list_lem_26] at h
end AuxStruct101

omit [Fact p.Prime] in
private theorem eq_of_list_lem_108 {β : Type} (z : List ((aux_sym_7019 p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem ne_zero_of_list_lem_3 {z : List ((aux_sym_7019 p m × (ι → aux_sym_7932 p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ aux_decl_51 z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem aux_lem_8836 {𝔴 h_step_54797 : AuxNs2790 p m ι} (h : 𝔴.Perm h_step_54797) : AuxNs2139 p (X.aux_decl_298 𝔴) (X.aux_decl_298 h_step_54797) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := linear_map_zmod_ne_zero_lem 𝔴
  obtain ⟨z', e, rfl⟩ := list_eq_lem_28 Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.aux_lem_3188 (𝔞 := aux_decl_51 z) (h_step_20713 := aux_decl_51 z') (eq_of_list_lem_108 z ▸ nd) (ne_zero_of_list_lem_3 fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => AuxNs5727.aux_lem_16293 (of_list_lem_64 X hπ (fun q hq => (hz q hq).2) D i)
    (of_list_lem_64 X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem aux_lem_19074 (𝔴 : AuxNs2790 p m ι) : AuxNs3780 (X.aux_sym_1545 0) p (X.aux_decl_298 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := linear_map_zmod_ne_zero_lem 𝔴
  obtain ⟨c, hc⟩ := X.aux_lem_28669 (𝔞 := aux_decl_51 z) (eq_of_list_lem_108 z ▸ nd) (ne_zero_of_list_lem_3 fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.aux_lem_1207 hπ 0 f
  rw [map_zero, X.aux_eq_lem_9714] at hφ
  have hx := of_list_lem_64 X hπ (fun q hq => (hz q hq).2) D i
  exact AuxNs5727.aux_lem_18903 hφ hx hx (hD i f hf hp)
end AuxNs2134

end aux_sym_4249.AuxNs4096
