module
public import Proofs.Measure.MeasureIntegralZmod16
import Proofs.Topology.PrimeTendstoEventuallyEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p)))

private theorem sum_le_of_zmod_lem_4 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p N z s) u := by
  have h := sum_le_lem_121 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
    (aux_sym_138 (K := aux_sym_7932 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [AuxNs5099.eq_of_zmod_lem_284, aux_sym_312] using h

private theorem list_sum_eq_lem_9 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X} (h_step_11735 : AuxNs938 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ aux_sym_6129 x (l.foldr (· ⊞₂ ·) 0) = (l.map (aux_sym_6129 x)).sum
  | [], _ => ⟨h_step_11735.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := list_sum_eq_lem_9 h_step_11735 hx l fun w hw => hl w (by simp [hw])
    refine ⟨h_step_11735.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [h_step_11735.add y hy _ hm x hx, he]

private theorem sum_le_lem_307 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (z : X) :
    ∀ l : List X, (l.map (aux_sym_6129 z)).sum ≤ aux_sym_6129 z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (sum_le_lem_307 z l)).trans (aux_lem_27896 z y _)

theorem eq_of_zmod_lem_134 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (aux_sym_8794 N z).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) = aux_sym_312 p N z s := by
  rw [aux_sym_8794, aux_eq_lem_14502]
  rfl

theorem of_zmod_lem_193 (z : OnePoint (ZMod p) → M.F) :
    AuxNs4528.AuxNs3240 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_8794 N z) :=
  aux_lem_17755 p _ _

theorem sum_le_of_zmod_lem_3 (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, aux_sym_6129 (z w) u ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) (aux_sym_8794 N z) := by
  have H := (of_zmod_lem_193 N z).le (AuxNs4528.aux_sym_2745 _ u) (by simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167])
  rw [AuxNs4528.sum_eq_lem_863, Finset.sum_map] at H
  simpa only [AuxNs5099.eq_of_zmod_lem_284] using H

theorem sum_le_of_zmod_lem_2 (z r : OnePoint (ZMod p) → M.F) :
    aux_sym_2804 (aux_sym_8794 N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, aux_sym_6129 (z w) (r v) ≤
      AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂
        r (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_8794 N z) := by
  have e := (of_zmod_lem_193 N z).eq
  unfold AuxNs4528.AuxNs6552 at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [AuxNs5099.eq_of_zmod_lem_284] at e ⊢
  have key : ∀ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) (aux_sym_8794 N z) + ∑ w ∈ N, aux_sym_6129 (z w) (r v) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v ⊞₂ r v) (aux_sym_8794 N z) := fun v _ =>
    (add_le_add (le_refl _) (sum_le_of_zmod_lem_3 N z (r v))).trans (AuxNs4528.aux_le_lem_10053 _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem sum_le_of_zmod_lem (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, aux_sym_6129 (z w) (r v) ≤ aux_sym_6129 (aux_sym_312 p N z s) (aux_sym_312 p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := sum_le_of_zmod_lem_2 N z r
  have h2 : AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂
      r (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_8794 N z) ≤ aux_sym_6129 (aux_sym_8794 N z) (aux_sym_8794 N fun v => z v ⊞₂ r v) :=
    (of_zmod_lem_193 N fun v => z v ⊞₂ r v).le (aux_sym_8794 N z) (of_zmod_lem_193 N z).fin
  have h3 := AuxNs4528.aux_le_lem_412 (aux_sym_8794 N z) (aux_sym_8794 N fun v => z v ⊞₂ r v) (aux_sym_138 (K := aux_sym_7932 p) p s)
  rw [eq_of_zmod_lem_134, eq_of_zmod_lem_134] at h3
  have h4 : aux_sym_2804 (aux_sym_312 p N z s) = aux_sym_2804 (aux_sym_8794 N z) := by rw [← eq_of_zmod_lem_134 N z s, AuxNs4528.aux_eq_lem_8989]
  rw [h4]
  linarith

theorem sum_le_of_zmod_lem_6 (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, aux_sym_6129 (z v) (z' w) ≤ aux_sym_6129 (aux_sym_8794 N z) (aux_sym_8794 N z') := by
  haveI : Infinite (OnePoint (aux_sym_7932 p)) :=
    Infinite.of_injective (fun x : aux_sym_7932 p => (x : OnePoint (aux_sym_7932 p))) OnePoint.coe_injective
  have aux_sym_2202 : ∀ s : OnePoint (aux_sym_7932 p), ∑ v ∈ N, ∑ w ∈ N, aux_sym_6129 (z v) (z' w) ≤
      aux_sym_6129 ((aux_sym_8794 N z).aux_sym_347 s) ((aux_sym_8794 N z').aux_sym_347 s) := by
    intro s
    simp only [aux_sym_8794, aux_eq_lem_14502]
    refine le_trans ?_ (sum_le_lem_121 p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [AuxNs5099.eq_of_zmod_lem_284]
    have h := sum_le_lem_121 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [AuxNs5099.eq_of_zmod_lem_284] at h
    rw [Finset.sum_congr rfl fun w _ => aux_sym_876 (z v) (z' w), aux_sym_876 (z v)]
    exact h
  exact ge_of_tendsto (AuxNs4528.tendsto_nhds_lem_252 _ _) (Filter.Eventually.of_forall aux_sym_2202)

private theorem aux_lem_23205 (s : OnePoint (aux_sym_7932 p)) : (0 : aux_sym_3096 p M).aux_sym_347 s = 0 := by
  simpa using AuxNs4528.aux_eq_lem_6979 (0 : aux_sym_3096 p M) s 0

private theorem list_eq_of_finset_lem_5 {ι : Type} (t : Finset ι) (ξ : ι → aux_sym_3096 p M) (s : OnePoint (aux_sym_7932 p)) {𝒦 : Set M.F}
    (h_step_11735 : AuxNs938 𝒦) (hK : ∀ i ∈ t, (ξ i).aux_sym_347 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → aux_sym_6129 ((ξ i).aux_sym_347 s) ((ξ j).aux_sym_347 s) ≤ aux_sym_6129 (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).aux_sym_347 s = (l.map fun i => (ξ i).aux_sym_347 s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using aux_lem_23205 s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := list_eq_of_finset_lem_5 t ξ s h_step_11735 hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [AuxNs4528.aux_eq_lem_11007 _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).aux_sym_347 s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(list_sum_eq_lem_9 h_step_11735 (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (sum_le_lem_307 (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem eq_of_finset_lem_125 {ι : Type} (t : Finset ι) (ξ : ι → aux_sym_3096 p M) (s : OnePoint (aux_sym_7932 p))
    (aux_sym_10493 : ∃ 𝒦 : Set M.F, AuxNs938 𝒦 ∧ ∀ i ∈ t, (ξ i).aux_sym_347 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → aux_sym_6129 ((ξ i).aux_sym_347 s) ((ξ j).aux_sym_347 s) ≤ aux_sym_6129 (ξ i) (ξ j)) :
    (aux_sym_4518 t ξ).aux_sym_347 s = aux_sym_4518 t fun i => (ξ i).aux_sym_347 s := by
  obtain ⟨𝒦, h_step_11735, hK⟩ := aux_sym_10493
  exact list_eq_of_finset_lem_5 t ξ s h_step_11735 hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem list_sum_le_of_finset_lem {ι : Type} (ξ : ι → aux_sym_3096 p M) (N' : Finset (OnePoint (aux_sym_7932 p))) (z : OnePoint (aux_sym_7932 p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).AuxNs1207) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).AuxNs1207 ∧
        (l.map fun i => AuxNs4528.AuxNs6552 N' z (ξ i)).sum ≤ AuxNs4528.AuxNs6552 N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (0 : M.F)).AuxNs1207 := by simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167]
    have hf : (0 : aux_sym_3096 p M).AuxNs1207 := by simpa using AuxNs4528.AuxNs1207.smul h0 0
    refine ⟨hf, ?_⟩
    have hd := AuxNs4528.eq_of_nnreal_lem_238 N' z 0 (0 : aux_sym_3096 p M)
    simp only [aux_sym_10020.nnreal_eq_zero_lem_2, NNReal.coe_zero, zero_mul] at hd
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact le_of_eq hd.symm
  | a :: l, hl => by
    obtain ⟨hf, hd⟩ := list_sum_le_of_finset_lem ξ N' z l fun i hi => hl i (by simp [hi])
    have ha : (ξ a).AuxNs1207 := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨AuxNs4528.AuxNs1207.box ha hf, (add_le_add (le_refl _) hd).trans (AuxNs4528.aux_le_lem_7187 N' z ha hf)⟩

theorem sum_le_of_finset_lem_110 {ι : Type} (t : Finset ι) (ξ : ι → aux_sym_3096 p M) (hfin : ∀ i ∈ t, (ξ i).AuxNs1207)
    (N' : Finset (OnePoint (aux_sym_7932 p))) (z : OnePoint (aux_sym_7932 p) → M.F) :
    (aux_sym_4518 t ξ).AuxNs1207 ∧ ∑ i ∈ t, AuxNs4528.AuxNs6552 N' z (ξ i) ≤ AuxNs4528.AuxNs6552 N' z (aux_sym_4518 t ξ) := by
  obtain ⟨hf, hd⟩ := list_sum_le_of_finset_lem ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem nnreal_card_eq_of_zmod_lem_6 {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : aux_sym_6129 V (aux_sym_312 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 V (z v)) :
    aux_sym_312 p N (fun v => z v ⊞₂ V) s = aux_sym_312 p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := zmod_finset_le_lem_14 (p := p) V
  have e1 := hbot N z s hV
  have u1 : aux_sym_2804 (aux_sym_312 p N (fun v => z v ⊞₂ V) s) ≤ aux_sym_2804 (aux_sym_312 p N (fun v => d.aux_sym_4638 (z v ⊞₂ V)) s) :=
    aux_le_lem_10288 p _ _ _ d _
  have h_step_5932 : ∀ v, d.aux_sym_4638 (z v ⊞₂ V) = d.aux_sym_4638 (z v) ⊞₂ (1 : ℝ≥0) • d.aux_sym_4638 V := fun v => by
    simpa using hd.eq_of_nnreal_lem_201 (z v) 1
  have aux_sym_8753 : aux_sym_312 p N (fun v => d.aux_sym_4638 (z v ⊞₂ V)) s = aux_sym_312 p N (fun v => d.aux_sym_4638 (z v)) s ⊞₂ k • d.aux_sym_4638 V := by
    simp only [h_step_5932]
    have hk' := sum_eq_of_nnreal_lem_13 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => d.aux_sym_4638 (z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))
      (aux_sym_138 (K := aux_sym_7932 p) p s) hd.aux_sym_2786 (fun v _ => hd.aux_sym_10934 _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have aux_sym_10939 : aux_sym_2804 (aux_sym_312 p N (fun v => d.aux_sym_4638 (z v)) s ⊞₂ k • d.aux_sym_4638 V) = aux_sym_2804 (aux_sym_312 p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.eq_of_nnreal_lem_201, d.aux_eq_lem_13179]
  have aux_sym_10764 : aux_sym_2804 (aux_sym_312 p N (fun v => z v ⊞₂ V) s) ≤ aux_sym_2804 (aux_sym_312 p N z s ⊞₂ k • V) := by
    rw [← aux_sym_10939, ← aux_sym_8753]
    exact u1
  have t1 := sum_le_of_zmod_lem N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := sum_le_of_zmod_lem_4 N (fun v => z v ⊞₂ V) s V
  have aux_sym_9222 : ∀ v ∈ N, aux_sym_6129 V (z v) + aux_sym_2804 V ^ 2 ≤ aux_sym_6129 (z v ⊞₂ V) V := fun v _ => by
    rw [aux_sym_876 (z v ⊞₂ V), ← aux_sym_2604 V]
    exact aux_lem_27896 V (z v) V
  have aux_sym_8421 := Finset.sum_le_sum aux_sym_9222
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at aux_sym_8421
  have hsq : aux_sym_2804 (aux_sym_312 p N z s ⊞₂ k • V) ^ 2 =
      aux_sym_2804 (aux_sym_312 p N z s) ^ 2 + (k : ℝ) ^ 2 * aux_sym_2804 V ^ 2 + 2 * (k * aux_sym_6129 V (aux_sym_312 p N z s)) := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876]
    ring
  have hsym : ∑ w ∈ N, aux_sym_6129 (z w) V = ∑ w ∈ N, aux_sym_6129 V (z w) := Finset.sum_congr rfl fun w _ => aux_sym_876 _ _
  have aux_sym_6142 : (0 : ℝ) ≤ k := k.2
  refine aux_eq_lem_16131 aux_sym_10764 ?_
  rw [hsq, eq_of_nnreal_lem_359, aux_sym_876 (aux_sym_312 p N (fun v => z v ⊞₂ V) s) (aux_sym_312 p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ aux_sym_6142
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (aux_sym_8421.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : zmodPrimeDef_17 p} [W.IsDense]

theorem nnreal_card_eq_of_zmod_lem_3 {Γ Δ : Type} {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : AuxNs3846 x)
    (hx₁ : aux_sym_34 Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z₂ (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ aux_sym_312 p N y s := by
  have hfix : aux_sym_34 Z₂ (aux_sym_312 p N y s) := by
    refine AuxNs2241.of_prime_finset_lem_2 (fun v aux_sym_6589 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    simpa only [AuxNs5099.eq_of_zmod_lem_284] using hy w hw
  have h0 : aux_sym_6129 x (aux_sym_312 p N y s) = 0 := aux_eq_zero_lem_338 hi hx hx₁ hfix
  have hV : aux_sym_6129 x (aux_sym_312 p N y s) ≤ ∑ v ∈ N, aux_sym_6129 x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v aux_sym_6589 => aux_eq_zero_lem_338 hi hx hx₁ (hy v aux_sym_6589)]
  have e := nnreal_card_eq_of_zmod_lem_6 N s hV
  rw [aux_sym_7494] at e
  simpa only [aux_sym_7494 x] using e

end aux_sym_9833.Cone
