module

public import Proofs.Measure.MeasurableMeasurePrime8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}
theorem AuxNs6435.aux_eq_lem_3795 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : aux_sym_10033.AuxNs66 M}
    (he : AuxNs6435 V V' κ θ R e) (hκ : κ ≠ 0) (d : aux_sym_3844.AuxStruct334 M N)
    (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 V) (d.aux_sym_4638 V')) : ∃ e' : aux_sym_10033.AuxNs66 N, AuxNs6435 (d.aux_sym_4638 V) (d.aux_sym_4638 V') κ θ R e' ∧
      e'.z = d.aux_sym_4638 e.z ∧ e'.z' = d.aux_sym_4638 e.z' := by
  obtain ⟨e', aux_sym_7719⟩ := exists_of_nnreal_lem_6 hd hκ θ R
  have hz : e'.z = d.aux_sym_4638 e.z := by rw [aux_sym_7719.z, he.z]; exact (of_nnreal_lem_96 _ _ _ R κ θ V).symm
  have aux_sym_8706 := aux_eq_lem_854 d hd he.aux_sym_4773.2
  have hip : aux_sym_6129 (d.aux_sym_4638 e.z) (d.aux_sym_4638 e.z') = aux_sym_6129 e.z e.z' :=
    aux_sym_6440.aux_eq_lem_5172 _ _ _ (by rw [aux_sym_876]; exact (aux_sym_8706.2.1.trans (aux_sym_876 _ _)).le)
      (he.aux_eq_lem_10336 hκ)
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 e'.z (d.aux_sym_4638 e.z') := by
    rw [hz]; exact (d.aux_eq_lem_15705 hip).symm.trans ((congrArg d.aux_sym_4638 e.aux_sym_2786).trans d.aux_eq_zero_lem_919)
  exact ⟨e', aux_sym_7719, hz, aux_sym_7719.aux_eq_lem_4332 aux_sym_2786 aux_sym_8706.1⟩
theorem aux_eq_lem_12313 {e : aux_sym_10033.AuxNs66 M} {e' : aux_sym_10033.AuxNs66 N} (d : aux_sym_3844.AuxStruct334 M N) (hR : e'.R = e.R)
    (hz : e'.z = d.aux_sym_4638 e.z) (hz' : e'.z' = d.aux_sym_4638 e.z') {S : M.Sub Unit}
    (hS : aux_sym_6440.AuxNs6352 e.z e.z' S)
    (hS' : aux_sym_6440.AuxNs6352 e'.z e'.z' (d.aux_sym_8744 Unit S)) {m : ℤ} (hm : m ∈ aux_sym_4391 e') :
    d.aux_sym_8744 Unit S ⊓ aux_sym_2433 e' m = d.aux_sym_8744 Unit (S ⊓ aux_sym_2433 e m) := by
  have g := (d.aux_sym_8744 Unit).mono
  have le : ∀ m, d.aux_sym_8744 Unit (S ⊓ aux_sym_2433 e m) ≤ d.aux_sym_8744 Unit S ⊓ aux_sym_2433 e' m := fun m => by
    unfold aux_sym_2433; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : aux_sym_4391 e' = aux_sym_4391 e := by rw [aux_sym_4391, aux_sym_4391, hR]
  have sum : ∑ m ∈ aux_sym_4391 e, val (d.aux_sym_8744 Unit (S ⊓ aux_sym_2433 e m)) =
      ∑ m ∈ aux_sym_4391 e, val (d.aux_sym_8744 Unit S ⊓ aux_sym_2433 e' m) := by
    rw [← hr, ← sum_eq_lem_690 hS', hr, show val (d.aux_sym_8744 Unit S) = val S from d.aux_sym_6370 Unit S,
      sum_eq_lem_690 hS]
    exact Finset.sum_congr rfl fun m _ => d.aux_sym_6370 Unit _
  exact (AuxStruct315.aux_eq_lem_1841 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => AuxStruct315.aux_sym_5520 (le m)).1 sum m (hr ▸ hm)).ge).symm
theorem sum_eq_lem_236 {ι : Type} [Fintype ι] {e : aux_sym_10033.AuxNs66 M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, aux_sym_6440.AuxNs5301 e.z e.z' (x i)) (hy : ∀ i, aux_sym_6440.AuxNs5301 e.z e.z' (y i))
    (hz : aux_sym_6440.AuxNs5301 e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ aux_sym_4391 e, ∀ t, (x i).step t ⊓ aux_sym_2433 e m = (y (σ m i)).step t ⊓ aux_sym_2433 e m) :
    ∑ i, aux_sym_6129 (x i) z = ∑ i, aux_sym_6129 (y i) z := by
  have step : ∀ a, ∑ i, aux_sym_6129 (aux_sym_6440.aux_sym_294 ((x i).step a)) z = ∑ i, aux_sym_6129 (aux_sym_6440.aux_sym_294 ((y i).step a)) z :=
    fun a => by
    simp only [sum_eq_lem_112 (hx _ a) hz, sum_eq_lem_112 (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm => ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i => aux_sym_6129 (aux_sym_6440.aux_sym_294 ((y i).step a ⊓ aux_sym_2433 e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [aux_sym_6440.integral_lem_11 (x _), aux_sym_6440.integral_lem_11 (y _)]
  rw [← integral_finsetSum _ fun i _ => aux_sym_6440.integrable_le_lem_5 _ _,
    ← integral_finsetSum _ fun i _ => aux_sym_6440.integrable_le_lem_5 _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem aux_lem_25296 {J : ℕ} (aux_sym_5952 : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast aux_sym_5952
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i => ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i => ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e => Fin.ext ?_, fun i => ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : AuxNs1460 K} {α α' β β' : M.F}
theorem aux_le_lem_7246 (hM : M.aux_sym_127 = 1) (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β)
    (ξ : AuxNs4528 Λ M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K)
    (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (α ⊞₂ β)) (d.aux_sym_4638 (α' ⊞₂ β'))) (z : N.F)
    (hz : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 (α ⊞₂ β)) (d.aux_sym_4638 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_8403 : ℕ, ∀ ϱ ≥ h_step_8403, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p hβ j θ ϱ))) z - ε ≤
        aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p H.aux_sym_6252 j θ ϱ))) z := by
  have n0 := aux_sym_6881 z
  obtain ⟨h_step_8403, J, aux_sym_5952, aux_sym_3679⟩ := dist_nnreal_ne_zero_lem (p := p) hM H hβ ξ hξ s (ε := ε / (aux_sym_2804 z + 1))
    (div_pos hε (by linarith))
  refine ⟨h_step_8403, fun ϱ h_step_2350 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, aux_sym_4646, hsum⟩ := aux_sym_3679 ϱ h_step_2350 j
  obtain ⟨e', aux_sym_7719, hz₁, hz₂⟩ := he.aux_eq_lem_3795 hκ d hd
  have ke : ∀ {X}, aux_sym_6440.AuxNs5301 e.z e.z' X → aux_sym_6440.AuxNs5301 e'.z e'.z' (d.aux_sym_4638 X) := fun hX => by
    rw [hz₁, hz₂]; exact (aux_eq_lem_854 d (hz₁ ▸ hz₂ ▸ e'.aux_sym_2786) hX).1
  have h_step_50772 : ∀ t, aux_sym_6440.AuxNs5301 e.z e.z' (ξ.aux_sym_347 t) := fun t => he.aux_sym_10934 (hξ t)
  have h_step_40811 := fun τ => H.aux_lem_24413 (p := p) he j τ ϱ
  have aux_sym_9338 := fun {c : aux_sym_10033.AuxNs66 M} (hc : aux_sym_6440.AuxNs5301 e.z e.z' c.z ∧ aux_sym_6440.AuxNs5301 e.z e.z' c.z') =>
    ξ.aux_lem_29167 j s c e.aux_sym_2786 h_step_50772 hc.1 hc.2
  choose σ hσ hfr using aux_lem_25296 aux_sym_5952
  have perm := sum_eq_lem_236 (x := fun i => d.aux_sym_4638 (ξ.auxDef_6872 j s (c i)))
    (y := fun k : Fin J => d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p H.aux_sym_6252 j ((k : ℕ) / J) ϱ)))
    (fun i => ke (aux_sym_9338 (aux_sym_4646 i).aux_sym_10934)) (fun k => ke (aux_sym_9338 (h_step_40811 _))) (aux_sym_7719.aux_sym_10934 hz) hσ fun i m hm t => by
      have gp := fun {c : aux_sym_10033.AuxNs66 M} hc => aux_eq_lem_12313 d (aux_sym_7719.range.trans he.range.symm) hz₁ hz₂
        (aux_sym_9338 (c := c) hc t) (ke (aux_sym_9338 hc) t) hm
      rw [aux_sym_3844.AuxStruct334.aux_sym_1662, aux_sym_3844.AuxStruct334.aux_sym_1662, gp (aux_sym_4646 i).aux_sym_10934, gp (h_step_40811 _),
        aux_eq_lem_9192 j s ξ h_step_50772 (aux_sym_4646 i).aux_sym_10934 (h_step_40811 _)
          (fun t => by simpa only [hfr m i] using (aux_sym_4646 i).eq m t) t]
  have bound : ∀ x y, aux_sym_6129 (d.aux_sym_4638 x) z ≤ aux_sym_6129 (d.aux_sym_4638 y) z + aux_sym_2804 z * dist y x := fun x y => by
    have := d.aux_lem_6366.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [aux_sym_876, aux_sym_876 (d.aux_sym_4638 y)]
    nlinarith [dist_le_lem_5 z (d.aux_sym_4638 x) (d.aux_sym_4638 y), dist_comm x y]
  have q : aux_sym_2804 z * (J * (ε / (aux_sym_2804 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, aux_sym_5952⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ =>
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast aux_sym_5952)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) =>
    bound (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)) (ξ.auxDef_6872 j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
end aux_sym_4249.aux_sym_1256
