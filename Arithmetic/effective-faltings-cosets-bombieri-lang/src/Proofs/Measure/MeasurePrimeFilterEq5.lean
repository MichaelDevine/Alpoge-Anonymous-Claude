module

public import Proofs.Measure.MeasurableMeasurePrime3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

theorem AuxNs6435.aux_eq_lem_3795 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : aux_sym_10033.AuxNs66 M} (he : AuxNs6435 V V' κ θ R e)
    (hκ : κ ≠ 0) (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 V) (d.aux_sym_4638 V')) :
    ∃ e' : aux_sym_10033.AuxNs66 N, AuxNs6435 (d.aux_sym_4638 V) (d.aux_sym_4638 V') κ θ R e' ∧ e'.z = d.aux_sym_4638 e.z ∧ e'.z' = d.aux_sym_4638 e.z' := by
  obtain ⟨e', aux_sym_7719⟩ := exists_of_nnreal_lem_6 hd hκ θ R
  have hz : e'.z = d.aux_sym_4638 e.z := by
    rw [aux_sym_7719.z, he.z]
    exact (of_nnreal_lem_96 _ _ _ R κ θ V).symm
  obtain ⟨aux_sym_10934, prod, -⟩ := aux_eq_lem_854 d hd he.aux_sym_4773.2
  refine ⟨e', aux_sym_7719, hz, aux_sym_7719.aux_eq_lem_4332 (aux_eq_zero_lem_249 ?_ ?_) aux_sym_10934⟩
  · rw [hz, aux_eq_lem_5348, aux_eq_lem_5348, (dist_eq_lem_16 e.aux_sym_2786).1]
  · rw [hz, aux_eq_lem_5348, ← (dist_eq_lem_16 e.aux_sym_2786).2.1]
    exact (aux_sym_6440.aux_eq_lem_5172 _ _ _ (by rw [aux_sym_876, aux_sym_876 V]; exact prod.le) (he.aux_eq_lem_10336 hκ)).le

theorem aux_eq_lem_12313 {e : aux_sym_10033.AuxNs66 M} {e' : aux_sym_10033.AuxNs66 N} (d : aux_sym_3844.AuxStruct334 M N) (hR : e'.R = e.R) (hz : e'.z = d.aux_sym_4638 e.z)
    (hz' : e'.z' = d.aux_sym_4638 e.z') {S : M.Sub Unit} (hS : aux_sym_6440.AuxNs6352 e.z e.z' S)
    (hS' : aux_sym_6440.AuxNs6352 e'.z e'.z' (d.aux_sym_8744 Unit S)) {m : ℤ} (hm : m ∈ aux_sym_4391 e') :
    d.aux_sym_8744 Unit S ⊓ aux_sym_2433 e' m = d.aux_sym_8744 Unit (S ⊓ aux_sym_2433 e m) := by
  have le : ∀ m, d.aux_sym_8744 Unit (S ⊓ aux_sym_2433 e m) ≤ d.aux_sym_8744 Unit S ⊓ aux_sym_2433 e' m := fun m => by
    rw [aux_sym_2433, aux_sym_2433, hz, hz']
    exact ((d.aux_sym_8744 Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.aux_sym_8744 Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ aux_sym_4391 e', val (d.aux_sym_8744 Unit (S ⊓ aux_sym_2433 e m)) = ∑ m ∈ aux_sym_4391 e', val (d.aux_sym_8744 Unit S ⊓ aux_sym_2433 e' m) := by
    rw [← sum_eq_lem_690 hS', aux_sym_4391, hR]
    simp only [aux_sym_3844.aux_eq_lem_4150, d.aux_sym_6370]
    exact (sum_eq_lem_690 hS).symm
  exact (AuxStruct315.aux_eq_lem_1841 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => AuxStruct315.aux_sym_5520 (le m)).1 sum m hm).ge).symm

theorem sum_eq_lem_236 {ι : Type} [Fintype ι] {e : aux_sym_10033.AuxNs66 M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, aux_sym_6440.AuxNs5301 e.z e.z' (x i)) (hy : ∀ i, aux_sym_6440.AuxNs5301 e.z e.z' (y i)) (hz : aux_sym_6440.AuxNs5301 e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ aux_sym_4391 e, ∀ t, (x i).step t ⊓ aux_sym_2433 e m = (y (σ m i)).step t ⊓ aux_sym_2433 e m) :
    ∑ i, aux_sym_6129 (x i) z = ∑ i, aux_sym_6129 (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => aux_sym_6440.integral_lem_11 (x i) z,
    Finset.sum_congr rfl fun i _ => aux_sym_6440.integral_lem_11 (y i) z,
    ← integral_finsetSum _ fun i _ => aux_sym_6440.integrable_le_lem_5 _ z,
    ← integral_finsetSum _ fun i _ => aux_sym_6440.integrable_le_lem_5 _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, sum_eq_lem_112 (hx _ t) hz, sum_eq_lem_112 (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => aux_sym_6129 (aux_sym_6440.aux_sym_294 ((y i).step t ⊓ aux_sym_2433 e m)) z

private theorem aux_lem_25296 {J : ℕ} (aux_sym_5952 : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 aux_sym_5952
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : AuxNs1460 K} {α α' β β' : M.F}
theorem aux_le_lem_7246 (hM : M.aux_sym_127 = 1) (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β) (ξ : AuxNs4528 Λ M)
    (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K) (d : aux_sym_3844.AuxStruct334 M N)
    (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (α ⊞₂ β)) (d.aux_sym_4638 (α' ⊞₂ β'))) (z : N.F)
    (hz : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 (α ⊞₂ β)) (d.aux_sym_4638 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_8403 : ℕ, ∀ ϱ ≥ h_step_8403, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p hβ j θ ϱ))) z - ε ≤ aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p H.aux_sym_6252 j θ ϱ))) z := by
  have hn := aux_sym_6881 z
  obtain ⟨h_step_8403, J, aux_sym_5952, main⟩ := dist_nnreal_ne_zero_lem (p := p) hM H hβ ξ hξ s (show 0 < ε / (aux_sym_2804 z + 1) by positivity)
  refine ⟨h_step_8403, fun ϱ h_step_2350 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, aux_sym_3679⟩ := main ϱ h_step_2350 j
  obtain ⟨e', aux_sym_7719, aux_sym_3994, h_step_11545⟩ := he.aux_eq_lem_3795 hκ d hd
  have h_step_26704 : ∀ t, aux_sym_6440.AuxNs5301 e.z e.z' (ξ.aux_sym_347 t) := fun t => he.aux_sym_10934 (hξ t)
  have aux_sym_5653 := fun i => ξ.aux_lem_29167 j s (c i) e.aux_sym_2786 h_step_26704 (hc i).aux_sym_10934.1 (hc i).aux_sym_10934.2
  have aux_sym_5702 := fun θ => ξ.aux_lem_29167 j s (auxDef_3599 p H.aux_sym_6252 j θ ϱ) e.aux_sym_2786 h_step_26704 (H.aux_lem_24413 he j θ ϱ).1
    (H.aux_lem_24413 he j θ ϱ).2
  have down : ∀ {x : M.F}, aux_sym_6440.AuxNs5301 e.z e.z' x → aux_sym_6440.AuxNs5301 e'.z e'.z' (d.aux_sym_4638 x) := fun hx => by
    have aux_sym_2786 := e'.aux_sym_2786
    rw [aux_sym_3994, h_step_11545] at aux_sym_2786 ⊢
    exact (aux_eq_lem_854 d aux_sym_2786 hx).1
  choose σ hσ fract using aux_lem_25296 aux_sym_5952
  have perm : ∑ i, aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (c i))) z =
      ∑ i : Fin J, aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p H.aux_sym_6252 j ((i : ℕ) / J) ϱ))) z := by
    refine sum_eq_lem_236 (fun i => down (aux_sym_5653 i)) (fun i => down (aux_sym_5702 _)) (aux_sym_7719.aux_sym_10934 hz) hσ fun i m hm t => ?_
    have hR := aux_sym_7719.range.trans he.range.symm
    refine (aux_eq_lem_12313 d hR aux_sym_3994 h_step_11545 (aux_sym_5653 i t) (down (aux_sym_5653 i) t) hm).trans
      (Eq.trans ?_ (aux_eq_lem_12313 d hR aux_sym_3994 h_step_11545 (aux_sym_5702 _ t) (down (aux_sym_5702 _) t) hm).symm)
    rw [aux_eq_lem_9192 j s ξ h_step_26704 (hc i).aux_sym_10934 (H.aux_lem_24413 he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ))) z - aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (c i))) z ≤
      aux_sym_2804 z * dist (ξ.auxDef_6872 j s (c i)) (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [aux_sym_876 _ z, aux_sym_876 _ z, dist_comm]
    refine (dist_le_lem_5 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (aux_lem_23895 d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : aux_sym_2804 z * (J * (ε / (aux_sym_2804 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, aux_sym_5952⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p H.aux_sym_6252 j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left aux_sym_3679 hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 aux_sym_5952)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end aux_sym_4249.aux_sym_1256
