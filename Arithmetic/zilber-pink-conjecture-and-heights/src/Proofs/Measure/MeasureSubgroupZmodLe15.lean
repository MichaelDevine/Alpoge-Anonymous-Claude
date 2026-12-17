module
public import Proofs.Measure.MeasureSubgroupZmodLe12
public import Proofs.Measure.MeasurePrimeDistLe
public import Proofs.Measure.MeasureZmodPrimeLe81
public import Proofs.Measure.MeasureAlgHomSubgroupEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {aux_sym_9860 : aux_sym_10109 D} {n : ℕ}
  {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset aux_sym_247}
  {G : Subgroup auxDef_4947} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_step_565 ζ : ℝ}

theorem dist_le_lem_177 (F : AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_step_565 ζ)
    (x : Fin k → (Bool × Fin H') × G) (hx : auxDef_8977 (subgroupZmodPrimeDef p Y H' G) (zmodPrimeDef_18 p H' k) x) :
    dist (lam.toNNReal⁻¹ • (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347
        ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (aux_sym_2804 (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have aux_sym_9068 := F.aux_sym_9068
  let c : Fin k → OnePoint (ZMod p) := fun j => (((AuxNs5259.aux_sym_118 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, subgroupZmodPrimeDef p Y H' G (x j) = aux_sym_138 (K := aux_sym_7932 p) p (c j) := fun j => rfl
  have h_step_55393 : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have h_step_30343 : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact h_step_55393 h.choose_spec
  have h_step_39032 : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [h_step_30343]
  let z : OnePoint (ZMod p) → W.M.F := fun u => subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G (x (jx u))
  let L : OnePoint (ZMod p) → aux_sym_1797 → ZMod (p ^ n) :=
    fun u o => h_step_36706 o + ((AuxNs5259.aux_sym_118 Y H' (x (jx u)).1 : ℤ) : ZMod (p ^ n)) * h_step_26997 o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (zmod_dist_le_lem_28 F (x (jx u))).choose
  let B : OnePoint (ZMod p) → aux_sym_788 := fun u => ⟨((x (jx u)).2 : auxDef_4947), I₀⟩
  have h_step_23817 : ∀ s, (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347 s =
      (aux_sym_8794 N z).aux_sym_347 s := by
    intro s
    unfold finsetDef_241 aux_sym_8794
    rw [aux_eq_lem_14502, aux_eq_lem_14502]
    have h_step_10881 : N.map (aux_sym_138 (K := aux_sym_7932 p) p) = Finset.univ.image (subgroupZmodPrimeDef p Y H' G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [h_step_10881]
    apply aux_eq_lem_12947
    intro v aux_sym_6589
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp aux_sym_6589
    have h : ∃ j', subgroupZmodPrimeDef p Y H' G (x j') = (subgroupZmodPrimeDef p Y H' G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective (c j), z, h_step_30343]
  have h_step_14260 : aux_sym_2804 (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x) = aux_sym_2804 (aux_sym_8794 N z) := by
    rw [← AuxNs4528.aux_eq_lem_8989 _ ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ← AuxNs4528.aux_eq_lem_8989 (aux_sym_8794 N z) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
      h_step_23817]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ h_step_55393]
    simp
  have h_step_27425 : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.aux_sym_4677]
    exact_mod_cast h1
  have hNN : Disjoint N (zmodFinsetDef_16 p H' k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have h_step_41068 : b = ((AuxNs5259.aux_sym_118 Y H' (x j).1 : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact AuxNs5259.zmod_lem_44 F.aux_sym_5173 h_step_27425 F.aux_sym_3941 (x j).1 (h_step_41068 ▸ hb)
  have hF : ∀ u ∈ N, AuxNs6901 h_step_36706 h_step_26997 u (L u) ((fun _ => h_step_26997) u) := by
    intro u hu
    have := zmod_lem_35 h_step_36706 h_step_26997 (AuxNs5259.aux_sym_118 Y H' (x (jx u)).1)
    rwa [show (((AuxNs5259.aux_sym_118 Y H' (x (jx u)).1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from h_step_39032 u hu] at this
  have hy : ∀ u ∈ N, AuxNs3134 (y u) := fun u _ => (zmod_dist_le_lem_28 F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂
      zmodPrimeNnrealDef_6 aux_sym_9860 n om ((fun _ => h_step_26997) u)) ⊞₂ y u) ⊞₂ (AuxNs4213.aux_sym_5344 e).toNNReal • (B u).aux_sym_191 W)) ≤ t * η :=
    fun u _ => (zmod_dist_le_lem_28 F (x (jx u))).choose_spec.2
  have h_step_21851 : η ≤ 1 := by linarith [F.aux_sym_6355, F.hδ1, F.hη, F.aux_sym_6897, F.aux_sym_6898, F.aux_sym_5513]
  have hε₀ : 0 ≤ ε₁ := F.aux_sym_6898.trans F.aux_sym_5513
  have hε₁ : ε₁ ≤ 1 := by linarith [F.aux_sym_6355, F.hδ1, F.hη, F.aux_sym_6897]
  have h_step_35330 : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := aux_le_lem_403 aux_sym_9860 F.hyps F.aux_sym_4795 F.T hN hNN L (fun _ => h_step_26997) hF y hy B z F.hη h_step_21851 hz (M := 36 * M ^ 4) h_step_35330
    (aux_le_lem_10298 F) hε₀ hε₁ F.aux_sym_6898 F.aux_sym_5513
  rw [zmod_eq_lem_125, zmod_eq_of_nnreal_lem_4, ← h_step_23817, ← h_step_14260] at hl
  have aux_sym_6910 : 0 < lam := by
    rw [F.hyps.aux_sym_2466]
    have := F.hyps.aux_sym_2130
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have h_step_17229 : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr aux_sym_6910).ne'
  have hP : zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997 =
      lam.toNNReal⁻¹ • (lam.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997)) := by
    rw [smul_smul, inv_mul_cancel₀ h_step_17229, one_smul]
  rw [hP, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, Real.coe_toNNReal _ aux_sym_6910.le]
  have aux_sym_7560 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((finsetDef_241 p (subgroupZmodPrimeDef p Y H' G)
        (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
        (lam.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (aux_sym_2804 (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * aux_sym_7560

open Classical in
theorem dist_le_lem_258 [NeZero H'] (F : AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_step_565 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if auxDef_8977 (subgroupZmodPrimeDef p Y H' G) (zmodPrimeDef_18 p H' k) x then
        dist (lam.toNNReal⁻¹ • (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
          (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') := by
  have aux_sym_9068 := F.aux_sym_9068
  have aux_sym_6910 : 0 < lam := by
    rw [F.hyps.aux_sym_2466]
    have := F.hyps.aux_sym_2130
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have aux_sym_2439 : 0 ≤ η + ε₁ := by linarith [F.hη, F.aux_sym_6898, F.aux_sym_5513]
  have aux_sym_2202 : ∀ x : Fin k → (Bool × Fin H') × G,
      (if auxDef_8977 (subgroupZmodPrimeDef p Y H' G) (zmodPrimeDef_18 p H' k) x then
        dist (lam.toNNReal⁻¹ • (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347
          ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if auxDef_8977 (subgroupZmodPrimeDef p Y H' G) (zmodPrimeDef_18 p H' k) x then
        aux_sym_2804 (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x) ^ 2 -
          lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact dist_le_lem_177 F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) aux_sym_2439
  refine (Finset.expect_le_expect fun x _ => aux_sym_2202 x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (aux_le_lem_8380 F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have aux_sym_7560 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.aux_sym_6035]
  have h_step_25365 : η + ε₁ ≤ δ := by nlinarith [F.aux_sym_6355, F.hη, F.aux_sym_6897, F.aux_sym_6035]
  have hX : δ ≤ δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H' := by
    have h1 := F.aux_sym_4691
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 / H' := by positivity
    linarith
  have h_step_35330 : 0 ≤ M ^ 4 := by positivity
  have aux_sym_8470 : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_nonneg h_step_35330 (F.aux_sym_6035.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H'))) * aux_sym_7560
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_le_mul_of_nonneg_left (h_step_25365.trans hX) h_step_35330
  nlinarith

theorem dist_le_lem_23 (F : AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_step_565 ζ)
    (x : Fin k → (Bool × Fin H') × G) :
    dist (lam.toNNReal⁻¹ • (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
      (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997) ≤ 20 * M ^ 2 := by
  classical
  have aux_sym_6910 : 0 < lam := by
    rw [F.hyps.aux_sym_2466]
    have := F.hyps.aux_sym_2130
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.aux_sym_2130
  have hM := F.hM
  have h_step_23817 : aux_sym_2804 ((finsetDef_241 p (subgroupZmodPrimeDef p Y H' G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347
      ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) ≤ k * (8 * t * M ^ 2) := by
    unfold finsetDef_241
    rw [aux_eq_lem_14502]
    refine (sum_le_lem_265 p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact aux_le_lem_4457 F _
      · rw [aux_eq_zero_lem_2150]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h_step_35581 := dist_triangle (lam.toNNReal⁻¹ • (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G)
    (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) 0
    (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997)
  rw [dist_comm 0] at h_step_35581
  have h1 : dist (lam.toNNReal⁻¹ • (finsetDef_241 p (subgroupZmodPrimeDef p Y H' G)
      (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G) x).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) 0 ≤ 8 * M ^ 2 := by
    change aux_sym_2804 _ ≤ _
    rw [aux_eq_lem_14871, NNReal.coe_inv, Real.coe_toNNReal _ aux_sym_6910.le]
    have h_step_21241 : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.aux_sym_2466]
      have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * aux_sym_2804 _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := h_step_21241
  have h2 : dist (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997) 0 ≤ 6 * M ^ 2 := aux_le_lem_3361 F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end aux_sym_9833
