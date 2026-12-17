module

public import Proofs.Measure.MeasureZmodFilter23
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

private theorem aux_lem_25377 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {F : aux_sym_1797 → σ → ZMod (p ^ n)}
    (hF : AuxNs2909 F) (α : σ) : AuxNs2909 fun ω => F ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α

theorem of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) : aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem aux_lem_15404 (n : ℕ) : aux_sym_9833.AuxNs5949 n (aux_sym_9833.Cone.auxDef_5939 n 1) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_9833.Cone.auxDef_5939; split_ifs <;> exact measurable_const
  · unfold aux_sym_9833.Cone.auxDef_5939; split_ifs <;> simp
  · unfold aux_sym_9833.Cone.auxDef_5939; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold aux_sym_9833.Cone.auxDef_5939; rw [if_neg (by omega)]

theorem lt_of_nnreal_lem_14 (n : ℕ) (c : ℝ≥0) :
    (fun j (_ : ℝ) => if j < n then c else 0) = c • aux_sym_9833.Cone.auxDef_5939 n 1 := by
  funext j μ
  simp only [aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem aux_lem_6177 (g : aux_sym_6503) {m n : ℕ} (hmn : m ≤ n) (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 1 m) :
    aux_sym_9833.AuxNs5949 n (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.aux_sym_2084 i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem nnreal_finset_of_zmod_lem_2 {w : aux_sym_9833.AuxNs1686} (r m k n : ℕ) (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun o (i : Fin (m + 1)) => E o ((), i)) :
    zmodDef_80 (w := w) r m k n g i₀ kl aux_sym_2565 P E =
      aux_sym_4518 Finset.univ (fun i : Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9505 (w.core P).W' fun o => E o ((), i)) ⊞₂
      aux_sym_9833.Cone.aux_decl_413 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  have hA : ∀ i : Fin (m + 1), aux_sym_9833.AuxNs5949 n (((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9833.Cone.auxDef_5939 n 1) := fun _ =>
    of_nnreal_lem_244 (aux_lem_15404 n) _
  have hB : ∀ i : Fin (m + 1), aux_sym_9833.AuxNs5949 n ((5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i)) := fun i =>
    of_nnreal_lem_244 (aux_lem_6177 g hmn i₀ kl aux_sym_2565 _) _
  have hsplit : aux_sym_6869 r m k n g i₀ kl aux_sym_2565 = (fun _ => ((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9833.Cone.auxDef_5939 n 1) +
      fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i) := by
    funext i j μ
    simp only [aux_sym_6869, Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_9833.Cone.auxDef_5939]
    split_ifs <;> simp
  unfold zmodDef_80
  rw [dif_pos hP, hsplit, aux_sym_9833.Cone.aux_eq_lem_7198 _ hA hB hE]
  congr 1
  unfold aux_sym_9833.Cone.aux_decl_413
  refine aux_eq_lem_11186 fun i _ => ?_
  beta_reduce
  rw [aux_sym_9833.Cone.aux_lem_17964 _ (aux_lem_15404 n) _ (aux_lem_25377 hE i), aux_sym_9833.Cone.aux_lem_7330 _ w.aux_sym_545 le_rfl (aux_lem_25377 hE i)]
  congr 2
  funext o
  exact ZMod.natCast_zmod_val _

theorem nnreal_finset_of_zmod_lem_3 {w : aux_sym_9833.AuxNs1686} (r m k n : ℕ) (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun o (i : Fin (m + 1)) => E o ((), i)) :
    zmodDef_80 (w := w) r m k n g i₀ kl aux_sym_2565 P E =
      aux_sym_4518 Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9505 (w.core P).W' fun o => E o α) ⊞₂
      aux_sym_9833.Cone.aux_decl_413 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  rw [nnreal_finset_of_zmod_lem_2 r m k n g i₀ kl aux_sym_2565 P hP hmn E hE]
  congr 1
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := (w.sys P hP).eq_zero_of_zmod_lem_25 (E := fun (i : Fin (m + 1)) ω => E ω ((), i)) hE
  let f : Fin (m + 1) ↪ Unit × Fin (m + 1) := ⟨fun i => ((), i), fun a b h => (Prod.mk.inj h).2⟩
  have huniv : Finset.map f Finset.univ = Finset.univ := by
    ext ⟨u, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  rw [← huniv, h_step_50765.eq_of_finset_lem_98 f]
  · rfl
  · intro i _
    have h1 := aux_sym_9833.Cone.aux_lem_7330 (w.sys P hP) w.aux_sym_545 (le_refl n) (aux_lem_25377 hE i)
    have h2 := aux_sym_9833.Cone.aux_lem_17964 (w.sys P hP) (aux_lem_15404 n) ((5 * r - k : ℕ) : ℝ≥0) (aux_lem_25377 hE i)
    have hx : ((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9505 (w.core P).W' (fun o => E o (f i)) =
        zmodPrimeNnrealDef_6 (w.sys P hP) n (((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9833.Cone.auxDef_5939 n 1) (fun ω => E ω ((), i)) := by
      rw [h2, h1]
      congr 2
      funext o
      exact (ZMod.natCast_zmod_val _).symm
    rw [hx]
    exact hmem i _ (aux_sym_9833.Cone.aux_sym_6999 _ (of_nnreal_lem_244 (aux_lem_15404 n) _))

end aux_sym_10207.aux_sym_142.AuxNs4769
