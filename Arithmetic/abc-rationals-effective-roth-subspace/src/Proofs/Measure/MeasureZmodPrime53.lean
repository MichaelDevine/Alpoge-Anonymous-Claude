import Proofs.Metric.ZmodDistNnreal5
import Proofs.Measure.MeasurableMeasureZmod10

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_lem_23252 {q : ℕ} [NeZero q] {E : σ → aux_sym_1797 → ZMod q}
    (h : AuxNs2909 fun ω α => E α ω) (β : σ) : AuxNs2909 (E β) :=
  h.comp (aux_sym_1256.aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem dist_sum_le_of_zmod_lem_9 (hz : ZmodDistNnrealStruct ζ κ κ₁ l) (E E' : σ → aux_sym_1797 → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : AuxNs2909 fun ω α => E α ω) (h_step_42058 : AuxNs2909 fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(aux_sym_1256.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ h_step_42058 fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have h_step_13455 : ∀ F : σ → aux_sym_1797 → ZMod (p ^ n), (AuxNs2909 fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ h_step_42058, Finset.sum_insert hβ, h_step_13455 E hE,
      h_step_13455 E' h_step_42058]
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (aux_lem_23252 hE β) (aux_lem_23252 h_step_42058 β)

end Points

def zmodDistNnrealDef_8 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (P : Nat.Primes) (E E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.aux_sym_5528 → AuxNs2068 ((P : ℕ) ^ n) Z E p → AuxNs2068 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.aux_sym_5969 P E a) (S.aux_sym_5969 P E' a) ≤ (∑ x, (a x : ℝ)) * S.auxDef_8258 (p + p')

theorem aux_lem_20848 : zmodDistNnrealDef_8 := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE h_step_42058 hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans h_step_42058.2)
  have aux_sym_5417 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.fld_2324 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.log_fld_30 P hP).2 n.cast_nonneg
  have hH (α : σ) : aux_sym_1256.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.fld_2324) :=
    (aux_lem_27361 _ Z E E' p p' hE h_step_42058 hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left aux_sym_5417 hp))
  have h := dist_sum_le_of_zmod_lem_9 (S.fld_76 P hP) E E' a hE.1 h_step_42058.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [AuxNs2854.auxDef_8258, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def zmodDistNnrealDef : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.aux_sym_5528 → AuxNs2909 (fun ω α => E α ω) →
    dist (S.aux_sym_5969 P E a) (S.aux_sym_5969 P E b) = nnrealDef_119 S a b ∧ aux_sym_2804 (S.aux_sym_5969 P E a) = nnrealDef_119 S a 0 ∧
      aux_sym_6129 (S.aux_sym_5969 P E a) (S.aux_sym_5969 P E b) = sumDef_16 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section DistNnrealNs4

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_lem_1407 (S : AuxNs2854 d n) (u v : σ × Fin n → ℝ) :
    sumDef_16 S (fun x => u x - v x) (fun x => u x - v x) =
      sumDef_16 S u u - sumDef_16 S u v - sumDef_16 S v u + sumDef_16 S v v := by
  simp only [sumDef_16, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem sum_le_lem_58 (S : AuxNs2854 d n) (c : σ × Fin n → ℝ) :
    sumDef_16 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.fld_2906
  simp only [sumDef_16, aux_decl_156, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end DistNnrealNs4

theorem aux_lem_17417 : zmodDistNnrealDef := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : aux_sym_6129 (S.aux_sym_5969 P E u) (S.aux_sym_5969 P E v) =
      sumDef_16 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.fld_76 P hP).gram E u v hU
  have h_step_14260 (u : σ × Fin n → ℝ≥0) : aux_sym_2804 (S.aux_sym_5969 P E u) ^ 2 =
      sumDef_16 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, aux_sym_10020.aux_sym_6129, dist_self]
    ring
  have hdist : dist (S.aux_sym_5969 P E a) (S.aux_sym_5969 P E b) ^ 2 =
      sumDef_16 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [aux_lem_1407, ← hip, ← hip, ← hip, ← hip, aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_6129,
      dist_self, dist_self, dist_comm (S.aux_sym_5969 P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [nnrealDef_119, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [nnrealDef_119, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← h_step_14260]
    exact (Real.sqrt_sq dist_nonneg).symm

def nnrealSumDef_9 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    nnrealDef_119 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem aux_lem_19857 : nnrealSumDef_9 := by
  intro A d n S σ _ _ a b
  have := S.fld_2906
  rw [nnrealDef_119, Real.sq_sqrt']
  exact max_le (sum_le_lem_58 S _) (by positivity)

def nnrealDef_18 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), auxDef_9306 S (fun P E => S.aux_sym_5969 P E a) ∧
      auxDef_9306 S fun P E => S.fld_1627 P E a

theorem aux_lem_28780 : nnrealDef_18 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.fld_76 P hP).aux_sym_2144 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.aux_sym_2144 E a g hU

end aux_sym_4781.AuxNs6801
