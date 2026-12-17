module
public import Proofs.Measure.MeasurableMeasureZmodDefs
import Proofs.Measure.MeasurableMeasureZmod42
import Proofs.Measure.MeasurableMeasureZmod43
import Proofs.Measure.MeasureZmodPrimeLe65
import Proofs.Measure.MeasureZmodPrime107
import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_305

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

private theorem aux_lem_29449 {r n : ℕ} {x y : (aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) → W.M.F} {δ δ' : ℝ}
    (h : distDef_23 δ x y) (hle : δ ≤ δ') : distDef_23 δ' x y := by
  intro E E' hE
  exact (h E E' hE).trans hle

private theorem sum_eq_of_zmod_nnreal_lem_14 {σ : Type} [Fintype σ] [DecidableEq σ] (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α)) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n A E) (aux_sym_9505 W E) = ∑ α, aux_sym_9833.Cone.aux_sym_127 p n (A α) := by
  classical
  have h_step_23314 : ∀ α, AuxNs2909 fun ω => E ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => E ω α)).1 hE).1 α
  have h_step_40667 : ∀ α, auxDef_10189 (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have h_step_42243 : ∀ α, aux_sym_6129 (aux_sym_9505 W E) (aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) = aux_sym_9833.Cone.aux_sym_127 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := aux_sym_9833.Cone.aux_exists_lem_99 hE (h_step_23314 α) (h_step_40667 α)
    rw [aux_eq_lem_12077 h₂ h₁]
    exact aux_sym_9833.Cone.aux_eq_lem_3433 S (hA α) (h_step_23314 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, aux_sym_34 E (aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) :=
    fun α _ => ((aux_sym_9833.Cone.aux_sym_460 S (hA α)).eqv.aux_sym_35 (h_step_23314 α)).mono (h_step_40667 α)
  have h := (aux_sym_9833.Cone.sum_eq_of_list_lem_2 hE (fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) _ hfix).2
  rw [aux_sym_876]
  show aux_sym_6129 _ (aux_sym_4518 Finset.univ fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) = _
  rw [aux_sym_4518, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_step_42243 α

private theorem nnreal_le_lem_87 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r - k + 1)) (j : ℕ) (μ : ℝ) :
    aux_sym_3755 r (r - k) k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold aux_sym_3755
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem nnreal_le_lem_80 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    aux_decl_837 r k (aux_sym_3755 r (r - k) k f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold aux_decl_837
  split_ifs
  · exact nnreal_le_lem_87 r k f _ j μ
  · positivity

private theorem nnreal_le_lem_59 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    finsetDef_111 r k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold finsetDef_111
  exact Finset.sup_le fun k' _ => nnreal_le_lem_80 r k' f i j μ

private theorem nnreal_le_lem_86 (r : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    aux_sym_2849 r f i j μ ≤ ((10 * r : ℕ) : ℝ≥0) := by
  unfold aux_sym_2849
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem aux_eq_lem_16276 (r : ℕ) (f : ℝ → ℕ) : finsetDef_111 r 0 f = aux_decl_837 r 0 (aux_sym_3755 r (r - 0) 0 f) := by
  funext i j μ
  simp only [finsetDef_111, zero_add, Finset.range_one, Finset.sup_singleton]

private theorem aux_eq_lem_1653 (r k : ℕ) (f : ℝ → ℕ) :
    finsetDef_111 r (k + 1) f = fun i j μ =>
      max (finsetDef_111 r k f i j μ) (aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ) := by
  funext i j μ
  simp only [finsetDef_111]
  rw [show Finset.range (k + 1 + 1) = insert (k + 1) (Finset.range (k + 1)) by
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sup_insert, sup_comm]

theorem dist_le_of_zmod_nnreal_lem_25 (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r) (hpr : r < p)
    (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : AuxNs3906 p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (h_step_13890 : ∀ k ≤ r, distDef_23 δ (aux_sym_9833.Cone.aux_decl_413 S n (aux_decl_837 r k (aux_sym_3755 r (r - k) k f))) (aux_decl_212 S n ϖ r 0 f))
    (h0 : ∀ E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (aux_decl_212 S n ϖ r 0 f E)) ≤ δ)
    {E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    dist (aux_decl_212 S n ϖ r 0 f E) (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) ^ 2 ≤
      10 * (r + 1) * δ * (10 * r * aux_sym_2804 (aux_sym_9505 W E) + aux_sym_2804 (aux_decl_212 S n ϖ r 0 f E) + aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) +
        (r + 1) * δ) := by
  have hh : Eqv (aux_decl_212 S n ϖ r 0 f) := aux_lem_28403 (m := r) (k := 0) S hW hp hn hϖ hf
  have key : ∀ k, k ≤ r → distDef_23 (((k : ℝ) + 1) * δ) (aux_sym_9833.Cone.aux_decl_413 S n (finsetDef_111 r k f)) (aux_decl_212 S n ϖ r 0 f) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [aux_eq_lem_16276]
      convert h_step_13890 0 (Nat.zero_le _) using 1
      simp
    | succ k ih =>
      intro h_step_20869
      obtain ⟨c, hc, aux_sym_10764, h_step_7145⟩ := measurable_nnreal_le_lem (r := r) hf (k := k) (by omega)
      have hmax := of_measurable_zmod_lem_8 S hW (ξ₁ := finsetDef_111 r k f) (ξ₂ := aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f))
        (aux_lem_27058 hf) (aux_lem_27094 (aux_lem_17467 hf)) (K := ((6 * r : ℕ) : ℝ≥0))
        (fun α i μ _ => nnreal_le_lem_59 r k f α i μ) (fun α i μ _ => nnreal_le_lem_80 r (k + 1) f α i μ)
        hc aux_sym_10764 h_step_7145 hh (ih (by omega)) (h_step_13890 (k + 1) h_step_20869)
      rw [aux_eq_lem_1653]
      convert hmax using 1
      push_cast
      ring
  have hT : distDef_23 (((r : ℝ) + 1) * δ) (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f)) (aux_decl_212 S n ϖ r 0 f) := by
    have h_step_55675 : finsetDef_111 r r f = aux_sym_2849 r f := funext fun i => funext fun j => funext fun μ => aux_eq_lem_9756 i j μ
    have := key r le_rfl
    rwa [h_step_55675] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have aux_sym_5513 : 0 ≤ ((r : ℝ) + 1) * δ := by positivity
  have h_step_34487 : distDef_23 (((r : ℝ) + 1) * δ) (aux_decl_212 S n ϖ r 0 f) fun E => ((10 * r : ℕ) : ℝ≥0) • aux_sym_9505 W E :=
    aux_lem_29449 (nnreal_lem_36 S hW hp hn hϖ hf) aux_sym_5513
  have h_step_51736 : ∀ E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (aux_decl_212 S n ϖ r 0 f E)) ≤ ((r : ℝ) + 1) * δ :=
    fun E hE => (h0 E hE).trans (le_mul_of_one_le_left hδ (by linarith))
  have h_step_7688 := dist_le_of_zmod_nnreal_lem_5 S hW (b := aux_sym_2849 r f) (aux_lem_27407 hf) (K := ((10 * r : ℕ) : ℝ≥0))
    (fun α i μ _ => nnreal_le_lem_86 r f α i μ) hh aux_sym_5513 hT h_step_34487 h_step_51736 hE
  have hm : aux_sym_6129 (aux_decl_212 S n ϖ r 0 f E) (aux_sym_9505 W E) = aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) (aux_sym_9505 W E) := by
    rw [eq_of_zmod_lem_348 S hW hp hn hϖ hf hE, sum_eq_of_zmod_nnreal_lem_14 S (aux_lem_27407 hf) hE, ← aux_eq_lem_3919 (r := r) hf]
    rfl
  rw [hm, sub_self, mul_zero, zero_add] at h_step_7688
  rw [dist_comm]
  convert h_step_7688 using 1
  push_cast
  ring

end aux_sym_10207.aux_sym_142
