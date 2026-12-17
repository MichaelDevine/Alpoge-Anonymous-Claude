module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Metric.AlgHomZmodPrimeEq4
public import Proofs.Metric.ZmodPrimeDistNe4
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem dist_nnreal_le_of_alg_hom_lem_2 (w : AuxNs1686 L) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T aux_sym_1872 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, AuxNs5949 n (b i)) (h_step_876 : 1 ≤ aux_sym_1872)
    (aux_sym_6184 : ∀ i m μ, (b i m μ : ℝ) ≤ aux_sym_1872) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), aux_sym_5829) m μ ≤ b (none, aux_sym_5829) m μ ∧
      b (none, aux_sym_5829) (m + 1) μ ≤ b (some (.inr j), aux_sym_5829) m μ) {k : ℕ} (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≠ 0 → μ ≤ aux_sym_1872 ∧
      2 * μ / k ≤ (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ∧
      (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (aux_sym_9320 : ∀ v, dist (w.aux_sym_27 P (z v))
      (w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.aux_sym_27 P x)
      (w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (aux_sym_5944 (P : ℕ) c (fun v => w.aux_sym_27 P (z v)) s) (w.aux_sym_27 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * aux_sym_1872 * T + k * e := by
  classical
  have := (w.core P).dense
  have aux_sym_6142 : 0 < k := by omega
  have hij : ((none, aux_sym_5829) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), aux_sym_5829) := by simp
  set x' : ℤ → (w.core P).W'.M.F := zmodNnrealDef_33 (w.sys P h7) n b E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_step_45899 : OnePoint.infty ∉ N := by
    simp [hN]
  have h_step_19939 : 0 < aux_sym_1872 := by linarith
  have hw := of_zmod_log_lem_17 (w.sys P h7) b N w.aux_sym_545 hT hn hij hcard hb aux_sym_6184 hsupp hint h_step_45899 (hNcard ▸ hk)
    (fun m μ hd => ⟨(aux_sym_3898 m μ hd).1, by rw [hNcard]; exact (aux_sym_3898 m μ hd).2.1, (aux_sym_3898 m μ hd).2.2⟩) h_step_19939 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, h_step_12553⟩ := hw
  have h_step_36340 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have h_step_14909 : ∀ t : ℤ, w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).aux_decl_62 (x' t) := by
    intro t
    rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_18 w.aux_sym_345 P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (aux_sym_9320 ⟨0, aux_sym_6142⟩)
  have e1 : dist (aux_sym_5944 (P : ℕ) c (fun v => w.aux_sym_27 P (z v)) s)
      (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) s) ≤ k * e₁ := by
    unfold aux_sym_5944
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v aux_sym_6589
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← h_step_14909]
          exact aux_sym_9320 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) s)
      ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' s)) ≤ 2 * aux_sym_1872 * T := by
    rw [← eq_of_zmod_lem_85 (w.core P) c h_step_36340, (w.core P).aux_lem_6748.dist_eq,
      eq_of_zmod_lem_11 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := h_step_12553 s
    rwa [hNcard] at h
  have aux_sym_7858 : dist ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' s)) (w.aux_sym_27 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).aux_decl_62 ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).aux_decl_62 (x' s) := by
      simp only [Core.aux_decl_62]
      exact aux_sym_3844.aux_sym_10195 _ _ _ _
    rw [hi, AuxNs1686.aux_sym_925, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, ← h_step_14909]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (aux_sym_5944 (P : ℕ) c (fun v => w.aux_sym_27 P (z v)) s) (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) s) +
        dist (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) s) ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' s)) (w.aux_sym_27 P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * aux_sym_1872 * T + k * e := by linarith

end aux_sym_9833.Field.AuxNs305
