module

public import Proofs.Measure.MeasureZmodNnreal36
public import Proofs.Metric.ZmodPrimeDist32
public import Proofs.Matrix.MatrixNnreal

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

open Classical in
theorem eq_of_zmod_lem_11 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    aux_sym_5944 p c z u = aux_sym_312 p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (auxDef_1360 x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have h_step_36340 : Function.Injective (algebraMap (ZMod p) (aux_sym_7932 p)) := (algebraMap (ZMod p) (aux_sym_7932 p)).injective
  have hcast : ∀ n : ℤ, aux_sym_138 (K := aux_sym_7932 p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    intro n
    simp [aux_sym_138, map_intCast]
  unfold aux_sym_5944 aux_sym_312
  rw [hcast u]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (aux_sym_138 (K := aux_sym_7932 p) p) =
      Finset.univ.image fun v => ((c v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply aux_eq_lem_12947
  intro v aux_sym_6589
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
  have hex : ∃ i', ((c i' : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : aux_sym_7932 p)) = (c i : aux_sym_7932 p) := OnePoint.coe_injective hex.choose_spec
    apply h_step_36340
    simpa [map_intCast] using h2
  rw [hi, hz i]
  have hinv : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective _
  simp only [hinv, auxDef_1360, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem dist_nnreal_le_of_zmod_lem_3 (w : AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {T aux_sym_1872 e₁ e : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)
    (hb : ∀ α, AuxNs5949 n (b α)) (h_step_876 : 1 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) {k : ℕ}
    (hk : 3 ≤ k) (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ aux_sym_1872 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun ω α => E α ω) (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.A.M.F)
    (aux_sym_9320 : ∀ v, dist (w.A.auxDef_6224 P (z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : ℤ) (x : w.A.M.F)
    (hx : dist (w.A.auxDef_6224 P x) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (u : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (aux_sym_5944 (P : ℕ) c (fun v => w.A.auxDef_6224 P (z v)) u) (w.A.auxDef_6224 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * aux_sym_1872 * T + k * e := by
  classical
  have := (w.core P).dense
  have aux_sym_6142 : 0 < k := by omega
  set x' : ℤ → (w.core P).W'.M.F := zmodNnrealDef_33 (w.sys P h7) n b E none (some (.inr j)) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_step_45899 : OnePoint.infty ∉ N := by
    simp [hN]
  have h_step_29418 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → 1 ≤ μ := by
    intro m μ hd
    by_cases h0 : b none m μ = 0
    · have h1 : b (some (.inr j)) m μ ≠ 0 := by
        intro h1
        apply hd
        simp [h0, h1]
      exact (hsupp _ m μ h1).1.le
    · exact (hsupp _ m μ h0).1.le
  have hw := of_zmod_log_lem_2 (w.sys P h7) j b N w.aux_sym_545 hT hn hcard hb aux_sym_6184 hsupp hint h_step_45899 (hNcard ▸ hk)
    (lo := 1) (hi := aux_sym_1872) (fun m μ hd => ⟨⟨h_step_29418 m μ hd, (aux_sym_3898 m μ hd).1⟩, by rw [hNcard]; exact (aux_sym_3898 m μ hd).2.1,
      (aux_sym_3898 m μ hd).2.2⟩) one_pos h_step_876 le_rfl E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, h_step_12553⟩ := hw
  have h_step_36340 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have h_step_14909 : ∀ s : ℤ, w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).aux_decl_62 (x' s) := by
    intro s
    rw [AuxNs1686.eq_of_zmod_nnreal_lem_18 w P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (aux_sym_9320 ⟨0, aux_sym_6142⟩)
  have e1 : dist (aux_sym_5944 (P : ℕ) c (fun v => w.A.auxDef_6224 P (z v)) u)
      (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) u) ≤ k * e₁ := by
    unfold aux_sym_5944
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v aux_sym_6589
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← h_step_14909]
          exact aux_sym_9320 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) u)
      ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' u)) ≤ 2 * aux_sym_1872 * T := by
    rw [← eq_of_zmod_lem_85 (w.core P) c h_step_36340, (w.core P).aux_lem_6748.dist_eq,
      eq_of_zmod_lem_11 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) u]
    have h := h_step_12553 u
    rwa [hNcard] at h
  have aux_sym_7858 : dist ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' u)) (w.A.auxDef_6224 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).aux_decl_62 ((k : ℝ≥0) • x' u) = (k : ℝ≥0) • (w.core P).aux_decl_62 (x' u) := by
      simp only [Core.aux_decl_62]
      exact aux_sym_3844.aux_sym_10195 _ _ _ _
    rw [hi, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, ← h_step_14909]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (aux_sym_5944 (P : ℕ) c (fun v => w.A.auxDef_6224 P (z v)) u) (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) u) +
        dist (aux_sym_5944 (P : ℕ) c (fun v => (w.core P).aux_decl_62 (x' (c v))) u) ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' u)) +
        dist ((w.core P).aux_decl_62 ((k : ℝ≥0) • x' u)) (w.A.auxDef_6224 P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * aux_sym_1872 * T + k * e := by linarith

end aux_sym_9833
