module

public import Proofs.Metric.ZmodDistLog13
public import Proofs.Metric.ZmodPrimeDist32
public import Proofs.Matrix.MatrixZmodPrime45
public import Proofs.Measure.MeasureIntegralPrimeEq5
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
namespace ZmodPrimeNs6
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem aux_eq_zero_lem_2115 {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (aux_sym_7932 p)) :
    aux_sym_10283 p (N.map (aux_sym_4249.aux_sym_1256.aux_sym_138 p)) (fun _ => (0 : M.F)) s = 0 := by
  have h1 := nnreal_of_zmod_finset_lem (M := M) (p := p) (z := fun _ => (0 : M.F)) (s := s) N 1
  have h2 := aux_eq_lem_14450 (M := M) p (N.map (aux_sym_4249.aux_sym_1256.aux_sym_138 p)) (fun _ => (0 : M.F)) (aux_sym_196 p 1 s) s
  simp only [aux_sym_10020.eq_zero_of_nnreal_lem] at h1
  rw [h1, aux_eq_lem_14871] at h2
  have hp : (1 : ℝ) < ((p : ℝ≥0) ^ 1 : ℝ≥0) := by
    have := (Fact.out : p.Prime).one_lt
    simp only [pow_one, NNReal.coe_natCast]
    exact_mod_cast this
  have h0 : aux_sym_2804 (aux_sym_10283 p (N.map (aux_sym_4249.aux_sym_1256.aux_sym_138 p)) (fun _ => (0 : M.F)) s) = 0 := by
    have hn := aux_sym_6881 (aux_sym_10283 p (N.map (aux_sym_4249.aux_sym_1256.aux_sym_138 p)) (fun _ => (0 : M.F)) s)
    nlinarith
  exact dist_eq_zero.mp h0

theorem sum_le_of_zmod_prime_lem_2 {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : aux_sym_2804 (aux_sym_312 p N z s) ≤ ∑ v ∈ N, aux_sym_2804 (z v) := by
  unfold aux_sym_312
  have hl := dist_sum_le_lem_6 (M := M) p (N.map (aux_sym_4249.aux_sym_1256.aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 p) v))
    (fun _ => 0) (aux_sym_4249.aux_sym_1256.aux_sym_138 p s)
  rw [aux_eq_zero_lem_2115] at hl
  refine hl.trans (le_of_eq ?_)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 p).injective v]
  rfl

theorem aux_le_lem_2433 {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (h_step_41257 : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  rcases le_or_gt δ A' with h | h
  · nlinarith
  · nlinarith

theorem aux_lem_33514 {B B' δ M : ℝ} (hB : 0 ≤ B) (h_step_45557 : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

def auxDef_5004 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (aux_sym_7243 P) :=
  fun v => ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

def aux_sym_9928 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin (k + 1) → OnePoint (aux_sym_7243 P) :=
  fun v => Fin.lastCases OnePoint.infty (auxDef_5004 P c) v

theorem eq_of_zmod_prime_lem_24 (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    aux_sym_2804 (aux_sym_312 (P : ℕ) C Z r) = aux_sym_2804 (aux_sym_10283 (P : ℕ) (C.map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)))
      (fun s => (w.core P).aux_decl_62 (Z (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))) (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) r)) := by
  rw [← ((w.core P).aux_eq_lem_14581 (aux_sym_312 (P : ℕ) C Z r) 0).2]
  unfold aux_sym_312 Core.aux_decl_62
  rw [aux_eq_lem_12801]

theorem zmod_eq_of_prime_lem (P : Nat.Primes) [Fact (P : ℕ).Prime] (u : ℤ) :
    aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P) ((u : ZMod P) : OnePoint (ZMod P)) = ((u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
  simp [aux_sym_4249.aux_sym_1256.aux_sym_138]

open Classical in
theorem card_option_le_of_zmod_lem_3 (P : Nat.Primes) (h_step_32314 : P ∈ ω.S) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, AuxNs5949 n (b α))
    (aux_sym_4053 : 100 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (he₁ : e₁ ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293)
    (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) (hV : ∀ α, Loc (V α))
    (aux_sym_1020 : ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (hτ : 0 ≤ τ) (aux_sym_8195 : τ ≤ h_step_25573) (aux_sym_959 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_25573 ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (aux_sym_9320 : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T) (h_step_39105 : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, auxDef_10189 (V (some (.inl a))) T₀) (hV₁ : ∀ b', auxDef_10189 (V (some (.inr b'))) T₁)
    (y : w.A.M.F) (hy : dist (w.A.auxDef_6224 P y) (hi.toNNReal • aux_sym_9505 (w.A.res P) T₁) ≤ 3)
    (h_step_6667 : aux_sym_10033.AuxStruct29 w.A.M (k + 1)) (h2 : ∀ v : Fin k, h_step_6667.z v.castSucc = D.z v) (h5 : h_step_6667.z (Fin.last k) = y)
    (aux_sym_8976 : ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (aux_sym_9928 P c v) = w.A.auxDef_6224 P (h_step_6667.z v)) →
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) z OnePoint.infty) ^ 2 ≤ aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 + 1)
    (aux_sym_10764 : ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_5004 P c v) = w.A.auxDef_6224 P (D.z v)) →
      aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) z OnePoint.infty) ^ 2) :
    2 * k * (hi * nnrealSumDef_11 n (fun b' : σ₁ => b (some (.inr b'))) +
        integralNnrealFinsetDef_2 n (b none) (b (some (.inr j)))) - aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P h_step_32314
  obtain ⟨E, hE⟩ := aux_sym_1020
  have h_step_31911 : AuxNs1163 h_step_25573 E V := ⟨hE.1, fun α => (hE.2 α).trans aux_sym_8195⟩
  set S := w.sys P h7 with hS
  set x := zmodNnrealDef_33 S n b E none (some (.inr j)) with hx
  set aux_sym_10849 : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with h_step_3918
  have h_step_21209 : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : aux_sym_10849.card = k := by
    rw [h_step_3918, Finset.card_image_of_injective _ h_step_21209]; simp
  have h_step_45899 : (OnePoint.infty : OnePoint (ZMod P)) ∉ aux_sym_10849 := by simp [h_step_3918]
  have hk' : 3 ≤ aux_sym_10849.card := hNcard ▸ hk
  have h_step_10331 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (aux_sym_9839 P h_step_32314)⟩
  have h_step_13665 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / aux_sym_10849.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact aux_sym_3898
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_9191 := of_zmod_log_lem_2 S j b aux_sym_10849 w.aux_sym_545 aux_sym_9572 hn hcard hb aux_sym_6184 h_step_10331 hint h_step_45899 hk' h_step_13665 (by linarith) hlh hhi
    E hE.1
  have wi := of_zmod_exp_lem_2 S j b aux_sym_10849 w.aux_sym_545 aux_sym_9572 hn hcard hb aux_sym_6184 h_step_10331 hint h_step_45899 hk' h_step_13665 (by linarith) hlh hhi
    (le_trans hτ aux_sym_8195) aux_sym_959 X T₀ T₁ h_step_1663 hN h_step_44881 h_step_49748 V h_step_39105 (fun a => ⟨hV _, h_step_47763 a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E h_step_31911
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    aux_sym_9191.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_step_3227 : ∀ v, (w.core P).aux_decl_62 (x (c v)) =
      w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.eq_of_zmod_nnreal_lem_21 P h7]; rfl
  have hx0 : ∀ s, aux_sym_2804 (x s) ≤ aux_sym_1872 * T := by
    intro s
    have h1 := aux_sym_9191.2.1 s
    have h2 := aux_sym_9191.2.1 0
    have h_step_54125 : x 0 = Cone.aux_decl_413 S n b fun o α => E α o := by
      simp [hx, zmodNnrealDef_33, zmodDef_11]
    have h3 : aux_sym_2804 (x 0) ≤ aux_sym_1872.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [h_step_54125]
      refine Cone.log_card_le_of_nnreal_lem_3 S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (aux_sym_6184 α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : aux_sym_2804 (x s) = aux_sym_2804 (x 0) := by
      have := aux_sym_6881 (x s); have := aux_sym_6881 (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have h_step_35359 : aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [aux_sym_4249.aux_sym_1256.aux_sym_138]
  have h_step_29464 : ∀ v, auxDef_5004 P c v = aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (zmod_eq_of_prime_lem P (c v)).symm
  have h_step_50732 : Function.Injective (auxDef_5004 P c) := fun a a' h => by
    rw [h_step_29464, h_step_29464] at h
    exact h_step_21209 ((aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective h)
  have h_step_35370 : ∀ v, Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P)) (auxDef_5004 P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_step_29464]; exact Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective _
  have h_step_14210 : Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P)) OnePoint.infty = OnePoint.infty := by
    rw [← h_step_35359]; exact Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective _
  have h_step_1996 : aux_sym_10849.map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) = Finset.univ.image (auxDef_5004 P c) := by
    rw [h_step_3918, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_step_29464 v).symm
  have h_step_8987 : (insert OnePoint.infty aux_sym_10849).map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) = Finset.univ.image (aux_sym_9928 P c) := by
    rw [Finset.map_insert, h_step_1996]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', aux_sym_9928,
      Fin.lastCases_castSucc, Fin.lastCases_last, h_step_35359]
    tauto
  set z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := Function.extend (auxDef_5004 P c) (fun v => w.A.auxDef_6224 P (D.z v)) 0
    with h_step_4499
  have hz : ∀ v, z (auxDef_5004 P c v) = w.A.auxDef_6224 P (D.z v) := fun v => h_step_50732.extend_apply _ _ v
  set aux_sym_8230 := Function.update z OnePoint.infty (w.A.auxDef_6224 P y) with h_step_23876
  have h_step_55417 : ∀ v, auxDef_5004 P c v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, aux_sym_8230 (aux_sym_9928 P c v) = w.A.auxDef_6224 P (h_step_6667.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_step_23876, aux_sym_9928, h5]
    | cast u => simp [h_step_23876, aux_sym_9928, Function.update_of_ne (h_step_55417 u), hz, h2]
  set F₁ := hi.toNNReal • aux_sym_9505 (w.core P).W' T₁ with h_step_32376
  set aux_sym_7538 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun s =>
    (w.core P).aux_decl_62 (auxDef_1360 x (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s)) with hfw
  set h_step_24678 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun s =>
    (w.core P).aux_decl_62 (Function.update (auxDef_1360 x) OnePoint.infty F₁ (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))
    with h_step_36259
  have h_step_21724 : ∀ v, aux_sym_7538 (auxDef_5004 P c v) = w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_step_35370]
    rw [← h_step_3227, ← hcong]
    rfl
  have h_step_52005 : ∀ v, h_step_24678 (aux_sym_9928 P c v.castSucc) = aux_sym_7538 (auxDef_5004 P c v) := by
    intro v
    simp only [h_step_36259, hfw, aux_sym_9928, Fin.lastCases_castSucc, h_step_35370]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have h_step_29039 : Loc T₁ := h_step_1663.1.comp (fun t => t.2.2)
  have h_step_37620 : Function.Injective (aux_sym_9928 P c) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [aux_sym_9928] at h; exact absurd h.symm (h_step_55417 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [aux_sym_9928] at h; exact absurd h (h_step_55417 u)
      | cast u' => simp only [aux_sym_9928, Fin.lastCases_castSucc] at h; rw [h_step_50732 h]
  have h_step_33835 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) z OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) aux_sym_7538 OnePoint.infty) ≤ k * e₁ := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_step_50732 h]
    calc ∑ v, dist (z (auxDef_5004 P c v)) (aux_sym_7538 (auxDef_5004 P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_step_21724]; exact aux_sym_9320 v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).aux_decl_62 F₁ = hi.toNNReal • aux_sym_9505 (w.A.res P) T₁ := by
    rw [h_step_32376, Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_12468 _ h_step_29039]
  have h_step_8017 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) aux_sym_8230 OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) h_step_24678 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_step_37620 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (aux_sym_8230 (aux_sym_9928 P c v.castSucc)) (h_step_24678 (aux_sym_9928 P c v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, h_step_52005, h2, h_step_21724]; exact aux_sym_9320 v E hE
        _ = k * e₁ := by simp
    · rw [hzI, h5]
      simp only [h_step_36259, aux_sym_9928, Fin.lastCases_last, h_step_14210, Function.update_self]
      rw [hF₁]; exact hy
  have h_step_26578 : ∀ u, aux_sym_2804 (auxDef_1360 x u) ≤ aux_sym_1872 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [auxDef_1360, OnePoint.elim_infty]; rw [aux_sym_2804, dist_self]; positivity
    | coe a => exact hx0 _
  have hHT : aux_sym_4249.aux_sym_1256.H T₁ ≤ T := by
    refine (log_card_le_lem_38 h_step_29039).trans ?_
    rcases eq_or_ne (Fintype.card h_step_39495 : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) h_step_49748).trans (by rw [Real.log_exp])
  have h_step_46243 : aux_sym_2804 F₁ ≤ hi * √T := by
    rw [h_step_32376, aux_eq_lem_14871, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc aux_sym_2804 (aux_sym_9505 (w.core P).W' T₁) = √(aux_sym_2804 (aux_sym_9505 (w.core P).W' T₁) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
      _ = √(aux_sym_4249.aux_sym_1256.H T₁) := by rw [aux_eq_lem_12804 h_step_29039]
      _ ≤ √T := Real.sqrt_le_sqrt hHT
  have h_step_37166 : aux_sym_2804 (aux_sym_312 (P : ℕ) aux_sym_10849 (auxDef_1360 x) OnePoint.infty) ≤ k * (aux_sym_1872 * T) := by
    refine (sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_step_26578 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_step_36224 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert OnePoint.infty aux_sym_10849) (Function.update (auxDef_1360 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (aux_sym_1872 * T) + hi * √T := by
    refine (sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    rw [Finset.sum_insert h_step_45899, Function.update_self, add_comm]
    refine add_le_add ?_ h_step_46243
    refine (Finset.sum_le_card_nsmul aux_sym_10849 _ (aux_sym_1872 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_step_45899 hu)]; exact h_step_26578 u
    · rw [hNcard, nsmul_eq_mul]
  have h_step_55090 : aux_sym_2804 (aux_sym_312 (P : ℕ) aux_sym_10849 (auxDef_1360 x) OnePoint.infty) =
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) aux_sym_7538 OnePoint.infty) := by
    rw [eq_of_zmod_prime_lem_24, h_step_1996, h_step_35359]
  have h_step_28492 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert OnePoint.infty aux_sym_10849) (Function.update (auxDef_1360 x) OnePoint.infty F₁)
      OnePoint.infty) = aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) h_step_24678 OnePoint.infty) := by
    rw [eq_of_zmod_prime_lem_24, h_step_8987, h_step_35359]
  have h_step_42243 := (eq_of_prime_nnreal_lem_6 w.aux_sym_545 (σ := σ₁) (fun b' => b (some (.inr b'))) (fun _ => hb _)
    (fun _ => h_step_10331 _)).2
  have h_step_4830 := eq_of_prime_nnreal_lem_4 w.aux_sym_545 (b none) (b (some (.inr j))) (hb _) (hb _) (h_step_10331 _) (h_step_10331 _)
  have wi' := wi OnePoint.infty
  rw [h_step_42243, h_step_4830, hNcard, h_step_55090, h_step_28492] at wi'
  rw [h_step_55090] at h_step_37166
  rw [h_step_28492] at h_step_36224
  have h_step_10793 := aux_sym_8976 aux_sym_8230 hzI
  have h_step_37402 := aux_sym_10764 z hz
  set A := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) aux_sym_8230 OnePoint.infty) with hA
  set A' := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) h_step_24678 OnePoint.infty) with hA'
  set B₀ := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) z OnePoint.infty) with hB₀
  set B' := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) aux_sym_7538 OnePoint.infty) with hB'
  have h_step_41257 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) h_step_24678 OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9928 P c)) aux_sym_8230 OnePoint.infty) 0
    rw [dist_comm] at h_step_8017
    simp only [hA, hA', aux_sym_2804] at this ⊢
    linarith
  have h_step_45557 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) z OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) aux_sym_7538 OnePoint.infty) 0
    simp only [hB₀, hB', aux_sym_2804] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ aux_sym_1872 * T := by positivity
  have h_step_53037 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have h_step_5088 : (k : ℝ) * (aux_sym_1872 * T) + hi * √T ≤ 2 * k * (aux_sym_1872 * T) := by
    have : hi * √T ≤ aux_sym_1872 * T := mul_le_mul hhi h_step_53037 (Real.sqrt_nonneg _) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_step_23160 := aux_le_lem_2433 (aux_sym_6881 _) (aux_sym_6881 _) (by positivity) h_step_41257 h_step_36224
  have h_step_22657 := aux_lem_33514 (aux_sym_6881 _) h_step_45557 h_step_37166 (by positivity)
  have h1 : 2 * ((k : ℝ) * (aux_sym_1872 * T) + hi * √T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
    have := mul_le_mul h_step_5088 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
    have h_step_34827 : aux_sym_1872 ≤ aux_sym_1872 * T := by nlinarith only [hT, aux_sym_4053]
    have : e₁ * e₁ ≤ (e₁ + 3) * (aux_sym_1872 * T) := mul_le_mul (by linarith) (he₁.trans h_step_34827) he₀ (by linarith)
    have aux_sym_969 : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this aux_sym_969]
  have h3 : 2 * ((k : ℝ) * (aux_sym_1872 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (aux_sym_1872 * T) ≤ k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (aux_sym_1872 * T))
      linarith only [this]
    linarith only [this]
  have h_step_40574 : 0 ≤ 10 * aux_sym_1872 ^ 2 * T := by positivity
  have h_step_21577 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by positivity
  unfold aux_sym_6032
  linarith only [h_step_10793, h_step_37402, h_step_23160, h_step_22657, wi', h1, h2', h3, h_step_40574, h_step_21577]


end ZmodPrimeNs6
end aux_sym_9833
