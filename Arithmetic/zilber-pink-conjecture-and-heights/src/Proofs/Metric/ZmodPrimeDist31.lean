module

public import Proofs.Metric.ZmodPrimeDistEqZero2
public import Proofs.Matrix.MatrixZmodPrimeLe7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
namespace ZmodPrimeNs9
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 ZmodPrimeNs6

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

def auxDef_571 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) (v' : ℤ) : Fin (k + 1) → OnePoint (aux_sym_7243 P) :=
  fun v => Fin.lastCases ((v' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) (auxDef_5004 P c) v

theorem le_of_zmod_exp_lem {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] {T : ℝ} (hT : 0 ≤ T)
    (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495) (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω))
    (U : aux_sym_1797 → ℤ) (hU : Loc U) (hN : (N : ℝ) ≤ Real.exp T) (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) :
    Loc (fun ω => (aux_sym_76 X U ω, T₀ ω)) ∧ aux_sym_4249.aux_sym_1256.H (fun ω => (aux_sym_76 X U ω, T₀ ω)) ≤ 2 * T := by
  have hL : Loc (fun ω => (aux_sym_76 X U ω, T₀ ω)) := by
    refine Loc.aux_decl_1006 (h_step_1663.1.aux_sym_352 hU) fun ω ω' h => ?_
    simp only [aux_sym_352, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := h
    simp only [aux_sym_76, h1, h2, h3]
  refine ⟨hL, (log_card_le_lem_38 hL).trans ?_⟩
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rcases eq_or_ne (Fintype.card h_step_41925 : ℝ) 0 with h0 | h0
  · rw [h0, mul_zero, Real.log_zero]; linarith
  · have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hc0 : (0 : ℝ) < Fintype.card h_step_41925 := lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm
    rw [Real.log_mul aux_sym_6804.ne' hc0.ne']
    have h1 := (Real.log_le_log aux_sym_6804 hN).trans (by rw [Real.log_exp])
    have h2 := (Real.log_le_log hc0   h_step_44881).trans (by rw [Real.log_exp])
    linarith

open Classical in
theorem card_option_le_of_zmod_lem_5 (P : Nat.Primes) (h_step_32314 : P ∈ ω.S) (v' : ℤ) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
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
    (hv' : ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (aux_sym_9320 : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T) (h_step_39105 : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, auxDef_10189 (V (some (.inl a))) T₀) (hV₁ : ∀ b', auxDef_10189 (V (some (.inr b'))) T₁)
    (h_step_3873 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ aux_sym_1850 X ω + v' * V (some (.inr j)) ω) ≤ h_step_25573)
    (y : w.A.M.F) (hy : dist (w.A.auxDef_6224 P y) (lo.toNNReal • aux_sym_9505 (w.A.res P)
      (fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3)
    (h_step_6667 : aux_sym_10033.AuxStruct29 w.A.M (k + 1)) (h2 : ∀ v : Fin k, h_step_6667.z v.castSucc = D.z v) (h5 : h_step_6667.z (Fin.last k) = y)
    (aux_sym_8976 : ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_571 P c v' v) = w.A.auxDef_6224 P (h_step_6667.z v)) →
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) z OnePoint.infty) ^ 2 ≤ aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 + 1)
    (aux_sym_10764 : ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_5004 P c v) = w.A.auxDef_6224 P (D.z v)) →
      aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) z OnePoint.infty) ^ 2) :
    2 * k * lo * (integralNnrealFinsetDef_3 n (b none) + nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a)))) -
        aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P h_step_32314
  obtain ⟨E, hE⟩ := aux_sym_1020
  have h_step_31911 : AuxNs1163 h_step_25573 E V := ⟨hE.1, fun α => (hE.2 α).trans aux_sym_8195⟩
  set S := w.sys P h7 with hS
  set x := zmodNnrealDef_33 S n b E none (some (.inr j)) with hx
  set aux_sym_10849 : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with h_step_3918
  set aux_sym_9334 : OnePoint (ZMod P) := ((v' : ZMod P) : OnePoint (ZMod P)) with aux_sym_10432
  have h_step_21209 : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : aux_sym_10849.card = k := by
    rw [h_step_3918, Finset.card_image_of_injective _ h_step_21209]; simp
  have h_step_45899 : (OnePoint.infty : OnePoint (ZMod P)) ∉ aux_sym_10849 := by simp [h_step_3918]
  have h_step_8070 : ∀ v, ((c v : ZMod P) : OnePoint (ZMod P)) ≠ aux_sym_9334 := fun v h => hv' v (OnePoint.coe_injective h)
  have h_step_54789 : aux_sym_9334 ∉ aux_sym_10849 := by
    rw [h_step_3918, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact h_step_8070 v h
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
  have wp := of_zmod_exp_lem_3 S j b aux_sym_10849 w.aux_sym_545 aux_sym_9572 hn hcard hb aux_sym_6184 h_step_10331 hint h_step_45899 hk' h_step_13665 (by linarith) hlh hhi
    (le_trans hτ aux_sym_8195) aux_sym_959 X T₀ T₁ h_step_1663 hN h_step_44881 h_step_49748 V h_step_39105 (fun a => ⟨hV _, h_step_47763 a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E h_step_31911
    v' h_step_54789 h_step_3873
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
  have h_step_50318 : aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P) aux_sym_9334 = ((v' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := zmod_eq_of_prime_lem P v'
  have h_step_38575 : Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P)) ((v' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = aux_sym_9334 := by
    rw [← h_step_50318]; exact Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective _
  have h_step_1996 : aux_sym_10849.map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) = Finset.univ.image (auxDef_5004 P c) := by
    rw [h_step_3918, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_step_29464 v).symm
  have h_step_4107 : (insert aux_sym_9334 aux_sym_10849).map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) = Finset.univ.image (auxDef_571 P c v') := by
    rw [Finset.map_insert, h_step_1996]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', auxDef_571,
      Fin.lastCases_castSucc, Fin.lastCases_last, h_step_50318]
    tauto
  set z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := Function.extend (auxDef_5004 P c) (fun v => w.A.auxDef_6224 P (D.z v)) 0
    with h_step_4499
  have hz : ∀ v, z (auxDef_5004 P c v) = w.A.auxDef_6224 P (D.z v) := fun v => h_step_50732.extend_apply _ _ v
  set h_step_9564 := Function.update z ((v' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) (w.A.auxDef_6224 P y) with h_step_46050
  have h_step_4395 : ∀ v, auxDef_5004 P c v ≠ ((v' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := fun v h => by
    rw [h_step_29464, ← h_step_50318] at h
    exact h_step_8070 v ((aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective h)
  have hzV : ∀ v, h_step_9564 (auxDef_571 P c v' v) = w.A.auxDef_6224 P (h_step_6667.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_step_46050, auxDef_571, h5]
    | cast u => simp [h_step_46050, auxDef_571, Function.update_of_ne (h_step_4395 u), hz, h2]
  set Y : aux_sym_1797 → ZMod N × h_step_41925 := fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with h_step_47949
  obtain ⟨h_step_16090, h_step_6141⟩ := le_of_zmod_exp_lem (by linarith) X T₀ T₁ h_step_1663 (fun ω => v' * V (some (.inr j)) ω)
    ((hV _).comp fun t => v' * t) hN h_step_44881
  set F₁ := lo.toNNReal • aux_sym_9505 (w.core P).W' Y with h_step_32376
  set aux_sym_7538 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun s =>
    (w.core P).aux_decl_62 (auxDef_1360 x (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s)) with hfw
  set h_step_36661 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun s =>
    (w.core P).aux_decl_62 (Function.update (auxDef_1360 x) aux_sym_9334 F₁ (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))
    with h_step_56057
  have h_step_21724 : ∀ v, aux_sym_7538 (auxDef_5004 P c v) = w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_step_35370]
    rw [← h_step_3227, ← hcong]
    rfl
  have h_step_4933 : ∀ v, h_step_36661 (auxDef_571 P c v' v.castSucc) = aux_sym_7538 (auxDef_5004 P c v) := by
    intro v
    simp only [h_step_56057, hfw, auxDef_571, Fin.lastCases_castSucc, h_step_35370]
    rw [Function.update_of_ne (h_step_8070 v)]
  have h_step_54139 : Function.Injective (auxDef_571 P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [auxDef_571, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_step_4395 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [auxDef_571, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_step_4395 u)
      | cast u' => simp only [auxDef_571, Fin.lastCases_castSucc] at h; rw [h_step_50732 h]
  have h_step_33835 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) z OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) aux_sym_7538 OnePoint.infty) ≤ k * e₁ := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_step_50732 h]
    calc ∑ v, dist (z (auxDef_5004 P c v)) (aux_sym_7538 (auxDef_5004 P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_step_21724]; exact aux_sym_9320 v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).aux_decl_62 F₁ = lo.toNNReal • aux_sym_9505 (w.A.res P) Y := by
    rw [h_step_32376, Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_12468 _ h_step_16090]
  have h_step_8017 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) h_step_9564 OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) h_step_36661 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_step_54139 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (h_step_9564 (auxDef_571 P c v' v.castSucc)) (h_step_36661 (auxDef_571 P c v' v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzV, h_step_4933, h2, h_step_21724]; exact aux_sym_9320 v E hE
        _ = k * e₁ := by simp
    · rw [hzV, h5]
      simp only [h_step_56057, auxDef_571, Fin.lastCases_last, h_step_38575, Function.update_self]
      rw [hF₁]; exact hy
  have h_step_26578 : ∀ u, aux_sym_2804 (auxDef_1360 x u) ≤ aux_sym_1872 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [auxDef_1360, OnePoint.elim_infty]; rw [aux_sym_2804, dist_self]; positivity
    | coe a => exact hx0 _
  have h_step_53037 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have h_step_46243 : aux_sym_2804 F₁ ≤ lo * T := by
    rw [h_step_32376, aux_eq_lem_14871, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc aux_sym_2804 (aux_sym_9505 (w.core P).W' Y) = √(aux_sym_2804 (aux_sym_9505 (w.core P).W' Y) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
      _ = √(aux_sym_4249.aux_sym_1256.H Y) := by rw [aux_eq_lem_12804 h_step_16090]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_step_6141
      _ ≤ T := h_step_53037
  have h_step_37166 : aux_sym_2804 (aux_sym_312 (P : ℕ) aux_sym_10849 (auxDef_1360 x) OnePoint.infty) ≤ k * (aux_sym_1872 * T) := by
    refine (sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_step_26578 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_step_36224 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert aux_sym_9334 aux_sym_10849) (Function.update (auxDef_1360 x) aux_sym_9334 F₁)
      OnePoint.infty) ≤ k * (aux_sym_1872 * T) + lo * T := by
    refine (sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    rw [Finset.sum_insert h_step_54789, Function.update_self, add_comm]
    refine add_le_add ?_ h_step_46243
    refine (Finset.sum_le_card_nsmul aux_sym_10849 _ (aux_sym_1872 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_step_54789 hu)]; exact h_step_26578 u
    · rw [hNcard, nsmul_eq_mul]
  have h_step_55090 : aux_sym_2804 (aux_sym_312 (P : ℕ) aux_sym_10849 (auxDef_1360 x) OnePoint.infty) =
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) aux_sym_7538 OnePoint.infty) := by
    rw [eq_of_zmod_prime_lem_24, h_step_1996, h_step_35359]
  have h_step_28492 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert aux_sym_9334 aux_sym_10849) (Function.update (auxDef_1360 x) aux_sym_9334 F₁)
      OnePoint.infty) = aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) h_step_36661 OnePoint.infty) := by
    rw [eq_of_zmod_prime_lem_24, h_step_4107, h_step_35359]
  have h_step_28578 := (eq_of_prime_nnreal_lem_6 w.aux_sym_545 (σ := σ₀) (fun a => b (some (.inl a))) (fun _ => hb _)
    (fun _ => h_step_10331 _)).2
  have h_step_49065 : Cone.aux_sym_127 (P : ℕ) n (b none) = integralNnrealFinsetDef_3 n (b none) := by
    have := (eq_of_prime_nnreal_lem_6 w.aux_sym_545 (σ := Unit) (fun _ => b none) (fun _ => hb _) (fun _ => h_step_10331 _)).2
    simpa [primeNnrealSumDef, nnrealSumDef_11] using this
  have aux_sym_500 := wp OnePoint.infty
  rw [h_step_49065, h_step_28578, hNcard, h_step_55090, h_step_28492] at aux_sym_500
  rw [h_step_55090] at h_step_37166
  rw [h_step_28492] at h_step_36224
  have h_step_10793 := aux_sym_8976 h_step_9564 hzV
  have h_step_37402 := aux_sym_10764 z hz
  set A := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) h_step_9564 OnePoint.infty) with hA
  set A' := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) h_step_36661 OnePoint.infty) with hA'
  set B₀ := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) z OnePoint.infty) with hB₀
  set B' := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P c)) aux_sym_7538 OnePoint.infty) with hB'
  have h_step_41257 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) h_step_36661 OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_571 P c v')) h_step_9564 OnePoint.infty) 0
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
  have h_step_5088 : (k : ℝ) * (aux_sym_1872 * T) + lo * T ≤ 2 * k * (aux_sym_1872 * T) := by
    have : lo * T ≤ aux_sym_1872 * T := mul_le_mul_of_nonneg_right (hlh.trans hhi) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_step_23160 := aux_le_lem_2433 (aux_sym_6881 _) (aux_sym_6881 _) (by positivity) h_step_41257 h_step_36224
  have h_step_22657 := aux_lem_33514 (aux_sym_6881 _) h_step_45557 h_step_37166 (by positivity)
  have h1 : 2 * ((k : ℝ) * (aux_sym_1872 * T) + lo * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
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
  have h_step_9445 : 2 * (k : ℝ) * lo * (integralNnrealFinsetDef_3 n (b none) + nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a)))) =
      2 * k * lo * integralNnrealFinsetDef_3 n (b none) + 2 * k * lo * nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a))) := by ring
  linarith only [h_step_10793, h_step_37402, h_step_23160, h_step_22657, aux_sym_500, h1, h2', h3, h_step_40574, h_step_21577, h_step_9445]

end ZmodPrimeNs9
end aux_sym_9833
