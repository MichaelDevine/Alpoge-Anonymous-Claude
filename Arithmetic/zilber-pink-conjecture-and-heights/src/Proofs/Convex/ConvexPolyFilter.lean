module

public import Proofs.Finset.FinsetSum36
import Proofs.Polynomial.PolyLocalizationFilterNeZero
import Proofs.Topology.FilterLogFinset5
import Proofs.Topology.FilterExpLogEq2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs4565
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section h_step_52070
variable (F : AuxStruct18 P)

theorem aux_lem_30558 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (auxDef_11793 F y).auxDef_2674 (aux_sym_6806 S T) (fun v a => ws v a.1 + wt v a.2) =
      (auxDef_11793 F y).auxDef_2674 S ws + (auxDef_11793 F y).auxDef_2674 T wt :=
  le_antisymm ((auxDef_11793 F y).aux_le_lem_1848 hS hT ws wt) (aux_le_lem_1701 F y hS hT ws wt)

theorem le_of_poly_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : IsTensorDegenerationAt A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (auxDef_11793 F y).auxDef_2674 S ws ≤ (auxDef_11793 F y).auxDef_2674 T wt := AuxNs4565.le_of_poly_sum_lem_2 F y A e h h0 hw

theorem exp_log_le_lem_106 {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((auxDef_11793 F y).auxDef_2674 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (auxDef_11793 F y).auxDef_2674 (finsetSumDef_51 S m₀ T) wt := AuxNs4565.exp_log_le_lem_106 F y hT hg wt

theorem sum_eq_lem_61 {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (auxDef_11793 F y).auxDef_2674 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (auxDef_11793 F (y ∘ h)).auxDef_2674 T wt :=
  le_antisymm (sum_le_lem_301 F h h0 y wt) (sum_le_lem_269 F h h0 y wt)

theorem log_card_le_of_finset_lem_22 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (auxDef_11793 F (Function.update y v q)).auxDef_2674 T wt ≤
      (auxDef_11793 F y).auxDef_2674 T wt + Real.log A.card * F.d (y v) q := by
  refine AuxNs2581.aux_le_lem_8511 _ h0 wt fun n τ hτ => ?_
  have h1 := (auxDef_11793 F y).aux_le_lem_2868 (fun _ a => a) wt T n τ hτ
  have h2 := F.move (aux_decl_365 (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((aux_ne_zero_lem_631 hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [aux_eq_lem_4486] at h1 ⊢
  linarith

theorem log_finset_le_lem_59 {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (auxDef_11793 F y).auxDef_2674 (finsetDef_320 S q c T) (fun v a => wt v a.1) ≤ (auxDef_11793 F y).auxDef_2674 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  AuxNs4565.log_finset_le_lem_59 F h0 y wt hS hc q

end h_step_52070

section flat
variable (F : Flat)

theorem convex_lem_8 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → AuxNs119) × (∀ v, X v → ℝ) => (auxDef_11793 F.toAuxStruct18 p.1).auxDef_2674 T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => AuxNs2581.aux_le_lem_8511 _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((auxDef_11793 F.toAuxStruct18 p.1).aux_le_lem_2868 (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((auxDef_11793 F.toAuxStruct18 q.1).aux_le_lem_2868 (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.convex_lem (aux_decl_365 (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : sumDef_80 (a • p + b • q).2 τ = a * sumDef_80 p.2 τ + b * sumDef_80 q.2 τ := by
    simp [sumDef_80, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [aux_eq_lem_4486, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem aux_eq_lem_14104 {T : (∀ v, X v) → ℚ} (y : V → AuxNs119) (wt : ∀ v, X v → ℝ) (c : AuxNs119) :
    (auxDef_11793 F.toAuxStruct18 fun v => y v + c).auxDef_2674 T wt = (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (aux_sym_2072 R fun v => y v + c) = F.val (aux_sym_2072 R y) :=
    F.aux_decl_183 (aux_sym_2072 R y) c
  simp only [AuxNs2581.auxDef_2674, aux_eq_lem_4486, h]

theorem aux_eq_lem_14546 (hF : F.AuxNs5223) {T : (∀ v, X v) → ℚ} (y : V → AuxNs119) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (auxDef_11793 F.toAuxStruct18 fun v => t • y v).auxDef_2674 T (fun v a => t * wt v a) = t * (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (aux_sym_2072 R fun v => t • y v) + sumDef_80 (fun v a => t * wt v a) τ) / n =
        t * ((F.val (aux_sym_2072 R y) + sumDef_80 wt τ) / n) := by
    have h1 : F.val (aux_sym_2072 R fun v => t • y v) = t * F.val (aux_sym_2072 R y) := hF (aux_sym_2072 R y) t ht
    have h2 : sumDef_80 (fun v a => t * wt v a) τ = t * sumDef_80 wt τ := by simp only [sumDef_80, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [AuxNs2581.auxDef_2674, aux_eq_lem_4486, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end aux_sym_4249.AuxNs65
