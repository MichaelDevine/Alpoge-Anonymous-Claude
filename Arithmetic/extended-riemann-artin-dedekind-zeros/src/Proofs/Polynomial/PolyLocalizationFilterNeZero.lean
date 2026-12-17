module

public import Proofs.Topology.FilterLogFinsetLe6

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4565
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] (F : AuxStruct18 P)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
private theorem aux_ne_zero_lem_479 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    aux_sym_6806 S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem aux_le_lem_1701 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0)
    (hT : T ≠ 0) (ws : ∀ v, X v → ℝ) (wt : ∀ v, Y v → ℝ) :
    (auxDef_11793 F y).auxDef_2674 S ws + (auxDef_11793 F y).auxDef_2674 T wt ≤
      (auxDef_11793 F y).auxDef_2674 (aux_sym_6806 S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le_of_log_lem_17 (C := (auxDef_11793 F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (auxDef_11793 F y).aux_lem_187 (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (auxDef_11793 F y).aux_lem_187 (fun _ a => a) wt hT n
  have key := (auxDef_11793 F y).le_of_sum_lem_16 (aux_ne_zero_lem_479 hS hT) (fun v a => ws v a.1 + wt v a.2)
    (aux_ne_zero_lem_479 hσ hτ) (fun v a => AuxNs1568 a.1 (σ v) ∧ AuxNs1568 a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [aux_sym_6806, aux_sym_760, hz, aux_sym_9569, prod_mul_distrib])
    (fun z hz v => ⟨(aux_ne_zero_lem_631 (mul_ne_zero_iff.1 hz).1).1 v,
      (aux_ne_zero_lem_631 (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := sumDef_80 ws σ + sumDef_80 wt τ) fun z hz => by
      rw [← sum_eq_lem_393 (mul_ne_zero_iff.1 hz).1 ws, ← sum_eq_lem_393 (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [aux_eq_lem_4486, F.mul _ _ y hσ hτ] at key hs ht
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem aux_eq_lem_685 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    aux_decl_365 (fun _ a => a) (c • T) n τ = c ^ n • aux_decl_365 (fun _ a => a) T n τ := by
  ext
  simp [aux_decl_365, aux_sym_9569, prod_mul_distrib]

theorem aux_le_lem_9828 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (auxDef_11793 F y).auxDef_2674 T wt ≤ (auxDef_11793 F y).auxDef_2674 (c • T) wt := by
  refine (auxDef_11793 F y).aux_le_lem_8511 hT wt fun n τ hp => ?_
  have h := (auxDef_11793 F y).aux_le_lem_2868 (fun _ a => a) wt (c • T) n τ
    (by rw [aux_eq_lem_685]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simp only [aux_eq_lem_4486, aux_eq_lem_685, F.smul (pow_ne_zero _ hc)] at h ⊢
  exact h

theorem poly_ne_zero_lem_23 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

theorem le_of_poly_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : IsTensorDegenerationAt A e S T) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (auxDef_11793 F y).auxDef_2674 S ws ≤ (auxDef_11793 F y).auxDef_2674 T wt := by
  obtain ⟨q, B, hq, hB⟩ := poly_ne_zero_lem_23 fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (aux_le_lem_9828 F hq' h0 y ws).trans <| (auxDef_11793 F y).le_of_poly_sum_lem (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v aux_sym_6589 => hA v ?_
  · simp only [AuxNs6087, IsTensorDegenerationAt] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, aux_sym_6589])

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq V'] [Fintype V] [Fintype V'] in
private theorem aux_ne_zero_lem_164 (h0 : T ≠ 0) : push h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩

theorem sum_le_lem_269 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (auxDef_11793 F (y ∘ h)).auxDef_2674 T wt ≤
      (auxDef_11793 F y).auxDef_2674 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (auxDef_11793 F (y ∘ h)).aux_le_lem_8511 h0 wt fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have key := (auxDef_11793 F y).le_of_sum_lem_16 (aux_ne_zero_lem_164 h h0)
    (fun v' a => ∑ v with h v = v', wt v (a v)) (R := push h (aux_decl_365 (fun _ a => a) T n τ))
    (Function.ne_iff.2 ⟨fun _ v => x v, hx⟩)
    (fun v' a => ∀ v, h v = v' → AuxNs1568 (a v) (τ v)) (fun _ a i v => a v i)
    (fun z hz => by simp [push, aux_sym_760, fun v => hz (h v) v rfl]; rfl)
    (fun z hz v' v aux_sym_6589 => by subst aux_sym_6589; exact (aux_ne_zero_lem_631 (z := fun v => z (h v) v) hz).1 v)
    (w := sumDef_80 wt τ) fun z hz => by
      rw [← sum_eq_lem_393 (z := fun v => z (h v) v) hz wt,
        ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
      refine (sum_congr rfl fun v' _ => ?_).le
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
  simp only [aux_eq_lem_4486, F.push'] at key ⊢
  exact key

theorem sum_le_lem_301 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (auxDef_11793 F y).auxDef_2674 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤
      (auxDef_11793 F (y ∘ h)).auxDef_2674 T wt := by
  refine (auxDef_11793 F y).aux_le_lem_8511 (aux_ne_zero_lem_164 h h0) _ fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have h1 : ∀ x, (∀ v', AuxNs1568 (x v') (τ v')) → aux_decl_365 (fun _ a => a) (push h T) n τ x =
      push h (aux_sym_23 T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
    intro x hx
    simp [aux_sym_760, hx, push, aux_sym_23, fun v => (hx (h v)).sum_lem_2 fun a => wt v (a v)]
    rfl
  have hc := (auxDef_11793 F (y ∘ h)).sum_le_lem_429 h0 wt
    (Function.ne_iff.2 ⟨_, (h1 x fun v' => (aux_ne_zero_lem_631 hx).1 v') ▸ hx⟩)
  have hres := F.aux_sym_81 (aux_lem_9178 (fun v' a => AuxNs1568 a (τ v')) (fun _ a v i => a i v) h1
    fun x hx => (aux_ne_zero_lem_631 hx).1) y
  have e : sumDef_80 (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
      ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
    rw [sumDef_80, ← sum_fiberwise univ h]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v aux_sym_6589 => by rw [(mem_filter.1 aux_sym_6589).2]
  simp only [aux_eq_lem_4486, F.push'] at hc hres ⊢
  linarith

end push
end aux_sym_4249.AuxNs65.AuxNs4565
