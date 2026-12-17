module

public import Proofs.Topology.TendstoNhdsFilterLe9

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4565
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : AuxStruct18 P)

theorem aux_le_lem_1701 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (auxDef_11793 F y).auxDef_2674 S ws + (auxDef_11793 F y).auxDef_2674 T wt ≤
      (auxDef_11793 F y).auxDef_2674 (aux_sym_6806 S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le_of_log_lem_17
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (auxDef_11793 F y).aux_lem_187 (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (auxDef_11793 F y).aux_lem_187 (fun _ a => a) wt hT n
  have h3 := (auxDef_11793 F y).le_of_sum_lem_16 (aux_ne_zero_lem_132 hS hT) (fun v a => ws v a.1 + wt v a.2) (aux_ne_zero_lem_132 hσ hτ)
    (fun v a => AuxNs1568 a.1 (σ v) ∧ AuxNs1568 a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [aux_sym_6806, aux_sym_760, aux_sym_9569]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(aux_ne_zero_lem_631 (left_ne_zero_of_mul hz)).1 v, (aux_ne_zero_lem_631 (right_ne_zero_of_mul hz)).1 v⟩)
    (w := sumDef_80 ws σ + sumDef_80 wt τ) fun z hz => by
      rw [← sum_eq_lem_393 (left_ne_zero_of_mul hz), ← sum_eq_lem_393 (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [aux_eq_lem_4486, F.mul _ _ y hσ hτ] at h3
  simp only [aux_eq_lem_4486, aux_eq_lem_11016] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem aux_eq_lem_685 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    aux_decl_365 (fun _ a => a) (c • T) n τ = c ^ n • aux_decl_365 (fun _ a => a) T n τ := by
  funext z
  simp only [aux_sym_760, aux_sym_9569, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem aux_le_lem_9828 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (auxDef_11793 F y).auxDef_2674 T wt ≤ (auxDef_11793 F y).auxDef_2674 (c • T) wt := by
  refine (auxDef_11793 F y).aux_le_lem_8511 hT wt fun n τ h => ?_
  have h1 := (auxDef_11793 F y).aux_le_lem_2868 (fun _ a => a) wt (c • T) n τ
    (by rw [aux_eq_lem_685]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [aux_eq_lem_685, aux_eq_lem_4486, F.smul (pow_ne_zero n hc)] at h1

theorem poly_ne_zero_lem_23 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem le_of_poly_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : IsTensorDegenerationAt A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (auxDef_11793 F y).auxDef_2674 S ws ≤ (auxDef_11793 F y).auxDef_2674 T wt := by
  obtain ⟨q, B, hq, hB⟩ := poly_ne_zero_lem_23 fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (aux_le_lem_9828 F hc h0 y ws).trans ((auxDef_11793 F y).le_of_poly_sum_lem (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v aux_sym_6589 => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [aux_sym_6589]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem sum_eq_lem_463 {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem sum_le_lem_269 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (auxDef_11793 F (y ∘ h)).auxDef_2674 T wt ≤
    (auxDef_11793 F y).auxDef_2674 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (auxDef_11793 F (y ∘ h)).aux_le_lem_8511 h0 wt fun n τ hτ => ?_
  rw [aux_eq_lem_4486, ← F.push' h, ← aux_eq_lem_4486]
  refine (auxDef_11793 F y).le_of_sum_lem_16 (aux_ne_zero_lem_129 h0 h) _ (aux_ne_zero_lem_129 hτ h)
    (fun v' a => ∀ v, h v = v' → AuxNs1568 (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, aux_sym_760, aux_sym_9569]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (aux_ne_zero_lem_631 hz).1 v
  · rw [← sum_eq_lem_393 hz wt, ← sum_eq_lem_463 h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v aux_sym_6589 => ?_).le
    rw [(mem_filter.1 aux_sym_6589).2]

theorem sum_le_lem_301 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (auxDef_11793 F y).auxDef_2674 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (auxDef_11793 F (y ∘ h)).auxDef_2674 T wt := by
  refine (auxDef_11793 F y).aux_le_lem_8511 (aux_ne_zero_lem_129 h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : AuxNs451 (aux_decl_365 (fun _ a => a) (push h T) n τ) (push h (aux_sym_23 T wt n c)) := by
    refine aux_lem_9178 (fun v' a => AuxNs1568 a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (aux_ne_zero_lem_631 hz).1
    simp only [push, aux_sym_760, aux_sym_23, aux_sym_9569]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).sum_lem_2 fun a => wt v (a v)]
  have h_step_26491 : aux_sym_23 T wt n c ≠ 0 := fun h1 => hres.aux_sym_356 hτ (by rw [h1]; rfl)
  have h1 := (auxDef_11793 F (y ∘ h)).sum_le_lem_429 h0 wt h_step_26491
  have h2 := F.aux_sym_81 hres y
  have h3 : sumDef_80 (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [sumDef_80, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v aux_sym_6589 => by simp only [hc, (mem_filter.1 aux_sym_6589).2]
  rw [F.push'] at h2
  simp only [aux_eq_lem_4486] at h1 ⊢
  linarith

end push
end aux_sym_4249.AuxNs65.AuxNs4565
