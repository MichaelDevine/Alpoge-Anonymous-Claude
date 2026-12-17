module

public import Proofs.Measure.MeasureZmodFilter12
public import Proofs.Measure.MeasureMatrixSubgroupMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111
open aux_sym_4249.AuxNs4096 AuxNs355 aux_sym_10207.MeasureMatrixNs7

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem dist_le_of_zmod_nnreal_lem_22 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, AuxNs5949 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (h_step_27813 : AuxNs2909 (aux_sym_352 X A))
    (P : Nat.Primes) (h_step_32314 : P ∈ sc.ω.S)
    (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs2909 E)
    (h_step_37732 : ∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    dist ((w.core P).aux_decl_62 (aux_decl_921 X (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A)))
      ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v)) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
  set t := zmodFinsetDef_11 (w := w) P sc.n (nnrealDef_48 ρ₀ g) E v with ht
  set p := zmodNnrealFinsetDef_23 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_step_35696
  have hA : AuxNs2909 A := aux_sym_1069.aux_sym_10511 h_step_27813
  have hX : Loc X := h_step_27813.1.comp Prod.fst
  have h_step_34477 : Indep A X := (AuxNs2909.aux_lem_150 h_step_27813).symm
  have ha : ∀ φ, auxDef_3059 sc.n (nnrealDef_48 ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have h_step_2350 : ∀ φ i, ∀ μ ∈ aux_decl_165 (P : ℕ), nnrealDef_48 ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have aux_sym_4717 : ∀ g' : auxDef_4947, aux_decl_574 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, eq_of_zmod_lem_331 P sc.n h7 _ ha v hE g', dist_comm]
    refine (dist_card_le_of_zmod_lem_10 P sc.n h7 _ ha h_step_2350 v hE (hE.aux_decl_574 g')).trans ?_
    have hs := le_of_zmod_card_lem aux_sym_9897 P h_step_32314 hnm X hX E hE h_step_37732 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := dist_le_lem_337 X aux_sym_4717
  obtain ⟨h_step_13302, h_step_47421⟩ := of_zmod_nnreal_lem_75 (w := w) P ρ₀ hA
  have h_step_23906 : aux_decl_921 X (q ⊞₂ p) = q := by
    rw [aux_sym_7494, aux_eq_lem_2134 h_step_34477 (fun _ _ h => h) h_step_13302 h_step_47421 hqX, AuxNs4126.aux_eq_lem_10327 hqX]
  have hd : dist (aux_decl_921 X (t ⊞₂ p)) t ≤ 2 * η := by
    calc dist (aux_decl_921 X (t ⊞₂ p)) t ≤ dist (aux_decl_921 X (t ⊞₂ p)) (aux_decl_921 X (q ⊞₂ p)) + dist (aux_decl_921 X (q ⊞₂ p)) t :=
          dist_triangle _ _ _
      _ ≤ dist (t ⊞₂ p) (q ⊞₂ p) + dist q t := by
          exact add_le_add (AuxNs5947.dist_le_lem_83 (W := (w.core P).W') X (t ⊞₂ p) (q ⊞₂ p)) (le_of_eq (by rw [h_step_23906]))
      _ ≤ (dist t q + dist p p) + dist q t := add_le_add (dist_lem_19 _ _ _ _) le_rfl
      _ ≤ 2 * η := by rw [dist_self, dist_comm]; linarith
  rw [(w.core P).aux_lem_6748.dist_eq]
  refine hd.trans ?_
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have he := sc.aux_sym_1729
  set u := sc.T ^ (1 / 1000 : ℝ) with h_step_24134
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have h_step_22072 : u * u ≤ sc.T := by
    rw [h_step_24134, ← Real.rpow_add (by linarith)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    have : Fintype.card Φ ≤ Fintype.card (Φ × Fin (r + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    exact_mod_cast this
  have h_step_38379 : (ϱ : ℝ) ≤ u := by rw [h_step_35696]; push_cast; exact hρ
  have h1 := aux_sym_10207.aux_sym_7357.LogNnrealNs4.aux_le_lem_9221 aux_sym_9897
  have h13 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_8200 : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
    (mul_le_mul hΦ h_step_38379 (by positivity) hu0).trans h_step_22072
  have : 2 * η = 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
  rw [this]
  have h_step_17156 : 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 16 * (sc.T * sc.e) := by
    rw [mul_assoc]; gcongr
  have h_step_39840 : 0 ≤ sc.T * sc.e := by positivity
  have h_step_48525 : 1000 * (sc.T * sc.e) ≤ aux_sym_7357.aux_decl_302 sc 1 := by rw [← mul_assoc]; exact h1
  linarith


end aux_sym_10207.aux_sym_86.MeasureZmodNs4
