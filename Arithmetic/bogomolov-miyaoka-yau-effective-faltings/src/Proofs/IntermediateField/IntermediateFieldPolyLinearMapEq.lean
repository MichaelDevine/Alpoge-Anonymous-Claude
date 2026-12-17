import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.IntermediateFieldPolyNs18

open Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_eq_lem_1131 (v : k → ℝ) (hm : ∀ a a', v (a * a') = v a * v a') (a : k) (n : ℕ) :
    v (a ^ (n + 1)) = v a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hm, ih]; ring

theorem aux_eq_lem_401 (X : Frame k K) (hx : Transcendental k X.x) (ψ : K) (c : k)
    (h1 : traceAevalDef X ψ) (h2 : traceAevalDef X (c • ψ)) : aux_sym_79 X (c • ψ) = C c * aux_sym_79 X ψ := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k X.x) : k[X] → k⟮X.x⟯) := by
    intro p q hpq
    have h := congrArg (algebraMap k⟮X.x⟯ K) hpq
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at h
    exact (transcendental_iff_injective.mp hx) h
  apply hinj
  rw [h2, map_mul, aeval_C, h1, LinearMap.map_smul_of_tower, Algebra.smul_def]

theorem eq_of_poly_lem_31 (v : k → ℝ) (aux_sym_6589 : ∀ a, 0 ≤ v a) (hm : ∀ a a', v (a * a') = v a * v a')
    (a : k) (p : k[X]) (c : k) (ρ : ℝ) : aux_sym_3533 v (C a * p) c ρ = v a * aux_sym_3533 v p c ρ := by
  unfold aux_sym_3533
  rw [Real.mul_iSup_of_nonneg (aux_sym_6589 a)]
  congr 1
  ext j
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, hm, mul_assoc]

theorem le_of_poly_lem_106 (v : k → ℝ) (aux_sym_6589 : ∀ a, 0 ≤ v a) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ aux_sym_3533 v p c ρ :=
  Real.iSup_nonneg fun j => mul_nonneg (aux_sym_6589 _) (pow_nonneg hρ j)

end aux_sym_5167.AuxNs6225.Val.IntermediateFieldPolyNs18

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial IntermediateFieldPolyNs18
open scoped NNReal Classical

theorem aux_lem_7571 : auxDef_3064 := by
  intro hO hF k K _ _ _ _ X s b hb v aux_sym_6589 _ hm w φ hφ a
  have hx : Transcendental k X.x := (hO k K X s b hb).1
  have hfac : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ →
      (0 ≤ ⨆ i : Fin (aux_sym_377 X), aux_sym_3533 v (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) ∧
      (⨆ i : Fin (aux_sym_377 X), aux_sym_3533 v (aux_sym_79 X ((a • φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) =
        v a * ⨆ i : Fin (aux_sym_377 X), aux_sym_3533 v (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ)) := by
    intro c ρ hρ
    refine ⟨Real.iSup_nonneg fun i => Real.rpow_nonneg (le_of_poly_lem_106 v aux_sym_6589 _ c hρ) _, ?_⟩
    rw [Real.mul_iSup_of_nonneg (aux_sym_6589 a)]
    congr 1
    ext i
    have aux_sym_4595 : (a • φ * aux_sym_310 X b ^ w) ^ (i.1 + 1) = a ^ (i.1 + 1) • (φ * aux_sym_310 X b ^ w) ^ (i.1 + 1) := by
      rw [smul_mul_assoc, _root_.smul_pow]
    have h1 := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have h2 := (hF k K X s b hb w (a • φ) ((X.R w 0).smul_mem a hφ) (i.1 + 1)).1
    rw [aux_sym_4595] at h2 ⊢
    rw [aux_eq_lem_401 X hx _ _ h1 h2, eq_of_poly_lem_31 v aux_sym_6589 hm, aux_eq_lem_1131 v hm,
      Real.mul_rpow (pow_nonneg (aux_sym_6589 a) _) (le_of_poly_lem_106 v aux_sym_6589 _ c hρ)]
    congr 1
    have he : (1 / (i.1 + 1 : ℝ)) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [he, Real.pow_rpow_inv_natCast (aux_sym_6589 a) (Nat.succ_ne_zero _)]
  have hq : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ (ρ / ∏ j, max ρ (v (c - b j))) ^ w := fun c ρ hρ =>
    pow_nonneg (div_nonneg hρ (Finset.prod_nonneg fun j _ => le_max_of_le_left hρ)) w
  have hgs : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ aux_sym_7356 v X b w φ c ρ ∧ aux_sym_7356 v X b w (a • φ) c ρ = v a * aux_sym_7356 v X b w φ c ρ := by
    intro c ρ hρ
    unfold aux_sym_7356
    refine ⟨mul_nonneg (hfac c ρ hρ).1 (hq c ρ hρ), ?_⟩
    rw [(hfac c ρ hρ).2, mul_assoc]
  refine ⟨hgs, Real.iSup_nonneg fun π => (hgs _ _ (aux_sym_6589 _)).1, ?_⟩
  unfold aux_sym_5630
  rw [Real.mul_iSup_of_nonneg (aux_sym_6589 a)]
  congr 1
  ext π
  exact (hgs _ _ (aux_sym_6589 _)).2

end aux_sym_5167.AuxNs6225.Val
