import Mathlib.NumberTheory.Primorial
import Proofs.CombinatoricsGraph.OneProdEqMatrix
import Proofs.WittSubspace.CoreArithmeticNs174FinPlaceSupp
import Proofs.WittSubspace.ArtinGaloisNs60InfPlaceFin
import Proofs.WittSubspace.RelativeFormDefsOrder

noncomputable section
namespace Arithmetic2.RelativeForm.WittSubspaceNs546
open NumberField Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One Real
variable {F : Type} [Field F]

theorem witt_subspace_le_of_abs_lem_4 (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0) (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀, map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity), log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def IsFinPlaceIdealNormIdealLtPred (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem prime_spectrum_fin_place_ideal_ne_zero_lem (w : FinitePlace F) : 0 < IsFinPlaceIdealNormIdealLtPred w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem ideal_val_ne_zero_of_fin_place_lem (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) = -(order w x * IsFinPlaceIdealNormIdealLtPred w) := by
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log, Int.cast_neg, neg_mul, neg_neg,
    IsFinPlaceIdealNormIdealLtPred]

theorem witt_subspace_le_of_fin_place_lem_22 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem fin_place_ne_zero_lem_6 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using witt_subspace_le_of_fin_place_lem_22 w n

theorem witt_subspace_eq_of_fin_place_lem_42 (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ} (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using fin_place_ne_zero_lem_6 w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W := Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this

theorem inf_place_fin_place_supp_ne_zero_lem (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e => h ((congrArg log e).trans log_one)

theorem inf_place_log_eq_zero_of_fin_place_lem_4 {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  ArtinGaloisNs60.inf_place_log_eq_zero_of_fin_place_lem y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem log_height_log_le_of_fin_place_lem_4 (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤ 2 * (Module.finrank ℚ F * AbcStatement.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := CoreArithmeticNs174.fin_place_supp_eq_lem F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [AbcStatement.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem convex_measure_exists_lem_112 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (inf_place_fld_8 : ComplexAnalyticNs64 σ s 𝓛.s r) (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (convex_measure_eq_lem_6218 : inf_place_fld_8.IsLinearRecurrenceEqZeroPred W) (hu : ∀ b, w (u (b, inf_place_fld_8.real)) ≤ 1) (hw : if inf_place_fld_8.real then w 2 = 2 else IsNonarchimedean w)
    (hk : inf_place_fld_8.kind = 1 → w (inf_place_fld_8.e inf_place_fld_8.i₀) = 1 ∧ ∀ l, w (inf_place_fld_8.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, inf_place_fld_8.real) : F) ^ (-inf_place_fld_8.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, inf_place_fld_8.real) : F) ^ (inf_place_fld_8.e l + if inf_place_fld_8.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id inf_place_fld_8.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (inf_place_fld_8.B j) = 0) →
      ∀ l, w (u (true, inf_place_fld_8.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 → (∀ a, ∃ ρ : F, w (u (false, inf_place_fld_8.real) * ρ) ≤ 1 ∧ (inf_place_fld_8.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * inf_place_fld_8.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 (matrixDef_466 ε x V A ν) W ∧
      (∀ i, w (coreArithmeticDef_68 u κ.real (κ.wittSubspaceDef_20 (matrixDef_466 ε x V A ν) i)) ≤ 1) ∧
      log (w (coreArithmeticDef_68 u κ.real (κ.wittSubspaceDef_534 (matrixDef_466 ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, inf_place_fld_8.real))) +
          (inf_place_fld_8.artin_galois_exists_lem_16 D W - if inf_place_fld_8.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, inf_place_fld_8.real))) := by
  have x0 := h_le_hyp_8720.ne_zero
  have hV : ∀ a b, (matrixDef_466 ε x V A ν).x (.inl (ε b)) * (matrixDef_466 ε x V A ν).V (.inl (ε b)) a = if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((h_le_hyp_8720.dual _ _).trans (by simp))
  have base : inf_place_fld_8.ArtinGaloisStruct12 (matrixDef_466 ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (inf_place_fld_8.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (matrixDef_466 ε x V A ν).ν l a + ∑ k, (matrixDef_466 ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [matrixDef_466, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := core_arithmetic_ne_zero_of_val_lem w inf_place_fld_8 (matrixDef_466 ε x V A ν) ε (u (false, inf_place_fld_8.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right (x0 _)) l
  refine ⟨{inf_place_fld_8 with τ := τ}, ⟨convex_measure_eq_lem_6218, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (ComplexAnalyticNs64.prod_eq_lem_488 {inf_place_fld_8 with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, h_log_eq_hyp_38⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (h_log_eq_hyp_38 l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, matrixDef_466, mul_div_assoc]
  have sum_mem_of_ideal_lem_10 : (ComplexAnalyticNs64.polynomialRingsDef_106 {inf_place_fld_8 with τ := τ} (s + r) : ℝ) * l' = if inf_place_fld_8.kind = 1 then (l' : ℝ) else 0 := by
    simp [ComplexAnalyticNs64.polynomialRingsDef_106]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, inf_place_fld_8.real)).ne_zero
  have a₆ := w.pos (u (true, inf_place_fld_8.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV convex_measure_eq_lem_6218 hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (inf_place_fld_8.artin_galois_exists_lem_16 D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← sum_mem_of_ideal_lem_10, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [ComplexAnalyticNs64.wittSubspaceDef_534]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) l')

theorem abs_eq_lem_258 (s' W : ℕ) : {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩, ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end Arithmetic2.RelativeForm.WittSubspaceNs546
