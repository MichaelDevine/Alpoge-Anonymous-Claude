import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.CMvpolyPolySupp
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs2284.C
open Polynomial WithZero UniformBounds UniformPoints2.C Set

theorem abelian_heights_ne_zero_lem_392 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) : UniformPoints2.C.IsValIffPred24 := by
  classical
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E abelianHeightsDef_16 g artinGaloisDef_1418 μ
  have rr := fun m => ((matrix_linear_iff_lem_1256 k K abelianHeightsDef_16.fg σ z D abelianHeightsDef_16).1 μ m).1
  have sp : ∀ (W : Valuation M ℤᵐ⁰) (γ : ℤᵐ⁰) c, (∀ s, W (algebraMap k M s) ≤ 1) → (∀ a ≤ c, ∀ h ∈ submoduleAbsDef_18 D μ a, W (algebraMap K M h * y ^ a) ≤ γ) →
      ∀ f ∈ CoreArithmeticAttributeNs D μ y c, W f ≤ γ := fun W γ c o h f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, l, s, n, rfl⟩ := m; exact h a l s n
    | zero => simp
    | add f f' _ _ a b => exact W.map_add_le a b
    | smul s f _ a => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (o s)).trans a
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := convex_measure_prop_lem_8 g abelianHeightsDef_16 artinGaloisDef_1418
  have h_step_hyp_48574 : I y = exp 1 := by simpa using core_arithmetic_le_lem_3670 1 one_ne_zero 1
  have q := I.isEquiv_valuation_valuationSubring
  have matrix_linear_eq_of_matrix_lem_1332 : ∀ f (c : ℕ), I.valuationSubring.valuation f ≤ I.valuationSubring.valuation y ^ c ↔ I f ≤ exp (c : ℤ) := fun f c => by
    rw [← map_pow, ← q, map_pow, h_step_hyp_48574, ← exp_nsmul, nsmul_one]
  have core_arithmetic_le_lem_3792 : I y⁻¹ = exp (-1) := by rw [map_inv₀, h_step_hyp_48574, exp_neg]
  refine ⟨{O | IsValLePred12 E (y ^ 2)⁻¹ O ∧ ∀ c, ∀ f ∈ CoreArithmeticAttributeNs D μ y c, f ∈ O}, I.valuationSubring, forall_mem_insert.2 ⟨core_arithmetic_le_lem_4728, fun O h => h.1⟩,
    ⟨inv_ne_zero (sumDef_200 abelianHeightsDef_16 artinGaloisDef_1418), q.lt_one_iff_lt_one.1 (by rw [core_arithmetic_le_lem_3792, ← exp_zero, exp_lt_exp]; omega), fun a l => (q _ _).1 ((mvpoly_poly_val_lt_lem_4 (q.lt_one_iff_lt_one.2 l)).trans core_arithmetic_le_lem_3792.ge)⟩,
    fun c f => ⟨fun m => ⟨fun O h => h.2 c f m, (matrix_linear_eq_of_matrix_lem_1332 f c).2 (sp I _ c core_arithmetic_le_lem_4728.1.2 (fun a l s _ => ?_) f m)⟩, fun ⟨h, l⟩ => ?_⟩⟩
  · by_cases n : s = 0
    · simp [n]
    · rw [core_arithmetic_le_lem_3670 s n, exp_le_exp]
      exact_mod_cast l
  obtain ⟨p, rfl⟩ := fin g abelianHeightsDef_16 artinGaloisDef_1418 (f := f) fun O a b => h O ⟨a, fun c f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, -, s, -, rfl⟩ := m; exact aeval_monomial (R := K) y ▸ b (monomial a s)
    | zero => exact zero_mem O
    | add f f' _ _ a b => exact add_mem a b
    | smul s f _ e => rw [Algebra.smul_def]; exact mul_mem (a.1.2 s) e⟩
  have val_iff_lem_160 : ∀ P (u : σ → K) i, IsMvpolyPolyValNeZeroPred k P u i → MatrixLinearNs1134 P (u i) → ∀ a π, MatrixLinearNs1134 P π → ArtinGaloisNs1958 D P a (p.coeff a * π ^ (a - a ⌈/⌉ μ P)) 1 := fun P u i d n a π r => by
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := cone_2 g abelianHeightsDef_16 artinGaloisDef_1418 matrixLinearDef_1116 val_abs_ne_zero_lem_4 d n (μ P)
    have IsConvexMeasureLePred102 := (val_abs_ne_zero_lem_4 k K abelianHeightsDef_16.fg σ P u i d).1
    have t : ∀ s a π, MatrixLinearNs1134 P π → (ArtinGaloisNs1958 D P a (s * π ^ (a - a ⌈/⌉ μ P)) 1 ↔ W (algebraMap K M s * y ^ a) ≤ 1) := fun s a π r => by
      rw [(val_exists_lem_172 k K abelianHeightsDef_16.fg σ z D abelianHeightsDef_16 P IsConvexMeasureLePred102).2.1 u i _ _ _ d n, one_mul, ← map_pow, complexAnalyticDef_128 s a π r]
    exact (t _ a π r).2 ((complexAnalyticDef_38 p a).trans (h _ ⟨abelianHeightsDef_260, fun c => sp W 1 c abelianHeightsDef_260.1.2 fun a _ s m => (t s a _ n).1 ((rr a s).1 m P IsConvexMeasureLePred102 _ n)⟩))
  rw [polynomial_rings_exists_lem_12]
  refine sum_mem fun a m => Submodule.subset_span ⟨a, ?_, _, (rr a _).2 fun P d π r => ?_, rfl⟩
  · have := (core_arithmetic_le_lem_2850 p a).trans ((matrix_linear_eq_of_matrix_lem_1332 _ c).1 l)
    rw [core_arithmetic_le_lem_3670 _ (mem_support_iff.1 m), exp_le_exp] at this
    exact_mod_cast this
  rcases val_iff_lem_404 k K abelianHeightsDef_16.fg σ z D abelianHeightsDef_16 P d with e | ⟨u, i, e, n⟩
  swap
  · exact val_iff_lem_160 P u i e n a π r
  cases a with
  | succ a => simpa [add_comm] using (e (p.coeff (a + 1) * π ^ (a + 1 - (a + 1) ⌈/⌉ μ P))).mul ((e 1).pow a)
  | zero =>
    rw [core_arithmetic_eq_zero_lem_680, Nat.zero_sub, pow_zero, mul_one, P.valuation_le_one_iff]
    have ex : ∀ j, ∃ w ∈ P, w = z j ∨ w⁻¹ = z j := fun j => (P.mem_or_inv_mem (z j)).elim (fun a => ⟨_, a, .inl rfl⟩) fun a => ⟨_, a, .inr (inv_inv _)⟩
    choose w abelianHeightsDef_260 complexAnalyticDef_38 using ex
    have le : IntermediateField.adjoin k (range z) ≤ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      have : w j ∈ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.subset_adjoin k _ (by simp)
      exact (complexAnalyticDef_38 j).elim (· ▸ this) (· ▸ inv_mem this))
    have := abelianHeightsDef_16.fin
    refine polynomial_rings_eq_lem_2624 k K abelianHeightsDef_16.fg σ z D abelianHeightsDef_16 (Finset.univ.image w) ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x).ringHom_of_comp_eq
      (IntermediateField.inclusion le).toRingHom (RingHom.id K) (IntermediateField.inclusion le).injective rfl⟩ _ (fun O ⟨_, u, i, t, _⟩ => ?_) P d.2 (by simpa using abelianHeightsDef_260)
    obtain ⟨-, -, ⟨ϖ, s⟩, b, -⟩ := val_abs_ne_zero_lem_4 k K abelianHeightsDef_16.fg σ O u i t
    have := val_iff_lem_160 O _ i (b ϖ s) (by rwa [Function.update_self]) 0 ϖ s
    rwa [core_arithmetic_eq_zero_lem_680, Nat.zero_sub, pow_zero, mul_one, O.valuation_le_one_iff] at this
end UniformPoints2.ArtinGaloisNs2284.C
