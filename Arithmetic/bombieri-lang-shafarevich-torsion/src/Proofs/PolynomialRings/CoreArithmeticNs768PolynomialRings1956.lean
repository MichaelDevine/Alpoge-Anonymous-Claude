import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq
import Proofs.SchemesCurves.JSchemesCurvesEq
set_option autoImplicit false

noncomputable section
namespace UniformBounds.CoreArithmeticNs768
open IntermediateField ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Set
variable {k K L σ κ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem polynomial_rings_prop_lem_1956 [Finite κ] (x : κ → K) [Algebra.IsAlgebraic (adjoin k (range x)) K] [Algebra.IsAlgebraic K L] (h : (⊤ : IntermediateField k L).FG) :
    (⊤ : IntermediateField k K).FG := by
  have := fg_top_iff.1 h
  have := Algebra.IsAlgebraic.trans (adjoin k (range x)) K L
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range x)) L
  have : Module.Finite (adjoin k (range x)) L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := Module.Finite.left (adjoin k (range x)) K L
  have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range x))
  exact fg_top_iff.2 (Algebra.EssFiniteType.comp k (adjoin k (range x)) K)
theorem up [Algebra.IsAlgebraic K L] {u : σ → K} (h : IsTranscendenceBasis k u) : IsTranscendenceBasis k (algebraMap K L ∘ u) := h.algebraMap_comp
variable (K) in
theorem matrix_linear_eq_of_mvpoly_poly_lem [Algebra.IsAlgebraic K L] {z : σ → L} (h : IsTranscendenceBasis k z) : ∃ u : σ → K, IsTranscendenceBasis k u := by
  obtain ⟨τ, u, b⟩ := exists_isTranscendenceBasis' k K
  obtain ⟨e⟩ := Cardinal.eq.1 (h.cardinalMk_eq (up b))
  exact ⟨_, b.comp_equiv e⟩
theorem separable_eq_lem_16 (d : Derivation k K K) : ∃ δ : Derivation ℤ K K, ∀ a, δ a = d a := ⟨d.restrictScalars ℤ, fun _ => rfl⟩
theorem sum_exists_lem_6 [CharZero k] {u : σ → K} (h : IsTranscendenceBasis k u) : Algebra.IsSeparable (adjoin k (range u)) K := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := h.isAlgebraic_field
  infer_instance
section
variable [CharZero k] [Fintype σ] [DecidableEq σ] {u : σ → K} (b : IsTranscendenceBasis k u) {D : σ → Derivation k K K} (du : ∀ a b, D a (u b) = if a = b then 1 else 0)
  (D' : σ → Derivation k L L)
include b du
theorem polynomial_rings_eq_lem_2236 (h : σ → K) : IsDerivExistsPred14 D' (algebraMap K L ∘ h) = IsDerivExistsPred14 D' (algebraMap K L ∘ u) * algebraMap K L (IsDerivExistsPred14 D h) :=
  have := sum_exists_lem_6 b
  matrix_det_eq_lem_118 du (IsScalarTower.toAlgHom k K L) D' h
theorem tensor_liouville_le_lem_2 (h_step_hyp_4438 : ∀ a b, D' a ((algebraMap K L ∘ u) b) = if a = b then 1 else 0) (a : σ) (h : K) : D' a (algebraMap K L h) = algebraMap K L (D a h) := by
  have := sum_exists_lem_6 b
  refine (log_card_sum_le_lem du (IsScalarTower.toAlgHom k K L) (D' a) h).trans ((Finset.sum_congr rfl fun c _ => congrArg (· * _) (h_step_hyp_4438 a c)).trans ?_)
  simp
omit b [CharZero k] [Fintype σ] in
theorem core_arithmetic_prop_of_tendsto_lem_2 (O : ValuationSubring K) (c : σ) : ∀ a ∈ range (algebraMap k K) ∪ range u, D c a ∈ O := by
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [Derivation.map_algebraMap]
    exact O.zero_mem
  · rw [du]
    split_ifs
    exacts [O.one_mem, O.zero_mem]
end
variable (L) in
theorem top [Fintype κ] (h_step_hyp_54108 : ValuationSubring K) (x : κ → K) : ∃ h ≠ 0, h_step_hyp_54108.valuation h = max 1 (valDef_34 h_step_hyp_54108 x) ∧
    ∀ O : ValuationSubring L, O.valuation (algebraMap K L h) ≤ max 1 (valDef_34 O (algebraMap K L ∘ x)) := by
  rcases le_or_gt (valDef_34 h_step_hyp_54108 x) 1 with c | c
  · exact ⟨1, one_ne_zero, by rw [map_one, max_eq_left c], fun O => by rw [map_one, map_one]; exact le_max_left _ _⟩
  · obtain ⟨i, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => h_step_hyp_54108.valuation (x i)
    exact ⟨x j, (Valuation.pos_iff _).1 ((one_pos.trans c).trans_eq e), e.symm.trans (max_eq_right c.le).symm, fun O =>
      (Finset.le_sup (f := fun i => O.valuation ((algebraMap K L ∘ x) i)) (Finset.mem_univ j)).trans (le_max_right _ _)⟩
variable {O : ValuationSubring L} {h_step_hyp_54108 : ValuationSubring K} (o : O.comap (algebraMap K L) = h_step_hyp_54108)
include o
theorem convex_measure_mem_lem_12 {a : K} : algebraMap K L a ∈ O ↔ a ∈ h_step_hyp_54108 := o ▸ Iff.rfl
theorem sum_eq_lem_4 : (O.valuation.comap (algebraMap K L)).IsEquiv h_step_hyp_54108.valuation := Valuation.isEquiv_iff_val_le_one.2 fun {_} =>
  (O.valuation_le_one_iff _).trans ((convex_measure_mem_lem_12 o).trans (h_step_hyp_54108.valuation_le_one_iff _).symm)
theorem mvpoly_poly_val_lt_lem_4 {a : K} (h : h_step_hyp_54108.valuation a < 1) : O.valuation (algebraMap K L a) < 1 := (sum_eq_lem_4 o).lt_one_iff_lt_one.2 h
theorem matrix_linear_le_lem_506 {u : σ → K} {P : MvPolynomial σ k} (h : h_step_hyp_54108.valuation (MvPolynomial.aeval u P) = 1) : O.valuation (MvPolynomial.aeval (algebraMap K L ∘ u) P) = 1 :=
  (congrArg _ (MvPolynomial.aeval_algebraMap_apply L u P)).trans ((sum_eq_lem_4 o).eq_one_iff_eq_one.2 h)
theorem artin_galois_exists_lem_16 [Fintype κ] {π : K} (un : ∀ a, h_step_hyp_54108.valuation a < 1 → h_step_hyp_54108.valuation a ≤ h_step_hyp_54108.valuation π) {w : κ → K} (c : ¬ ∀ i, algebraMap K L (w i) ∈ O) {y : L}
    (h : O.valuation (y * algebraMap K L π) < 1) : O.valuation y ≤ max 1 (valDef_34 O (algebraMap K L ∘ w)) := by
  obtain ⟨i, c⟩ := not_forall.1 c
  have a : 1 < h_step_hyp_54108.valuation (w i) := not_le.1 fun l => c ((convex_measure_mem_lem_12 o).2 ((h_step_hyp_54108.valuation_le_one_iff _).1 l))
  have a' : 1 < O.valuation (algebraMap K L (w i)) := not_le.1 fun l => c ((O.valuation_le_one_iff _).1 l)
  have b : O.valuation (algebraMap K L (w i)⁻¹) ≤ O.valuation (algebraMap K L π) := (sum_eq_lem_4 o _ _).2 (un _ ((map_inv₀ _ _).trans_lt (inv_lt_one_of_one_lt₀ a)))
  rw [map_inv₀, map_inv₀] at b
  rw [map_mul] at h
  refine le_trans ?_ ((Finset.le_sup (f := fun i => O.valuation ((algebraMap K L ∘ w) i)) (Finset.mem_univ i)).trans (le_max_right _ _))
  exact (div_le_one₀ (one_pos.trans a')).1 ((div_eq_mul_inv _ _).trans_le ((mul_le_mul' le_rfl b).trans h.le))
omit o
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
theorem mvpoly_poly_eq_lem {n t J : Γ} {m : ℕ} (m0 : 0 < m) (t1 : 1 ≤ t) (h : max 1 (n * t) ≤ 1 * J ^ 1) : n ≤ t⁻¹ * J ^ m := by
  rw [one_mul, pow_one, max_le_iff] at h
  rw [le_inv_mul_iff₀ (one_pos.trans_le t1), mul_comm]
  exact h.2.trans (le_self_pow₀ h.1 m0.ne')
theorem IsCoreArithmeticEqPred2 {n t J : Γ} {m e : ℕ} (e0 : 0 < e) (t1 : 1 ≤ t) (h : n ≤ (J ^ m / t) ^ e) : n ≤ t⁻¹ * J ^ (m * e) := by
  rw [div_pow, ← pow_mul, div_eq_inv_mul] at h
  exact h.trans (mul_le_mul' (inv_anti₀ (one_pos.trans_le t1) (le_self_pow₀ t1 e0.ne')) le_rfl)
theorem primeCardDef {g T t c J y : Γ} {M : ℕ} {P : Fin M → Γ} (h : g ≤ (T * ∏ l, max 1 (P l))⁻¹ * (c * J * y) ^ M) (p : ∀ l, y ≤ max 1 (P l)) (l : t ≤ T) (t0 : t ≠ 0) (c0 : c ≠ 0) :
    g / c ^ M ≤ J ^ M / t := by
  have a : y ^ M ≤ ∏ l, max 1 (P l) := (Fin.prod_const M y).ge.trans (Finset.prod_le_prod' fun l _ => p l)
  have b : ∏ l, max 1 (P l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (one_pos.trans_le (le_max_left _ _)).ne'
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.2 c0) M)]
  rw [mul_pow, mul_inv] at h
  refine h.trans ((mul_le_mul' (mul_le_mul' (inv_anti₀ (zero_lt_iff.2 t0) l) le_rfl) (mul_le_mul' le_rfl a)).trans_eq ?_)
  rw [mul_mul_mul_comm, inv_mul_cancel₀ b, mul_one, mul_pow, div_eq_inv_mul, mul_assoc, mul_comm (c ^ M)]

end UniformBounds.CoreArithmeticNs768
