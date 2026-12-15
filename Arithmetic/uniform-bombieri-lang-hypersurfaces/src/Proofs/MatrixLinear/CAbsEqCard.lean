import Proofs.MatrixLinear.CMatrixLinearMemPart2
import Proofs.MatrixLinear.ArtinGaloisNs1296DiffEq124
import Proofs.MatrixLinear.MatrixLinearNs1860MatrixEq1402
import Proofs.MatrixLinear.MatrixLinearNs976AbsLe2022
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs2406.C
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Filter UniformBounds UniformBounds.ArtinGaloisNs1296
open UniformBounds.MatrixLinearNs786 (polynomial_rings_eq_lem_3886)
open DynamicalSetting (ArtinGaloisStruct462)

theorem abs_eq_of_card_lem (lim : UniformBounds.CombinatoricsGraphNs804) (rel : UniformBounds.MvpolyPolyStruct108) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) {k K σ : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : ArtinGaloisNs1316 z D) [Algebra ArtinGaloisStruct462 k]
    (matrix_linear_le_lem_842 : ArtinGaloisNs ArtinGaloisStruct462 k) {μ : ValuationSubring K → ℕ} {m : ℕ} {g : K} (matrixLinearDef_936 : g ≠ 0)
    (tac_step_4 : MatrixLinearNs556 D μ m (fun O => (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (g ^ (Fintype.card σ + 1))) :
    span (adjoin k (range z)) {x | MatrixLinearNs556 D μ (m + 1) (fun _ => 1) x} = ⊤ := by
  have artinGaloisDef_710 := f.fg
  classical
  let _ : Algebra ArtinGaloisStruct462 K := ((algebraMap k K).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, mvpolyPolyDef_504⟩ := ArtinGaloisStruct2 matrix_linear_le_lem_842
  obtain ⟨artinGaloisDef_1418, card_ne_zero_lem_14⟩ := UniformBounds.ArtinGaloisNs1296.core_arithmetic_prop_lem_12 f.tb
  have := f.fin
  have : IsScalarTower ArtinGaloisStruct462 (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_step_hyp_48936 : ArtinGaloisNs ArtinGaloisStruct462 (adjoin k (range z)) := ArtinGaloisNs.trans matrix_linear_le_lem_842 artinGaloisDef_1418
  have fK' : ArtinGaloisNs ArtinGaloisStruct462 K := ArtinGaloisNs.trans matrix_linear_le_lem_842 artinGaloisDef_710
  have := polynomial_rings_eq_lem_3886 h_step_hyp_48936
  have := polynomial_rings_eq_lem_3886 fK'
  obtain ⟨Z, h_eq_hyp_5126, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis ArtinGaloisStruct462 Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, artin_galois_prop_lem_1352 mvpolyPolyDef_504 card_ne_zero_lem_14, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 _ h_step_hyp_48936 _ Z h_eq_hyp_5126).1
  obtain ⟨D₁, f₁, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨matrix_linear_mem_lem_1776, congrFun matrix_linear_ne_zero_lem_38⟩)]
    exact artin_galois_prop_lem_1352 mvpolyPolyDef_504 f.tb)).1
  have r := (rel ArtinGaloisStruct462 k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [matrix_linear_ne_zero_lem_38]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (matrix_linear_mem_lem_1776 i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := core_arithmetic_eq_of_matrix_lem_476 k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  obtain ⟨M, combinatoricsGraphDef_404, polynomialRingsDef_390, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span ArtinGaloisStruct462 (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((matrix_linear_prop_of_submodule_lem_4 red f₀ f₁ (submodule_eq_lem_242 b d0) (pow_ne_zero _ matrixLinearDef_936) l.succ_pos combinatoricsGraphDef_404 polynomialRingsDef_390 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x IsMatrixLinearLePred76 => fun O o π u => ?_))
  have o' : MatrixLinearRingNs4 ArtinGaloisStruct462 O := o.ideal_prime_eq_zero_lem
  have h1 := artin_galois_le_lem_100 z O
  have p0 : ∀ e : ℕ, 0 < O.valuation π ^ e := fun e => pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 u.1)) e
  have le : m - m ⌈/⌉ μ O ≤ m + 1 - (m + 1) ⌈/⌉ μ O := by
    have := UniformBounds.MatrixLinearNs976.abs_eq_zero_lem_198 m 1 (μ O)
    have := UniformBounds.MatrixLinearNs976.abs_le_lem_2022 1 (μ O)
    omega
  generalize m + 1 - (m + 1) ⌈/⌉ μ O = e at le ⊢
  have w := ((r O o _ _ _).2 (tac_step_4 O o π u)).smul (g' := (π ^ (m - m ⌈/⌉ μ O))⁻¹)
    (γ' := O.valuation (π ^ e)⁻¹ * (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (mul_le_mul' (by
      rw [map_inv₀, map_inv₀, map_pow, map_pow]
      exact inv_anti₀ (p0 e) (pow_le_pow_of_le_one zero_le u.2.1.le le)) le_rfl)
  rw [mul_comm (_ : K)⁻¹, mul_inv_cancel_right₀ (pow_ne_zero _ u.1)] at w
  have h_ne_zero_hyp_1158 : (π ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ u.1)
  have hG := (span_le (p := submoduleDef_152 D₁ ((l + 1) * m) (O.valuation (π ^ e)⁻¹ ^ (l + 1) * (ht z O)⁻¹) ArtinGaloisStruct462 o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show ArtinGaloisNs1958 D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      rw [mul_pow, mul_left_comm]
      generalize O.valuation (π ^ e)⁻¹ = B
      simp only [map_mul, map_prod, map_pow]
      refine mul_le_mul' le_rfl (card_prod_le_lem_38 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (matrix_linear_mem_lem_1776 i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun matrix_linear_ne_zero_lem_38 i)).trans_le (val_le_lem_190 z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2)
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (val_le_lem_190 b O i))).trans (hl O o.2))
  rw [mul_comm x]
  refine (r O o _ _ _).1 ((lm O o' m _ h_ne_zero_hyp_1158 ?_ x IsMatrixLinearLePred76).smul (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ u.1), map_one]))
  rw [pow_one, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h_ne_zero_hyp_1158)) _) (inv_lt_one_of_one_lt₀ h), fun y q => hG q⟩
  refine .inr ⟨fun y q => ArtinGaloisNs1958.mono (hG q) (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ h1)), fun y q =>
    (span_le (p := submoduleDef_152 D₁ _ _ ArtinGaloisStruct462 o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u' : ArtinGaloisNs1958 D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((val_le_lem_190 z O i).trans h.ge), by
    rw [show IsDerivExistsPred14 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u')
  rw [mul_one, mul_one, ← h, inv_one, one_pow, mul_one] at v
  exact v

theorem matrix_linear_eq_lem_4736 (lim : UniformBounds.CombinatoricsGraphNs804) (rel : UniformBounds.MvpolyPolyStruct108) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) : UniformPoints2.C.IsPolynomialRingsLtPred4 := by
  rintro k K _ _ _ _ artinGaloisDef_710 σ _ _ z D f _ μ l matrix_linear_le_lem_842 _ ⟨convexMeasureDef_642, y, g, ty, n, hg⟩ m hm
  obtain ⟨r, -, ch⟩ := matrix_linear_iff_lem_1256 k K artinGaloisDef_710 σ z D f
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 k K artinGaloisDef_710 σ y ty).1
  obtain ⟨c, c0, hc⟩ := ch k σ y D' f'
  have eq : ∀ a w x, MatrixLinearNs556 D' μ a w (x * c ^ a) ↔ MatrixLinearNs556 D μ a w x := fun a w x =>
    forall₂_congr fun O o => forall₂_congr fun π _ => by rw [mul_right_comm, hc O o]
  have sp := abs_eq_of_card_lem lim rel core_arithmetic_eq_of_matrix_lem_476 matrixLinearDef_1116 f' matrix_linear_le_lem_842 (mul_ne_zero n (pow_ne_zero l c0))
    (card_abs_exists_lem_12 matrix_linear_eq_lem_10120 f' ((eq _ _ _).2 (low fun a q => ((r μ l).1 _).1 (hg a q))) _)
  rw [mul_comm l] at sp
  refine UniformBounds.MatrixLinearNs1860.abs_le_lem_2164 (UniformPoints2.C.submoduleAbsDef_18 D μ) (((r μ 0).1 _).2 C.matrixLinearDef_936) (matrix_linear_mem_lem_1030 matrix_linear_iff_lem_1256 matrix_linear_eq_lem_10120 f μ) y (c := Fintype.card σ + 1) convexMeasureDef_642 n
    (mul_one g ▸ hg 1 (.inl rfl)) (fun i => mul_comm g _ ▸ hg _ (.inr ⟨i, rfl⟩)) (top_le_iff.1 fun x _ => ?_)
    (le_trans (by nlinarith [Nat.zero_le (Fintype.card σ * l), Nat.zero_le (l * l)]) hm)
  have q := pow_ne_zero ((Fintype.card σ + 1) * l + 1) c0
  rw [← mul_inv_cancel_right₀ q x]
  have le : span (adjoin k (range y)) {x | MatrixLinearNs556 D' μ ((Fintype.card σ + 1) * l + 1) (fun _ => 1) x} ≤
      (span (adjoin k (range y)) (UniformPoints2.C.submoduleAbsDef_18 D μ ((Fintype.card σ + 1) * l + 1) : Set K)).comap
        (LinearMap.mulRight (adjoin k (range y)) (c ^ ((Fintype.card σ + 1) * l + 1))⁻¹) := span_le.2 fun a s =>
    Submodule.mem_comap.2 (subset_span (((r μ _).1 (a * _)).2 ((eq _ _ _).1 ((inv_mul_cancel_right₀ q a).symm ▸ s))))
  exact Submodule.mem_comap.1 (le (sp.ge (Submodule.mem_top (x := x * c ^ ((Fintype.card σ + 1) * l + 1)))))

end UniformPoints2.MatrixLinearNs2406.C
