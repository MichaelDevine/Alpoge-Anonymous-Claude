import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.ArtinGaloisNs1296DiffEq124
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs142
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Filter UniformBounds UniformBounds.ArtinGaloisNs1296
open MatrixLinearNs2160.MatrixLinearNs718 (CombinatoricsGraphNs812 matrixLinearDef_666 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (matrix_linear_eq_zero_lem_258 matrix_linear_mem_lem_1402)
open UniformBounds.MatrixLinearNs786 (polynomial_rings_eq_lem_3886 matrix_linear_exists_lem nz coreArithmeticDef_2492)
open DynamicalSetting (ArtinGaloisStruct462)

theorem card_prod_le_lem_18 {Γ σ τ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype σ] [Fintype τ] {h ν : Γ} (h1 : 1 ≤ h) {Z : τ ⊕ σ → Γ} (a : ∀ i, Z (.inl i) ≤ 1) (b : ∀ i, Z (.inr i) ≤ h)
    {l s : ℕ} (n : ν ≤ h ^ l) {α : τ ⊕ σ → ℕ} (c : ∀ i, α i ≤ s) : (∏ i, Z i ^ α i) * ν * 1 ≤ h ^ (s * Fintype.card σ + l) := by
  have p : ∏ i, Z i ^ α i ≤ 1 * (h ^ s) ^ Fintype.card σ := by
    rw [Fintype.prod_sum_type]
    exact mul_le_mul' (Finset.prod_le_one' fun i _ => pow_le_one' (a i) _)
      (Finset.prod_le_pow_card _ _ _ fun i _ => (pow_le_pow_left' (b i) _).trans (pow_le_pow_right' h1 (c _)))
  refine (mul_le_mul' (mul_le_mul' p n) le_rfl).trans_eq ?_
  rw [one_mul, mul_one, ← pow_mul, ← pow_add]

theorem matrix_linear_prop_of_submodule_lem_18 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (red : PolynomialRingsNs6 W) {E K σ ι : Type} [Field E] [Field K] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 K] [PolynomialRingsNs1660 ArtinGaloisStruct462 E] [PolynomialRingsNs1660 ArtinGaloisStruct462 K] [Algebra E K]
    [IsScalarTower ArtinGaloisStruct462 E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation ArtinGaloisStruct462 E E} {D : σ → Derivation ArtinGaloisStruct462 K K} (f₀ : ArtinGaloisNs1316 z D₀)
    (f : ArtinGaloisNs1316 (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (prop_fld_754 : ω ≠ 0) {s e : ℕ} (s0 : 0 < s) {G H M : Submodule ArtinGaloisStruct462 K} (combinatoricsGraphDef_404 : M.FG)
    (tac_step_4 : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : 1 ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ e * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : PolynomialRingsNs1660 ArtinGaloisStruct462 ArtinGaloisStruct462 := polynomial_rings_eq_lem_3886 (fg_top_iff.2 inferInstance)
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_eq_lem_7804 W red E K
  have e0 : ∃ᶠ p in CombinatoricsGraphNs812, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, m1, n1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := (e0.and_eventually (linear_recurrence_eq_lem_486.and ((matrix_linear_eq_lem_7804 W red ArtinGaloisStruct462 K).1.and ((matrix_linear_eq_lem_7804 W red ArtinGaloisStruct462 E).1.and
    ((linear_recurrence_eq_lem_500 _ (finite_range μ)).and ((linear_recurrence_eq_lem_320 _ _ (fg_span (finite_range μ)) (prod_eq_of_submodule_lem combinatoricsGraphDef_404)).1.and (((matrix_linear_eq_lem_8648 W red E E).2 σ z D₀ (matrix_linear_exists_lem f₀)).and (((matrix_linear_eq_lem_8648 W red K K).2 σ _ D (matrix_linear_exists_lem f)).and
      (Eventually.and tac_step_4 ((red.mem K ω).and ((nz red prop_fld_754).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨h_step_hyp_9970, h_step_hyp_40608, -⟩ := matrix_linear_ne_zero_lem_334
  obtain ⟨D', fr', -⟩ := core_arithmetic_exists_lem_1208
  obtain ⟨C₀, c₀⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 _ _ _ σ _ h_step_hyp_9970 pp h_step_hyp_40608
  obtain ⟨C, c⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (core_arithmetic_exists_lem_182.2.2 (le_top.trans (artin_galois_le_of_submodule_sum_lem (matrixLinearDef_666 (W E p) ∘ z) (matrixLinearDef_666 (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (matrixLinearDef_666 (W K p) ω ^ e) ^ (j + 1) * matrixLinearDef_666 (W K p) 1) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) ((matrix_linear_mem_lem_1402 (W := W K p)).trans_ne one_ne_zero)) _ fun α i => ?_))))
  · rw [range_comp, ← witt_subspace_eq_lem_336.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, matrix_linear_eq_zero_lem_258 a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      matrixLinearDef_666 (W K p) ω ^ e * (∏ i, matrixLinearDef_666 (W K p) (algebraMap E K (z i)) ^ α i) * matrixLinearDef_666 (W K p) (u.elim 1 μ) ∈ IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W K p) G := fun α l u q => by
    rw [← diff_eq_lem_124 m1 q log_sum_prod_exists_lem]
    exact coreArithmeticDef_2492 (hG α l u)
  have x := polynomial_rings_eq_lem_2634 C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (prod_mem_of_submodule_lem_12 (IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W K p) G) (matrixLinearDef_666 (W K p) ω ^ e) (matrixLinearDef_666 (W K p) (μ i))
    (fun i => matrixLinearDef_666 (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← matrix_linear_mem_lem_1402 (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (abelian_heights_eq_lem_2914 i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (coreArithmeticDef_2492 (W := W ArtinGaloisStruct462 p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (MatrixLinearNs2160.MatrixLinearNs718.PolynomialRingsNs1156 (W E p)) (MatrixLinearNs2160.MatrixLinearNs718.PolynomialRingsNs1156 (W K p)) ((matrixLinearDef_666 (W E p) ∘ z) j) = matrixLinearDef_666 (W K p) (algebraMap E K (z j)) from o.mvpoly_poly_le_lem_86.2 _), Function.comp_apply]
  ring

theorem matrix_linear_eq_lem_7470 (lim : UniformBounds.CombinatoricsGraphNs804) (rel : UniformBounds.MvpolyPolyStruct108) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.IsPolynomialRingsNePred2 := by
  intro k K _ _ _ _ artinGaloisDef_710 σ _ _ z D f _ matrix_linear_le_lem_842 c c0 ne m m0
  obtain ⟨g, tac_step_4, matrixLinearDef_936⟩ := (Submodule.ne_bot_iff _).1 ne
  replace tac_step_4 := submodule_iff_lem_30.1 tac_step_4
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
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
  obtain ⟨s, hs⟩ : ∃ s, s = c * (l + 1) := ⟨_, rfl⟩
  have artin_galois_le_lem_820 : l < s := hs ▸ Nat.le_mul_of_pos_left _ c0
  obtain ⟨M, combinatoricsGraphDef_404, polynomialRingsDef_390, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) s 1 (span ArtinGaloisStruct462 (range fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ (Nat.zero_lt_of_lt artin_galois_le_lem_820) (fg_span (finite_range _))
      (fg_span_singleton 1) D₁ f₁
  have top := matrix_linear_prop_of_submodule_lem_18 red f₀ f₁ (submodule_eq_lem_242 b d0) matrixLinearDef_936 (Nat.zero_lt_of_lt artin_galois_le_lem_820) combinatoricsGraphDef_404 polynomialRingsDef_390 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩
  obtain ⟨x, IsMatrixLinearLePred76, x0⟩ : ∃ x ∈ M, x ≠ 0 := by
    by_contra h
    exact bot_ne_top ((span_eq_bot.2 fun x IsMatrixLinearLePred76 => by_contra fun n => h ⟨x, IsMatrixLinearLePred76, n⟩).symm.trans top)
  refine ⟨x, x0, fun O o => ?_⟩
  have o' : MatrixLinearRingNs4 ArtinGaloisStruct462 O := o.ideal_prime_eq_zero_lem
  have h1 := artin_galois_le_lem_100 z O
  have w : ArtinGaloisNs1958 D₁ O (s * a) (g ^ (a * (l + 1))) 1 := by
    have := ((r O o _ _ _).2 (tac_step_4 O o)).pow (a * (l + 1))
    rwa [one_pow, show a * (l + 1) * c = s * a by rw [hs]; ring] at this
  have hG := (span_le (p := submoduleDef_152 D₁ (s * a) (ht z O ^ (s * Fintype.card σ + l)) ArtinGaloisStruct462 o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    show ArtinGaloisNs1958 D₁ O _ (g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (a * (l + 1)))]
      refine w.smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine card_prod_le_lem_18 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (matrix_linear_mem_lem_1776 i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun matrix_linear_ne_zero_lem_38 i)).trans_le (val_le_lem_190 z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (val_le_lem_190 b O i))).trans (hl O o.2))
  obtain ⟨β, -, h_ne_zero_hyp_1158, hβ⟩ := val_exists_lem_122 z O
  refine (r O o _ _ _).1 ((lm O o' a (β ^ (Fintype.card σ + 1)) (pow_ne_zero _ h_ne_zero_hyp_1158) ?_ x IsMatrixLinearLePred76).mono (by rw [map_pow, hβ]))
  rw [map_pow, hβ, ← pow_mul, pow_one, one_mul]
  have lt : s * Fintype.card σ + l < (Fintype.card σ + 1) * s := by rw [add_mul, mul_comm s, one_mul]; exact Nat.add_lt_add_left artin_galois_le_lem_820 _
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, pow_lt_pow_right₀ h lt, fun y q => hG q⟩
  refine .inr ⟨fun y q => ArtinGaloisNs1958.mono (hG q) (pow_le_pow_right' h1 lt.le), fun y q => ArtinGaloisNs1958.mono ((span_le (p := submoduleDef_152 D₁ _ 1 ArtinGaloisStruct462 o'.2)).2 (singleton_subset_iff.2 ?_) q) (one_le_pow₀ h1)⟩
  have u : ArtinGaloisNs1958 D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((val_le_lem_190 z O i).trans h.ge), by
    rw [show IsDerivExistsPred14 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := ((r O o _ _ _).2 u).pow (a + 1)
  rw [mul_one, one_pow, one_pow] at v
  exact v
end UniformPoints2.MatrixLinearNs142
