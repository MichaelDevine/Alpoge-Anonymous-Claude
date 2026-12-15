module
public import Proofs.TensorLiouville.MatrixLinearNs1650CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs1650PointsCoreArithmeticEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

variable {R : ConvexMeasureNs2052} {δ : ℝ} {a b c : ℕ → ℕ} (h : ArtinGaloisNs2700 R δ a b c) {k : PolynomialRingsPointsNs} (hk : k.CoreArithmeticPointsNs2)
  (ha : (CoreArithmeticNs226.fin a).depth R < k.val_fld_1590) (F : CoreArithmeticNs772 R k.r₀ a b c)

private def IsLogAbsLtPred (R : ConvexMeasureNs2052) (t : ℝ≥0) (u : convexMeasureDef_58) : Prop :=
  R.ConvexMeasureNs88 u ∧ R.matrix_linear_le_lem_4 (fun i => Real.log (max 1 |(u i : ℝ)|)) < t

private theorem core_arithmetic_eq_lem_19946 {t : ℝ≥0} (ht : 0 < t) : IsLogAbsLtPred R t 0 := by
  simpa [IsLogAbsLtPred] using tendsto_eq_lem_498 R (τ := fun _ => t) (fun _ => ht) 0 0

include h in
private theorem core_arithmetic_prop_lem_3108 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : (CoreArithmeticNs226.fin u).depth R < t) :
    IsLogAbsLtPred R t (IsAbelianHeightsLePred24 u) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.log_abs_le_lem_110 hu
  exact ⟨h₁, h₂ ▸ ht⟩

include h in
private theorem core_arithmetic_prop_lem_1466 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : 1 / 2 < t) :
    IsLogAbsLtPred R t (IsAbelianHeightsLePred24 u) :=
  core_arithmetic_prop_lem_3108 h hu ((h.log_abs_le_lem_110 hu).2.2.1.trans_lt (by exact_mod_cast ht))

include h in
private theorem core_arithmetic_le_lem_2814 (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have h₁ := h.pos i
  have h₂ := h.add i
  fin_cases v <;> simp <;> omega

include h in
private theorem exp_le_lem_414 (f : F.ι) :
    (∀ i, 0 < F.u f i ∧ F.u f i ≤ c i) ∧ ∀ i, 0 < F.u' f i ∧ F.u' f i ≤ c i := by
  have key : ∀ i, 0 < F.u f i ∧ F.u f i ≤ c i ∧ 0 < F.u' f i ∧ F.u' f i ≤ c i := fun i => by
    obtain ⟨core_arithmetic_eq_lem_15176, hc⟩ := core_arithmetic_le_lem_2814 h (F.v f) i
    rw [F.eq f i] at core_arithmetic_eq_lem_15176 hc
    have he : F.e f ≠ 0 := by have := (F.he f).1; omega
    have hu' := Nat.pos_of_mul_pos_left core_arithmetic_eq_lem_15176
    have hu := Nat.pos_of_mul_pos_right core_arithmetic_eq_lem_15176
    exact ⟨Nat.pos_of_ne_zero fun h₀ => by simp [h₀, he] at hu,
      (Nat.le_self_pow he _).trans ((Nat.le_mul_of_pos_right _ hu').trans hc), hu', (Nat.le_mul_of_pos_left _ hu).trans hc⟩
  exact ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2⟩

private theorem matrix_linear_iff_of_submodule_lem_18 {k : PolynomialRingsPointsNs} {x : ArtinGaloisNs1088 convexMeasureDef_58} (h₀ : IsLogAbsLtPred R k.val_fld_1590 (x 0)) (h₁ : IsLogAbsLtPred R k.TensorLiouvilleStruct34 (x 1))
    (h₂ : IsLogAbsLtPred R k.val_fld_1590 (x 2)) (h₃ : IsLogAbsLtPred R k.TensorLiouvilleStruct34 (x 3)) (h₄ : IsLogAbsLtPred R 1 (x 4)) (h₅ : IsLogAbsLtPred R 1 (x 5))
    (h₆ : IsLogAbsLtPred R (3 / 2) (x 6)) : ConvexMeasureNs1540 R k.τ x := by
  intro l
  fin_cases l
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

include h hk ha in
theorem core_arithmetic_prop_lem_374 : ConvexMeasureNs1540 R k.τ (z₁ a b) ∧ ConvexMeasureNs1540 R k.τ (z₂ a b) ∧ (∀ f, ConvexMeasureNs1540 R k.τ (schemesCurvesDef_654 a b (F.u f) (F.u' f))) ∧
    ∀ v, ConvexMeasureNs1540 R k.τ (artinGaloisDef_98 a b (![a, b, c] v)) := by
  have hA : IsLogAbsLtPred R k.val_fld_1590 (IsAbelianHeightsLePred24 a) := core_arithmetic_prop_lem_3108 h (core_arithmetic_le_lem_2814 h 0) ha
  have hB : IsLogAbsLtPred R k.TensorLiouvilleStruct34 (IsAbelianHeightsLePred24 b) := core_arithmetic_prop_lem_1466 h (core_arithmetic_le_lem_2814 h 1) hk.TensorLiouvilleStruct34.1
  have hb : 0 < k.TensorLiouvilleStruct34 := lt_trans (by norm_num) hk.TensorLiouvilleStruct34.1
  refine ⟨matrix_linear_iff_of_submodule_lem_18 hA hB (core_arithmetic_eq_lem_19946 hk.val_fld_1590.1) (core_arithmetic_eq_lem_19946 hb) (core_arithmetic_eq_lem_19946 one_pos) (core_arithmetic_eq_lem_19946 one_pos)
      (core_arithmetic_eq_lem_19946 (by norm_num)), matrix_linear_iff_of_submodule_lem_18 hA hB hA hB (core_arithmetic_eq_lem_19946 one_pos) (core_arithmetic_eq_lem_19946 one_pos)
      (core_arithmetic_eq_lem_19946 (by norm_num)), fun f => ?_, fun v => ?_⟩
  · obtain ⟨hu, hu'⟩ := exp_le_lem_414 h F f
    exact matrix_linear_iff_of_submodule_lem_18 hA hB (core_arithmetic_eq_lem_19946 hk.val_fld_1590.1) (core_arithmetic_eq_lem_19946 hb) (core_arithmetic_prop_lem_1466 h hu (by norm_num))
      (core_arithmetic_prop_lem_1466 h hu' (by norm_num)) (core_arithmetic_prop_lem_1466 h hu (by norm_num))
  · exact matrix_linear_iff_of_submodule_lem_18 hA hB hA hB (core_arithmetic_eq_lem_19946 one_pos) (core_arithmetic_eq_lem_19946 one_pos) 
      (core_arithmetic_prop_lem_1466 h (core_arithmetic_le_lem_2814 h v) (by norm_num))

private theorem core_arithmetic_iff_lem_382 {α : Type} {q : α → Prop} {x y : ArtinGaloisJoinNs α} : (x ⊔ y).CoreArithmeticNs186 q ↔ x.CoreArithmeticNs186 q ∧ y.CoreArithmeticNs186 q := Iff.rfl

private theorem artin_galois_iff_lem_620 {P : polynomialRingsDef_112 (ArtinGaloisNs1088 convexMeasureDef_58) → Prop} (h₁ : ∀ f, 0 < k.g (F.e f) → ∀ q ∈ k.polynomialRingsDef_96 F f, P q)
    (h₂ : ∀ v, ∀ q ∈ k.polynomialRingsDef_676 a b c v, P q) : ∀ q ∈ k.absDef_100 F, P q := by
  intro q hq
  simp only [PolynomialRingsPointsNs.absDef_100, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with (⟨f, ⟨-, hf⟩, hq⟩ | hq) | hq
  exacts [h₁ f hf q hq, h₂ 1 q hq, h₂ 2 q hq]

include h hk ha in
theorem matrix_linear_mem_lem_618 : ∀ q ∈ k.matrix_linear_prop_of_mvpoly_poly_lem_14 a b :: k.absDef_100 F,
    (q.1.CoreArithmeticNs186 fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R k.τ) ∧ q.2.CoreArithmeticNs186 fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R k.τ := by
  obtain ⟨h₁, h₂, hf, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_prop_lem_374 h hk ha F
  have hθ := hk.θ.le
  have core_arithmetic_mem_lem_676 : ∀ {z T θ}, ConvexMeasureNs1540 R k.τ z → T.Nonempty → 0 ≤ θ →
      (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t z T θ)).CoreArithmeticNs186 fun x : CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58) => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R k.τ :=
    fun hz hT hθ => (ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).2 ⟨⟨hT, hθ⟩, hz⟩
  have hH : (k.h : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58))).CoreArithmeticNs186 fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R k.τ :=
    (ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).2 ⟨PolynomialRingsPointsNs.core_arithmetic_lt_lem_584 hθ, trivial⟩
  have hU := Finset.univ_nonempty (α := Fin 7)
  refine List.forall_mem_cons.2 ⟨⟨core_arithmetic_mem_lem_676 h₂ hU hθ, hk.core_arithmetic_eq_lem_762 R hk.core_arithmetic_lt_lem_396⟩, artin_galois_iff_lem_620 F (fun f _ q hq => ?_) (fun v q hq => ?_)⟩
  · simp only [PolynomialRingsPointsNs.polynomialRingsDef_96, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨core_arithmetic_mem_lem_676 h₁ core_arithmetic_eq_lem_9680 (by linarith), core_arithmetic_iff_lem_382.2 ⟨core_arithmetic_mem_lem_676 (hf f) core_arithmetic_eq_lem_9680 (by linarith), hH⟩⟩
    · exact ⟨core_arithmetic_mem_lem_676 (hf f) core_arithmetic_eq_lem_9680 (by linarith), hk.core_arithmetic_eq_lem_762 R (hk.core_arithmetic_le_lem_1480 _ _)⟩
    · exact ⟨core_arithmetic_mem_lem_676 (hf f) core_arithmetic_eq_lem_9680 (by linarith), core_arithmetic_mem_lem_676 (hf f) (Finset.singleton_nonempty _) (by linarith)⟩
  · simp only [PolynomialRingsPointsNs.polynomialRingsDef_676, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨core_arithmetic_mem_lem_676 h₂ hU hθ, core_arithmetic_iff_lem_382.2 ⟨core_arithmetic_mem_lem_676 (core_arithmetic_eq_lem_15176 v) hU (by linarith), hH⟩⟩
    · exact ⟨core_arithmetic_mem_lem_676 (core_arithmetic_eq_lem_15176 v) hU (by linarith), core_arithmetic_iff_lem_382.2 ⟨core_arithmetic_mem_lem_676 h₁ core_arithmetic_eq_lem_9680 (by linarith), hH⟩⟩
    · exact ⟨core_arithmetic_mem_lem_676 (core_arithmetic_eq_lem_15176 v) hU (by linarith), hk.core_arithmetic_eq_lem_762 R (hk.core_arithmetic_le_lem_6504 v)⟩
    · exact ⟨core_arithmetic_mem_lem_676 (core_arithmetic_eq_lem_15176 v) hU (by linarith), core_arithmetic_mem_lem_676 (core_arithmetic_eq_lem_15176 v) (Finset.singleton_nonempty _) (by linarith)⟩

variable {D : primeZmodDef_28} {p : ℕ} [Fact p.Prime] {N : ℝ} (hF : k.ConvexMeasureNs1966 D p N) (i : ℕ)

include h hk hF in
private theorem core_arithmetic_eq_zero_lem_774 (f : F.ι) (hf : 0 < k.g (F.e f)) : ∀ q ∈ k.polynomialRingsDef_96 F f,
    D p k.n N (q.1.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) (q.2.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [PolynomialRingsPointsNs.polynomialRingsDef_96, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hF.zmod_lt_fld_2 _ _ mvpoly_poly_eq_lem mvpoly_poly_eq_lem _ subset_rfl
      (fun l _ hl => by simp only [tensor_liouville_le_lem_2, core_arithmetic_lt_lem_406 a b (F.u f) (F.u' f) hl]) (by linarith)
  · show D p k.n N (.atom (.t (tensor_liouville_le_lem_2 i _ (schemesCurvesDef_654 a b (F.u f) (F.u' f))) mvpoly_poly_eq_lem (3 * k.θ + k.θ)))
      ((up convexMeasureDef_58 (k.a (F.v f) (F.e f))).map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) = 0
    rw [zmod_eq_lem_1076, zmod_eq_lem_250 i _ (h.add i) (F.eq f i), show 3 * k.θ + k.θ = 4 * k.θ by ring]
    exact hF.prop_fld_688 (F.v f, F.e f) (PolynomialRingsPointsNs.core_arithmetic_mem_lem_280 (F.he f) hf) _
  · exact hF.free _ _ {6} mvpoly_poly_eq_lem _ (by decide) (fun _ _ => rfl) (by linarith)

include h hk hF in
private theorem core_arithmetic_eq_zero_lem_266 (v : Fin 3) : ∀ q ∈ k.polynomialRingsDef_676 a b c v,
    D p k.n N (q.1.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) (q.2.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [PolynomialRingsPointsNs.polynomialRingsDef_676, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hF.zmod_lt_fld_2 _ _ _ _ _ subset_rfl
      (fun l _ hl => by simp only [tensor_liouville_le_lem_2, core_arithmetic_lt_lem_830 a b (![a, b, c] v) hl]) hθ
  · exact hF.zmod_lt_fld_2 _ _ mvpoly_poly_eq_lem _ _ (Finset.subset_univ _)
      (fun l hl h4 => by simp only [tensor_liouville_le_lem_2, zmod_lt_lem_46 a b (![a, b, c] v) hl h4]) (by linarith)
  · show D p k.n N (.atom (.t (tensor_liouville_le_lem_2 i _ (artinGaloisDef_98 a b (![a, b, c] v))) Finset.univ (k.θ + k.θ)))
      ((up convexMeasureDef_58 (k.d v)).map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) = 0
    rw [zmod_eq_lem_1076, zmod_eq_lem_1036 i _ (h.add i) v, show k.θ + k.θ = 2 * k.θ by ring]
    exact hF.prop_fld_742 v _
  · exact hF.free _ _ {6} _ _ (Finset.subset_univ _) (fun _ _ => rfl) (by linarith)

include h hk hF in
theorem core_arithmetic_eq_zero_lem_1042 : ∀ q ∈ k.absDef_100 F,
    D p k.n N (q.1.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) (q.2.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) = 0 :=
  artin_galois_iff_lem_620 F (fun f hf => core_arithmetic_eq_zero_lem_774 h hk F hF i f hf) (fun v => core_arithmetic_eq_zero_lem_266 h hk hF i v)

private theorem zmod_prop_of_prime_lem_16 {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : IsUnit (x : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime x (p ^ n)).2
    (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)).symm

include h hF in
theorem core_arithmetic_le_lem_3764 (hb : ¬ p ∣ b i) (hc : ¬ p ∣ c i) : k.absDef_232 ≤
    D p k.n N ((k.matrix_linear_prop_of_mvpoly_poly_lem_14 a b).1.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) ((k.matrix_linear_prop_of_mvpoly_poly_lem_14 a b).2.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _))) := by
  show k.absDef_232 ≤ D p k.n N (.atom (.t (tensor_liouville_le_lem_2 i _ (z₂ a b)) Finset.univ k.θ)) ((up convexMeasureDef_58 k.k₂).map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 i _)))
  rw [zmod_eq_lem_1076, zmod_lt_lem_48]
  have hab : (a i : ZMod (p ^ k.n)) + b i = (c i : ℕ) := by rw [← h.add i]; push_cast; rfl
  exact hF.zmod_fld_10 _ _ (zmod_prop_of_prime_lem_16 hb k.n) (hab ▸ zmod_prop_of_prime_lem_16 hc k.n)

end PlacedTensorLiouville.MatrixLinearNs1650
