module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureExpLog5
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureMatrixZmod20
public import Proofs.Measure.MeasureIntegrableZmod
public import Proofs.Measure.MeasureMatrixDet32
public import Proofs.Metric.AlgHomZmodPrimeEq3
public import Proofs.Measure.MeasureIntegrableIntegralLe78
public import Proofs.Measure.MeasureMatrixZmod26
public import Proofs.Measure.MeasureMatrixZmod15
public import Proofs.Metric.ZmodPrimeDistEqZero
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Measure.MeasureExpNnrealLt

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs3354

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

open Classical in
theorem alg_hom_zmod_of_prime_lem {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} (c : Core W) {k : ℕ} (ν : Fin k → ℤ)
    (x : OnePoint (ZMod p) → c.W'.M.F) (z : OnePoint (AlgebraicClosure (ZMod p)) → W.M.F)
    (hz : ∀ v, z (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      c.aux_decl_62 (x (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))))
    (s : ZMod p) :
    aux_sym_10283 p (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p)))) z
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
    c.aux_decl_62 (aux_sym_312 p (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))) x (s : OnePoint (ZMod p))) := by
  classical
  have hr : ∀ u : ZMod p, aux_sym_138 (K := AlgebraicClosure (ZMod p)) p (u : OnePoint (ZMod p)) =
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := fun u => rfl
  have hri : ∀ i : ℤ, aux_sym_138 (K := AlgebraicClosure (ZMod p)) p ((i : ZMod p) : OnePoint (ZMod p)) =
      ((i : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    intro i
    rw [hr, map_intCast]
  unfold aux_sym_312
  show _ = aux_sym_3844.aux_decl_926 c.φ (c.aux_sym_6360 Unit) _
  rw [← aux_eq_lem_12801 (p := p) (φ := c.φ) (hφ := c.aux_sym_6360 Unit), hr s]
  have hN : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))).map
      (aux_sym_138 (K := AlgebraicClosure (ZMod p)) p) =
      Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply aux_eq_lem_12947
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [hz i]
  have hinv : Function.invFun (aux_sym_138 (K := AlgebraicClosure (ZMod p)) p)
      (((ν i : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      (((ν i : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hri (ν i)]
    exact Function.leftInverse_invFun (aux_sym_138 (K := AlgebraicClosure (ZMod p)) p).injective _
  rw [hinv]
  rfl


theorem dist_log_le_of_zmod_lem_18 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
    {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
    {m : ℕ} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (aux_sym_2202 : ∀ i μ, |(a i μ : ℝ) - b i μ| ≤ δ) (hsupp : ∀ i μ, a i μ ≠ b i μ → i < m ∧ μ ∈ Set.Icc A B) :
    dist (zmodPrimeNnrealDef_6 S n a E) (zmodPrimeNnrealDef_6 S n b E) ≤ δ * Real.sqrt (m * Real.log (B / A)) := by
  set L := Real.log (B / A) with hL
  have h_step_14704 : 0 ≤ L := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hsq := Cone.dist_eq_lem_91 S ha hb hE
  have h_step_12338 : ∀ i ∈ Finset.range n, aux_sym_4249.AuxNs4096.aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (b i)) ≤
      if i < m then δ ^ 2 * L else 0 := by
    intro i _
    split_ifs with aux_sym_6739
    · exact aux_sym_9833.AuxNs5138.le_of_prime_nnreal_lem hA hAB hδ (aux_sym_2202 i) (fun μ aux_sym_8036 => (hsupp i μ aux_sym_8036).2)
    · have hab : a i = b i := by
        funext μ
        by_contra aux_sym_8036
        exact aux_sym_6739 (hsupp i μ aux_sym_8036).1
      rw [hab]
      unfold aux_sym_4249.AuxNs4096.aux_decl_804
      simp
  have hbound : Cone.aux_sym_6029 p n a b ≤ m * (δ ^ 2 * L) := by
    unfold Cone.aux_sym_6029
    refine (Finset.sum_le_sum h_step_12338).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg δ) h_step_14704)
    have hc : ((Finset.range n).filter fun i => i < m).card ≤ m := by
      calc ((Finset.range n).filter fun i => i < m).card ≤ (Finset.range m).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
        _ = m := Finset.card_range m
    exact_mod_cast hc
  have hd : dist (zmodPrimeNnrealDef_6 S n a E) (zmodPrimeNnrealDef_6 S n b E) ≤ Real.sqrt (m * (δ ^ 2 * L)) := by
    rw [← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (hsq ▸ hbound)
  have he : Real.sqrt (m * (δ ^ 2 * L)) = δ * Real.sqrt (m * L) := by
    rw [show (m : ℝ) * (δ ^ 2 * L) = δ ^ 2 * (m * L) by ring, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ]
  rw [he] at hd
  exact hd



theorem of_nnreal_lem_328 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 m a) (hmn : m ≤ n) : AuxNs5949 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (le_trans hmn hj)⟩

theorem of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem aux_lem_13585 {n k : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i μ, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hd : ∀ m μ, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    AuxNs5949 n (a - Cone.aux_sym_6004 k a c) ∧ AuxNs5949 n (c + Cone.aux_sym_6004 k a c) ∧
      ∀ i μ, (c + Cone.aux_sym_6004 k a c) i μ ≤ (a - Cone.aux_sym_6004 k a c) i μ ∧
        (a - Cone.aux_sym_6004 k a c) (i + 1) μ ≤ (c + Cone.aux_sym_6004 k a c) i μ := by
  have h2 : ∀ i μ, c i μ + Cone.aux_sym_6004 k a c i μ + Cone.aux_sym_6004 k a c i μ ≤ a i μ := by
    intro i μ
    unfold Cone.aux_sym_6004
    split_ifs with he
    · simp [he]
    · rcases hd i μ with h | ⟨h1, -⟩
      · exact absurd h he
      · rw [← NNReal.coe_le_coe]
        push_cast
        rcases le_or_gt μ 0 with hμ | hμ
        · rw [Real.toNNReal_of_nonpos hμ]; simp; exact_mod_cast (hac i μ).1
        · rw [Real.coe_toNNReal _ hμ.le]
          have : μ / k + μ / k = 2 * μ / k := by ring
          linarith
  have aux_sym_3086 : ∀ i μ, c i μ + Cone.aux_sym_6004 k a c i μ ≤ a i μ - Cone.aux_sym_6004 k a c i μ := by
    intro i μ
    exact le_tsub_of_add_le_right (h2 i μ)
  have hmeas : ∀ m, Measurable (Cone.aux_sym_6004 k a c m) := by
    intro m
    unfold Cone.aux_sym_6004
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hmeas m), ⟨aux_sym_7615, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hmeas m), ⟨aux_sym_7615, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun i μ => ⟨aux_sym_3086 i μ, ?_⟩⟩
  · exact (tsub_le_self).trans (h_step_37978 m μ)
  · show a (m + 1) μ - _ ≤ a m μ - _
    exact (tsub_le_self.trans (hac m μ).2).trans (le_add_right le_rfl |>.trans (aux_sym_3086 m μ))
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    show a m μ - _ = 0
    rw [h0]; simp
  · exact (aux_sym_3086 m μ).trans (tsub_le_self.trans (h_step_37978 m μ))
  · show c (m + 1) μ + _ ≤ c m μ + _
    exact ((aux_sym_3086 (m + 1) μ).trans (tsub_le_self.trans (hac m μ).2)).trans le_self_add
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    have h1 : c m μ = 0 := by rw [hc.2.2.2 m hm]; rfl
    show c m μ + Cone.aux_sym_6004 k a c m μ = 0
    simp [Cone.aux_sym_6004, h0, h1]
  · show a (i + 1) μ - _ ≤ c i μ + _
    exact (tsub_le_self.trans (hac i μ).2).trans le_self_add

theorem aux_lem_25815 (ω : AuxNs26) (ε : ℝ) (hε : 0 ≤ ε) (Q : Nat.Primes → Prop)
    (hQ : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Q P) : ω.AuxNs6603 ε Q := by
  classical
  unfold AuxNs26.AuxNs6603
  rw [Finset.filter_false_of_mem fun P hP => not_not.2 (hQ P (ω.aux_sym_9979 P hP))]
  simpa using hε

theorem aux_sym_10174 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} (Z : aux_sym_1797 → Γ) :
    aux_sym_1256.aux_sym_34 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]

end aux_sym_10207.AuxNs3354
