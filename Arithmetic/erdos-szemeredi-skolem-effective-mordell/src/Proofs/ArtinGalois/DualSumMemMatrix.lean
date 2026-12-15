import Proofs.AbelianHeights.DualMatrixSumIff

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module
noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs632

variable {n : Type} [Fintype n] [DecidableEq n]

theorem sum_mem_of_matrix_lem_22 {L : AddSubgroup (PolynomialRingsStruct384 n)} (h : L ≤ PolynomialRingsNs410.MatrixLinearNs2444 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, m • a ∈ L) : ∃ T l, CoreArithmeticNs1934 L T l ∧ ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ a, a ∈ PolynomialRingsNs410.MatrixLinearNs2444 (CoreArithmeticNs2670 n) ↔ ∀ i : Fin 4, LinearRecurrenceNs14 L (matrix_linear_iff_of_submodule_lem_24 (i.castAdd 4) (T a)) ∧
        matrix_linear_iff_of_submodule_lem_24 (i.natAdd 4) (T a) - ∑ j, A i j • matrix_linear_iff_of_submodule_lem_24 (j.castAdd 4) (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_exists_lem_250 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : PolynomialRingsStruct384 (CoreArithmeticNs2670 n) →ₗ[ℚ] Fin 4 → PolynomialRingsStruct384 n := LinearMap.pi fun i => matrix_linear_iff_of_submodule_lem_24 (σ (.inl i))
  let q : PolynomialRingsStruct384 (CoreArithmeticNs2670 n) →ₗ[ℚ] Fin 4 → PolynomialRingsStruct384 n := LinearMap.pi fun i => matrix_linear_iff_of_submodule_lem_24 (σ (.inr i))
  have all : ∀ {P : PolynomialRingsStruct384 n → Prop} {a : PolynomialRingsStruct384 (CoreArithmeticNs2670 n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (matrix_linear_iff_of_submodule_lem_24 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨core_arithmetic_exists_of_log_surj_lem fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, IsMatrixSumEqPred2 a b = matrixSumDef_38 (p a) (p b) + matrixSumDef_38 (q a) (q b) := fun a b => by
    rw [sum_iff_lem_24, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_1246, sum_eq_lem_1246]
    rfl
  let r := q - sumMatrixDef_8 A ∘ₗ p
  let L' : AddSubgroup (PolynomialRingsStruct384 (CoreArithmeticNs2670 n)) :=
    { carrier := {a | (∀ i, p a i ∈ coreArithmeticDef_1548 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ coreArithmeticDef_1548 L := fun a p b q => sum_eq_zero_lem_48 (h p) (h q)
  have low : ∀ a, (∀ i, matrix_linear_iff_of_submodule_lem_24 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (core_arithmetic_mem_of_matrix_lem_56 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • matrix_linear_iff_of_submodule_lem_24 i a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n := fun a x =>
    all (P := fun y => m • y ∈ PolynomialRingsNs410.MatrixLinearNs2444 n) (fun i => core_arithmetic_mem_lem_476 k (x.1 i)) fun i => core_arithmetic_mem_lem_476 k (by
      have := add_mem (le (x.2 i)) (core_arithmetic_mem_of_matrix_lem_56 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : MatrixLinearNs1312 (M := ⊥) 1 m L' := ⟨m0, fun a => (core_arithmetic_mem_of_matrix_lem_48 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => core_arithmetic_iff_lem_370.2 fun i => map_nsmul (matrix_linear_iff_of_submodule_lem_24 i) m a ▸ up a x i, fun g a a' x y => by
      have := core_arithmetic_iff_lem_370.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (matrix_linear_iff_of_submodule_lem_24 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : AlgClosureLoc10) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ AlgebraicNumbers)) }
  obtain ⟨T, t₁, t₂⟩ := st.MatrixLinearStruct10
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (matrix_linear_iff_of_submodule_lem_24 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    A, fun a => (t₂ a).symm.trans forall_and.symm⟩
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - sumMatrixDef_8 A _ i = y (_ - sumMatrixDef_8 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_318, sum_eq_of_matrix_lem_318, map_sum]
  simp only [map_zsmul]
  rfl

end ArtinGaloisNs632

theorem artin_galois_eq_lem_8016 : ArtinGaloisNs632 := by
  intro K M A e ε g X π h
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, a₀, sh⟩ := ArtinGaloisNs632.sum_mem_of_matrix_lem_22 h.ker.1 m0 hm
  let q : Fin (8 * g) ≃ CoreArithmeticNs2670 (Fin g) := finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨W, w, lin⟩ : ∃ W, MatrixLinearNs1282 W ∧ IsMatrixMatrixExistsPred6 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := core_arithmetic_eq_lem_18712 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_lem_80 (core_arithmetic_eq_lem_17372 fun _ : Fin 8 => X.finrankDef_12.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (linear_recurrence_eq_of_computable_lem a) :)⟩
  have rr : ∀ a, coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q a) = a := core_arithmetic_lt_lem_486 q.symm
  let φ (i : Fin 8) := (matrix_linear_iff_of_submodule_lem_24 i ∘ₗ T.toLinearMap) ∘ₗ coreArithmeticDef_224 q.symm
  have pi : ∀ i a, φ i (coreArithmeticDef_224 q (T.symm a)) = matrix_linear_iff_of_submodule_lem_24 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := fun a o => by
    simpa only [core_arithmetic_lt_lem_486] using core_arithmetic_mem_lem_488 q (z.low (coreArithmeticDef_224 q.symm a) o)
  have up : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (core_arithmetic_mem_lem_488 q.symm k) i
  have l1 : IsMatrixMatrixExistsPred6 (W.submatrix q q) W (coreArithmeticDef_224 q.symm) := by
    simpa using matrix_exists_lem_286 q.symm (W.submatrix q q)
  have iso : MatrixLinearNs62 (W.submatrix q q) X.Ω φ l := ⟨fun i => core_arithmetic_prop_of_matrix_lem_56 l1 (core_arithmetic_prop_of_matrix_lem_56 lin (matrix_eq_lem_2846 i)),
    fun a b => ((sum_iff_lem_24 _ _).symm.trans (z.sp _ _)).trans (matrix_eq_lem_194 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have la : ∀ b, b ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ ↔ coreArithmeticDef_224 q.symm b ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := fun b =>
    ⟨core_arithmetic_mem_lem_488 q.symm, fun o => by simpa only [core_arithmetic_lt_lem_486] using core_arithmetic_mem_lem_488 q o⟩
  refine ⟨W.submatrix q q, φ, l, ⟨h, core_arithmetic_eq_lem_10964 q w, iso, fun x => ⟨_, fun i => pi i (core_arithmetic_exists_of_log_surj_lem x)⟩, low, up⟩,
    fun γ f => ⟨f, ?_⟩, a₀, fun b => (la b).trans (sh _)⟩
  obtain ⟨c, c0, k⟩ := z.lift h f
  refine ⟨c, c0, fun N U d u => ⟨coreArithmeticDef_224 q ∘ₗ T.symm.toLinearMap ∘ₗ coreArithmeticDef_856 (fun _ : Fin 8 => U) ∘ₗ
    T.toLinearMap ∘ₗ coreArithmeticDef_224 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, core_arithmetic_eq_lem_15634]
    rfl
  · have := core_arithmetic_mem_lem_488 q (k N U d u (coreArithmeticDef_224 q.symm a) (by rw [← map_nsmul]; exact core_arithmetic_mem_lem_488 q.symm o))
    rwa [map_sub, core_arithmetic_lt_lem_486] at this

end Arithmetic2.AbelianHeights.Dual
