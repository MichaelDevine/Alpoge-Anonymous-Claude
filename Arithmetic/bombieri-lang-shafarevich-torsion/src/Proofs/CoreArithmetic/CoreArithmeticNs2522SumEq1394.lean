import Proofs.ArtinGalois.CoreArithmeticNs2522NormEqPrime
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinear40
import Proofs.ArtinGalois.CoreArithmeticNs2796SumExists54

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem sum_eq_lem_1394 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) {φ : ι → PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)}
    (linear : ∀ i, IsMatrixMatrixExistsPred6 Ω W (φ i)) (d : ι → ℤ) : ∃ T : V (Fin g) →L[ℝ] V (Fin h),
      IsMatrixPropPred10 Ω W T.toLinearMap ∧ ∀ a, T (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (∑ i, d i • φ i a) := by
  obtain ⟨T, hT⟩ := combinatorics_graph_eq_lem_60 (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ := And.intro (core_arithmetic_exists_lem_216 h_step_hyp_61992) (core_arithmetic_exists_lem_216 hW)
  obtain ⟨M, hM⟩ := (s.matrix_linear_prop_of_mvpoly_poly_lem_16 t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s.matrix_linear_prop_of_mvpoly_poly_lem_16 t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => core_arithmetic_exists_lem_1374.induction_on (p := fun x => convex_measure_exists_lem_240 W (T x) = M *ᵥ convex_measure_exists_lem_240 Ω x) x
    (isClosed_eq (by unfold convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop) (by unfold convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem PolynomialRingsNs1366.convex_measure_ne_zero_lem_112 (X : PolynomialRingsNs1366 g k Γ) (hW : MatrixLinearNs1282 W) {φ : ι → PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}
    (linear : ∀ i, IsMatrixMatrixExistsPred6 W X.Ω (φ i)) (isometry : ∀ a b, ∑ i, IsMatrixSumEqPred2 (φ i a) (φ i b) = IsMatrixSumEqPred2 a b)
    (combinatorics_graph_eq_lem_462 : ∀ x : ι → PolynomialRingsStruct384 (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a, (∀ i, φ i a ∈ X.lattice) → a ∈ MatrixLinearNs2444 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ MatrixLinearNs2444 _, ∀ i, l • φ i a ∈ X.lattice) : ∃ Y : PolynomialRingsNs1366 h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (combinatorics_graph_eq_lem_462 x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ := core_arithmetic_eq_lem_12698 X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) := X.matrixLinearDef_40 hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i => map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem core_arithmetic_eq_lem_25418 (hr : 2 ≤ r) : IsMatrixPrimeExistsPred r := fun K _ e g k X p _ ι nd polynomial_rings_eq_zero_of_inj_lem_4 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := sum_exists_lem_54 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ CoreArithmeticNs2670 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := core_arithmetic_eq_lem_17372 fun _ : Fin 8 => X.absDef_314
  obtain ⟨W, w, lin⟩ : ∃ W, MatrixLinearNs1282 W ∧ IsMatrixMatrixExistsPred6 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := core_arithmetic_eq_lem_18712 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_lem_80 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (linear_recurrence_eq_of_computable_lem a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (core_arithmetic_exists_lem_216 w) (core_arithmetic_exists_lem_216 block)
  have back : IsMatrixMatrixExistsPred6 _ W T.symm.toLinearMap := (s'.matrix_linear_prop_of_mvpoly_poly_lem_16 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.matrix_linear_prop_of_mvpoly_poly_lem_16 s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (matrix_linear_iff_of_submodule_lem_24 i ∘ₗ T.toLinearMap) ∘ₗ coreArithmeticDef_224 q.symm
  let ψ (i : Fin 8) := coreArithmeticDef_224 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (coreArithmeticDef_224 q (T.symm a)) = matrix_linear_iff_of_submodule_lem_24 i a :=
    congrArg (matrix_linear_iff_of_submodule_lem_24 i) ((congrArg T (core_arithmetic_lt_lem_486 q.symm _)).trans (T.apply_symm_apply a))
  have artinGaloisDef_450 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ MatrixLinearNs2444 _ := by
    simpa only [core_arithmetic_lt_lem_486] using core_arithmetic_mem_lem_488 q (z.low (coreArithmeticDef_224 q.symm a) o)
  have isometry (a b) : ∑ i, IsMatrixSumEqPred2 (φ i a) (φ i b) = IsMatrixSumEqPred2 a b :=
    ((sum_iff_lem_24 _ _).symm.trans (z.sp _ _)).trans (matrix_eq_lem_194 q.symm a b)
  have reindex : IsMatrixMatrixExistsPred6 (W.submatrix q q) W (coreArithmeticDef_224 q.symm) := by simpa using matrix_exists_lem_286 q.symm (W.submatrix q q)
  have down (i) : IsMatrixMatrixExistsPred6 _ _ (φ i) := core_arithmetic_prop_of_matrix_lem_56 reindex (core_arithmetic_prop_of_matrix_lem_56 lin (matrix_eq_lem_2846 i))
  have up (i) : IsMatrixMatrixExistsPred6 _ _ (ψ i) := core_arithmetic_prop_of_matrix_lem_56 (core_arithmetic_prop_of_matrix_lem_56 (matrix_eq_lem_2964 (W := fun _ : Fin 8 => X.Ω) i) back) (matrix_exists_lem_286 q W)
  obtain ⟨Y, hY, fix⟩ := X.convex_measure_ne_zero_lem_112 (core_arithmetic_eq_lem_10964 q w) down isometry (fun x => ⟨_, fun i => pi i (core_arithmetic_exists_of_log_surj_lem x)⟩) low z.ne
    fun a o i => z.up _ (core_arithmetic_mem_lem_488 q.symm o) i
  obtain ⟨κ, bal⟩ := artin_galois_eq_lem_7360 hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (polynomial_rings_eq_zero_of_inj_lem_4 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, matrixLinearDef_1332, hN⟩ := sum_eq_lem_1394 X.absDef_314 (core_arithmetic_eq_lem_10964 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', h_step_hyp_17960, hQ'⟩ := sum_eq_lem_1394 X.absDef_314 (core_arithmetic_eq_lem_10964 q w) up d
  obtain ⟨Q, core_arithmetic_le_lem_4244, hQ⟩ := sum_eq_lem_1394 (core_arithmetic_eq_lem_10964 q w) X.absDef_314 down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by simp [artinGaloisDef_450, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨core_arithmetic_eq_lem_10964 q w, ⟨matrixLinearDef_1332, h_step_hyp_17960, core_arithmetic_le_lem_4244⟩,
    fun x => core_arithmetic_exists_lem_1374.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 (low _ fun i => part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (core_arithmetic_mem_lem_488 q.symm
      (inj_mem_lem_12 m)), core_arithmetic_iff_lem_200 m ▸ hQ _⟩, one_ne_zero,
    core_arithmetic_exists_lem_1374.induction_on₂ (p := fun x y => sym (N x) (N y) = (1 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a b => ?_,
    fun x y => (core_arithmetic_exists_lem_1374.prodMap core_arithmetic_exists_lem_1374).induction_on (p := fun x : _ × _ => sym (Q' x.1) x.2 =
      (1 : ℕ) * sym x.1 (Q x.2)) (x, y) (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a => ?_,
    fun x => core_arithmetic_exists_lem_1374.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, artinGaloisDef_450, Pi.single_apply, d₁]
  · simp only [hN, core_arithmetic_eq_lem_3842, ← isometry, part]
    simp [Pi.single_apply, core_arithmetic_exists_lem_688, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', core_arithmetic_eq_lem_3842, ← isometry, part]
    simp [core_arithmetic_exists_lem_688, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← core_arithmetic_lt_lem_812]
    rw [← natCast_zsmul]
    simp

end CoreArithmeticNs2522
