import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522SumEq1394

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 PolynomialRingsNs1366

namespace CoreArithmeticNs2288

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem core_arithmetic_eq_lem_16580 {t : ℚ} (h : ex (t : ℂ) = 1) : ∃ z : ℤ, t = 2 * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (t : ℂ) = 2 * z := mul_left_cancel₀ hπ (by rw [hz]; ring)
  exact_mod_cast this

theorem core_arithmetic_mem_lem_564 {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))} (u : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ L)) {N : ℕ}
    (N₀ : N ≠ 0) : ∃ y : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g), ∀ x, N • x ∈ MatrixLinearNs2444 (Fin g) →
      ((y x : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ L) = u x := by
  let e₁ (i : Fin g) : PolynomialRingsStruct384 (Fin g) := (Pi.single i 1, 0)
  let e₂ (i : Fin g) : PolynomialRingsStruct384 (Fin g) := (0, Pi.single i 1)
  choose w₁ hw₁ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₁ i : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ L))
  choose w₂ hw₂ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₂ i : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ L))
  let y : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g) :=
    { toFun := fun x => ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring_nf }
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := CoreArithmeticNs2794.polynomial_rings_iff_lem_140.1 hx
  have h₁ (i) : (N : ℚ) * x.1 i = c.1 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hc) i
  have h₂ (i) : (N : ℚ) * x.2 i = c.2 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hc) i
  have hy : y x = ∑ i, c.1 i • w₁ i + ∑ i, c.2 i • w₂ i := by
    change ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i = _
    simp only [h₁, h₂, Int.cast_smul_eq_zsmul]
  have hsum : ∑ i, c.1 i • e₁ i + ∑ i, c.2 i • e₂ i = N • x := by
    rw [hc]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [e₁, e₂, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -zsmul_eq_mul]
  have hx' : x = ∑ i, c.1 i • ((N : ℚ)⁻¹ • e₁ i) + ∑ i, c.2 i • ((N : ℚ)⁻¹ • e₂ i) := calc
    x = (N : ℚ)⁻¹ • (N • x) := by rw [smul_comm]; exact (core_arithmetic_eq_lem_6752 N₀ x).symm
    _ = _ := by
      rw [← hsum, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  conv_rhs => rw [hx']
  simp only [hy, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_add, map_sum,
    map_zsmul, hw₁, hw₂]

theorem core_arithmetic_mem_lem_868 (X : PolynomialRingsNs1366 g k Γ) {x : PolynomialRingsStruct384 (Fin g)} (hx : LinearRecurrenceNs14 X.lattice x) : k • x ∈ MatrixLinearNs2444 (Fin g) :=
  core_arithmetic_mem_lem_446 fun l hl => (hx _ (X.exponent l hl)).elim fun z hz => ⟨-z, by
    rw [core_arithmetic_ne_zero_lem_744, core_arithmetic_eq_lem_14402, ← core_arithmetic_eq_lem_11608, hz]
    push_cast
    ring⟩

theorem core_arithmetic_prop_lem_828 (X : PolynomialRingsNs1366 g k Γ) (σ : Γ) {x x' : PolynomialRingsStruct384 (Fin g)} (hx : LinearRecurrenceNs14 X.lattice x)
    (e : X.action σ (x : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = x') : LinearRecurrenceNs14 X.lattice x' := by
  intro c hc
  have n₀ : k * k ≠ 0 := mul_ne_zero X.ne_zero X.ne_zero
  have m₀ : 2 * (k * k) ≠ 0 := mul_ne_zero two_ne_zero n₀
  have hn : (k * k) • x ∈ X.lattice := by
    rw [mul_smul]
    exact X.exponent _ (core_arithmetic_mem_lem_868 X hx)
  obtain ⟨b, hb, hb'⟩ := X.core_arithmetic_mem_lem_496 σ m₀ (((k * k : ℕ) : ℚ)⁻¹ • c)
  have nb : (k * k) • b ∈ X.lattice := hb' _ (by rw [core_arithmetic_eq_lem_6752 n₀]; exact hc)
  have cancel (v : PolynomialRingsStruct384 (Fin g)) : ((2 * (k * k) : ℕ) : ℚ)⁻¹ • (2 * (k * k)) • v = v := by
    rw [smul_comm]
    exact core_arithmetic_eq_lem_6752 m₀ v
  have ha : ConvexMeasureNs1152 (X.action σ) (2 * (k * k)) ((2 * (k * k)) • x) ((2 * (k * k)) • x') := by
    rw [ConvexMeasureNs1152, cancel, cancel, e]
  have key := X.core_arithmetic_eq_lem_15688 n₀ (by rw [smul_comm]; exact nsmul_mem hn _) nb ha hb
  obtain ⟨z, hz⟩ := hx _ nb
  have h₂ : IsMatrixSumEqPred2 ((2 * (k * k)) • x) b = 2 * z := by
    rw [core_arithmetic_eq_lem_14402, ← hz, core_arithmetic_eq_lem_11608]
    push_cast
    ring
  have h₃ : IsMatrixSumEqPred2 ((2 * (k * k)) • x') (((k * k : ℕ) : ℚ)⁻¹ • c) = 2 * IsMatrixSumEqPred2 x' c := by
    have : ((k * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [core_arithmetic_eq_lem_14402, core_arithmetic_eq_lem_8026]
    field_simp
    push_cast
    ring
  rw [h₂, h₃, show ex (((2 * z : ℚ)) : ℂ) = 1 by push_cast; exact TorusFourierNs4.artin_galois_ne_zero_lem_124 z, map_one] at key
  obtain ⟨z', hz'⟩ := core_arithmetic_eq_lem_16580 key.symm
  exact ⟨z', by linarith⟩

theorem core_arithmetic_exists_lem_1028 (X : PolynomialRingsNs1366 g k Γ) {T : PolynomialRingsStruct384 (CoreArithmeticNs2670 (Fin g)) ≃ₗ[ℚ] PolynomialRingsStruct384 (CoreArithmeticNs2670 (Fin g))} {l : ℕ}
    (z : CoreArithmeticNs1934 X.lattice T l) (σ : Γ) {a : PolynomialRingsStruct384 (CoreArithmeticNs2670 (Fin g))} (ha : a ∈ MatrixLinearNs2444 _) : ∃ a' ∈ MatrixLinearNs2444 _, ∀ i,
      X.action σ (matrix_linear_iff_of_submodule_lem_24 i (T a) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = (matrix_linear_iff_of_submodule_lem_24 i (T a') : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) := by
  have N₀ : l * (k * k) ≠ 0 := mul_ne_zero z.ne (mul_ne_zero X.ne_zero X.ne_zero)
  obtain ⟨y, hy⟩ := core_arithmetic_mem_lem_564 (X.action σ) N₀
  have low (x) (hx : x ∈ X.lattice) : (l * (k * k)) • x ∈ MatrixLinearNs2444 _ := nsmul_mem (X.le hx) _
  refine ⟨_, z.keep y (fun x hx => ?_) (fun x hx => ?_) a ha, fun i => ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff _).1 ((hy x (low x hx)).trans ?_)
    rw [(QuotientAddGroup.eq_zero_iff _).2 hx, map_zero]
  · refine core_arithmetic_prop_lem_828 X σ hx (hy x ?_).symm
    rw [show l * (k * k) = (l * k) * k by ring, mul_smul]
    exact nsmul_mem (core_arithmetic_mem_lem_868 X hx) _
  · rw [T.apply_symm_apply, core_arithmetic_eq_lem_15634]
    refine (hy _ ?_).symm
    rw [mul_comm, mul_smul]
    exact nsmul_mem (X.le (z.up a ha i)) _

end CoreArithmeticNs2288

open CoreArithmeticNs2288 in
theorem core_arithmetic_eq_lem_24566 : CoreArithmeticNs2288 := by
  intro g k Γ X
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
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = (φ i a' : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (core_arithmetic_exists_of_log_surj_lem x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := core_arithmetic_eq_lem_12698 X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (MatrixLinearNs2444 _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := core_arithmetic_exists_lem_1028 X z σ (core_arithmetic_mem_lem_488 q.symm o)
      refine ⟨coreArithmeticDef_224 q a', core_arithmetic_mem_lem_488 q m, fun i => (h i).trans ?_⟩
      change _ = ((matrix_linear_iff_of_submodule_lem_24 i (T (coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q a'))) : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)
      rw [show coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q a') = a' from core_arithmetic_lt_lem_486 q.symm a']
  have h_subset_hyp_244 (σ) (a a' : PolynomialRingsStruct384 (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : PolynomialRingsStruct384 (Fin g)) = (l • φ i a' : PolynomialRingsStruct384 (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (core_arithmetic_mem_lem_488 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.matrixLinearDef_40 (core_arithmetic_eq_lem_10964 q w) down isometry z.ne (fun a o i => z.up _ (core_arithmetic_mem_lem_488 q.symm o) i) σ
    (u := Φ σ) (h_subset_hyp_244 σ)
  let Y : PolynomialRingsNs1366 (8 * g) 1 Γ := ⟨W.submatrix q q, MatrixLinearNs2444 _, Φ, core_arithmetic_eq_lem_10964 q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  obtain ⟨N, matrixLinearDef_1332, hN⟩ := sum_eq_lem_1394 X.absDef_314 (core_arithmetic_eq_lem_10964 q w) up (Pi.single i₀ 1)
  obtain ⟨Q, core_arithmetic_le_lem_4244, hQ⟩ := sum_eq_lem_1394 (core_arithmetic_eq_lem_10964 q w) X.absDef_314 down d
  have hN' (a) : N (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (ψ i₀ a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' : Hom X Y := ⟨ψ i₀, N.toLinearMap, hN', matrixLinearDef_1332.1, fun a o => low _ fun i => by
    rw [artinGaloisDef_450]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun i => by
      change X.action σ (φ i (ψ i₀ a) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = (φ i (ψ i₀ a') : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)
      rw [artinGaloisDef_450, artinGaloisDef_450]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', core_arithmetic_le_lem_4244.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (core_arithmetic_mem_lem_488 q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (core_arithmetic_mem_lem_488 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : PolynomialRingsStruct384 (Fin (8 * g))) : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : PolynomialRingsStruct384 (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, ⟨fun x y => ?_, fun a o => ?_⟩, fun x => ?_⟩
  · refine core_arithmetic_exists_lem_1374.induction_on₂ (p := fun x y => sym (N x) (N y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', core_arithmetic_eq_lem_3842, core_arithmetic_eq_lem_3842, ← isometry]
    simp [artinGaloisDef_450, apply_ite, ite_apply, core_arithmetic_exists_lem_688]
  · have m := retract _ (core_arithmetic_mem_lem_488 q.symm o)
    have e : ∑ j, d j • φ j (ψ i₀ a) = a := by simp [artinGaloisDef_450, d₁, -zsmul_eq_mul]
    rwa [show ∑ j, d j • matrix_linear_iff_of_submodule_lem_24 j (T (coreArithmeticDef_224 q.symm (ψ i₀ a))) = a from e] at m
  · refine core_arithmetic_exists_lem_1374.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_
    rw [hN', hQ']
    simp [LinearMap.sum_apply, artinGaloisDef_450, d₁, -zsmul_eq_mul]

end CoreArithmeticNs2522.AbelianHeightsNs4
