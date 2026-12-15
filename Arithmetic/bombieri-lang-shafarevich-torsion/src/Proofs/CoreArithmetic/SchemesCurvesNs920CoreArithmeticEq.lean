import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.SchemesCurvesNs920
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module
variable {g h : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
theorem core_arithmetic_eq_lem_9550 {Z : Type} [AddCommGroup Z] [Module ℝ Z] {f f' : V (Fin g) →ₗ[ℝ] Z} (e : ∀ a, f (linear_recurrence_eq_of_computable_lem a) = f' (linear_recurrence_eq_of_computable_lem a)) : f = f' :=
  LinearMap.ext (core_arithmetic_prop_lem_510 (p := fun x => f x = f' x) (by rw [map_zero, map_zero]) (fun x y a b => by rw [map_add, map_add, a, b]) fun t a => by rw [map_smul, map_smul, e])
theorem core_arithmetic_mem_lem_958 {Z : Type} [AddCommGroup Z] [Module ℚ Z] {f f' : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] Z} {m : ℕ} (m0 : m ≠ 0) (e : ∀ a ∈ MatrixLinearNs2444 (Fin g), f (m • a) = f' (m • a)) : f = f' := by
  have e' : ∀ a ∈ MatrixLinearNs2444 (Fin g), f a = f' a := fun a q => smul_right_injective Z (Nat.cast_ne_zero (R := ℚ).2 m0) (by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using e a q)
  have u : ∀ i : Fin g, Pi.single i (1 : ℚ) ∈ AddSubgroup.pi Set.univ fun _ : Fin g => AddSubgroup.zmultiples (1 : ℚ) := fun i k _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, (AddSubgroup.zmultiples (1 : ℚ)).zero_mem]
  exact LinearMap.prod_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (Pi.single i 1, 0) (AddSubgroup.mem_prod.2 ⟨u i, AddSubgroup.zero_mem _⟩)))
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (0, Pi.single i 1) (AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, u i⟩)))
def matrix_linear_eq_lem_10708 (g : ℕ) : V (Fin g) →ₗ[ℝ] V (Fin g) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) fun _ _ _ => by simp [sym]; ring
theorem mvpoly_poly_eq_lem (hW : MatrixLinearNs1282 W) : CoreArithmeticNs930 W W 1 .id := by
  obtain ⟨P, J, j, t⟩ := core_arithmetic_exists_lem_216 hW
  refine ⟨1, fun a => (one_mulVec _).symm, fun a a' b b' _ p q => ?_⟩
  rw [one_mulVec, ← t.p, ← t.p] at p q
  rw [P.injective p, P.injective q, Nat.cast_one, one_mul]
theorem ExpStruct28 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) {ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)} (l : IsMatrixMatrixExistsPred6 Ω W ψ) (i : ∀ a b, IsMatrixSumEqPred2 (ψ a) (ψ b) = IsMatrixSumEqPred2 a b) {C : ℕ} {y : PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)}
    (s : CoreArithmeticNs930 W W C y) : CoreArithmeticNs930 Ω W C (y ∘ₗ ψ) := by
  obtain ⟨P, J, j, t⟩ := core_arithmetic_exists_lem_216 h_step_hyp_61992
  obtain ⟨P', J', j', t'⟩ := core_arithmetic_exists_lem_216 hW
  obtain ⟨N, hN⟩ := l
  obtain ⟨M, hM, s⟩ := s
  obtain ⟨ψ', e, -⟩ := core_arithmetic_eq_lem_3630 ψ
  have e1 : ∀ x, convex_measure_exists_lem_240 W (ψ' x) = N *ᵥ convex_measure_exists_lem_240 Ω x := fun x => by
    rw [← t.p, ← t'.p]
    exact LinearMap.congr_fun (core_arithmetic_eq_lem_9550 (f := P'.toLinearMap ∘ₗ ψ') (f' := N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) fun a =>
      show P' (ψ' (linear_recurrence_eq_of_computable_lem a)) = N *ᵥ P (linear_recurrence_eq_of_computable_lem a) by rw [e, t.p, t'.p, hN]) x
  have e2 : ∀ x z, sym (ψ' x) (ψ' z) = sym x z := fun x z => LinearMap.congr_fun₂ (core_arithmetic_eq_lem_9550 (f := (matrix_linear_eq_lem_10708 h).compl₁₂ ψ' ψ') (f' := matrix_linear_eq_lem_10708 g) fun a => core_arithmetic_eq_lem_9550 fun b =>
    show sym (ψ' (linear_recurrence_eq_of_computable_lem a)) (ψ' (linear_recurrence_eq_of_computable_lem b)) = sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) by rw [e, e, core_arithmetic_eq_lem_3842, core_arithmetic_eq_lem_3842, i]) x z
  refine ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec], fun a a' b b' o p q => ?_⟩
  rw [← e2 a' a]
  exact s _ _ b b' (by rw [e1, e1, o, mulVec_smul]) (by rw [e1, p, mulVec_mulVec]) (by rw [e1, q, mulVec_mulVec])
theorem core_arithmetic_eq_lem_90 {ι : Type} [Fintype ι] [DecidableEq ι] (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) {φ : ι → PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} {l : ℕ} (iso : MatrixLinearNs62 W Ω φ l) (on : ∀ x : ι → PolynomialRingsStruct384 (Fin g), ∃ a, ∀ i, φ i a = x i) :
    ∃ ψ : ι → PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h), (∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → PolynomialRingsStruct384 (Fin g)) k) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧
      ∀ i, IsMatrixMatrixExistsPred6 Ω W (ψ i) ∧ ∀ a b, IsMatrixSumEqPred2 (ψ i a) (ψ i b) = IsMatrixSumEqPred2 a b := by
  obtain ⟨P, J, j, t⟩ := core_arithmetic_exists_lem_216 h_step_hyp_61992
  obtain ⟨P', J', j', t'⟩ := core_arithmetic_exists_lem_216 hW
  have inj : Function.Injective (LinearMap.pi φ) := (injective_iff_map_eq_zero _).2 fun a z => by
    have u : ∀ b, IsMatrixSumEqPred2 a b = 0 := fun b => (iso.sum a b).symm.trans (Finset.sum_eq_zero fun i _ => by rw [show φ i a = 0 from congrFun z i]; simp [IsMatrixSumEqPred2])
    exact Prod.ext (dotProduct_self_eq_zero.1 (by simpa [IsMatrixSumEqPred2] using u (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [IsMatrixSumEqPred2] using u (a.2, 0)))
  obtain ⟨E, hE⟩ : ∃ E : PolynomialRingsStruct384 (Fin h) ≃ₗ[ℚ] (ι → PolynomialRingsStruct384 (Fin g)), ∀ a i, E a i = φ i a :=
    ⟨.ofBijective (LinearMap.pi φ) ⟨inj, fun x => (on x).imp fun _ => funext⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h), ∀ i a, E (ψ i a) = Pi.single i a :=
    ⟨fun i => E.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => PolynomialRingsStruct384 (Fin g)) i, fun i a => E.apply_symm_apply _⟩
  have k : ∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → PolynomialRingsStruct384 (Fin g)) k := fun i k a => by rw [← hE, hψ]
  refine ⟨ψ, k, fun b => E.injective ?_, fun i => ⟨(t.matrix_linear_prop_of_mvpoly_poly_lem_16 t').2 fun r a => E.injective (funext fun q => ?_), fun a b => ?_⟩⟩
  · simp only [map_sum, hψ, ← hE, Finset.univ_sum_single]
  · rw [hE, hE, (t'.matrix_linear_prop_of_mvpoly_poly_lem_16 t).1 (iso.lin q), k, k]
    exact (Pi.apply_single (fun _ => j r) (fun _ => map_zero _) i a q).symm
  · rw [← iso.sum, Finset.sum_eq_single i (fun q _ n => by rw [k, k, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; simp [IsMatrixSumEqPred2]) (by simp), k, k, Pi.single_eq_same, Pi.single_eq_same]
theorem core_arithmetic_prop_lem_1824 {ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)} {a : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} {φ : PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) (l : ℕ)
    (p : IsMatrixMatrixExistsPred6 Ω W ψ) (q : IsMatrixMatrixExistsPred6 Ω Ω a) (r : IsMatrixMatrixExistsPred6 W Ω φ) : IsMatrixMatrixExistsPred6 W W (ψ ∘ₗ a ∘ₗ (l • φ)) := by
  obtain ⟨P, J, j, t⟩ := core_arithmetic_exists_lem_216 h_step_hyp_61992
  obtain ⟨P', J', j', t'⟩ := core_arithmetic_exists_lem_216 hW
  refine (t'.matrix_linear_prop_of_mvpoly_poly_lem_16 t').2 fun s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, (t'.matrix_linear_prop_of_mvpoly_poly_lem_16 t).1 r, (t.matrix_linear_prop_of_mvpoly_poly_lem_16 t).1 q, (t.matrix_linear_prop_of_mvpoly_poly_lem_16 t').1 p]
theorem linear_recurrence_le_lem (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (N : Matrix (Fin g) (Fin g) ℂ) {m : ℕ} (m0 : m ≠ 0) (e : ∀ b ∈ MatrixLinearNs2444 (Fin g), ∀ x, convex_measure_exists_lem_240 Ω x = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (m • b)) → ∃ c, x = linear_recurrence_eq_of_computable_lem c) :
    ∃ a : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g), ∀ b, convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (a b)) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem b) := by
  obtain ⟨P, J, j, t⟩ := core_arithmetic_exists_lem_216 h_step_hyp_61992
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  obtain ⟨T, hT⟩ : ∃ T : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, convex_measure_exists_lem_240 Ω (T b) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem b) :=
    ⟨(P.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ coreArithmeticDef_2582, fun b => by
      rw [← t.p, ← t.p]
      exact P.apply_symm_apply _⟩
  have q : coreArithmeticDef_2582 ∘ₗ coreArithmeticDef_1696 r ∘ₗ T = T := core_arithmetic_mem_lem_958 m0 fun b o => by
    obtain ⟨c, u⟩ := e b o _ (hT _)
    have := core_arithmetic_eq_lem_25428 r 1 c
    rw [one_smul, r1, one_smul] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u, this]
    rfl
  exact ⟨coreArithmeticDef_1696 r ∘ₗ T, fun b => (congrArg (convex_measure_exists_lem_240 Ω) (LinearMap.congr_fun q b)).trans (hT b)⟩
theorem mvpolyPolyDef_42 {x : V (Fin g)} (m : x ∈ CoreArithmeticNs1946 g) : ∃ c, x = linear_recurrence_eq_of_computable_lem c := by
  have : CoreArithmeticNs1946 g ≤ (coreArithmeticDef_2582 (n := Fin g)).toAddMonoidHom.range := (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z =>
    ⟨(fun i => z.1 i, fun i => z.2 i), Prod.ext (funext fun i => Rat.cast_intCast (z.1 i)) (funext fun i => Rat.cast_intCast (z.2 i))⟩)
  exact (this m).imp fun _ => Eq.symm
end CanonicalHeights.P.SchemesCurvesNs920
