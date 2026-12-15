import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.CoreArithmetic.SchemesCurvesNs920CoreArithmeticEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix

theorem SchemesCurvesNs920.matrix_linear_prop_of_mvpoly_poly_lem_16 (schemes_curves_eq_lem_254 : CanonicalHeights.IsMatrixExistsPred226) {K : Ground} [NumberField K] {A : Arithmetic2.AbelianHeights.AbelianVariety K} {m : ℕ} {c : AbelianHeightsNs2 A m} (s : CoreArithmeticNs1540 c) (f : InjTypeclass A) (hf : IsMonHom f) :
    push f 0 = 0 ∧ ∃ a : MatrixLinearNs2280 A.dim A.dim, IsMatrixMatrixExistsPred6 s.X.Ω s.X.Ω a ∧ ∀ b, push f (s.π b) = s.π (a b) := by
  have := s.sum_exists_of_lin_indep_lem
  obtain ⟨add, -, -, N, hN⟩ := schemes_curves_eq_lem_254 K A m c s f hf
  have z : push f 0 = 0 := left_eq_add.1 ((congrArg (push f) (add_zero 0)).symm.trans (add 0 0))
  have u : ∀ b, (convex_measure_exists_lem_240 s.X.Ω (linear_recurrence_eq_of_computable_lem b), s.π b) ∈ s.u := fun b => (s.emb.matrixLinearDef_1292.2 _ _).2 (s.matrix_linear_eq_lem_6810 b).symm
  obtain ⟨n, n0, hn⟩ := s.un.abs_lt_lem_418.ker.2
  obtain ⟨a, ha⟩ := SchemesCurvesNs920.linear_recurrence_le_lem s.emb.tr.sg N n0 fun b o x e => by
    have := hN _ _ (u (n • b))
    rw [hn b o, z, ← e] at this
    exact SchemesCurvesNs920.mvpolyPolyDef_42 (s.emb.tr.ker.1 ((s.emb.matrixLinearDef_1292.1 x).1 ((s.emb.base.ker.1 _).1 this)))
  refine ⟨z, a, ⟨N, ha⟩, fun b => sub_eq_zero.1 (s.emb.base.ker.2 _ ?_)⟩
  have := sub_mem (hN _ _ (u b)) (u (a b))
  rwa [Prod.mk_sub_mk, ha, sub_self] at this

theorem SchemesCurvesNs920.wittSubspaceDef_454 {g : ℕ} {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {φ : Fin 8 → MatrixLinearNs2280 (8 * g) g} (h : Arithmetic2.AbelianHeights.Dual.IsMatrixSumIffPred2 L φ) {b : PolynomialRingsStruct384 (Fin (8 * g))} {a : PolynomialRingsStruct384 (Fin g)}
    (k : ∀ q, φ q b = (Pi.single 4 a : Fin 8 → PolynomialRingsStruct384 (Fin g)) q) (m : b ∈ MatrixLinearNs2444 _) : a ∈ L := by
  obtain ⟨t, ht⟩ := h
  have := ((ht b).1 m 0).2
  have z : ∀ j : Fin 4, φ (j.castAdd 4) b = 0 := fun j => (k _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 8 => PolynomialRingsStruct384 (Fin g)) (i := 4) (i' := j.castAdd 4) (Fin.ne_of_val_ne j.2.ne) a)
  have w : φ (Fin.natAdd 4 (0 : Fin 4)) b = a := (k 4).trans (by rw [Pi.single_eq_same])
  simpa only [z, w, smul_zero, Finset.sum_const_zero, sub_zero] using this
theorem SchemesCurvesNs920.matrix_linear_prop_of_matrix_lem {g h : ℕ} {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : MatrixLinearNs1282 Ω) (o' : MatrixLinearNs1282 W) {φ : Fin 8 → MatrixLinearNs2280 h g} {l : ℕ}
    (iso : MatrixLinearNs62 W Ω φ l) (on : ∀ x : Fin 8 → PolynomialRingsStruct384 (Fin g), ∃ a, ∀ i, φ i a = x i) {π : PolynomialRingsStruct384 (Fin g) →+ G} (low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ MatrixLinearNs2444 (Fin h))
    (up : ∀ a ∈ MatrixLinearNs2444 (Fin h), ∀ i, π (l • φ i a) = 0) : ∃ ψ : Fin 8 → MatrixLinearNs2280 g h, (∀ i k a, φ k (ψ i a) = (Pi.single i a : Fin 8 → PolynomialRingsStruct384 (Fin g)) k) ∧
      (∀ i, (IsMatrixMatrixExistsPred6 Ω W (ψ i) ∧ ∀ a, π a = 0 → ψ i a ∈ MatrixLinearNs2444 (Fin h)) ∧ CoreArithmeticNs930 Ω W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧ (∀ C y, CoreArithmeticNs930 W W C y → CoreArithmeticNs930 Ω W C (y ∘ₗ ψ 4)) ∧
      ∀ i (a : MatrixLinearNs2280 g g), IsMatrixMatrixExistsPred6 Ω Ω a → (∀ b, π b = 0 → π (a b) = 0) → ∃ y : MatrixLinearNs2280 h h, IsMatrixMatrixExistsPred6 W W y ∧ (∀ b ∈ MatrixLinearNs2444 (Fin h), y b ∈ MatrixLinearNs2444 (Fin h)) ∧ y ∘ₗ ψ 4 = l • (ψ i ∘ₗ a) := by
  obtain ⟨ψ, k, matrix_linear_le_lem_2338, li⟩ := SchemesCurvesNs920.core_arithmetic_eq_lem_90 o o' iso on
  have la : ∀ i a, π a = 0 → ψ i a ∈ MatrixLinearNs2444 (Fin h) := fun i a z => low _ fun q => by
    rw [k]
    obtain rfl | n := eq_or_ne q i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne n, map_zero]
  refine ⟨ψ, k, fun i => ⟨⟨(li i).1, la i⟩, ?_⟩, matrix_linear_le_lem_2338, fun C y => SchemesCurvesNs920.ExpStruct28 o o' (li 4).1 (li 4).2, fun i a p e =>
    ⟨ψ i ∘ₗ a ∘ₗ (l • φ 4), SchemesCurvesNs920.core_arithmetic_prop_lem_1824 o o' l (li i).1 p (iso.lin 4), fun b q => la i (a (l • φ 4 b)) (e _ (up b q 4)), LinearMap.ext fun b => ?_⟩⟩
  · have := SchemesCurvesNs920.ExpStruct28 o o' (li i).1 (li i).2 (SchemesCurvesNs920.mvpoly_poly_eq_lem o')
    rwa [LinearMap.id_comp] at this
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, k, Pi.single_eq_same, map_nsmul]

theorem norm_le_of_matrix_abs_lem_2 (schemes_curves_eq_lem_254 : CanonicalHeights.IsMatrixExistsPred226) : CanonicalHeights.IsSumExistsPred130 := by
  intro K _ A m c s
  have := s.sum_exists_of_lin_indep_lem
  obtain ⟨ψ, k, h1, h2, h3, h4⟩ := SchemesCurvesNs920.matrix_linear_prop_of_matrix_lem s.emb.tr.sg s.un.sg s.un.iso s.un.combinatorics_graph_eq_lem_462 s.un.low s.un.up
  refine ⟨ψ, h1, h2, fun a q => AddMonoidHom.mem_ker.1 (SchemesCurvesNs920.wittSubspaceDef_454 s.wittSubspaceDef_454 (fun r => k 4 r a) q), h3, fun f i hf => ?_⟩
  obtain ⟨z, a, l, e⟩ := SchemesCurvesNs920.matrix_linear_prop_of_mvpoly_poly_lem_16 schemes_curves_eq_lem_254 s f hf
  obtain ⟨y, hy⟩ := h4 i a l fun b q => (e b).symm.trans ((congrArg (push f) q).trans z)
  exact ⟨a, y, l, e, hy⟩
end CanonicalHeights.P
