import Proofs.ArtinGalois.ArtinGaloisNs3056NatDegSum
import Proofs.MatrixLinear.MatrixLinearNs1446MatrixLinearEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Top.ArtinGaloisNs3056
open Polynomial Finset IntermediateField Module
theorem finrank_exists_of_prime_lem (s : Finset CoreArithmeticNs2402) (n : ℕ) (cm : ∀ E ∈ s, Lie.CombinatoricsGraphNs366 E) {r : ℕ} (primeDef_224 : n * n + n * s.sup (fun E => finrank ℚ E) + 4 ≤ r) (p : r.Prime) :
    ∃ E, E = adjoin ℚ ((CoreArithmeticNs38 (n * n) (r ^ (n * n + 1)) ∪ (X ^ (4 * r) - C 1 : ℚ[X]).rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)) ∧ 3 < r ∧ Lie.CombinatoricsGraphNs366 E ∧
      ConvexMeasureNs1308 r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * finrank ℚ E' ≤ finrank ℚ E := by
  have matrix_linear_le_lem_1950 : 0 < 4 * r := by omega
  let g : ℚ[X] := X ^ (4 * r) - C 1
  have coreArithmeticDef_2634 : ∀ z : ℂ, z ∈ g.rootSet ℂ ↔ z ^ (4 * r) = 1 := fun z => by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero matrix_linear_le_lem_1950 1)]; simp [sub_eq_zero]
  have re : ∀ a ∈ CoreArithmeticNs38 (n * n) (r ^ (n * n + 1)), star a = a := fun a h => artin_galois_eq_lem_8258 (Set.mem_iUnion.1 h).choose_spec
  let S := (CoreArithmeticNs38 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)
  have fd : FiniteDimensional ℚ (adjoin ℚ S) := by
    have : Finite ↥(CoreArithmeticNs38 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) :=
      (Set.finite_iUnion fun _ => rootSet_finite _ _).union (rootSet_finite _ _)
    have := finiteDimensional_adjoin (K := ℚ) (S := CoreArithmeticNs38 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) fun a h =>
      IsAlgebraic.isIntegral (h.elim (fun h => ⟨_, mem_rootSet.1 (Set.mem_iUnion.1 h).choose_spec⟩) fun h => ⟨_, mem_rootSet.1 h⟩)
    have := fun E : s => (cm E.1 E.2).1
    rw [adjoin_union, adjoin_iUnion, iSup_congr fun E : s => adjoin_self ℚ E.1]
    infer_instance
  have u : ∀ z : ℂ, z ^ (4 * r) = 1 → z ∈ adjoin ℚ S := fun z h => subset_adjoin _ _ (.inl (.inr ((coreArithmeticDef_2634 z).2 h)))
  refine ⟨adjoin ℚ S, rfl, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
    AbelianHeightsNs16.matrix_linear_eventually_lem_2 ?_⟩, fun ν sum_le_lem_288 h f mvpolyPolyDef_182 d a ha ε e => ?_, fun E hE => ⟨fun a h => subset_adjoin _ _ (.inr (Set.mem_iUnion.2 ⟨⟨E, hE⟩, h⟩)), ?_⟩⟩
  · rintro σ a ((h | h) | h)
    · have k : σ a ∈ CoreArithmeticNs38 _ _ := Set.mem_iUnion.2 ⟨_, combinatorics_graph_mem_lem_160 σ (Set.mem_iUnion.1 h).choose_spec⟩
      exact ⟨.inl (.inl k), by rw [re _ h, re _ k]⟩
    · have k : ∀ z ∈ g.rootSet ℂ, star z = z⁻¹ := fun z h =>
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ((coreArithmeticDef_2634 z).1 h) matrix_linear_le_lem_1950.ne')).symm
      exact ⟨.inl (.inr (combinatorics_graph_mem_lem_160 σ h)), by rw [k _ h, k _ (combinatorics_graph_mem_lem_160 σ h), map_inv₀]⟩
    · obtain ⟨E, h⟩ := Set.mem_iUnion.1 h
      exact ((cm E.1 E.2).2.2 σ a h).imp_left fun k => .inr (Set.mem_iUnion.2 ⟨E, k⟩)
  · obtain ⟨b, hb, l⟩ := artin_galois_lt_of_deriv_lem (m := n * n) sum_le_lem_288 p h (by omega) mvpolyPolyDef_182 (Nat.mul_le_mul d d) ha e
    exact ⟨b, adjoin.mono ℚ _ _ (fun _ k => .inl (.inl k)) hb, log_le_lem re b hb, l⟩
  · have z := Complex.isPrimitiveRoot_exp r p.ne_zero
    have l := finrank_le_of_le_right (adjoin_simple_le_iff.2 (u _ (by rw [pow_mul', z.pow_eq_one, one_pow])))
    rw [adjoin.finrank (z.isIntegral p.pos).tower_top, ← cyclotomic_eq_minpoly_rat z p.pos, natDegree_cyclotomic,
      Nat.totient_prime p] at l
    have := Nat.mul_le_mul_left n (le_sup (f := fun E : CoreArithmeticNs2402 => finrank ℚ E) hE)
    omega
end PureShimura.Top.ArtinGaloisNs3056
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs1446
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs2232 PureShimura.Top.MatrixLinearNs2288 Submodule
open CoreArithmeticNs3762 (IsFinrankEqZeroPred ContainsSpecialLinear)
set_option maxSynthPendingDepth 3 in
theorem artin_galois_prop_of_inj_lem_40 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) {D : PolynomialRingsNs280} {c 𝔱 U} (b : ContainsSpecialLinear D c 𝔱) (r : IsFinrankEqZeroPred c 𝔱 U) {D₁ : PolynomialRingsNs280} {φ : CombinatoricsGraphNs978 D.n D₁.n ℤ}
    (inj : Function.Injective φ.mulVec) (hom : ∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) (la : ∀ x, submoduleDef_248 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁)
    (z : ad D.L ℝ (c - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0) :
    MatrixLinearNs1300 c 𝔱 U D₁ (𝔱.comap (φ.map Int.cast).mulVecLin) φ (c - φ.map Int.cast *ᵥ D₁.y₀) := by
  have t := r.1
  have matrix_linear_eq_lem_1834 := ((val_fld_3346 D U c).2 t).2.1
  have iq := LinearMap.ker_eq_bot.1 (matrix_linear_eq_zero_of_inj_lem_4 inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := matrix_linear_eq_lem_1280 hom ℝ
  have hq := matrix_linear_eq_lem_1280 hom ℚ
  have combinatoricsGraphDef_120 := matrix_linear_eq_lem_5110 la
  have complexAnalyticDef_58 := submodule_matrix_iff_lem_26 φ
  rw [← complexAnalyticDef_58] at z hr
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → SchemesCurvesNs.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.SchemesCurvesNs922 D₁ D α (c - submoduleMatrixMatrixDef_2 α *ᵥ D₁.y₀) ∧
      D.submoduleAbsDef U c = (submoduleMatrixMatrixDef_2 α *ᵥ · + (c - submoduleMatrixMatrixDef_2 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := k _ rfl
    ⟨⟨linear_recurrence_eq_lem_486, b, r⟩, ⟨complexAnalyticDef_58 ▸ linear_recurrence_eq_lem_500, inj, la⟩, ⟨(add_sub_cancel _ _).symm, complexAnalyticDef_58 ▸ linear_recurrence_eq_lem_320⟩, linear_recurrence_eq_lem_844⟩
  intro α eα
  simp only [← eα] at iq hq hr combinatoricsGraphDef_120 z
  clear eα complexAnalyticDef_58 la hom inj φ
  have matrix_linear_le_of_matrix_lem_2 : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ submoduleMatrixMatrixDef_2 α *ᵥ v = submoduleMatrixMatrixDef_2 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have finrank_exists_lem_34 : ∀ x, x ∈ matrixLinearDef_666 U ↔ ∃ z, submoduleMatrixMatrixDef_2 α *ᵥ z = x := fun x => by
    rw [combinatoricsGraphDef_120, submodule_mem_lem_98]; exact exists_congr fun z => and_iff_right matrix_linear_mem_lem_2534
  have matrix_linear_iff_lem_120 : PolynomialRingsNs756 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨matrix_linear_eq_lem_426 x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => matrix_linear_le_of_matrix_lem_2 x x', by rw [← matrix_eq_lem_1592, e]⟩⟩
    refine (map_injective_of_injective iq ((combinatoricsGraphDef_120.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, matrix_linear_le_of_matrix_lem_2 x x'⟩
    · obtain ⟨v, rfl⟩ := (finrank_exists_lem_34 w).1 c.1
      rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 t.1.1 c.2, e, e, submodule_mem_lem_98]
      exact ⟨_, b ⟨matrix_linear_mem_lem_2534, _, rfl⟩, rfl⟩
  have matrix_linear_le_lem_368 : D.cen 𝔱 = 𝔱 := Submodule.ext fun a => matrix_linear_iff_lem_1120.trans
    ((forall₂_congr fun x _ => by rw [matrix_eq_lem_1910, neg_eq_zero]).trans (b.2.1 a).symm)
  have h_mem_hyp_1832 : ∀ y ∈ matrixLinearDef_666 𝔱, ∀ a ∈ matrixLinearDef_666 U, y - a ∈ matrixLinearDef_666 (D.cen U) → a ∈ matrixLinearDef_666 𝔱 := fun y p a q o => matrix_linear_le_lem_368 ▸ matrix_linear_iff_lem_1038.2 fun s w => by
    have n := matrix_linear_mem_of_submodule_lem_100 (L := D.L) (W := matrixLinearDef_666 U) (fun x a x' b => submodule_iff_lem_144 (r.2.1 x a x' b)) s w
    refine matrix_linear_eq_zero_lem_512 sp t.1 matrix_linear_eq_lem_1834 (n a q) (matrix_linear_iff_lem_1038.2 fun u m => ?_)
    have := matrix_linear_eq_lem_128 (L := D.L) s u (y - a)
    rwa [matrix_linear_iff_lem_1038.1 o u m, matrix_linear_iff_lem_1038.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, matrix_linear_iff_lem_1038.1 (matrix_linear_le_lem_368.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have core_arithmetic_le_lem_1694 := h_mem_hyp_1832 c b.1.2.2 _ ((finrank_exists_lem_34 _).2 ⟨_, rfl⟩) (matrix_linear_iff_lem_1038.2 fun u m => by
    obtain ⟨v, rfl⟩ := (finrank_exists_lem_34 u).1 m
    rw [matrix_eq_lem_1910, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, combinatoricsGraphDef_120, Submodule.map_top]
  have fr := fun V : MatrixLinearNs1520 D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : IsFinrankEqZeroPred D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨matrix_linear_iff_lem_120.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← combinatoricsGraphDef_120, r.2.2.1],
    fun x _ n => (matrix_linear_exists_lem_958 D₁ n).elim fun y q => iq ((r.2.2.2 _ (combinatoricsGraphDef_120.ge ⟨x, trivial, rfl⟩) (witt_subspace_exists_lem_2 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← matrix_linear_eq_lem_4996, ← matrix_linear_le_of_matrix_lem_2, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, submoduleMatrixMatrixDef_2 α *ᵥ x + (c - submoduleMatrixMatrixDef_2 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (core_arithmetic_eq_lem_24986 _ _ _ _ _ _ matrix_linear_iff_lem_120 x ⟨p, matrix_linear_mem_lem_2534⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from matrix_linear_le_of_matrix_lem_2 x x' ▸ b.1.2.1 _ p _ q, submodule_matrix_iff_lem_6.2 core_arithmetic_le_lem_1694⟩, fun a => ⟨fun p x q =>
    iq ((matrix_linear_le_of_matrix_lem_2 a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 matrix_linear_mem_lem_2534)⟩, r1⟩, ⟨hq, ⟨z, Top.U.submodule_eq_zero_lem_50.2 fun φ ψ =>
        have := matrix_linear_iff_lem_1258.1 (sub_mem b.1.2.2 core_arithmetic_le_lem_1694); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (finrank_exists_lem_34 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := complex_analytic_exists_of_submodule_lem U (fun w => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 t.1) s
    have o : s - u ∈ D.cen U := matrix_linear_iff_lem_1120.2 fun x m => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 t.1 (by
      rw [mulVec_sub, matrix_eq_lem_1910]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [matrix_eq_lem_1636, core_arithmetic_eq_lem_20322 _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, matrix_linear_iff_lem_854.1 (h_mem_hyp_1832 _ (submodule_iff_lem_144 w) _ (submodule_iff_lem_144 u1)
      ((congrArg (· ∈ matrixLinearDef_666 (D.cen U)) (funext fun _ => Rat.cast_sub _ _)).mp (submodule_iff_lem_144 o)))⟩
    have := matrix_linear_iff_lem_1120.1 o _ (combinatoricsGraphDef_120.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← matrix_linear_le_of_matrix_lem_2, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show matrix_linear_prop_of_prime_lem_26 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (matrix_mem_lem_164 D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (finrank_exists_lem_34 Y).1 a
    refine ⟨_, cont_mem_lem_18 Y x0, ?_⟩
    have := linear_recurrence_eq_lem_504 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := submoduleMatrixMatrixDef_2 α) (A' := ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [matrix_eq_lem_1910, matrix_eq_lem_1910 (submoduleMatrixMatrixDef_2 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end PureShimura.MatrixLinearNs832.MatrixLinearNs1446
