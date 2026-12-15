import Proofs.MatrixLinear.MixedShimuraCoreArithmetic830
import Proofs.MatrixLinear.AbelianHeightsNs16CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.AbelianHeightsNs16
section
open Matrix Complex PureShimura PureShimura.L Set Module
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 CombinatoricsGraphNs30)
open MatrixLinearNs2372.F (IsAbsExistsPred10)
theorem matrix_linear_mem_of_submodule_lem_168 {ι R : Type} [Fintype ι] [Field R] [CharZero R] {U : Submodule ℚ (ι → ℚ)} {y : ι → R} :
    y ∈ OptimalSubvarieties.submoduleDef_192 R (U : Set (ι → ℚ)) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  unfold OptimalSubvarieties.submoduleDef_192
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ a x : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)} {γ : matrixLinearDef_768 n} {G : Submodule ℚ (Fin n ⊕ Fin n → ℚ)}
theorem matrix_linear_eq_lem_3298 : Countable (Submodule ℚ (Fin n ⊕ Fin n → ℚ)) := Function.Surjective.countable
  (f := fun s : Finset (Fin n ⊕ Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n ⊕ Fin n → ℚ))) fun U => IsNoetherian.noetherian U
theorem matrix_linear_exists_lem_458 (u : x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    ∃ G, coreArithmeticDef_830 D G ∧ x ∈ convex_measure_eq_lem_120 D μ₀ a G ∧ ∀ G', coreArithmeticDef_830 D G' → x ∈ convex_measure_eq_lem_120 D μ₀ a G' → convex_measure_eq_lem_120 D μ₀ a G ⊆ convex_measure_eq_lem_120 D μ₀ a G' :=
  ⟨sInf {G | coreArithmeticDef_830 D G ∧ x ∈ convex_measure_eq_lem_120 D μ₀ a G}, ⟨fun y v z w => Submodule.mem_sInf.2 fun _ h => h.1.1 y (sInf_le h v) z (sInf_le h w),
    fun s m => ⟨Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).1, Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).2⟩⟩,
    ⟨u, matrix_linear_mem_of_submodule_lem_168.2 fun φ => Submodule.mem_sInf.2 fun _ h => matrix_linear_mem_of_submodule_lem_168.1 h.2.2 φ⟩,
    fun G' t m _ h => ⟨h.1, matrix_linear_mem_of_submodule_lem_168.2 fun φ => Submodule.mem_sInf.1 (matrix_linear_mem_of_submodule_lem_168.1 h.2 φ) G' ⟨t, m⟩⟩⟩
theorem matrix_linear_exists_lem_286 (h : LinearRecurrenceNs94 D μ₀ γ⁻¹) (u : coreArithmeticDef_830 D G) : ∃ G', coreArithmeticDef_830 D G' ∧ ac γ '' convex_measure_eq_lem_120 D μ₀ a G = convex_measure_eq_lem_120 D μ₀ a G' := by
  let L := (fromBlocks (1 : CoreArithmeticNs1920 n ℚ) 0 0 (artinGaloisDef_1108 ℚ γ⁻¹)).mulVecLin
  have e : ∀ y, L y = Sum.elim (y ∘ .inl) (artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ y ∘ .inr) := fun y => by simp [L, fromBlocks_mulVec]
  have k : ∀ μ, μ ∈ convex_measure_eq_lem_120 D μ₀ a (G.comap L) ↔ ac γ⁻¹ μ ∈ convex_measure_eq_lem_120 D μ₀ a G := fun μ =>
    and_congr ⟨h.convex_measure_mem_lem_12, fun v => matrix_linear_eq_lem_13912 γ⁻¹ μ ▸ h.mem' v⟩ (matrix_linear_mem_of_submodule_lem_168.trans (.trans (forall_congr' fun φ => iff_of_eq (congrArg (· ∈ G)
      ((e _).trans (funext fun o => by
        cases o <;> simp [ac, mulVec, dotProduct, ← zsmul_eq_mul])))) matrix_linear_mem_of_submodule_lem_168.symm))
  refine ⟨G.comap L, ⟨fun y v z w => ?_, fun s m => ⟨?_, ?_⟩⟩, Subset.antisymm (forall_mem_image.2 fun μ m =>
    (k _).2 ((matrix_linear_eq_lem_13912 γ μ).symm ▸ m)) fun μ m => ⟨_, (k μ).1 m, matrix_linear_eq_lem_13912 γ⁻¹ μ⟩⟩ <;> rw [Submodule.mem_comap, e]
  · simpa only [e, Sum.elim_comp_inl, Sum.elim_comp_inr, (h.artinGaloisDef_8 ℚ).matrix_linear_le_of_matrix_lem_2] using u.1 _ v _ w
  · exact (congrArg (Sum.elim s · ∈ G) (mulVec_zero _)).mpr (u.2 s m).1
  · exact (congrArg (Sum.elim (fun _ => 0) · ∈ G) (funext fun i => Rat.cast_injective (α := ℂ) (congrFun
      ((matrix_mem_lem_10 s).symm.trans (h.polynomial_rings_exists_lem (submodule_mem_lem_122 (Submodule.subset_span ⟨s, m, rfl⟩)))) i))).mpr (u.2 s m).2
variable (aut : IsArtinGaloisExistsPred448) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (p : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include aut p
theorem matrix_linear_eq_lem_4204 (u : coreArithmeticDef_830 D G) : IsComplexAnalyticMemPred2 D (convex_measure_eq_lem_120 D μ₀ a G) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (submodule_mem_lem_122 c), by
  let j := (fromRows (0 : CoreArithmeticNs1920 n ℂ) (1 : CoreArithmeticNs1920 n ℂ)).mulVecLin
  have e : ∀ y, j y = Sum.elim (0 : IsPolynomialRingsEqPred490 n ℂ) y := fun y => by simp [j, fromRows_mulVec]
  rw [show Sum.elim a ((1 + ad D.L ℂ s) *ᵥ x) = Sum.elim a x + j (ad D.L ℂ s *ᵥ x) by
    rw [e, add_mulVec, one_mulVec]; ext o; cases o <;> simp]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (j ∘ₗ toLin' (ad D.L ℂ s) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (OptimalSubvarieties.submoduleDef_192 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap (j ∘ₗ (mulVecBilin ℂ ℂ).flip (matrix_det_eq_lem_2 ℂ (y ∘ .inr)) ∘ₗ matrixDef_478 D.L ℂ)
    (OptimalSubvarieties.submoduleDef_192 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  refine Submodule.subset_span ⟨_, u.1 _ (u.2 z d).2 y b, (((congrArg j (linear_recurrence_exists_lem_4 z _)).trans (e _)).trans (funext fun o => ?_)).symm⟩
  cases o
  · exact ((congrArg (fun A => ((A *ᵥ _) _ : ℚ) : CoreArithmeticNs1920 n ℚ → ℂ) sum_eq_zero_lem_176).trans (by simp)).symm
  · rfl⟩
theorem matrix_linear_iff_lem_836 {S} : IsSubmoduleAbsExistsPred86 D μ₀ Γ a S ↔ ∃ G, coreArithmeticDef_830 D G ∧ (convex_measure_eq_lem_120 D μ₀ a G).Nonempty ∧ S = IsAbsExistsPred10 ac Γ (convex_measure_eq_lem_120 D μ₀ a G) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by
    rw [← matrix_linear_eq_lem_8342 (matrix_linear_eq_lem_4204 aut p u)]
    exact and_congr_left fun e => e ▸ ⟨fun ⟨_, x, m, _⟩ => ⟨x, m⟩, fun ⟨x, m⟩ => ⟨x, x, m, matrix_linear_subset_lem_6 x⟩⟩)
include mvpolyPolyIdealDef_138
theorem core_arithmetic_le_lem_5908 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (polynomial_rings_not_lem_24 : MatrixLinearNs2372.F.ArtinGaloisNs32) (artin_galois_le_lem_2710 : MatrixLinearNs2372.F.AbsStruct64) {a₁ : IsPolynomialRingsEqPred490 n ℂ}
    (sp : ∀ Λ S, SchemesCurvesGaloisNs D μ₀ Λ → IsSubmoduleAbsExistsPred86 D μ₀ Λ a₁ S → MatrixLinearNs2372.F.Subvariety (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Λ) S) {Γ₀ N} (a₀ : SchemesCurvesGaloisNs D μ₀ Γ₀) (a : SchemesCurvesGaloisNs D μ₀ Γ)
    (n0 : MatrixLinearNs2372.F.ArtinGaloisStruct628 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀)) (matrixLinearDef_936 : CoreArithmeticNs192.PolynomialRingsNs1144.GeneralPosition (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀))
    (o : MatrixLinearNs2372.F.IsAbsEqPred30 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) (IsSubmoduleAbsExistsPred86 D μ₀ Γ₀ a₁))
    (d : IsGreatest (MatrixLinearNs2372.F.chains_2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)) N) :
    OptimalSubvarieties.ZilberPinkHolds (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) (IsSubmoduleAbsExistsPred86 D μ₀ Γ a₁) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a₀ b (l.trans inf_le_right) nm
  have c' := SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a b (l.trans inf_le_left) nm
  have no := c.polynomial_rings_prop_lem_686 n0.wf n0.bdd
  have mv : ∀ {G}, SchemesCurvesGaloisNs D μ₀ G → ∀ S, IsSubmoduleAbsExistsPred86 D μ₀ Λ a₁ S → ∀ γ ∈ (⊤ : Subgroup G), IsSubmoduleAbsExistsPred86 D μ₀ Λ a₁ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (matrix_linear_iff_lem_836 aut p).1 h
    obtain ⟨U', u', e⟩ := matrix_linear_exists_lem_286 (a := a₁) (g.1 _ γ⁻¹.2) u
    refine (matrix_linear_iff_lem_836 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [matrix_linear_eq_lem_6616, matrix_linear_eq_lem_13912, matrix_linear_eq_lem_6616]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← matrix_linear_eq_lem_6616]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', IsSubmoduleAbsExistsPred86 D μ₀ G a₁ S' ↔ ∃ S, IsSubmoduleAbsExistsPred86 D μ₀ Λ a₁ S ∧ S' = IsAbsExistsPred10 (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [matrix_linear_iff_lem_836 aut p, matrix_linear_le_lem_1054]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (core_arithmetic_eq_lem_5028 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, core_arithmetic_eq_lem_5028 l]⟩⟩
  have := matrix_linear_eq_lem_3298 (n := n)
  have witt_subspace_eq_lem_2272 := CoreArithmeticNs192.PolynomialRingsNs1144.submodule_lt_lem (c.gen n1 no matrixLinearDef_936) ((countable_range fun U => OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Λ) (convex_measure_eq_lem_120 D μ₀ a₁ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp Λ S b) fun x u => by
    obtain ⟨U₀, u₀, m, lt⟩ := matrix_linear_exists_lem_458 (a := a₁) u
    refine ⟨_, ⟨(matrix_linear_iff_lem_836 aut p).2 ⟨U₀, u₀, ⟨x, m⟩, rfl⟩, matrix_linear_subset_lem_86 m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (matrix_linear_iff_lem_836 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := matrix_linear_exists_lem_286 (a := a₁) (b.1 _ (inv_mem v)) a
    obtain ⟨z, w, rfl⟩ := e'.ge (lt U' a' (e'.le ⟨y, t, e.symm⟩) t')
    exact ⟨δ * γ, mul_mem v' v, z, w, (matrix_linear_eq_lem_6616 _ _ z).symm⟩
  obtain ⟨witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := artin_galois_le_lem_2710 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (IsSubmoduleAbsExistsPred86 D μ₀ Γ a₁) no c'.act c'.polynomial_rings_eq_lem_4466 c'.cl (mv a)
    (up (l.trans inf_le_left)) witt_subspace_eq_lem_2272
  have op := polynomial_rings_eq_lem_2634 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) witt_subspace_eq_lem_2272 o)
  have hl := fun W h => (((mvpolyPolyIdealDef_138 _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) Y → x ∈ Y → OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_6090 c.cl n1 no c.act c.polynomial_rings_eq_lem_4466 (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_18 c.act subset_rfl), ← matrix_linear_ne_zero_lem_334] at d
  refine ⟨⟨fun x u => ⟨linear_recurrence_iff_lem_94.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, sum_eq_lem_4 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, matrix_linear_subset_lem_6 x⟩).imp (k y) (k z)⟩, hl, core_arithmetic_exists_lem_1208.1, d, core_arithmetic_exists_lem_1208.2⟩, op, polynomial_rings_not_lem_24 _ _ _ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_1208 op⟩
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := (mvpolyPolyIdealDef_138 _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ linear_recurrence_eq_lem_228 x rfl⟩ m).2 F rfl⟩

end
open Matrix PureShimura Set OptimalSubvarieties.PolynomialRingsNs58
open CoreArithmeticNs3622 hiding up
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
theorem core_arithmetic_dvd_lem_44 (A : CoreArithmeticStruct268) (lv : F.CanonicalHeights) (pd : MatrixLinearNs806.ArtinGaloisNs40) : IsMatrixLinearExistsPred498 := by
  rintro poly_exists_lem_24 l1 polynomial_rings_lt_lem_158 emb h_step_hyp_23984 aut mvpolyPolyIdealDef_138 grp core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 ta mvpolyPolyIdealDef_142 submodule_eq_lem_454 IsMatrixLinearExistsPred212 mod alg ⟨S, zp⟩ n D μ₀ Γ p a a₁ ha
  obtain ⟨n1, polynomial_rings_not_lem_24, artin_galois_le_lem_2710, tensorKronecker, tr, mu⟩ : MatrixLinearNs2372.F.WittSubspaceWeightNs10 ∧ MatrixLinearNs2372.F.ArtinGaloisNs32 ∧ MatrixLinearNs2372.F.AbsStruct64 ∧ MatrixLinearNs2372.F.ArtinGaloisStruct496 ∧ OptimalSubvarieties.AbsStruct106 ∧ OptimalSubvarieties.IsTensorLiouvilleMemPred10 :=
    ⟨A.G.f.val_fld_2810, A.G.f.val_fld_1030, A.G.f.val_fld_5568, A.G.f.val_fld_4112, A.k.val_fld_4834, A.b.val_fld_5882⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (polynomial_rings_lt_lem_158 g) (grp n D μ₀ p g r B 𝔲 e)) (core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_3772 g) (polynomial_rings_eq_lem_776 g)))
    (core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (mod g) (core_arithmetic_eq_of_matrix_lem_476 (alg g) (zp g))) (mu g))
  have abelian_heights_eq_lem_2914 := dvd_mul_right 3 M
  obtain ⟨⟨⟨polynomial_rings_lt_lem_158, Γ₀, gp⟩, core_arithmetic_eq_lem_3772, polynomial_rings_eq_lem_776⟩, ⟨mod, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.IsMatrixSumEqPred2.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) abelian_heights_eq_lem_2914).1
  have gen := (polynomial_rings_lt_lem_158 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs).2
  replace core_arithmetic_eq_lem_3772 := core_arithmetic_eq_lem_3772 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace polynomial_rings_eq_lem_776 := polynomial_rings_eq_lem_776 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨⟨𝒯, finrankDef_12⟩, par⟩ := mod r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 abelian_heights_eq_lem_2914 B
  beta_reduce at core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 alg zp
  generalize artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 finrankDef_12 par alg zp
  clear polynomial_rings_lt_lem_158 mod mu bs h
  obtain ⟨l1, sqrtNormIntegralDef⟩ := l1 g r B
  replace l1 := l1 𝔲 e.IsMatrixSumEqPred2.1
  obtain ⟨d1, d2, d3, -⟩ := h_step_hyp_23984 n D μ₀ p g r B 𝔲 e
  have no := (tensorKronecker _ _ _ _ _ finrankDef_12).1
  have m : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have combinatorics_graph_eq_lem_5482 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, MatrixLinearNs2372.ConvexMeasureNs1122 (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have mvpoly_poly_coeff_le_lem_128 : ∀ 𝓕, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) 𝓕 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((mvpolyPolyIdealDef_138 _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 fun μ => θ (e.σ μ)) W → MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) W := fun W c =>
    ((mvpolyPolyIdealDef_138 _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨core_arithmetic_eq_lem_3772 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (mvpoly_poly_coeff_le_lem_128 _)).le ⟨x, computable_eq_lem_108 c u, q⟩
      (witt_subspace_mem_lem_272 c (computable_eq_lem_108 c u) v ((combinatorics_graph_eq_lem_5482 _ (computable_eq_lem_108 c u) _ v).2 q)).2 u) fun x u => ⟨x, u, matrix_linear_subset_lem_6 x⟩⟩
  have ul : ∀ {W Z}, W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ → MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (witt_subspace_mem_lem_272 c (m x (s u)) t q).2 (h x u)
  have matrix_linear_le_lem_562 : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  obtain ⟨E₂, e₂, pr⟩ := pd B.E B.E
  obtain ⟨matrix_linear_le_lem_1054, zp⟩ := zp _ (m a₁ ha)
  have uo : ∀ W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (3 * M) (e.σ '' W)) → up (B.X r) θ e.σ W = abelian_heights_le_lem_94 (3 * M) (e.σ '' W) := fun W s c =>
    Subset.antisymm (ul s c fun x t => artin_galois_mem_lem_1248 ⟨x, t, rfl⟩) fun T t => by
      obtain ⟨γ, b, δ, b', _, ⟨x, y, rfl⟩, q⟩ := id t
      exact ⟨computable_eq_lem_108 c t, x, y, (par _ (m x (s y)) _ (computable_eq_lem_108 c t)).2 ⟨γ, b, δ, b', _, ((sqrtNormIntegralDef _ _).2 (l1 _ (m x (s y))).2.1).1, q⟩⟩
  have sU : ∀ U, coreArithmeticDef_830 D U → (convex_measure_eq_lem_120 D μ₀ a₁ U).Nonempty → SchemesCurvesNs872 (3 * M) 𝔲 (e.σ a₁) (up (B.X r) θ e.σ (convex_measure_eq_lem_120 D μ₀ a₁ U)) := fun U u v => by
    obtain ⟨𝔥, G, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (mvpolyPolyIdealDef_142 n D μ₀ p g r B 𝔲 e a₁ ha E₂ e₂ pr).1 U u v
    have : SchemesCurvesNs872 (3 * M) 𝔲 (e.σ a₁) (abelian_heights_le_lem_94 (3 * M) (e.σ '' convex_measure_eq_lem_120 D μ₀ a₁ U)) :=
      ⟨E₂, e₂, 𝔥, G, pr, (v.image _).mono fun _ => artin_galois_mem_lem_1248, linear_recurrence_eq_lem_486, by rw [linear_recurrence_eq_lem_500]⟩
    rwa [uo _ (fun _ x => x.1) (matrix_linear_le_lem_1054.1 _ this).1]
  have deriv_norm_integral_le_lem_2 : ∀ Z, SchemesCurvesNs872 (3 * M) 𝔲 (e.σ a₁) Z → ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ x ∈ Z → ∃ U, coreArithmeticDef_830 D U ∧ x ∈ convex_measure_eq_lem_120 D μ₀ a₁ U ∧ ∀ y ∈ convex_measure_eq_lem_120 D μ₀ a₁ U, e.σ y ∈ Z := by
    intro Z s x u v
    have c := computable_eq_lem_108 (matrix_linear_le_lem_1054.1 _ s).1
    obtain ⟨E', e', 𝔥, G, val_fld_4360, -, k, rfl⟩ := s
    obtain ⟨γ, b, δ, b', z, t, q⟩ := v
    have i := OptimalSubvarieties.tensor_liouville_eq_lem_816 A.l b
    have i' := OptimalSubvarieties.matrix_linear_eq_lem_3084 A.l i
    obtain ⟨h_step_hyp_41076, G', k', w⟩ := ta g r B 𝔲 E' e' 𝔥 G γ δ (core_arithmetic_le_lem_6248 lv _ abelian_heights_eq_lem_2914 b') val_fld_4360 i k
    have x' : CoreArithmeticNs6 B B e' h_step_hyp_41076 G' (e.σ a₁) (e.σ x) := q ▸ (w _ z (c (artin_galois_mem_lem_1248 t))).1 t
    obtain ⟨U, u', f⟩ := (mvpolyPolyIdealDef_142 n D μ₀ p g r B 𝔲 e a₁ ha E' e' val_fld_4360).2 h_step_hyp_41076 G' k' x u x'
    refine ⟨U, u', f.ge ⟨u, x'⟩, fun y h => ?_⟩
    obtain ⟨_, -, -, mm, -⟩ := (poly_exists_lem_24 g r B).1 _ i' _ (core_arithmetic_le_lem_6248 lv _ abelian_heights_eq_lem_2914 (inv_mem b'))
    have matrixLinearDef_962 : matrix_linear_eq_lem_120 γ δ (matrix_linear_eq_lem_120 γ⁻¹ δ⁻¹ (e.σ y)) = e.σ y := by simpa using norm_exists_lem_180 A i' δ⁻¹ (m y h.1)
    exact ⟨γ, b, δ, b', _, (w _ _ (mm _ (m y h.1)).1).2 (matrixLinearDef_962.symm ▸ (f.le h).2), matrixLinearDef_962.symm⟩
  have submoduleDef_184 : IsAbsExistsPred6 D μ₀ ⊤ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial
  have artin_galois_eq_lem_1714 : convex_measure_eq_lem_120 D μ₀ a₁ ⊤ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => matrix_linear_mem_of_submodule_lem_168.2 fun _ => trivial
  have h_step_hyp_38604 : coreArithmeticDef_830 D ⊤ := ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  have m0 : μ₀ ∈ IsAbsExistsPred6 D μ₀ ⊤ := submoduleDef_184.ge (mem_connectedComponentIn p)
  have sY := artin_galois_eq_lem_1714 ▸ sU ⊤ h_step_hyp_38604 ⟨_, artin_galois_eq_lem_1714.ge ha⟩
  have polynomial_rings_eq_lem_4332 := fun Λ Z b h => submodule_eq_lem_454 _ D μ₀ p Λ Z b ((IsMatrixLinearExistsPred212 _ D μ₀ p Λ a₁ ha).1 Z h)
  have IsSubmoduleAbsExistsPred82 := fun {W} c => polynomial_rings_prop_lem_1244 (matrix_linear_le_lem_1054.1 _ sY).1 (polynomial_rings_eq_lem_776 W c)
  have mu := fun {W} c {x} => matrix_linear_iff_of_matrix_lem_58 m (polynomial_rings_eq_lem_776 W c) (p := x)
  have core_arithmetic_le_lem_1128 : ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) W → {x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨computable_eq_lem_108 c h, (mu c (computable_eq_lem_108 c h)).2 h⟩⟩
  have := matrix_linear_eq_lem_3298 (n := n)
  obtain ⟨witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := tr _ _ _ (forms D μ₀ Γ₀) (IsSubmoduleAbsExistsPred86 D μ₀ Γ₀ a₁) _ _ _ (up (B.X r) θ e.σ) no matrix_linear_le_lem_1054
    ⟨⊤, h_step_hyp_38604.1, h_step_hyp_38604.2, ⟨_, ha⟩, ((congrArg _ artin_galois_eq_lem_1714).trans (hl _ (mvpoly_poly_coeff_le_lem_128 _))).symm⟩
    (fun W W₁ => by ext T; simp only [OptimalSubvarieties.PolynomialRingsNs58.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [OptimalSubvarieties.PolynomialRingsNs58.up]) ⟨fun W c => ⟨IsSubmoduleAbsExistsPred82 c, matrix_linear_le_lem_562 (computable_eq_lem_108 c)⟩, fun W c W₁ c₁ e => by rw [← core_arithmetic_le_lem_1128 W c, e, core_arithmetic_le_lem_1128 W₁ c₁],
      fun W' c => ⟨_, cl _ (ideal_prime_eq_zero_lem m c.1), abs_mem_lem_6 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (ideal_prime_eq_zero_lem m (no.union _ _ (IsSubmoduleAbsExistsPred82 c) (IsSubmoduleAbsExistsPred82 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [core_arithmetic_le_lem_1128 W c, core_arithmetic_le_lem_1128 W₁ c₁] at this)
    (by simpa using cl _ (ideal_prime_eq_zero_lem m no.empty)) fun Z => ⟨fun h => ⟨(polynomial_rings_eq_lem_4332 Γ₀ Z gp.1 h).1, by
      have c := computable_eq_lem_108 (polynomial_rings_eq_lem_4332 Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      obtain ⟨_, t, t', -⟩ := t
      have s := sU U ⟨u, u'⟩ ⟨t, t'⟩
      rwa [Subset.antisymm (ul c (matrix_linear_le_lem_1054.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (combinatorics_graph_eq_lem_5482 _ q.1.1 _ (c v)).2 q.2⟩)
        (matrix_linear_le_lem_562 fun x v => ⟨x, v, matrix_linear_subset_lem_6 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (convex_measure_eq_lem_120 D μ₀ a₁ U)) ''
        {U | coreArithmeticDef_830 D U ∧ (convex_measure_eq_lem_120 D μ₀ a₁ U).Nonempty ∧ convex_measure_eq_lem_120 D μ₀ a₁ U ⊆ Z}) (matrix_linear_le_lem_1054.1 _ s) ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (matrix_linear_le_lem_1054.1 _ (sU U u.1 u.2.1)).1) fun T ⟨t, x, v, q⟩ => by
          obtain ⟨U, u, i, k⟩ := deriv_norm_integral_le_lem_2 _ s x (computable_eq_lem_108 c v) ((mu c (computable_eq_lem_108 c v)).2 v)
          exact ⟨_, ⟨U, ⟨u, ⟨x, i⟩, fun y z => (mu c z.1).1 (k y z)⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t.mono l, Subset.antisymm (fun x v => (q ((mu c (computable_eq_lem_108 c v)).2 v)).2.imp fun y z =>
        ⟨z.1, (combinatorics_graph_eq_lem_5482 _ z.1.1 _ (computable_eq_lem_108 c v)).1 z.2⟩) fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine core_arithmetic_le_lem_5908 aut mvpolyPolyIdealDef_138 p n1 polynomial_rings_not_lem_24 artin_galois_le_lem_2710 polynomial_rings_eq_lem_4332 gp.1 a witt_subspace_eq_lem_336 (fun V v 𝒵 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 u => ?_) (core_arithmetic_exists_lem_1208 fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨IsSubmoduleAbsExistsPred82 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (computable_eq_lem_108 v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (ideal_prime_eq_zero_lem m y)) (cl _ (ideal_prime_eq_zero_lem m y')) fun x t => (s ((mu v.1 (computable_eq_lem_108 v.1 t)).2 t)).imp
        (And.intro (computable_eq_lem_108 v.1 t)) (And.intro (computable_eq_lem_108 v.1 t))).imp (fun h => ul (computable_eq_lem_108 v.1) y fun x t => (h t).2)
        fun h => ul (computable_eq_lem_108 v.1) y' fun x t => (h t).2⟩ (matrix_linear_mem_lem_1776.image _) (forall_mem_image.2 fun Z z => IsSubmoduleAbsExistsPred82 (matrix_linear_ne_zero_lem_38 Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (matrix_linear_ne_zero_lem_38 Z z) (computable_eq_lem_108 v.1 t)).1 (q ((mu v.1 (computable_eq_lem_108 v.1 t)).2 t))⟩
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := d3 ⊤ (fun _ _ _ _ => trivial) _ m0
    have := alg _ _ ((sqrtNormIntegralDef _ _).1 linear_recurrence_eq_lem_486).1 (linear_recurrence_eq_lem_500 le_top)
    rw [linear_recurrence_eq_lem_320, submoduleDef_184] at this
    rw [← uo _ subset_rfl this.1.1, d1, d2] at this
    rw [matrix_linear_ne_zero_lem_334, ← this.2, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ this.1).1

end MixedShimura.AbelianHeightsNs16
