import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq
import Proofs.ArtinGalois.OptimalSubvarietiesMatrixLinearEq
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.KCoreArithmeticNs2824

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.H.MatrixLinearNs1412
open Matrix PureShimura PureShimuraBounds.K PureShimuraBounds.K.P
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60 IsArtinGaloisEqPred1512 ArtinGaloisNs818 ExplicitInequalities IsPolynomialRingsExistsPred280 artinGaloisDef_1422 MatrixLinearNs44)
open MatrixLinearNs2372 (ConvexMeasureNs1122 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 dim)

theorem mvpoly_poly_eq_lem {P κ ι : Type} [Fintype κ] [Countable ι] {X W : Set P} {θ : P → κ → ℂ} {𝒯} (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298)
    (m : MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯) (w : MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) W) (C : ι → Set P) {d : ℕ}
    (h : ∀ p ∈ W, ∃ i, p ∈ C i ∧ MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) (C i) ∧ dim X (polynomial_rings_iff_lem_218 θ) (C i) ≤ d) : ∃ i, W ⊆ C i ∧ dim X (polynomial_rings_iff_lem_218 θ) (C i) ≤ d := by
  choose! s hs using fun i (c : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) (C i)) => ((linear_recurrence_eq_lem_320 _ _ X θ).1 _ c).1
  obtain ⟨p, a, b⟩ := (p2 _ _ X θ 𝒯 m).1 W (⋃ i, (Subfield.closure (s i : Set ℂ) : Set ℂ)) w (Set.countable_iUnion fun i =>
    Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))))
  obtain ⟨i, c, d, e⟩ := h p a
  obtain ⟨T, t, o⟩ := hs i d
  refine ⟨i, fun z y => o.ge ⟨(b y).1, fun f u => (b y).2 f ?_ ((o.le c).2 f u)⟩, e⟩
  obtain ⟨k, Q, h1, h2, h3⟩ := t u
  exact ⟨k, Q, h1, fun m => Set.mem_iUnion.2 ⟨i, h2 m⟩, h3⟩
theorem matrixLinearDef_1292 {F S} (N : ExplicitInequalities F S) {D E : PolynomialRingsNs280} {M R : ℕ} (d : ArtinGaloisNs818 D R) (d' : ArtinGaloisNs818 E R) (l : PureShimuraBounds.ConvexMeasureSitesNs M R) (c : Fin D.n → Fin E.n)
    (h : ∀ x y : IsPolynomialRingsEqPred490 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (c a)) = ad D.L ℚ (fun a => x (c a)) *ᵥ fun a => y (c a))
    (m : ∀ z ∈ E.X, (fun a => z (c a)) ∈ D.X) : IsArtinGaloisEqPred1512 (F R) (IsPolynomialRingsExistsPred280 E.X ((S.C E).θ 3) fun z => (S.C D).θ M fun a => z (c a)) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if c a = k then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ z, α *ᵥ z = fun a => z (c a) := fun z => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ z, submoduleMatrixMatrixDef_2 α *ᵥ z + 0 = fun a => z (c a) := fun z => funext fun a => by
    simp [e, submoduleMatrixMatrixDef_2, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have p : 1 ≤ R := le_trans (by decide) d.1
  have := N.matrixLinearDef_1292 E D α 0 3 M R d' d ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩ l (fun a k => by
      rw [e]; split_ifs
      exacts [PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (c := 1) (Int.ofNat_le.2 p) p, PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 p]) (fun _ => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 p)
    ⟨fun x => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, h], ⟨by simp [ad],
      Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => by
        rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨fun _ _ _ z => by rw [(Submodule.mem_bot ℚ).1 z, mulVec_zero]; exact zero_mem _,
          zero_mem _⟩ : D.submoduleDef_14 0 ≤ ⊥) u), mulVec_zero]⟩, fun z u => k' z ▸ m z u⟩
  simpa only [k'] using this
theorem lift {s : PureShimuraBounds.K.Sc} {β : Type} [MatrixLinearNs44 ℂ β] {C : β → Prop} (h : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 4) C) (c : PureShimuraBounds.diff_deriv_eq_lem ℂ β ≤ s.convex_measure_le_lem_54 9) (α : Type) [MatrixLinearNs44 ℂ α] (f : α → β)
    (j : ℕ) [PolynomialRingsNs782 ℂ s f j] : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ a => C (f a)) (max 9 j + 1) := CoreArithmeticNs2824.comp (S := fun _ => C) ⟨c, matrix_linear_eq_lem_5486 h s.up⟩ α f j
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cone_2 {s : PureShimuraBounds.K.Sc} [ArtinGaloisNs1484 artinGaloisDef_1422 s] {κ inf_place_fld_8 μ ν ν' : Type} [Fintype κ] [Fintype inf_place_fld_8] [Fintype μ] [Fintype ν] [Fintype ν']
    [CoreArithmeticNs1070 s (Fintype.card κ) 4] [CoreArithmeticNs1070 s (Fintype.card inf_place_fld_8) 4] [CoreArithmeticNs1070 s (Fintype.card μ) 4] [CoreArithmeticNs1070 s (Fintype.card ν) 4] [CoreArithmeticNs1070 s (Fintype.card ν') 4]
    {C : (κ → ℂ) → Prop} {Q : (ν → ℂ) → Prop} {G₁ : (ν → ℂ) × (ν' → ℂ) → Prop} {G₂ : (ν → ℂ) × (μ → ℂ) → Prop}
    {G : (inf_place_fld_8 → ℂ) × (ν' → ℂ) → Prop} (ι : inf_place_fld_8 → κ) (c : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 4) C) (q : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 4) Q) (g₁ : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 4) G₁) (g₂ : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 4) G₂)
    (g : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 4) G) : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 40) fun z : κ × μ → ℂ =>
      ∃ u v w b, C u ∧ Q w ∧ G₁ (w, b) ∧ G₂ (w, v) ∧ G (u ∘ ι, b) ∧ ∀ i, z i = u i.1 * v i.2 := by
  have c := lift c (absDef s _ _)
  have q := lift q (absDef s _ _)
  have g₁ := lift g₁ (absDef s _ _)
  have g₂ := lift g₂ (absDef s _ _)
  have g := lift g (absDef s _ _)
  exact polynomial_rings_mem_lem_620 s 40

open MixedShimura MixedShimura.CoreArithmeticNs3622 PureShimura.MatrixLinearNs806.CoreArithmeticNs170
theorem matrix_linear_dvd_lem_16 (a : CoreArithmeticStruct268) (xs : CoreArithmeticStruct38) (lp : MatrixLinearNs806.IsMatrixLinearIffPred88) : IsCoreArithmeticEqPred2408 := by
  rintro cmp con core_arithmetic_eq_lem_23888 schemes_curves_prop_of_mvpoly_poly_lem_68 polynomial_rings_eq_lem_5372 F S matrixLinearDef_936 N matrix_linear_prop_lem_2200 core_arithmetic_eq_lem_10090 tgt g M lv ⟨r, 𝔲, 𝒟, B⟩ - R ⟨⟨scheme_eq_lem_284, -⟩, polynomialRingsDef_692⟩ l x ad sz
  dsimp only at scheme_eq_lem_284 polynomialRingsDef_692 l x ad sz ⊢
  have abelian_heights_eq_lem_2914 : 3 ∣ M := lv.core_arithmetic_le_lem_20 three_pos (le_trans (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 8 _))
  have submodule_iff_lem_122 : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1
  have matrixDef_32 : g ≤ R := le_self_add.trans scheme_eq_lem_284.2
  have CombinatoricsGraphNs392 : PureShimuraBounds.ConvexMeasureSitesNs M R := ⟨lv.1, abelian_heights_eq_lem_2914, submodule_iff_lem_122⟩
  have matrix_linear_eq_lem_4104 := ((S.C B.D).base M lv.1 abelian_heights_eq_lem_2914).1
  have polynomial_rings_eq_lem_3516 := ((S.C B.E).base 3 three_pos dvd_rfl).1
  have lm := core_arithmetic_eq_lem_23888 g M (lv.mono (by omega) le_rfl) r B _ _ _ matrix_linear_eq_lem_4104
  obtain ⟨U, core_arithmetic_ne_zero_lem_572, abs_exists_lem_394, deriv_norm_integral_le_lem_2, H⟩ := tgt g r B R l x polynomialRingsDef_692 scheme_eq_lem_284.2 ad sz
  obtain ⟨G, derivSumDef_2, hG⟩ := core_arithmetic_eq_lem_10090 g B.CoreArithmeticNs3580 B.ρ B.π B.sum_prod_eq_lem_184 M R lv scheme_eq_lem_284.1 matrixDef_32 polynomialRingsDef_692.2.1 polynomialRingsDef_692.2.2.2
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := lm.mod
  have n1 := a.G.f.val_fld_2810 _ _ _ (a.G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1
  have norm_sum_eq_lem_28 : ∀ {k}, ConvexMeasureNs1540 k x → ArtinGaloisNs1668 k x := fun h => ⟨(((a.l.val_fld_3830 g r).2.2 _ h.1.1).2.2.1 _ h.1).1, PureShimura.L.abelian_heights_eq_lem_404 h.2⟩
  have coreArithmeticDef_1054 : MatrixLinearNs806.ConvexMeasureGenNs B.E 3 (PureShimura.abelian_heights_le_lem_94 (B.E.core_arithmetic_eq_of_matrix_lem_476 3) (B.E.submoduleAbsDef U (B.IsMatrixLinearLePred x))) := (xs.polynomial_rings_eq_lem_776 _ _ _ _ _ three_pos dvd_rfl polynomial_rings_eq_lem_3516 _).1
    (xs.alg _ _ _ _ _ three_pos dvd_rfl polynomial_rings_eq_lem_3516 U _ (PureShimura.L.abelian_heights_eq_lem_404 core_arithmetic_ne_zero_lem_572.2)).1.1
  have core_arithmetic_eq_lem_17984 : ∀ {P : Type} {X W : Set P} {𝓕}, MatrixLinearNs2372.F.Closed2 X 𝓕 W → W ⊆ X := fun ⟨_, _, e⟩ => e ▸ Set.sep_subset _ _
  have πX : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, B.π (OptimalSubvarieties.tau_2 T) ∈ B.CoreArithmeticNs3580.X := fun T h => B.sum_prod_eq_lem_184.2.2.2.2.1.1 h.2
  have combinatorics_graph_mem_lem_228 : ∀ z ∈ B.X r, B.IsMatrixLinearLePred z ∈ B.E.X := fun z h => (B.card_prod_le_lem_40.2.1 _ _).2 ⟨πX _ h.1, h.2⟩
  have h_eq_hyp_9278 : submoduleAbsDef l x ⊆ B.X r := fun z h => ⟨h.1.1, ((B.card_prod_le_lem_40.2.1 _ _).1 h.2.1).2⟩
  have core_arithmetic_le_lem_4728 : ∀ z ∈ B.X r, z ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef (l.1, ⊤) x) ↔ z.1 ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef l.1 x.1) := fun z h =>
    ⟨fun ⟨γ, u, _, _, w, v, e⟩ => ⟨γ, u, w.1, v.1, congrArg Prod.fst e⟩, fun ⟨γ, u, T, v, e⟩ =>
      ⟨γ, u, 1, one_mem _, (T, z.2), ⟨v, combinatorics_graph_mem_lem_228 (T, z.2) ⟨v.1, h.2⟩, PureShimura.L.matrix_linear_mem_lem_2534⟩, Prod.ext e (artin_galois_eq_lem_8122 _).symm⟩⟩
  have abelianHeightsDef_244 := n1.1 _ _ (lm.alg (l.1, ⊤) x (norm_sum_eq_lem_28 ⟨ad.1, ad.2.1, fun _ _ _ _ => trivial, PureShimura.L.matrix_linear_mem_lem_2534⟩)).1.1
    ((((polynomial_rings_eq_lem_5372 g M lv r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ matrix_linear_eq_lem_4104).2.1 ⊤).1 _).1 (schemes_curves_prop_of_mvpoly_poly_lem_68 g M lv r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ matrix_linear_eq_lem_4104 _ coreArithmeticDef_1054)).1
  have IsAbsEqZeroPred22 := lm.alg l x (norm_sum_eq_lem_28 ad)
  have cn : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, ∀ t : ℂ, t ≠ 0 → ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 T)) ((t • OptimalSubvarieties.co M T) ∘ fun c => (none, c)) := fun T h t t0 =>
    ⟨t, t0, funext fun c => congrArg (t * ·) (((a.b.hB1 g r).1 T h).2.2.2 M (none, c)).2⟩
  let s := coreArithmeticDef_1832 matrixLinearDef_936 polynomialRingsDef_692.1.1
  have u0 : R ≤ F R := s.up (i := 0) (j := 1)
  have u1 : F R ≤ s.convex_measure_le_lem_54 4 := s.up (i := 1)
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_1832 matrixLinearDef_936 polynomialRingsDef_692.1.1
  have : PureShimuraBounds.K.CoreArithmeticNs1070 s g 0 := ⟨matrixDef_32⟩
  have : PureShimuraBounds.K.CoreArithmeticNs1070 s r 0 := ⟨le_add_self.trans scheme_eq_lem_284.2⟩
  have : PureShimuraBounds.K.CoreArithmeticNs1070 s M 0 := ⟨submodule_iff_lem_122⟩
  have linear_recurrence_eq_lem_486 : PureShimuraBounds.K.CoreArithmeticNs1070 s (Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M)) 4 := ⟨absDef s _ _⟩
  have linear_recurrence_eq_lem_500 : PureShimuraBounds.K.CoreArithmeticNs1070 s (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)) 4 := ⟨absDef s _ _⟩
  have linear_recurrence_eq_lem_320 := fun D M' (d : ArtinGaloisNs818 D R) (v : PureShimuraBounds.ConvexMeasureSitesNs M' R) =>
    (⟨(Fintype.card_fin _).trans_le ((N.nm D M' R d v).r.trans u1)⟩ : PureShimuraBounds.K.CoreArithmeticNs1070 s (Fintype.card (Fin ((S.C D).r M'))) 4)
  have := linear_recurrence_eq_lem_320 _ _ polynomialRingsDef_692.1 CombinatoricsGraphNs392
  have := linear_recurrence_eq_lem_320 _ _ polynomialRingsDef_692.2.1 CombinatoricsGraphNs392
  have := linear_recurrence_eq_lem_320 _ 3 polynomialRingsDef_692.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) polynomialRingsDef_692.1.1⟩
  have g1 := matrixLinearDef_1292 N polynomialRingsDef_692.2.1 polynomialRingsDef_692.2.2.1 CombinatoricsGraphNs392 (fun i => B.e (.inl i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 B.e x
    obtain ⟨y, y', rfl⟩ := abs_exists_lem_418 B.e y
    simp only [B.card_prod_le_lem_40.1, abs_eq_lem_874, matrix_linear_eq_lem_8066]) fun z m => by
      obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 B.e z
      simpa only [matrix_linear_eq_lem_8066] using ((B.card_prod_le_lem_40.2.1 _ _).1 m).1
  have g2 := matrixLinearDef_1292 N polynomialRingsDef_692.1 polynomialRingsDef_692.2.2.1 CombinatoricsGraphNs392 (fun i => B.e (.inr i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 B.e x
    obtain ⟨y, y', rfl⟩ := abs_exists_lem_418 B.e y
    simp only [B.card_prod_le_lem_40.1, abs_eq_lem_874, matrix_linear_exists_lem_1056]) fun z m => by
      obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 B.e z
      simpa only [matrix_linear_exists_lem_1056] using ((B.card_prod_le_lem_40.2.1 _ _).1 m).2
  have detDef_12 := cone_2 (s := s) (fun c => (none, c)) (matrix_linear_eq_lem_5486 (con g M lv r R scheme_eq_lem_284 _ _ ad.1 sz.1) (core_arithmetic_le_lem_2526 matrixLinearDef_936 (n := 4) (by omega) R))
    (matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_2200 B.E (F R) ⟨s.abs_lt_lem_418 1, ⟨polynomialRingsDef_692.2.2.1.2.1.1.trans u0, fun i j k => (polynomialRingsDef_692.2.2.1.2.1.2 i j k).trans (Int.ofNat_le.2 u0)⟩,
      fun j => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 (polynomialRingsDef_692.2.2.1.2.2 j) u0⟩ U _ core_arithmetic_ne_zero_lem_572.2 deriv_norm_integral_le_lem_2) (s.up (i := 2))) (matrix_linear_eq_lem_5486 g1 u1) (matrix_linear_eq_lem_5486 g2 u1) (matrix_linear_eq_lem_5486 derivSumDef_2 u1)
  refine matrix_linear_eq_lem_5486 (cmp _ _ _ _ 𝒯 (s.convex_measure_le_lem_54 40) _ _ mvpolyPolyDef_182 (s.abs_lt_lem_418 40) (absDef s _ _) abelianHeightsDef_244 ⟨⟨IsAbsEqZeroPred22.1, fun z h => ?_⟩, fun W ⟨w, h_step_hyp_28614⟩ coreArithmeticDef_610 => ?_⟩
    ((congrArg (IsArtinGaloisEqPred1512 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr detDef_12)) ((matrixLinearDef_936.le _).trans ((s.computable_eq_lem_30 40).ge.trans (s.up (j := 99))))
  · have val_fld_6270 := core_arithmetic_eq_lem_17984 IsAbsEqZeroPred22.1.1 h
    obtain ⟨γ, u, δ, v, w, m, e⟩ := h
    exact OptimalSubvarieties.N.witt_subspace_mem_lem_272 abelianHeightsDef_244 ⟨artin_galois_mem_lem_1248 ⟨m.1, m.2.1, PureShimura.L.matrix_linear_mem_lem_2534⟩, h_eq_hyp_9278 m, 1, one_mem _, _, (abs_exists_lem_394.ge m).2, (artin_galois_eq_lem_8122 _).symm⟩ val_fld_6270
      ((lm.sep w (h_eq_hyp_9278 m) z val_fld_6270).2 ⟨γ, u, δ, v, w, rfl, e⟩)
  · have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) := Subtype.countable
    have : Countable (CoreArithmeticNs1920 B.E.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (matrixLinearDef_768 B.E.n) := Units.val_injective.countable
    obtain ⟨i, cont_eq_lem_72, le⟩ := mvpoly_poly_eq_lem a.G.f.val_fld_3504 a.G.f.val_fld_1230 mvpolyPolyDef_182 w (fun i : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.E.n => CoreArithmeticNs3622.abelian_heights_le_lem_94 M {w ∈ B.X r |
        w.1 ∈ MatrixLinearNs2372.arithmeticAction i.1.1 '' OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ B.IsMatrixLinearLePred w ∈ arithmeticAction i.2 '' B.E.submoduleAbsDef U (B.IsMatrixLinearLePred x)}) (d := finrankDef_12 l x) fun p h => by
      obtain ⟨core_arithmetic_le_lem_1694, mvpolyPolyIdealDef_20, η, hη, y, hy, e⟩ := h_step_hyp_28614 h
      obtain ⟨γ, hγ, T, hT, e'⟩ := (core_arithmetic_le_lem_4728 p mvpolyPolyIdealDef_20).1 core_arithmetic_le_lem_1694
      obtain ⟨k, matrix_eq_lem_630, le, core_arithmetic_eq_lem_20546⟩ := H γ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l hγ) η hη p mvpolyPolyIdealDef_20 ⟨T, hT, e'.symm⟩ ⟨y, hy, e.symm⟩
      have := lm.alg k p matrix_eq_lem_630
      rw [core_arithmetic_eq_lem_20546] at this
      exact ⟨(γ, η), artin_galois_mem_lem_1248 ⟨mvpolyPolyIdealDef_20, ⟨T, hT, e'.symm⟩, y, hy, e.symm⟩, this.1.1, this.2.trans_le le⟩
    by_contra nn
    exact ((n1.2.2.2.2 _ IsAbsEqZeroPred22.1).2 W w ⟨coreArithmeticDef_610, nn⟩).not_ge ((n1.2.2.2.1 _ _ cont_eq_lem_72).trans (le.trans IsAbsEqZeroPred22.2.ge))
  · rintro ⟨p, ⟨core_arithmetic_le_lem_1694, mvpolyPolyIdealDef_20, polynomial_rings_eq_lem_2716⟩, t, t0, rfl⟩
    exact ⟨t • OptimalSubvarieties.co M p.1, (S.C B.D).θ M p.2, (S.C B.E).θ 3 (B.IsMatrixLinearLePred p), (S.C B.CoreArithmeticNs3580).θ M (B.π (OptimalSubvarieties.tau_2 p.1)),
      ⟨p.1, (core_arithmetic_le_lem_4728 p mvpolyPolyIdealDef_20).1 core_arithmetic_le_lem_1694, t, t0, rfl⟩, ⟨_, polynomial_rings_eq_lem_2716, 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨B.IsMatrixLinearLePred p, combinatorics_graph_mem_lem_228 p mvpolyPolyIdealDef_20, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, IsMatrixLinearLePred, matrix_linear_eq_lem_8066]⟩,
      ⟨B.IsMatrixLinearLePred p, combinatorics_graph_mem_lem_228 p mvpolyPolyIdealDef_20, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, IsMatrixLinearLePred, matrix_linear_exists_lem_1056]⟩,
      (hG _ mvpolyPolyIdealDef_20.1.2 _ (πX _ mvpolyPolyIdealDef_20.1) _ _ (cn _ mvpolyPolyIdealDef_20.1 t t0) ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 ⟨1, one_mem _, _, rfl, (artin_galois_eq_lem_8122 _).symm⟩,
      fun i => (mul_assoc _ _ _).symm⟩
  rintro ⟨_, v, w, b, ⟨T, hT, t, t0, rfl⟩, ⟨y, polynomial_rings_eq_lem_2716, t', t1, p0⟩, ⟨core_arithmetic_le_lem_1694, m1, s1, s1', n1, h_le_hyp_5534, e1⟩, ⟨y2, log_sum_prod_exists_lem, s2, s2', polynomial_rings_not_lem_24, h_step_hyp_49700, e2⟩, hg, hz⟩
  have h_mem_hyp_4126 : T ∈ OptimalSubvarieties.absDef_574 g r := let ⟨_, u, _, v, e⟩ := hT; e ▸ OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) v.1
  obtain ⟨y, y', rfl⟩ := abs_exists_lem_418 B.e y
  obtain ⟨l1, sqrtNormIntegralDef, -⟩ := lp _ _ _ _ B.card_prod_le_lem_40
  have k : ∀ z ∈ B.E.X, ∀ c : ℂ, c ≠ 0 → w = c • (S.C B.E).θ 3 z →
      ∃ α ∈ B.CoreArithmeticNs3580.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, z = MatrixLinearNs806.card_abs_prod_le_lem B.e (arithmeticAction α y) (arithmeticAction β y') := fun z m c c0 e => by
    obtain ⟨η, u, rfl⟩ := (polynomial_rings_eq_lem_3516.sep _ (core_arithmetic_eq_lem_17984 coreArithmeticDef_1054.1 polynomial_rings_eq_lem_2716) z m).1 ⟨c⁻¹ * t', mul_ne_zero (inv_ne_zero c0) t1, by
      rw [mul_smul, eq_inv_smul_iff₀ c0, ← e, p0]⟩
    obtain ⟨α, u1, β, core_arithmetic_eq_lem_20322, e⟩ := (l1 3 η dvd_rfl).1 u
    exact ⟨α, u1, β, core_arithmetic_eq_lem_20322, polynomial_rings_eq_lem_1488 e⟩
  obtain ⟨α, a1, _, -, rfl⟩ := k core_arithmetic_le_lem_1694 m1 s1 n1 (congrArg Prod.fst e1 :)
  obtain ⟨_, -, β, a2, rfl⟩ := k y2 log_sum_prod_exists_lem s2 polynomial_rings_not_lem_24 (congrArg Prod.fst e2 :)
  simp only [matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056, Prod.mk.injEq] at e1 e2
  obtain ⟨c, a3, _, rfl, matrix_linear_eq_lem_9940⟩ := (hG _ h_mem_hyp_4126.2 _ ((B.card_prod_le_lem_40.2.1 _ _).1 m1).1 _ _ (cn T h_mem_hyp_4126 t t0) ⟨s1', h_le_hyp_5534, e1.2⟩).1 hg
  obtain ⟨η, matrix_linear_eq_lem_662⟩ := sqrtNormIntegralDef (c⁻¹ * α) β
  have mvpolyPolyIdealDef_20 : (T, arithmeticAction β y') ∈ B.X r := ⟨h_mem_hyp_4126, ((B.card_prod_le_lem_40.2.1 _ _).1 log_sum_prod_exists_lem).2⟩
  refine ⟨_, ⟨(core_arithmetic_le_lem_4728 _ mvpolyPolyIdealDef_20).2 hT, mvpolyPolyIdealDef_20, coreArithmeticDef_1054.2.le ⟨η, (l1 3 η dvd_rfl).2 ⟨_, mul_mem (inv_mem (core_arithmetic_le_lem_6248 xs.lv _ abelian_heights_eq_lem_2914 a3)) a1, β, a2, matrix_linear_eq_lem_662⟩, _, polynomial_rings_eq_lem_2716, ?_⟩⟩,
    t * s2', mul_ne_zero t0 h_step_hyp_49700, funext fun i => ?_⟩
  · rw [polynomial_rings_eq_lem_1488 matrix_linear_eq_lem_662, artin_galois_eq_lem_1064, matrix_linear_eq_lem_9940, ← artin_galois_eq_lem_1064, inv_mul_cancel, artin_galois_eq_lem_8122]; rfl
  · simp only [hz, e2.2, artin_galois_exists_lem_240, Pi.smul_apply, smul_eq_mul]; ring

end MixedShimuraBounds.H.MatrixLinearNs1412
