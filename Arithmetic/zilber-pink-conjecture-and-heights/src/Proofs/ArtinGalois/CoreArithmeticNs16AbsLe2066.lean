import Mathlib
import Proofs.PolynomialRings.UMatrixLinear486
import Proofs.ArtinGalois.ATensorLiouville6
import Proofs.ArtinGalois.ArtinGaloisNs3128TensorLiouville6
import Proofs.CoreArithmetic.CoreArithmeticNs1418AbsExists
import Proofs.PolynomialRings.ArtinGaloisNs1714CombinatoricsGraphEq
import Proofs.MatrixLinear.ArtinGaloisNs1714MatrixLinearMem
import Proofs.ArtinGalois.ArtinGaloisNs1714MatrixLinearStruct10
import Proofs.ZetaLSeries.PureShimuraPolynomialRingsNs6
import Proofs.LinearRecurrence.PureShimuraSubmodule162
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.CoreArithmeticNs16
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial Finset CoreArithmeticNs1418.U.ArtinGaloisNs3128
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open ArtinGaloisNs298 (ArtinGaloisNs3186)

theorem abs_le_lem_2066 (k x : ℕ) : CoreArithmeticNs1418.absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, CoreArithmeticNs1418.artin_galois_eq_lem_8892, pow_add]
    have h1 : 2 ^ CoreArithmeticNs1418.absDef_436 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega

theorem artin_galois_le_lem_2550 (R : ℕ) : CoreArithmeticNs1418.E 1 R ≤ ack 6 R := by
  show CoreArithmeticNs1418.absDef_436 R R ≤ ack 6 R
  exact (abs_le_lem_2066 R R).trans ((ack_mono_right 4 (show R + R ≤ ack 2 R by rw [ack_two]; omega)).trans
    (ack_ack_lt_ack_max_add_two 4 2 R).le)

theorem artin_galois_eq_lem_3964 {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : CoreArithmeticNs1418.U.ArtinGaloisNs3128.IsMvpolyPolyExistsPred176 θ w ω W) : ArtinGaloisNs3186 θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, core_arithmetic_ne_zero_lem_70⟩, matrix_linear_le_lem_512⟩ := h c; ⟨P, p2, ⟨⟨k, linear_recurrence_eq_lem_486.trans (Nat.cast_le.1 p1), linear_recurrence_eq_lem_500⟩, core_arithmetic_ne_zero_lem_70⟩, matrix_linear_le_lem_512⟩

theorem artin_galois_le_of_mono_lem {f : ℕ → ℕ} (f1 : Monotone f) (artinGaloisDef_1418 : ∀ x, CoreArithmeticNs1418.E 1 x ≤ f x) :
    ∀ k y, (fun e => CoreArithmeticNs1418.E 1 (f e))^[k] y ≤ f^[2 * k] y := by
  intro k y
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (artinGaloisDef_1418 _).trans (f1 (f1 ih))

theorem artin_galois_eq_lem_4314 (hX : ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.X) : ArtinGaloisNs3128 := by
  rintro D C b f hb hr hd f1 linear_recurrence_eq_lem_96 core_arithmetic_ne_zero_lem_632 δ V ⟨𝒢, g1, hV⟩
  have hM : MatrixLinearNs2372.F.ArtinGaloisNs80 D.X (C.θ 3) (C.𝒯 3) := (C.base 3 (by norm_num) (by norm_num)).1.model
  have fx : CoreArithmeticNs1418.SchemesCurvesNs450 := CoreArithmeticNs1418.abs_exists_lem
  have hb' : CoreArithmeticNs1418.ContainsSpecialLinear b := hb
  have hn : Fintype.card (Fin (C.r 3)) ≤ b := by simpa using hr
  have hE := ArtinGaloisNs298.A.card_prop_lem_70 fx hM (hX D C) (Nat.add_le_add_right hn 2) (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono hd (Nat.le_add_right b 2))
  have mvpoly_poly_eq_lem_1986 : (b + 2) ^ ArtinGaloisNs298.A.IsCoreArithmeticLePred110 (Fintype.card (Fin (C.r 3))) + 1 ≤ CoreArithmeticNs1418.E 1 b :=
    CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hb' (CoreArithmeticNs1418.Le.add (CoreArithmeticNs1418.Le.pow (CoreArithmeticNs1418.Le.add (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14)
      (CoreArithmeticNs1418.Le.mul (CoreArithmeticNs1418.Le.pow .abelian_heights_le_lem_14 (CoreArithmeticNs1418.Le.mul (CoreArithmeticNs1418.Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14) (CoreArithmeticNs1418.Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14)))
        (CoreArithmeticNs1418.Le.pow (CoreArithmeticNs1418.Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14))) .abelian_heights_le_lem_14)
  generalize (b + 2) ^ ArtinGaloisNs298.A.IsCoreArithmeticLePred110 (Fintype.card (Fin (C.r 3))) = b₀ at hE mvpoly_poly_eq_lem_1986
  have e : Fin (C.r 3) ≃ Fin (C.r 3) := Equiv.refl _
  have hn' : C.r 3 ≤ b := hr
  have f2 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (linear_recurrence_eq_lem_96 x)
  have artinGaloisDef_1418 : ∀ x, CoreArithmeticNs1418.E 1 x ≤ f x := fun x => (artin_galois_le_lem_2550 x).trans (linear_recurrence_eq_lem_96 x)
  have x1 : δ + b ≤ CoreArithmeticNs1418.E 1 (δ + b) := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 (δ + b)
  have core_arithmetic_le_lem_5742 : b₀ + 1 ≤ CoreArithmeticNs1418.E 1 (δ + b) := mvpoly_poly_eq_lem_1986.trans (CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 (Nat.le_add_left b δ))
  have matrix_linear_eq_lem_4104 : 65536 ≤ b := hb
  generalize hx₀ : CoreArithmeticNs1418.E 1 (δ + b) = x₀ at x1 core_arithmetic_le_lem_5742
  have u := CoreArithmeticNs1418.U.ArtinGaloisNs3128.abelian_heights_le_lem_14 (n := C.r 3) hb' hn' f1 f2 (show b ≤ x₀ by omega)
  have sY : ∀ W, MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W → W ⊆ D.X := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun W (h : MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W) => CoreArithmeticNs1418.U.ArtinGaloisNs3128.cone_2 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d →
      (∀ W, MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin (C.r 3)) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, ArtinGaloisNs1714.ArtinGaloisNs2186 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W}, p < r → ∃ F ∈ Fs, F ∈ r :=
    fun {d p} G a1 a2 a3 polynomial_rings_le_lem_1128 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, polynomial_rings_le_lem_1128 W h l⟩⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := ArtinGaloisNs1714.polynomial_rings_eq_lem_3236 (ArtinGaloisNs1714.mvpoly_poly_coeff_exists_lem_8 ArtinGaloisNs1714.ArtinGaloisNs688 ArtinGaloisNs1714.SchemesCurvesNs494) (C.r 3) x₀ ⊤ f
    (q '' {W | MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 witt_subspace_eq_lem_336)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ex
      obtain ⟨τ, hτ⟩ := abelianHeightsDef_260.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := CoreArithmeticNs1418.U.ArtinGaloisNs3128.coreArithmeticDef_22 fx hM hE (show b₀ + 1 ≤ d by omega) e hp hR hτ (sY _ abelianHeightsDef_260 hτ) complexAnalyticDef_38.le
        (matrix_linear_ne_zero_lem_334 _ abelianHeightsDef_260)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩, ⟨σ, s1, s2⟩, witt_subspace_eq_lem_2272⟩ := core_arithmetic_ne_zero_lem_632 d V' v1 (artin_galois_eq_lem_3964 v3)
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k linear_recurrence_eq_lem_500).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (linear_recurrence_eq_lem_500.totalDegree_le.trans linear_recurrence_eq_lem_486)) (by omega) fun W h l => (matrix_linear_ne_zero_lem_334 W h Θ k linear_recurrence_eq_lem_500).2 ?_
        have c1 : W ⊆ V' := CoreArithmeticNs1418.U.ArtinGaloisNs3128.artin_galois_subset_of_mvpoly_poly_lem v1.1 h.1.1 fun Q k a b => (matrix_linear_ne_zero_lem_334 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine witt_subspace_eq_lem_2272 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (CoreArithmeticNs1418.U.ArtinGaloisNs3128.core_arithmetic_le_lem_5160 (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact (v2 P k linear_recurrence_eq_lem_500).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (linear_recurrence_eq_lem_500.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (matrix_linear_ne_zero_lem_334 W h P k linear_recurrence_eq_lem_500).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) W → MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) W' →
      CoreArithmeticNs1418.U.ArtinGaloisNs3128.ConvexMeasureNs74 (C.θ 3) e r W → CoreArithmeticNs1418.U.ArtinGaloisNs3128.ConvexMeasureNs74 (C.θ 3) e r W' → W = W' := fun a b c d =>
    (CoreArithmeticNs1418.U.ArtinGaloisNs3128.artin_galois_subset_of_mvpoly_poly_lem b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (CoreArithmeticNs1418.U.ArtinGaloisNs3128.artin_galois_subset_of_mvpoly_poly_lem a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W} := fun W h W' h' z =>
    eq h.1 h'.1 (matrix_linear_ne_zero_lem_334 W h) (z ▸ matrix_linear_ne_zero_lem_334 W' h')
  have core_arithmetic_eq_lem_20322 : x₀ ≤ (fun e => CoreArithmeticNs1418.E 1 (f e))^[b + 2] x₀ :=
    Function.monotone_iterate_of_id_le (f := fun e => CoreArithmeticNs1418.E 1 (f e))
    (fun e => (f2 e).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 _)) (Nat.zero_le (b + 2)) x₀
  have wittMvpolyPolyDef_84 : (fun e => CoreArithmeticNs1418.E 1 (f e))^[b + 2] x₀ ≤ f^[3 * b + 9] (δ + b) := by
    have h4 : x₀ ≤ f (δ + b) := by rw [← hx₀]; exact artinGaloisDef_1418 _
    refine ((artin_galois_le_of_mono_lem f1 artinGaloisDef_1418 (b + 2) x₀).trans ((f1.iterate _) h4)).trans ?_
    rw [← Function.iterate_succ_apply f]
    exact Function.monotone_iterate_of_id_le f2 (by omega) (δ + b)
  generalize h_step_hyp_61992 : (fun e => CoreArithmeticNs1418.E 1 (f e))^[b + 2] x₀ = ω at u core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  refine ⟨t1.of_finite_image inj, ?_, fun W h => ?_⟩
  · have := (inj.ncard_image.ge.trans t2).trans (u.trans wittMvpolyPolyDef_84)
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := CoreArithmeticNs1418.U.ArtinGaloisNs3128.coreArithmeticDef_22 fx hM hE (show b₀ + 1 ≤ ω by omega) e (witt_subspace_eq_lem_336 W h) (ArtinGaloisNs1714.R.artin_galois_prop_of_mvpoly_poly_lem_350
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_linear_le_lem_2088 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (matrix_linear_ne_zero_lem_334 W h)
  · exact absurd (a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (matrix_linear_ne_zero_lem_334 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := v3 c
    exact ⟨e', P, p1.trans (by exact_mod_cast wittMvpolyPolyDef_84), p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩

theorem artin_galois_prop_lem_978 (al : PureShimura.ArtinGaloisStruct436) (lv : PureShimura.F.CanonicalHeights) (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) :
    MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.X := by
  obtain ⟨B, -⟩ := C.base 3 (by norm_num) (by norm_num)
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef ⊤ D.y₀) = D.X := by
    refine Set.Subset.antisymm ?_ fun x h => PureShimura.WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ ⟨h, PureShimura.L.matrix_linear_mem_lem_2534⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact PureShimura.WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((lv D 3).1 γ).1 a).1 b.1
  have h := (al D 3 _ _ _ (by norm_num) (by norm_num) B ⊤ D.y₀
    (PureShimura.L.abelian_heights_eq_lem_404 ⟨x0, fun _ _ _ _ => trivial, PureShimura.L.matrix_linear_mem_lem_2534⟩)).1
  rwa [e] at h

theorem artin_galois_eq_lem_2628 (al : PureShimura.ArtinGaloisStruct436) (lv : PureShimura.F.CanonicalHeights) : ArtinGaloisNs3128 := artin_galois_eq_lem_4314 (artin_galois_prop_lem_978 al lv)

end PureShimuraBounds.U.CoreArithmeticNs16
