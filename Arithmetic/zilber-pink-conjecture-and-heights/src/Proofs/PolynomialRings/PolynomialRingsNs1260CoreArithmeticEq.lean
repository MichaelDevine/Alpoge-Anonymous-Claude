import Proofs.PolynomialRings.PolynomialRingsNs1260PolynomialRingsMem
import Proofs.PolynomialRings.PolynomialRingsNs1260CombinatoricsGraphNs1064

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260
open MatrixLinearNs2372.CurveReduction MvPolynomial Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36)

theorem core_arithmetic_eq_lem_24950 (hL : ArtinGaloisNs94) {g : ℕ} (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : combinatoricsGraphDef_32 (γ * δ).1 = combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem polynomial_rings_prop_of_zmod_lem {g N : ℕ} {γ δ : IsMultiplicativeSpectrumPoint g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : TensorLiouvilleNs68 N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem polynomial_rings_mem_lem_282 {n : ℕ} {w polynomial_rings_lt_lem_158 : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball polynomial_rings_lt_lem_158 r) :
    mvpolyPolyDef_574 w ∈ ball (mvpolyPolyDef_574 polynomial_rings_lt_lem_158) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem polynomial_rings_lt_lem_146 (val_fld_1272 : MvpolyPolyIdealStruct116) (hP1 : F.PolynomialRingsNs244) (matrix_eq_zero_lem_168 : MatrixLinearNs1428.CoreArithmeticNs2978) (hA : IsAnalyticEqPred) (h_step_hyp_27288 : IsPolynomialRingsExistsPred286) (hL : ArtinGaloisNs94) : MatrixLinearStruct122 := by
  intro g M m n h_step_hyp_62280 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU polynomial_rings_iff_lem_290 hl ok mvpoly_poly_submodule_exists_lem_6 s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := h_step_hyp_62280; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × ArtinGaloisFramesNs g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : TensorLiouvilleUltraNs (g + g) (Fin m) → Fin m ⊕ Bool × ArtinGaloisFramesNs g → ℂ := fun q =>
    Sum.elim q.2 fun k => subsetEqualIndicator l c₀ (sym (complexAnalyticDef_116 k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ mvpolyPolyDef_588 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (complexAnalyticDef_116 b p.2.1) ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_116 b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := (polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, polynomial_rings_le_lem_1128⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (complexAnalyticDef_116 b (IsAbsEqPred26 γ.1 p.2).1) = arithmeticAction (ρ b γ).1 (sym (complexAnalyticDef_116 b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(polynomial_rings_iff_lem_290.zmod_eq_lem_226 γ p hp).1, (polynomial_rings_iff_lem_290.zmod_eq_lem_226 γ p hp).2]
  let cls : Γ → Bool → AbelianHeightsNs14 g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have h_mem_hyp_1784 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (IsAbsEqPred26 γ.1 p.2) = f (IsAbsEqPred26 δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, IsAbsEqPred26]
    · have hp' := hτ b _ (polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := h_step_hyp_27288 g M h_step_hyp_62280 c₀ (ρ b (γ * δ⁻¹)) (polynomial_rings_iff_lem_290.st b _).1 (polynomial_rings_iff_lem_290.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact polynomial_rings_prop_of_zmod_lem (congrFun e b))
      have h3 : sym (complexAnalyticDef_116 b (IsAbsEqPred26 γ.1 p.2).1) = arithmeticAction (ρ b (γ * δ⁻¹)).1 (sym (complexAnalyticDef_116 b (IsAbsEqPred26 δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← core_arithmetic_eq_lem_24950 hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show subsetEqualIndicator l c₀ (sym (complexAnalyticDef_116 b (IsAbsEqPred26 γ.1 p.2).1)) a = subsetEqualIndicator l c₀ (sym (complexAnalyticDef_116 b (IsAbsEqPred26 δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J))) =
      eval (mvpolyPolyDef_574 w) (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) := fun w => eval_rename _ _ _
  have h_step_hyp_22396 : ∀ w : Option (Fin n) → ℂ, mvpolyPolyDef_574 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (polynomial_rings_iff_lem_436.2 fun _ => rfl).symm
  let φ' : mvpolyPolyDef_588 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (mvpolyPolyDef_588 T).subtype
  have core_arithmetic_eq_lem_15176 : ∀ a ∈ mvpolyPolyDef_588 T, val φ' a = G.j (s a) := fun a ha => artin_galois_eq_lem_2930 φ' ha
  obtain ⟨q, hq, e⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_976 val_fld_1272 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)))
    {a | ∃ q, (mvpolyPolyDef_574 a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := polynomial_rings_iff_lem_290.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_step_hyp_22396], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact (polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.mem _ hq).1)
    (fun polynomial_rings_lt_lem_158 h0 => by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h0
      obtain ⟨r, hr, 𝓑, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (IsAbsEqPred26 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ matrix_linear_eq_lem_4104, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (mvpoly_poly_eq_lem_1986 t ht).2 (mvpolyPolyDef_574 w) (polynomial_rings_mem_lem_282 hr hw)
        have hm' := fun w hw => polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (mvpolyPolyDef_574 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (mvpolyPolyDef_574 w)) w :=
          ((mvpoly_poly_eq_lem_1986 t ht).1 _ (polynomial_rings_mem_lem_282 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => IsAbsEqPred26 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w))) w :=
          (DifferentiableAt.comp (g := complexAnalyticDef_36 (Function.invFun cls c).1) (f := fun w => (t (mvpolyPolyDef_574 w)).1) w
            (((matrix_eq_zero_lem_168 _).2.2 _).1 _ (polynomial_rings_iff_lem_290.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : TensorLiouvilleUltraNs (g + g) (Fin m) => subsetEqualIndicator l c₀ (sym (complexAnalyticDef_116 b q.1)) a) w
            (polynomial_rings_eq_lem_2368 hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := polynomial_rings_eq_lem_4406 _ hq (polynomial_rings_mem_lem_282 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = IsAbsEqPred26 γ (t (mvpolyPolyDef_574 a.1)) from e']
        exact h_mem_hyp_1784 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (mvpolyPolyDef_574 a.1, t (mvpolyPolyDef_574 a.1)) ((mvpoly_poly_eq_lem_1986 t ht).2 _ (polynomial_rings_mem_lem_282 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, core_arithmetic_eq_lem_20322, -, u4⟩, hφ⟩ := mvpoly_poly_submodule_exists_lem_6 _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (polynomial_rings_iff_lem_436.1 (rfl : mvpolyPolyDef_574 a.1 = mvpolyPolyDef_574 a.1) i).trans (polynomial_rings_iff_lem_436.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [core_arithmetic_eq_lem_20322 i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [core_arithmetic_eq_lem_15176 b (polynomial_rings_mem_lem_336 hb), hs b hb])
    (by
      have e1 : (eval (mvpolyPolyDef_574 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (mvpolyPolyDef_146 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyDef_574, mvpolyPolyDef_146, core_arithmetic_eq_lem_15176 _ (artin_galois_mem_lem_198 T i), artin_galois_eq_lem_5568]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      have h_lt_hyp_1466 : J ≠ 0 := fun h_lt_hyp_1466 => polynomial_rings_iff_lem_290.nd (by rw [h_lt_hyp_1466]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_lt_hyp_1466 ?_
      refine inj_eq_lem_172 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact polynomial_rings_eq_lem_6696 (by omega) k)
  refine ⟨_, hq, congrArg mvpolyPolyDef_574 (funext fun i => core_arithmetic_eq_lem_15176 _ (artin_galois_mem_lem_198 T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (core_arithmetic_eq_lem_15176 _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (core_arithmetic_eq_lem_15176 _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (core_arithmetic_eq_lem_15176 _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260
