import Proofs.MvPolynomial.MvpolyMatrixComplex98
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091 aux_sym_9078.aux_sym_6091.aux_sym_5800 Metric
open aux_sym_9078.aux_sym_3096 (auxDef_10730 aux_sym_1568 aux_lem_9595 eq_of_alg_hom_lem_170 aux_injective_lem_138)

theorem aux_lem_31761 {R A κ : Type} [CommRing R] [CommRing A] (j : R →+* A) {x : κ → A} (hx : ∀ k, j.IsIntegralElem (x k))
    {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : A} (e : p.eval₂ (aeval x).toRingHom a = 0) :
    j.IsIntegralElem a := by
  letI := j.toAlgebra
  refine isIntegral_trans (A := integralClosure R A) a ⟨p.map (aeval fun k => ⟨x k, hx k⟩).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e]
  exact congrArg (p.eval₂ · a) (ringHom_ext' (RingHom.ext_int _ _) fun c => by simp)

theorem aux_sym_5353 (aux_sym_2373 : aux_sym_9078.mvpolyIdealComplexDef_48) (hP1 : aux_sym_9078.F.aux_sym_918) (hX : AuxStruct23.complexContinuousNormDef_2) {D : AuxStruct54} {C : D.AuxNs171} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : AuxStruct7 C m}
    {g : AuxStruct92} {Λ : aux_sym_899 C ζ m₀ l Y'} {R : aux_sym_7730 D g} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (aux_sym_4230 g n m)} {Γ : Subgroup (aux_sym_5458 g)} (G : aux_sym_9917 Λ L)
    (hU : ∀ j a, G.U j a ∈ aux_sym_4464 T) (aux_sym_5928 : AuxNs2555 I ζ T ξ Y J R 𝒮 Γ) (aux_sym_2720 : ∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, complexDef_312 I G T ξ R (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : L ≃ₐ[AuxNs187 T] L) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, complexDef_312 I G T ξ R (fun a => G.j (s a)) p := by
  classical
  obtain ⟨hT, hξ⟩ := aux_sym_5928.bas
  let x : Fin m ⊕ Bool × Λ.A → L := Sum.elim ξ fun k => G.U k.1 k.2
  let f : AuxNs473 g (Fin m) → Fin m ⊕ Bool × Λ.A → ℂ := fun q => Sum.elim q.2 fun k => Λ.U I.c₀ (R.pt k.1 q.1) k.2
  have hx : ∀ k, x k ∈ aux_sym_4464 T := Sum.forall.2 ⟨hξ, fun k => hU _ _⟩
  let cls : Γ → Bool → Λ.G := fun γ b => Λ.ι (R.ρ b γ)
  have h_step_22216 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (aux_sym_5466 γ.1 p.2) = f (aux_sym_5466 δ.1 p.2) := fun γ δ e p hp =>
    funext (Sum.forall.2 ⟨fun _ => rfl, fun k => congrFun ((aux_eq_lem_15893 aux_sym_5928 hp γ k.1).trans ((congrArg (Λ.aux_sym_8248 ·⁻¹ _)
      (congrFun e k.1)).trans (aux_eq_lem_15893 aux_sym_5928 hp δ k.1).symm)) k.2⟩)
  have aux_sym_398 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvpolyComplexDef_27 (mvpolyOptionDef J))) =
      eval (aux_sym_4323 w) (mvpolyComplexDef_27 (mvpolyOptionDef J)) := fun w => eval_rename _ _ _
  have h_step_19795 : ∀ w : Option (Fin n) → ℂ, aux_sym_4323 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (iff_of_complex_option_lem_2.2 fun _ => rfl).symm
  let φ' : aux_sym_4464 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (aux_sym_4464 T).subtype
  have aux_sym_6589 : ∀ a ∈ aux_sym_4464 T, val φ' a = G.j (s a) := fun a ha => aux_lem_9595 φ' ha
  obtain ⟨q, hq, e⟩ := aux_lem_29297 aux_sym_2373 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvpolyComplexDef_27 (mvpolyOptionDef J)))
    {a | ∃ q, (aux_sym_4323 a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := aux_sym_5928.aux_sym_5928.2.1.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_step_19795], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [aux_sym_398]; exact (aux_sym_5928.aux_sym_5928.1.mem _ hq).1)
    (fun aux_sym_6643 h0 => by
      rw [aux_sym_398] at h0
      obtain ⟨r, hr, 𝓑, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5928.aux_sym_5928.1.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (aux_sym_5466 (Function.invFun cls c).1 (t (aux_sym_4323 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ aux_sym_3389, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (aux_sym_8407 t ht).2 (aux_sym_4323 w) (dist_mem_of_complex_lem_5 hr hw)
        have hm' := fun w hw => aux_sym_5928.aux_sym_5928.1.aux_sym_940 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (aux_sym_4323 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (aux_sym_4323 w)) w :=
          ((aux_sym_8407 t ht).1 _ (dist_mem_of_complex_lem_5 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => aux_sym_5466 (Function.invFun cls c).1 (t (aux_sym_4323 w))) w :=
          (DifferentiableAt.comp (g := auxDef_2809 (Function.invFun cls c).1) (f := fun w => (t (aux_sym_4323 w)).1) w
            ((aux_sym_298.aux_sym_4079 g _).2 _ (aux_mem_lem_406 aux_sym_5928 (hm w hw))).1.differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) w
            (complex_analytic_lem_78 hX R (aux_mem_lem_406 aux_sym_5928 (hm' w hw)) Λ ((aux_sym_5928.aux_sym_8060 _ (hm' w hw)).1.2 b).2.1 a).differentiableAt d2.fst
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := aux_sym_6691 _ hq (dist_mem_of_complex_lem_5 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = aux_sym_5466 γ (t (aux_sym_4323 a.1)) from e']
        exact h_step_22216 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (aux_sym_4323 a.1, t (aux_sym_4323 a.1)) ((aux_sym_8407 t ht).2 _ (dist_mem_of_complex_lem_5 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, aux_sym_8753, u4⟩, hφ⟩ := aux_sym_2720 _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (iff_of_complex_option_lem_2.1 (rfl : aux_sym_4323 a.1 = aux_sym_4323 a.1) i).trans (iff_of_complex_option_lem_2.1 u1 i).symm
      · exact Sum.forall.2 ⟨aux_sym_8753, fun k => (u4 _ _).symm⟩)
    φ' (fun b hb => by rw [aux_sym_6589 b (aux_mem_lem_1384 hb), hs b hb])
    (by
      have e1 : (eval (aux_sym_4323 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (aux_sym_1037 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aux_sym_4323, aux_sym_1037, aux_sym_6589 _ (aux_sym_1568 T i), eq_of_alg_hom_lem_170]
      rw [aux_sym_398]
      have h_step_35628 : J ≠ 0 := fun h_step_35628 => aux_sym_5928.nd.1 (by rw [h_step_35628]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_step_35628 ?_
      refine aux_injective_lem_138 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (MvPolynomial.X 0 * J)).symm.trans h0)
  exact ⟨_, hq, congrArg aux_sym_4323 (funext fun i => aux_sym_6589 _ (aux_sym_1568 T i)), fun i => (congrFun e (.inl i)).symm.trans (aux_sym_6589 _ (hξ i)),
    fun j a => (aux_sym_6589 _ (hU j a)).symm.trans (congrFun e (.inr (j, a)))⟩

theorem aux_sym_6591 (hC : aux_sym_298.mvpolySubgroupComplexDef_6) (hX : AuxStruct23.complexContinuousNormDef_2) (hE : auxDef_10730) (aux_sym_2373 : aux_sym_9078.mvpolyIdealComplexDef_48) (hP1 : aux_sym_9078.F.aux_sym_918) : auxDef_12418 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ m₀ l Y' Λ aux_sym_5928 p₀ hp₀ hind => ?_⟩
  classical
  obtain ⟨hT, hξ⟩ := aux_sym_5928.bas
  haveI : Nontrivial (aux_sym_5800.aux_sym_10665 𝒮) := (aux_sym_6737 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (aux_sym_5800.aux_sym_10665 𝒮) := ⟨fun {a b} e =>
    let ⟨F, hF, aux_sym_8653⟩ := a.2
    let ⟨G, hG, h_step_37178⟩ := b.2
    (hC _ _ _ _ _ _ aux_sym_5928.aux_sym_5928.1 aux_sym_5928.aux_sym_5928.2.1.isPreconnected F G fun p k => ⟨hF p k, hG p k, (congrArg₂ (· * ·) (aux_sym_8653 ⟨p, k⟩)
      (h_step_37178 ⟨p, k⟩)).symm.trans (congrArg (aux_sym_6737 ⟨p, k⟩) e)⟩).imp (fun h => aux_sym_1821 fun p => (aux_sym_8653 p).trans (h p p.2))
        fun h => aux_sym_1821 fun p => (h_step_37178 p).trans (h p p.2)⟩
  haveI := NoZeroDivisors.to_isDomain (aux_sym_5800.aux_sym_10665 𝒮)
  let W : Fin (n + 1) → aux_sym_5800.aux_sym_10665 𝒮 := fun i => complexAnalyticDef_3 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let aux_sym_5827 : MvPolynomial (Fin (n + 1)) ℚ →+* aux_sym_5800.aux_sym_10665 𝒮 := eval₂Hom ((aux_sym_2745 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_step_26083 : ∀ p : 𝒮, (aux_sym_6737 p).comp aux_sym_5827 = aux_sym_5629 fun i => p.1.1 (finSuccEquiv n i) := fun p => aux_eq_lem_244 fun i => by
    rw [aux_eq_lem_2813, RingHom.comp_apply, eval₂Hom_X']; rfl
  have aux_sym_10936 : ∀ i, aux_sym_5827.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((aux_sym_2745 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact aux_sym_5827.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → aux_sym_5827.IsIntegralElem (aux_sym_2745 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map MvPolynomial.C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (aux_sym_5827.comp MvPolynomial.C) ((aux_sym_2745 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let aux_sym_6141 : Fin m → aux_sym_5800.aux_sym_10665 𝒮 := fun i => complexAnalyticDef_3 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, aux_sym_5827.IsIntegralElem (aux_sym_6141 i) := fun i => by
    obtain ⟨q, hq, e⟩ := aux_iff_lem_106.1 (hξ i)
    refine ⟨q, hq, aux_sym_1821 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := aux_sym_5928.aux_sym_8060 p p.2
    rw [Polynomial.hom_eval₂, h_step_26083, map_zero, ← funext (iff_of_complex_option_lem_2.1 e1), show aux_sym_6737 p (aux_sym_6141 i) = val φ (ξ i) from e2 i]
    exact aux_sym_8601 φ (hξ i) e
  let U : Bool → Λ.A → aux_sym_5800.aux_sym_10665 𝒮 := fun b a => complexAnalyticDef_3 (fun p => Λ.U I.c₀ (R.pt b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) (complex_analytic_lem_78 hX R (aux_mem_lem_406 aux_sym_5928 hp) Λ ((aux_sym_5928.aux_sym_8060 p hp).1.2 b).2.1 a)
      (analyticAt_fst.comp analyticAt_snd)
  have iU : ∀ b a, aux_sym_5827.IsIntegralElem (U b a) := fun b a => by
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := Λ.small I.c₀
    refine aux_lem_31761 aux_sym_5827 (fun c => iX (I.u b c)) aux_sym_1323.1 (aux_sym_1821 fun p => ?_)
    obtain ⟨a1, a2, a3⟩ := (aux_sym_5928.aux_sym_8060 p p.2).1.2 b
    rw [Polynomial.hom_eval₂, map_zero, ← aux_sym_1492 _ a1 a2 a]
    exact congrArg (q.eval₂ · _) (ringHom_ext' (RingHom.ext_int _ _) fun c =>
      (congrArg (aux_sym_6737 p) (aeval_X (fun c => aux_sym_6141 (I.u b c)) c)).trans ((a3 c).trans (aeval_X _ c).symm))
  obtain ⟨h_step_31185, φ₀, e1, e2⟩ := aux_sym_5928.aux_sym_8060 p₀ hp₀
  have h_step_5858 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := aux_lem_20466 hT φ₀ (by rw [funext (iff_of_complex_option_lem_2.1 e1)]; exact h_step_5858)
  have h_step_23378 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (aux_sym_1568 T i)).trans (iff_of_complex_option_lem_2.1 e1 i)
  have h_step_18486 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := aux_lem_26030 hE hT.1 aux_sym_5827 (aux_sym_6737 ⟨p₀, hp₀⟩) j (by
    rw [h_step_26083]; exact aux_eq_lem_244 fun i => by rw [aux_eq_lem_2813, RingHom.comp_apply, aux_eq_lem_2813, h_step_23378])
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : aux_sym_9917 Λ L := ⟨V, j, (R.pt · p₀.2.1)⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, complexDef_312 I G T ξ R (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (aux_sym_6737 ⟨p, hp⟩)
    exact ⟨ψ, ⟨iff_of_complex_option_lem_2.2 fun i => hψ _ (aux_sym_10936 i) _ (h_step_23378 i), fun i => (hψ _ (iX i) _ (h_step_18486 i)).symm,
      fun b a => hψ _ (iU b a) _ (v2 b a)⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, v2⟩, ⟨iff_of_complex_option_lem_2.2 h_step_23378, fun i => (h_step_18486 i).symm, v2⟩, fun p hp => (h3 p hp).imp fun _ => And.left,
    fun p hp e => ?_, aux_sym_5353 aux_sym_2373 hP1 hX G v1 aux_sym_5928 h3⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_step_18486]; exact h_step_31185
  · obtain ⟨ψ, ⟨u1, aux_sym_8753, aux_sym_10939⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := aux_lem_20466 hT ψ (by rw [funext (iff_of_complex_option_lem_2.1 u1), e]; exact h_step_5858)
    obtain ⟨s, hs⟩ := aux_eq_lem_4319 hT j j' fun i => by rw [hj' _ (aux_sym_1568 T i), iff_of_complex_option_lem_2.1 u1 i, e, h_step_23378]
    have k : ∀ a ∈ aux_sym_4464 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (aux_mem_lem_1384 h)).trans (ha a h)),
      iff_of_complex_option_lem_2.2 fun i => (k _ (aux_sym_1568 T i)).trans (iff_of_complex_option_lem_2.1 u1 i), fun i => (aux_sym_8753 i).trans (k _ (hξ i)).symm,
      fun b a => (k _ (v1 b a)).trans (aux_sym_10939 b a)⟩

end aux_sym_6671.H.E
