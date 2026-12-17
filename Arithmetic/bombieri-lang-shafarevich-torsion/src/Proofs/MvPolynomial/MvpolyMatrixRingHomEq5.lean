import Proofs.MvPolynomial.MvpolyPolyIdealMem2
import Proofs.MvPolynomial.MvpolyPolyMatrix46

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5800
open aux_sym_9078.aux_sym_3096 MvPolynomial Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809)

theorem aux_sym_10662 (hL : AuxNs459) {g : ℕ} (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : aux_sym_345 (γ * δ).1 = aux_sym_345 γ.1 * aux_sym_345 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem of_zmod_lem_158 {g N : ℕ} {γ δ : aux_sym_5458 g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : AuxNs1940 N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem dist_mem_of_complex_lem_5 {n : ℕ} {w aux_sym_6643 : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball aux_sym_6643 r) :
    aux_sym_4323 w ∈ ball (aux_sym_4323 aux_sym_6643) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem aux_lem_18037 (aux_sym_2373 : mvpolyIdealComplexDef_48) (hP1 : F.aux_sym_918) (aux_sym_5952 : aux_sym_5475.aux_sym_8014) (hA : auxDef_3082) (h_step_24139 : auxDef_8036) (hL : AuxNs459) : auxDef_4493 := by
  intro g M m n h_step_55136 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU aux_sym_5928 hl ok aux_sym_2720 s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := h_step_55136; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × AuxStruct24 g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : AuxNs473 (g + g) (Fin m) → Fin m ⊕ Bool × AuxStruct24 g → ℂ := fun q =>
    Sum.elim q.2 fun k => aux_decl_215 l c₀ (sym (auxDef_10143 k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ aux_sym_4464 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (auxDef_10143 b p.2.1) ∈ aux_sym_5808 g ∧ aux_sym_9136 M (sym (auxDef_10143 b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, aux_sym_6438, -⟩ := (aux_sym_5928.aux_sym_8060 p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, aux_sym_6438⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (auxDef_10143 b (aux_sym_5466 γ.1 p.2).1) = aux_sym_47 (ρ b γ).1 (sym (auxDef_10143 b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(aux_sym_5928.aux_sym_2144 γ p hp).1, (aux_sym_5928.aux_sym_2144 γ p hp).2]
  let cls : Γ → Bool → AuxNs196 g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have h_step_22216 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (aux_sym_5466 γ.1 p.2) = f (aux_sym_5466 δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, aux_sym_5466]
    · have hp' := hτ b _ (aux_sym_5928.aux_sym_5928.aux_sym_940 δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := h_step_24139 g M h_step_55136 c₀ (ρ b (γ * δ⁻¹)) (aux_sym_5928.st b _).1 (aux_sym_5928.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact of_zmod_lem_158 (congrFun e b))
      have h3 : sym (auxDef_10143 b (aux_sym_5466 γ.1 p.2).1) = aux_sym_47 (ρ b (γ * δ⁻¹)).1 (sym (auxDef_10143 b (aux_sym_5466 δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← aux_sym_10662 hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show aux_decl_215 l c₀ (sym (auxDef_10143 b (aux_sym_5466 γ.1 p.2).1)) a = aux_decl_215 l c₀ (sym (auxDef_10143 b (aux_sym_5466 δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have aux_sym_398 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvpolyComplexDef_27 (mvpolyOptionDef J))) =
      eval (aux_sym_4323 w) (mvpolyComplexDef_27 (mvpolyOptionDef J)) := fun w => eval_rename _ _ _
  have h_step_19795 : ∀ w : Option (Fin n) → ℂ, aux_sym_4323 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (iff_of_complex_option_lem_2.2 fun _ => rfl).symm
  let φ' : aux_sym_4464 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (aux_sym_4464 T).subtype
  have aux_sym_6589 : ∀ a ∈ aux_sym_4464 T, val φ' a = G.j (s a) := fun a ha => aux_lem_9595 φ' ha
  obtain ⟨q, hq, e⟩ := aux_lem_29297 aux_sym_2373 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvpolyComplexDef_27 (mvpolyOptionDef J)))
    {a | ∃ q, (aux_sym_4323 a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := aux_sym_5928.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_step_19795], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [aux_sym_398]; exact (aux_sym_5928.aux_sym_5928.mem _ hq).1)
    (fun aux_sym_6643 h0 => by
      rw [aux_sym_398] at h0
      obtain ⟨r, hr, 𝓑, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5928.aux_sym_5928.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (aux_sym_5466 (Function.invFun cls c).1 (t (aux_sym_4323 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ aux_sym_3389, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (aux_sym_8407 t ht).2 (aux_sym_4323 w) (dist_mem_of_complex_lem_5 hr hw)
        have hm' := fun w hw => aux_sym_5928.aux_sym_5928.aux_sym_940 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (aux_sym_4323 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (aux_sym_4323 w)) w :=
          ((aux_sym_8407 t ht).1 _ (dist_mem_of_complex_lem_5 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => aux_sym_5466 (Function.invFun cls c).1 (t (aux_sym_4323 w))) w :=
          (DifferentiableAt.comp (g := auxDef_2809 (Function.invFun cls c).1) (f := fun w => (t (aux_sym_4323 w)).1) w
            (((aux_sym_5952 _).2.2 _).1 _ (aux_sym_5928.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : AuxNs473 (g + g) (Fin m) => aux_decl_215 l c₀ (sym (auxDef_10143 b q.1)) a) w
            (complex_analytic_lem_49 hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := aux_sym_6691 _ hq (dist_mem_of_complex_lem_5 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = aux_sym_5466 γ (t (aux_sym_4323 a.1)) from e']
        exact h_step_22216 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (aux_sym_4323 a.1, t (aux_sym_4323 a.1)) ((aux_sym_8407 t ht).2 _ (dist_mem_of_complex_lem_5 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, aux_sym_8753, -, u4⟩, hφ⟩ := aux_sym_2720 _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (iff_of_complex_option_lem_2.1 (rfl : aux_sym_4323 a.1 = aux_sym_4323 a.1) i).trans (iff_of_complex_option_lem_2.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [aux_sym_8753 i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [aux_sym_6589 b (aux_mem_lem_1384 hb), hs b hb])
    (by
      have e1 : (eval (aux_sym_4323 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (aux_sym_1037 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aux_sym_4323, aux_sym_1037, aux_sym_6589 _ (aux_sym_1568 T i), eq_of_alg_hom_lem_170]
      rw [aux_sym_398]
      have h_step_35628 : J ≠ 0 := fun h_step_35628 => aux_sym_5928.nd (by rw [h_step_35628]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_step_35628 ?_
      refine aux_injective_lem_138 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact aux_lem_30028 (by omega) k)
  refine ⟨_, hq, congrArg aux_sym_4323 (funext fun i => aux_sym_6589 _ (aux_sym_1568 T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (aux_sym_6589 _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (aux_sym_6589 _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (aux_sym_6589 _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end aux_sym_9078.aux_sym_6091.aux_sym_5800
