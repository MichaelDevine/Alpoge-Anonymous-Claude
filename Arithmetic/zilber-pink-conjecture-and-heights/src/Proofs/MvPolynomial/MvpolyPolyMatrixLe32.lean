import Proofs.MvPolynomial.MvpolyMatrixComplex98
import Proofs.MvPolynomial.MvpolyPolyMatrixEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.R (aux_iff_lem_1464 mem_of_ring_hom_complex_lem_14 tendsto_nhds_exists_lem_4 tendsto_nhds_lem_211 aux_decl_1015 eventually_filter_mem_lem_5)
variable {D : AuxStruct54} {C : D.AuxNs171} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : AuxStruct7 C m} {g : AuxStruct92} {R : aux_sym_7730 D g}

theorem norm_prod_le_of_complex_lem_14 {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {T : Finset κ} (h : T ∈ 𝒯)
    (y : aux_sym_3583 D.n ℝ) {s : ℂ} (s0 : s ≠ 0) : ∏ c ∈ T, ‖s * θ y c‖ / ‖s • θ y‖ ≤ complexNormFinsetDef_15 D θ 𝒯 y := by
  simp only [norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
  exact Finset.single_le_sum (f := fun T => ∏ c ∈ T, ‖θ y c‖ / ‖θ y‖) (fun _ _ => by positivity) h

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (aux_sym_4230 g n m)} {Γ : Subgroup (aux_sym_5458 g)} (hX : AuxStruct23.complexContinuousNormDef_2) (h : AuxNs2555 I ζ T ξ Y J R S Γ) {r : ℝ} {y : Fin n → ℂ}
  {β : ℂ → AuxNs473 g (Fin m)} (B : AuxNs364 S r y β)
include h B

theorem aux_lem_20542 (i : Fin m) : aux_sym_9484 r y fun u => (β u).2 i := aux_iff_lem_1464.2
  ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => by
    obtain ⟨-, φ, a, b⟩ := h.aux_sym_8060 _ (B.2 u hu)
    rw [show aux_sym_7026 r y u = _ from a, show (β u).2 i = _ from b i]
    exact aux_sym_9078.aux_sym_3096.aux_iff_lem_386.2 fun O k k' => aux_sym_9078.aux_sym_3096.aux_iff_lem_386.1 (mem_of_ring_hom_complex_lem_14 φ (h.bas.2 i)) O
      (fun c => by simpa only [eq_of_complex_lem_1012] using k (finSuccEquiv n c)) k'⟩
include hX
theorem aux_lem_1617 (Λ : aux_sym_899 C ζ m₀ l Y') (j : Bool) (a : Λ.A) : aux_sym_9484 r y fun u => Λ.U I.c₀ (R.pt j (β u).1) a := by
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := Λ.small I.c₀
  have k := fun u hu => (h.aux_sym_8060 _ (B.2 u hu)).1.2 j
  exact aux_iff_lem_1464.2 ⟨fun u hu => AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt j v) a) (complex_analytic_lem_78 hX R (aux_mem_lem_406 h (B.2 u hu)) Λ
    (k u hu).2.1 a) (analyticAt_fst.comp (B.1 u hu)), fun u hu => aux_sym_9078.aux_sym_3096.mem_of_poly_coeff_lem_13 (aux_sym_1323.1.map (aux_sym_1037 _)) (fun c => by
      rw [Polynomial.coeff_map]
      exact aux_sym_9078.aux_sym_3096.aux_sym_8037 _ (fun c => (k u hu).2.2 c ▸ (aux_iff_lem_1464.1 (aux_lem_20542 h B _)).2 u hu) _)
    ((Polynomial.eval_map _ _).trans (aux_sym_1492 _ (k u hu).1 (k u hu).2.1 a))⟩
theorem complex_tendsto_lem_6 {j : Bool} {b : aux_sym_3583 D.n ℝ} (hb : AuxNs6770 D (fun u => R.pt j (β u).1) b) {f : aux_sym_3583 D.n ℝ → ℂ} (hf : f ∈ D.aux_sym_4913) :
    Tendsto (fun t : ℝ => f (R.pt j (β (t * Complex.I)).1)) atTop (𝓝 (f b)) :=
  (((hX D).2.1 f hf.1).1 b hb.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hb.2, (aux_decl_1015.eventually eventually_filter_mem_lem_5).mono fun _ u =>
    ((h.aux_sym_8060 _ (B.2 _ u)).1.2 j).1⟩)
omit h B

theorem aux_decl_25 (aux_sym_2765 : aux_sym_9774) (pu : aux_sym_9078.aux_sym_6091.complexDef_549) : AuxNs5132 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ X Y J g R 𝒮 Γ r y k β aux_sym_5201 M ⟨⟨T₀, hT, A, _, aux_sym_2105, h1⟩, h2, h3⟩ h P i =>
    ⟨aux_lem_20542 h (P.aux_sym_1028 i) _, fun ⟨s, hs, hz⟩ => ?_⟩⟩
  choose a ha using fun j => tendsto_nhds_exists_lem_4 pu (aux_lem_20542 h (P.aux_sym_1028 i) j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_nhds_lem_211 hz hs)
  have pt := (aux_decl_1015.eventually eventually_filter_mem_lem_5).mono fun x u => h.aux_sym_8060 _ ((P.aux_sym_1028 i).2 _ u)
  have aux_sym_5026 : ∀ f f' : MvPolynomial (Fin m) ℤ, aeval ξ f = aeval ξ f' → aeval a f = aeval a f' := fun f f' e =>
    have c : ∀ f : MvPolynomial (Fin m) ℤ, Continuous fun x : Fin m → ℂ => aeval x f := fun f =>
      (continuous_eval (map (algebraMap ℤ ℂ) f)).congr fun _ => eval_map _ _ _
    tendsto_nhds_unique_of_eventuallyEq (((c f).tendsto a).comp (tendsto_pi_nhds.2 ha))
      (((c f').tendsto a).comp (tendsto_pi_nhds.2 ha)) (pt.mono fun x ⟨_, φ, _, b⟩ => by
        have := congrArg (val φ) e
        rwa [aux_sym_9078.aux_sym_3096.aux_sym_10227 φ h.bas.2, aux_sym_9078.aux_sym_3096.aux_sym_10227 φ h.bas.2, ← funext b] at this)
  have r1 : ∀ j b, AuxNs6770 D (fun u => R.pt j (β i u).1) b → C.θ 3 b I.c₀ ≠ 0 ∧ aux_sym_138 (C.θ 3) I.c₀ b = a ∘ I.u j := fun j b hb => by
    have e : ∀ c, C.θ 3 b c = a (I.u j c) * C.θ 3 b I.c₀ := fun c => tendsto_nhds_unique_of_eventuallyEq
      (complex_tendsto_lem_6 hX h (P.aux_sym_1028 i) hb ((aux_sym_151 C).aux_sym_5811 c)) ((ha _).mul (complex_tendsto_lem_6 hX h (P.aux_sym_1028 i) hb ((aux_sym_151 C).aux_sym_5811 _)))
      (pt.mono fun t u => (div_eq_iff (u.1.2 j).2.1).1 ((u.1.2 j).2.2 c).symm)
    have z : C.θ 3 b I.c₀ ≠ 0 := fun z => (aux_sym_151 C).model.ne b hb.1 (funext fun c => (e c).trans (z ▸ mul_zero _))
    exact ⟨z, funext fun c => (div_eq_iff z).2 (e c)⟩
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · obtain ⟨c, hc⟩ := aux_sym_2765 D C
    have : ∀ j, ∃ b, AuxNs6770 D (fun u => R.pt j (β i u).1) b := fun j => P.lim i j (P.aux_sym_6435 i j (by
      have e := aux_sym_5026 (.X (I.χ j) * ∏ c ∈ T₀, .X (I.u j c)) 1 (by simpa [aux_sym_2105 t] using h1 j)
      have n0 : ∀ c ∈ T₀, 0 < ‖a (I.u j c)‖ ∧ 0 < ‖a ∘ I.u j‖ := fun c b =>
        have := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (show a (I.χ j) *
          ∏ c ∈ T₀, a (I.u j c) = 1 by simpa using e)) c b)
        ⟨this, this.trans_le (norm_le_pi_norm (a ∘ I.u j) c)⟩
      have p := Finset.prod_pos fun c b => div_pos (n0 c b).1 (n0 c b).2
      refine ⟨_, ((pt.and ((tendsto_finset_prod T₀ fun c b => (ha (I.u j c)).norm.div (tendsto_pi_nhds.2 fun c =>
        ha (I.u j c)).norm (n0 c b).2.ne').eventually_const_le (half_lt_self p))).mono fun x ⟨u, w⟩ => hc _ (u.1.2 j).1 _
          (abs_nonneg (Real.log _)) ((Real.exp_le_exp.2 (neg_abs_le _)).trans ((Real.exp_log (half_pos p)).trans_le
            (w.trans (le_of_eq_of_le ?_ (norm_prod_le_of_complex_lem_14 hT _ (inv_ne_zero (u.1.2 j).2.1))))))).frequently⟩
      have e := fun c => ((u.1.2 j).2.2 c).trans (div_eq_inv_mul _ _)
      exact Finset.prod_congr rfl fun c _ => congrArg₂ (‖·‖ / ‖·‖) (e c) (funext e)))
    choose b hb using this
    obtain ⟨κ, e⟩ := aux_eq_lem_8349 (hb false).1 (hb true).1 (r1 _ _ (hb _)).1 (r1 _ _ (hb _)).1 ((r1 _ _ (hb _)).2.trans
      (.trans (funext fun c => by simpa [z0, sub_eq_zero] using (aux_sym_5026 (.X (I.u false c) - .X (I.u true c))
        (.X I.z * .X (I.ρ c)) (by simpa using (h2 t).2 c))) (r1 _ _ (hb _)).2.symm))
    exact ⟨κ, _, (r1 _ _ (hb _)).1, hb false, e ▸ hb true⟩
  obtain ⟨b, hb⟩ := P.lim i false e
  obtain ⟨T₁, a1, a2⟩ := (aux_sym_151 C).model.aux_sym_4076 b hb.1
  obtain ⟨c, a3, aux_sym_6438⟩ := Finset.prod_eq_zero_iff.1 (show ∏ c ∈ T₁, a (I.u false c) = 0 by
    simpa only [map_prod, map_mul, aeval_X, z0, zero_mul] using aux_sym_5026 (∏ c ∈ T₁, .X (I.u false c)) (.X I.z * .X (I.μ T₁))
      (by simpa using h3 t T₁ a1))
  exact div_ne_zero (Finset.prod_ne_zero_iff.1 a2 c a3) (r1 _ _ hb).1 ((congrFun (r1 _ _ hb).2 c).trans aux_sym_6438)

end aux_sym_6671.H.E
