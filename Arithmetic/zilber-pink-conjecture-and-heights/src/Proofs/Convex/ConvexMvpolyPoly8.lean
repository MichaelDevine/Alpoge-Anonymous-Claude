import Proofs.Convex.ConvexMvpolyMatrix7

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_5475.P
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475

def AuxStruct114 (φ : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ AuxNs14, φ u ≤ C * Real.exp (C * u.im)

theorem exp_le_lem_27 {C C' t : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le h0

theorem of_complex_exp_lem_2 {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ AuxNs14, φ u ≤ C * Real.exp (C * u.im)) : AuxStruct114 φ :=
  ⟨|C|, abs_nonneg C, fun u hu => (h u hu).trans (exp_le_lem_27 (le_abs_self C) (abs_nonneg C) (le_of_lt hu))⟩

theorem AuxStruct114.mono {φ ψ : ℂ → ℝ} (h : AuxStruct114 ψ) (k : ∀ u ∈ AuxNs14, φ u ≤ ψ u) : AuxStruct114 φ :=
  let ⟨C, h0, h1⟩ := h
  ⟨C, h0, fun u hu => (k u hu).trans (h1 u hu)⟩

theorem aux_lem_4732 (c : ℝ) : AuxStruct114 fun _ => c :=
  ⟨|c|, abs_nonneg c, fun u hu => (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_exp (mul_nonneg (abs_nonneg c) (le_of_lt hu))))⟩

theorem AuxStruct114.add {φ ψ : ℂ → ℝ} (h : AuxStruct114 φ) (k : AuxStruct114 ψ) : AuxStruct114 fun u => φ u + ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, aux_sym_5270, aux_sym_5336⟩ := k
  refine ⟨C + D, add_nonneg h0 aux_sym_5270, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  have a : Real.exp (C * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  have b : Real.exp (D * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [h1 u hu, aux_sym_5336 u hu, mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b aux_sym_5270]

theorem AuxStruct114.mul {φ ψ : ℂ → ℝ} (h : AuxStruct114 φ) (k : AuxStruct114 ψ) (p : ∀ u, 0 ≤ ψ u) : AuxStruct114 fun u => φ u * ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, aux_sym_5270, aux_sym_5336⟩ := k
  have cd := mul_nonneg h0 aux_sym_5270
  refine ⟨C * D + C + D, by linarith, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  refine (mul_le_mul (h1 u hu) (aux_sym_5336 u hu) (p u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)

theorem sum_mem_of_finset_lem_66 {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℝ) (h : ∀ i, AuxStruct114 (φ i)) : AuxStruct114 fun u => ∑ i ∈ s, φ i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_4732 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem norm_eval_of_mvpoly_lem_2 {d : Type} [Fintype d] {a : ℂ → d → ℂ} (h : AuxStruct114 fun u => ‖a u‖) (R : MvPolynomial d ℂ) :
    AuxStruct114 fun u => ‖MvPolynomial.eval (a u) R‖ := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using aux_lem_4732 ‖c‖
  | add p q hp hq => exact (hp.add hq).mono fun u _ => by rw [map_add]; exact norm_add_le _ _
  | mul_X p i hp =>
    refine (hp.mul h fun _ => norm_nonneg _).mono fun u _ => ?_
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a u) i) (norm_nonneg _)

theorem aux_lem_11135 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (q : MvPolynomial d ℂ) (w : d → ℂ) (y : ℂ)
    (h0 : MvPolynomial.eval w (P.leadingCoeff * q) ≠ 0) (h : aux_sym_7206 P w y = 0) :
    ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) *
      (‖MvPolynomial.eval w q‖ * ‖MvPolynomial.eval w (P.leadingCoeff * q)‖⁻¹) + 1 := by
  rw [map_mul] at h0
  have aux_sym_7933 := left_ne_zero_of_mul h0
  have q0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
  have e1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) aux_sym_7933
  have e2 := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) aux_sym_7933
  have b := (Polynomial.IsRoot.norm_lt_cauchyBound (p := P.map (MvPolynomial.eval w))
    (Polynomial.leadingCoeff_ne_zero.1 (e1 ▸ aux_sym_7933)) h).le
  have s : (Finset.range P.natDegree).sup (fun i => ‖(P.map (MvPolynomial.eval w)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval w (P.coeff i)‖₊) (fun _ _ => zero_le) hi
  rw [Polynomial.cauchyBound, e1, e2] at b
  have aux_sym_6691 := b.trans (add_le_add (div_le_div_of_nonneg_right s zero_le) le_rfl)
  have aux_sym_5404 : ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) /
      ‖MvPolynomial.eval w P.leadingCoeff‖ + 1 := by simpa using NNReal.coe_le_coe.2 aux_sym_6691
  refine aux_sym_5404.trans_eq ?_
  rw [map_mul, norm_mul, mul_inv, mul_comm _ ‖MvPolynomial.eval w q‖⁻¹, mul_inv_cancel_left₀ q0, div_eq_mul_inv]

theorem aux_sym_196 : auxDef_692 := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.aux_sym_939
  have g1 : AuxStruct114 fun u => ‖(β u).1‖ := of_complex_exp_lem_2 fun u hu => (hC u hu).1
  have g2 : AuxStruct114 fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := of_complex_exp_lem_2 fun u hu => (hC u hu).2
  have aux_sym_8244 : ∀ j, AuxStruct114 fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((sum_mem_of_finset_lem_66 (Finset.range (Q.P j).natDegree) _ fun i => norm_eval_of_mvpoly_lem_2 g1 ((Q.P j).coeff i)).mul
      ((norm_eval_of_mvpoly_lem_2 g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (aux_lem_4732 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := aux_lem_11135 (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.aux_sym_5420 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := sum_mem_of_finset_lem_66 Finset.univ _ fun j : m => aux_sym_8244 (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := aux_sym_8244 (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem aux_sym_7554 : convexComplexDef := by
  intro κ _ D f ho hc hf u v hu aux_sym_6589 hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hn
  let l : ℂ → κ → ℂ := fun t => x + t • (y - x)
  have la : ∀ t, AnalyticAt ℂ l t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have aux_sym_7933 : l 0 = x := by simp [l]
  have l1 : l 1 = y := by simp [l]
  have pc : IsPreconnected (l ⁻¹' D) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    show l _ ∈ D
    rw [this]
    exact hc hs ht ha hb hab
  have ga : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' D) := fun t ht => (hf _ ht).comp (la t)
  have m0 : (0 : ℂ) ∈ l ⁻¹' D := by show l 0 ∈ D; rw [aux_sym_7933]; exact hx.1
  have m1 : (1 : ℂ) ∈ l ⁻¹' D := by show l 1 ∈ D; rw [l1]; exact hy.1
  have off : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → l t ∈ v → (l ⁻¹' u).indicator (f ∘ l) =ᶠ[𝓝 t] 0 := by
    intro t ht h0 htv
    filter_upwards [(la t).continuousAt.eventually (ho.mem_nhds ht), (ga t ht).continuousAt.eventually_ne h0,
      (la t).continuousAt.eventually (aux_sym_6589.mem_nhds htv)] with s a b c
    exact Set.indicator_of_notMem (fun k => hn ⟨l s, ⟨a, b⟩, k, c⟩) _
  have reg : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → AnalyticAt ℂ ((l ⁻¹' u).indicator (f ∘ l)) t := by
    intro t ht h0
    rcases hs ⟨ht, h0⟩ with k | k
    · refine (ga t ht).congr (((la t).continuousAt.eventually (hu.mem_nhds k)).mono fun s a => ?_)
      exact (Set.indicator_of_mem (show s ∈ l ⁻¹' u from a) _).symm
    · exact analyticAt_const.congr (off t ht h0 k).symm
  have aux_sym_4940 : AnalyticOnNhd ℂ ((l ⁻¹' u).indicator (f ∘ l)) (l ⁻¹' D) := by
    intro t ht
    by_cases h0 : f (l t) = 0
    swap
    · exact reg t ht h0
    rcases (ga t ht).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (aux_sym_7933 ▸ ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc ht k m0 : f x = 0) hx.2
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [k, ((la t).continuousAt.eventually (ho.mem_nhds ht)).filter_mono nhdsWithin_le_nhds]
        with s a b using (reg s b a).differentiableAt
    · have e : (l ⁻¹' u).indicator (f ∘ l) t = 0 := Set.indicator_apply_eq_zero.2 fun _ => h0
      rw [ContinuousAt, e]
      refine squeeze_zero_norm (fun s => norm_indicator_le_norm_self _ _) ?_
      have := (ga t ht).continuousAt.norm.tendsto
      rwa [show ‖(f ∘ l) t‖ = 0 from norm_eq_zero.2 h0] at this
  have := aux_sym_4940.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc m1
    (off 1 m1 (by rw [l1]; exact hy.2) (by rw [l1]; exact hyv)) m0
  rw [Set.indicator_of_mem (show (0 : ℂ) ∈ l ⁻¹' u by show l 0 ∈ u; rw [aux_sym_7933]; exact hxu)] at this
  exact hx.2 (aux_sym_7933 ▸ this : f x = 0)

theorem aux_sym_3622 : auxDef_3306 := by
  intro n0 _ G m _ U v1 C δ hδ hW hA hI
  let e := Fintype.equivFin (m ⊕ Option (aux_sym_6959 G × aux_sym_8611 G × aux_sym_8611 G))
  let X : complexDef_360 G → m ⊕ Option (aux_sym_6959 G × aux_sym_8611 G × aux_sym_8611 G) → ℂ := fun v =>
    Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ fun p => C.B p.1 v p.2.1 p.2.2
  have aux_sym_5687 : ∀ v, v ∈ C.W ↔ v ∈ U.Ω ∧ δ v ≠ 0 := fun v => by rw [hW]; rfl
  obtain ⟨x, hx⟩ : ∃ x : complexDef_360 G → Fin _ → ℂ, ∀ v k, x v (e k) = X v k :=
    ⟨fun v k => X v (e.symm k), fun v k => by simp⟩
  have hx1 : ∀ v j, x v (e (.inl j)) = U.x v j := fun v j => hx v _
  have st : ∀ γ ∈ U.Γ, ∀ v ∈ C.W, auxDef_2809 γ v ∈ C.W := fun γ hγ v aux_sym_6589 =>
    (aux_sym_5687 _).2 ⟨(U.aux_sym_940 γ hγ v (C.sub aux_sym_6589)).1, by rw [(hI γ hγ v aux_sym_6589).1]; exact ((aux_sym_5687 v).1 aux_sym_6589).2⟩
  let U' : AuxNs2909 G (Fin _) :=
    { Γ := U.Γ
      Ω := C.W
      x := x
      isOpen := C.isOpen
      aux_sym_8917 := fun γ hγ v aux_sym_6589 => U.aux_sym_8917 γ hγ v (C.sub aux_sym_6589)
      aux_sym_940 := fun γ hγ v aux_sym_6589 => ⟨st γ hγ v aux_sym_6589, funext fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx, X, (U.aux_sym_940 γ hγ v (C.sub aux_sym_6589)).2, (hI γ hγ v aux_sym_6589).1, (hI γ hγ v aux_sym_6589).2]⟩
      aux_sym_5420 := fun v aux_sym_6589 => AnalyticAt.pi fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx]
        rcases k with j | _ | p
        · exact analyticAt_pi_iff.1 (U.aux_sym_5420 v (C.sub aux_sym_6589)) j
        · exact (hδ v (C.sub aux_sym_6589)).inv ((aux_sym_5687 v).1 aux_sym_6589).2
        · exact C.complex_fld_8 p.1 p.2.1 p.2.2 v aux_sym_6589
      aux_sym_8220 := fun v aux_sym_6589 => ⟨fun p => e (.inl (C.f p)), by simpa only [hx1] using C.aux_sym_7565 v aux_sym_6589⟩
      proper := fun K hK => by
        obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (e (.inl j))) (by fun_prop))
        obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
        refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v aux_sym_6589 => (aux_sym_5687 v).2 ⟨a1 aux_sym_6589.1, fun k => ?_⟩,
          a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
            a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v aux_sym_6589 hk => ?_⟩
        · have : 1 ≤ M * ‖δ v‖ := aux_sym_6589.2
          rw [k, norm_zero, mul_zero] at this
          linarith
        · obtain ⟨γ, hγ, b⟩ := a3 v (C.sub aux_sym_6589) ⟨_, hk, funext fun j => hx1 v j⟩
          refine ⟨γ, hγ, b, ?_⟩
          show 1 ≤ M * ‖δ (auxDef_2809 γ v)‖
          have aux_sym_8407 := (norm_le_pi_norm (x v) (e (.inr none))).trans (hM _ hk)
          rw [hx] at aux_sym_8407
          have aux_sym_6691 : ‖δ v‖⁻¹ ≤ M := by simpa [X] using aux_sym_8407
          rw [(hI γ hγ v aux_sym_6589).1]
          exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ((aux_sym_5687 v).1 aux_sym_6589).2)).1 aux_sym_6691 }
  have hx2 : ∀ v j, U'.x v (e (.inl j)) = U.x v j := hx1
  let C' : AuxNs4271 U' v1 :=
    { aux_sym_5986 := C.aux_sym_5986
      μ := C.μ
      f := fun p => e (.inl (C.f p))
      W := C.W
      B := C.B
      complex_fld_14 := fun i j => (C.complex_fld_14 i j).mono C.sub
      aux_sym_2144 := fun γ hγ v aux_sym_6589 => C.aux_sym_2144 γ hγ v (C.sub aux_sym_6589)
      flag := fun v aux_sym_6589 => C.flag v (C.sub aux_sym_6589)
      isOpen := C.isOpen
      mem := C.mem
      sub := subset_rfl
      aux_sym_7565 := by simpa only [hx2] using C.aux_sym_7565
      complex_fld_19 := C.complex_fld_19
      ne := C.ne
      complex_fld_8 := C.complex_fld_8
      conn := by simpa only [hx2] using C.conn
      aux_sym_9447 := fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx2, show ∀ v, U'.x v (e k) = X v k from fun v => hx v k]
        rcases k with j | _ | p
        · exact C.aux_sym_9447 j
        · exact (n0 _ _ C.W _).2.2.2.1 δ hA fun v aux_sym_6589 => ((aux_sym_5687 v).1 aux_sym_6589).2
        · exact C.aux_sym_5550 p.1 p.2.1 p.2.2
      aux_sym_5550 := by simpa only [hx2] using C.aux_sym_5550 }
  exact ⟨_, U', C', fun j => e (.inl j), rfl, rfl, rfl, rfl, rfl, rfl, hx1,
    fun k i j => ⟨e (.inr (some (k, i, j))), fun v => (hx v (.inr (some (k, i, j)))).symm⟩⟩

theorem aux_sym_4867 : complexOptionDef_9 := by
  intro G m κ _ _ U δ ψ hδ hψ hI
  refine ⟨{
    Γ := U.Γ
    Ω := {v ∈ U.Ω | δ v ≠ 0}
    x := fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
    isOpen := hδ.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ne
    aux_sym_8917 := fun γ hγ v aux_sym_6589 => U.aux_sym_8917 γ hγ v aux_sym_6589.1
    aux_sym_940 := fun γ hγ v aux_sym_6589 => ⟨⟨(U.aux_sym_940 γ hγ v aux_sym_6589.1).1, by rw [(hI γ hγ v aux_sym_6589.1 aux_sym_6589.2).1]; exact aux_sym_6589.2⟩, by
      simp only [(U.aux_sym_940 γ hγ v aux_sym_6589.1).2, (hI γ hγ v aux_sym_6589.1 aux_sym_6589.2).1, (hI γ hγ v aux_sym_6589.1 aux_sym_6589.2).2]⟩
    aux_sym_5420 := fun v aux_sym_6589 => AnalyticAt.pi ?_
    aux_sym_8220 := fun v aux_sym_6589 => let ⟨f, hf⟩ := U.aux_sym_8220 v aux_sym_6589.1; ⟨fun p => .inl (f p), hf⟩
    proper := fun K hK => ?_ }, rfl, rfl, rfl⟩
  · rintro (j | _ | k)
    · exact analyticAt_pi_iff.1 (U.aux_sym_5420 v aux_sym_6589.1) j
    · exact (hδ v aux_sym_6589.1).inv aux_sym_6589.2
    · exact analyticAt_pi_iff.1 (hψ v aux_sym_6589) k
  · obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (.inl j)) (by fun_prop))
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v aux_sym_6589 => ⟨a1 aux_sym_6589.1, fun k => ?_⟩,
      a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
        a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v aux_sym_6589 hk => ?_⟩
    · have : 1 ≤ M * ‖δ v‖ := aux_sym_6589.2
      rw [k, norm_zero, mul_zero] at this
      linarith
    · obtain ⟨γ, hγ, b⟩ := a3 v aux_sym_6589.1 ⟨_, hk, rfl⟩
      refine ⟨γ, hγ, b, ?_⟩
      show 1 ≤ M * ‖δ (auxDef_2809 γ v)‖
      have aux_sym_6691 : ‖δ v‖⁻¹ ≤ M := by simpa using (norm_le_pi_norm _ (Sum.inr none)).trans (hM _ hk)
      rw [(hI γ hγ v aux_sym_6589.1 aux_sym_6589.2).1]
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 aux_sym_6589.2)).1 aux_sym_6691

theorem complex_analytic_of_mvpoly_lem_9 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {v : E}
    (h : AnalyticAt ℂ ξ v) (R : MvPolynomial d ℂ) : AnalyticAt ℂ (fun y => MvPolynomial.eval (ξ y) R) v :=
  (AnalyticOnNhd.eval_mvPolynomial R _ trivial).comp h

theorem complex_analytic_of_mvpoly_lem_7 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {φ : E → ℂ}
    {v : E} (h : AnalyticAt ℂ ξ v) (k : AnalyticAt ℂ φ v) (P : Polynomial (MvPolynomial d ℂ)) :
    AnalyticAt ℂ (fun y => aux_sym_7206 P (ξ y) (φ y)) v := by
  simp only [aux_sym_7206, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (complex_analytic_of_mvpoly_lem_9 h _).fun_mul (k.fun_pow i)

theorem of_complex_lem_46 {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} {φ : E → ℂ} (h : AuxNs1017 D ξ φ) (e : d' ≃ d) :
    AuxNs1017 D (fun w => ξ w ∘ e) φ := by
  obtain ⟨P, P0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename e.symm).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ e.symm.injective)).2 P0, fun w hw => ?_⟩
  rw [← hP w hw, aux_sym_7206, aux_sym_7206, Polynomial.map_map]
  congr 2
  ext <;> simp

theorem of_complex_lem_864 {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} (h : AuxNs5657 D ξ) (e : d' ≃ d) :
    AuxNs5657 D fun w => ξ w ∘ e := fun P hP =>
  MvPolynomial.rename_injective _ e.injective ((h _ fun w hw => by
    rw [MvPolynomial.eval_rename]; exact hP w hw).trans (map_zero _).symm)

theorem aux_eq_zero_lem_472 {d : Type} [Fintype d] {R : MvPolynomial d ℂ} {z : d → ℂ}
    (h : ∀ᶠ y in 𝓝 z, MvPolynomial.eval y R = 0) : R = 0 :=
  MvPolynomial.funext fun y => by
    rw [map_zero]
    exact (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ y)

theorem eq_zero_of_mvpoly_poly_lem_2 {d : Type} {P Q : Polynomial (MvPolynomial d ℂ)} {n : ℕ} (h : P ∣ Q ^ n) {w : d → ℂ} {y : ℂ}
    (k : aux_sym_7206 P w y = 0) : aux_sym_7206 Q w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun R => aux_sym_7206 R w y) hc
  simp only [aux_sym_7206, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul] at this k ⊢
  rw [k, zero_mul] at this
  exact eq_zero_of_pow_eq_zero this

section
variable {G : ℕ} {m : Type} [Fintype m] (U : AuxNs2909 G m)

theorem complex_analytic_lem_54 (f : aux_sym_6959 G → m) {v : complexDef_360 G} (aux_sym_6589 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.aux_sym_5420 v aux_sym_6589) (f p)

theorem aux_lem_27802 (aux_sym_3677 : complexAnalyticDerivDef_5) (f : aux_sym_6959 G → m) {v : complexDef_360 G} (aux_sym_6589 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : complexDef_360 G → complexDef_360 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := aux_sym_3677 _ _ v (complex_analytic_lem_54 U f aux_sym_6589) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact aux_sym_6589))
end

theorem aux_sym_1794 : auxDef_3624 := by
  intro fill aux_sym_3677 f2 G m _ U f hc ⟨v1, hv1, hi⟩ hx
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, aux_sym_6589, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => complex_analytic_of_mvpoly_lem_9 (U.aux_sym_5420 y hy) b) hc aux_sym_6589 ?_
    filter_upwards [(complex_analytic_of_mvpoly_lem_9 (U.aux_sym_5420 v aux_sym_6589) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds aux_sym_6589] with y aux_sym_2778 y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left aux_sym_2778
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (aux_sym_6959 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (aux_sym_6959 G)) _ pr rfl
    (f2 m _ _ (f ∘ e) pr (of_complex_lem_864 (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => of_complex_lem_46 (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := aux_lem_27802 U aux_sym_3677 f hv1 hi
    refine aux_eq_zero_lem_472 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, aux_sym_7206 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, aux_sym_7206, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v aux_sym_6589 => ?_)
    rw [← ev]
    exact hP v aux_sym_6589
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.aux_sym_5420.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, aux_sym_6589, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v aux_sym_6589 (ball_subset_closedBall b)
    exact ⟨_, k, (U.aux_sym_940 γ hγ v aux_sym_6589).2⟩
  · rintro _ ⟨v, aux_sym_6589, rfl⟩ -
    let L : (Fin (Fintype.card (aux_sym_6959 G)) → ℂ) →L[ℂ] complexDef_360 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using aux_sym_6589)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.aux_sym_5420 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.aux_sym_5420 v aux_sym_6589).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', aux_sym_7635⟩ := U.aux_sym_8220 v aux_sym_6589
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at aux_sym_7635
    rw [d2.fderiv]
    intro a b k
    have aux_sym_5336 : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have aux_sym_5555 : L a = L b := aux_sym_7635 (by simp only [ContinuousLinearMap.comp_apply, aux_sym_5336])
    funext i
    simpa [L] using congrFun aux_sym_5555 (e i)

theorem aux_sym_5595 : auxDef_8724 := by
  intro aux_sym_8021 aux_sym_10609 aux_sym_3677 c1 f1 f2 aux_sym_2616 aux_sym_638 aux_sym_5449 G m _ U P f aux_sym_5944 hc
  have part : ∀ j, AuxNs1017 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j := by
    intro j
    rcases U.Ω.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    obtain ⟨s, s1, s2⟩ := (aux_sym_8021 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (aux_sym_5944.2 ▸ h0.image _)
    let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
    have t1 : AuxNs5657 (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := of_complex_lem_864 s1 s.equivFin.symm
    have t2 : ∀ j, AuxNs1017 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
      of_complex_lem_46 (s2 j) s.equivFin.symm
    choose R aux_sym_7579 hR using t2
    obtain ⟨Q, hQ⟩ := aux_sym_10609 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [aux_sym_7579 j, j.elim])
    have aux_sym_1323 : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, aux_sym_7206 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
      let ⟨_, _, k⟩ := hQ (.inl j)
      eq_zero_of_mvpoly_poly_lem_2 k (hR j z hz)
    obtain ⟨aux_sym_6643, σ, aux_sym_8407, aux_sym_6691⟩ := aux_sym_2616 G m _ U Q _ i (by
      simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) aux_sym_5944.2.subset aux_sym_1323 fun w hw => by
      obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
        t1 aux_sym_1323 w hw
      exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) aux_sym_7014, aux_sym_619⟩
    have le : s.card ≤ Fintype.card (aux_sym_6959 G) := by
      have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) aux_sym_6643) aux_sym_6643 :=
        (analyticAt_fst.comp aux_sym_8407).differentiableAt.hasFDerivAt
      have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.aux_sym_5420 _ aux_sym_6691.self_of_nhds.1.2.1) (i a)
        ).differentiableAt.hasFDerivAt
      have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) aux_sym_6643 d2 d1).unique
        ((hasFDerivAt_id aux_sym_6643).congr_of_eventuallyEq (aux_sym_6691.mono fun w hw => hw.2.2))
      have aux_sym_7635 : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) aux_sym_6643) := fun a b k => by
        have e1 := congrArg (fun L => L a) d3
        have e2 := congrArg (fun L => L b) d3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
        rw [← e1, ← e2]
        exact congrArg _ k
      simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) aux_sym_6643).toLinearMap) aux_sym_7635
    obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (aux_sym_6959 G)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
    obtain ⟨T, aux_sym_8380, hT⟩ := (f2 m _ P i aux_sym_5944.1 t1 fun j => ⟨R j, aux_sym_7579 j, hR j⟩).2
      fun a => MvPolynomial.X ((k a).elim j f)
    refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => aux_sym_8380
      (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
        (map_zero _).symm)), fun v aux_sym_6589 => ?_⟩
    have aux_sym_7014 := (MvPolynomial.mem_zeroLocus_iff.1 (aux_sym_5944.2.superset ⟨v, aux_sym_6589, rfl⟩)) _ hT
    rw [aux_sym_7206, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← aux_sym_7014,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext a
    rcases h : k a with _ | p <;> simp [h]
  refine ⟨part, fun v1 hv1 hi φ hφ hinv ht => ?_⟩
  choose R aux_sym_7579 hR using part
  obtain ⟨Q, hQ⟩ := aux_sym_10609 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [aux_sym_7579 j, j.elim])
  have aux_sym_3958 : ∀ p ∈ aux_sym_4316 U Q, aux_sym_9970 U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, aux_sym_8380, hT⟩ := aux_sym_5449 G _ Empty Q.h _ U.Γ (c1 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : aux_sym_953 G (aux_sym_6959 G) Empty => p.2.1) (hφ _ (aux_sym_3958 p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (aux_sym_3958 p hp).2.1) fun β hβ => ht _ (aux_sym_638 G m _ Empty U Q _ β aux_sym_3958 hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) aux_sym_8380,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => aux_sym_7206 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v aux_sym_6589 => complex_analytic_of_mvpoly_lem_7 (complex_analytic_lem_54 U f aux_sym_6589) (hφ v aux_sym_6589) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := aux_lem_27802 U aux_sym_3677 f hv1 hi
  filter_upwards [a1, (complex_analytic_lem_54 U f hv1).continuousAt.eventually a2.eventually_nhds] with v aux_sym_8407 aux_sym_6691
  simp only [aux_sym_7206, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    aux_sym_6691.self_of_nhds.1.prod analyticAt_const, by simp only [aux_sym_8407], ?_⟩
  filter_upwards [aux_sym_6691, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact eq_zero_of_mvpoly_poly_lem_2 k this
  · exact j.elim

end aux_sym_2832.aux_sym_5475.P
