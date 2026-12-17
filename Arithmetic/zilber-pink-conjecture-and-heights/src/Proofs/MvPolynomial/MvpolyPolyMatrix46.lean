import Proofs.IntermediateField.IntermediateFieldMvpolyPoly14
import Proofs.Matrix.MatrixSubmoduleIdealEq

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5800
open aux_sym_9078.aux_sym_3096 MvPolynomial Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809)

section aux_sym_10665
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def aux_sym_10665 (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def complexAnalyticDef_3 {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : aux_sym_10665 S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def aux_sym_6737 {S : Set X} (p : S) : aux_sym_10665 S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (aux_sym_10665 S).subtype

def aux_sym_2745 (S : Set X) : ℂ →+* aux_sym_10665 S :=
  (Pi.constRingHom S ℂ).codRestrict (aux_sym_10665 S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem aux_sym_1821 {S : Set X} {a b : aux_sym_10665 S} (h : ∀ p, aux_sym_6737 p a = aux_sym_6737 p b) : a = b := Subtype.ext (funext h)

end aux_sym_10665

theorem of_mvpoly_subgroup_lem_2 (hC : aux_sym_5475.auxDef_14008) (aux_sym_5952 : aux_sym_5475.aux_sym_8014) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)} (hc : MvpolySubgroupComplexStruct6 h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ aux_sym_5475.aux_sym_7103 g)
    (hS : IsConnected S) : IsDomain (aux_sym_10665 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (aux_sym_10665 S) := (aux_sym_6737 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (aux_sym_10665 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, aux_sym_8653⟩ := a.2
    obtain ⟨G, hG, h_step_37178⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => aux_sym_1821 fun q => (h_step_37178 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (aux_sym_1821 fun p => (aux_sym_8653 p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, aux_sym_8407, aux_sym_6691⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := aux_sym_6691 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((aux_sym_8407 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => aux_sym_5466 γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := auxDef_2809 γ) (f := fun w => (s w).1)
        (((aux_sym_5952 g).2.2 γ).1 _ (hs _ ((aux_sym_8407 s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, aux_sym_5466 γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.aux_sym_940 γ hγ _ ((aux_sym_8407 s hs').2 w h1)
    have := congrArg (aux_sym_6737 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (h_step_37178 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((aux_sym_8653 ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem complex_analytic_lem_120 {g : ℕ} (b : Bool) (v : complexDef_360 (g + g)) : AnalyticAt ℂ (auxDef_10143 b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [auxDef_10143, aux_sym_5475.aux_sym_1184, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_5475.aux_sym_6959 (g + g) => ℂ) _).analyticAt v

theorem complex_analytic_lem_49 (hA : auxDef_3082) {g M m : ℕ} (l : ℕ) (c₀ : aux_sym_6119 g M) (b : Bool) (a : AuxStruct24 g) (q : AuxNs473 (g + g) (Fin m))
    (h : sym (auxDef_10143 b q.1) ∈ aux_sym_5808 g) (h0 : aux_sym_9136 M (sym (auxDef_10143 b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : AuxNs473 (g + g) (Fin m) => aux_decl_215 l c₀ (sym (auxDef_10143 b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : AuxNs473 (g + g) (Fin m) => aux_sym_5344 (sym (auxDef_10143 b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : complexDef_360 g => aux_sym_5344 (sym v) y) (f := fun q : AuxNs473 (g + g) (Fin m) => auxDef_10143 b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := auxDef_10143 b) (complex_analytic_lem_120 b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem iff_of_complex_option_lem_2 {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = aux_sym_4323 f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, aux_sym_4323], fun h => funext fun o => by simp [aux_sym_4323, h]⟩

theorem aux_lem_30028 {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (aux_sym_10798 h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : aux_sym_10798 h k ^ (8 * h ^ 2) = 1 := by
    rw [aux_sym_10798, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem aux_sym_3862 {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : AuxStruct24 g → ℂ} (S : aux_sym_10109 h ζ u) (κ : ℂ) (a : AuxStruct24 g) :
    ∃ s : (aux_sym_6975 g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * aux_sym_251 (-a) (aux_sym_106 m)) / 2 ^ g *
      (u (h • aux_sym_106 m) / κ) ^ 3 * (u (-a + -a + h • aux_sym_106 m) / κ) := by
  obtain ⟨s, hs⟩ := S.aux_sym_4782
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [aux_sym_6397.aux_eq_lem_14873 S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * aux_sym_251 (-a) (aux_sym_106 m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem aux_lem_29455 (hC : aux_sym_5475.auxDef_14008) (aux_sym_5952 : aux_sym_5475.aux_sym_8014) (hA : auxDef_3082) (hS : auxDef_11178) (hE : auxDef_10730) : auxDef_12418 := by
  intro g M m n h_step_55136 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ aux_sym_5928 hl p₀ hp₀ hind
  classical
  haveI := of_mvpoly_subgroup_lem_2 hC aux_sym_5952 aux_sym_5928.aux_sym_5928 aux_sym_5928.hs aux_sym_5928.conn
  have h_step_17229 : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := h_step_55136
  let W : Fin (n + 1) → aux_sym_10665 𝒮 := fun i => complexAnalyticDef_3 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let aux_sym_5827 : MvPolynomial (Fin (n + 1)) ℚ →+* aux_sym_10665 𝒮 := eval₂Hom ((aux_sym_2745 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_step_26083 : ∀ p : 𝒮, (aux_sym_6737 p).comp aux_sym_5827 = aux_sym_5629 fun i => p.1.1 (finSuccEquiv n i) := fun p => aux_eq_lem_244 fun i => by
    rw [aux_eq_lem_2813, RingHom.comp_apply, eval₂Hom_X']; rfl
  have aux_sym_10936 : ∀ i, aux_sym_5827.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((aux_sym_2745 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact aux_sym_5827.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → aux_sym_5827.IsIntegralElem (aux_sym_2745 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (aux_sym_5827.comp C) ((aux_sym_2745 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let aux_sym_6141 : Fin m → aux_sym_10665 𝒮 := fun i => complexAnalyticDef_3 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, aux_sym_5827.IsIntegralElem (aux_sym_6141 i) := fun i => by
    obtain ⟨q, hq, e⟩ := aux_iff_lem_106.1 (hξ i)
    refine ⟨q, hq, aux_sym_1821 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := aux_sym_5928.aux_sym_8060 p p.2
    rw [Polynomial.hom_eval₂, h_step_26083, map_zero, ← funext (iff_of_complex_option_lem_2.1 e1), show aux_sym_6737 p (aux_sym_6141 i) = val φ (ξ i) from e2 i]
    exact aux_sym_8601 φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (auxDef_10143 b p.2.1) ∈ aux_sym_5808 g ∧ aux_sym_9136 M (sym (auxDef_10143 b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = aux_sym_177 M c₀ (sym (auxDef_10143 b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, aux_sym_6438, -, aux_sym_1912⟩ := (aux_sym_5928.aux_sym_8060 p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (aux_sym_1912 c).1⟩, ⟨a2, aux_sym_6438, fun c => (aux_sym_1912 c).2⟩]
  let U : Bool → AuxStruct24 g → aux_sym_10665 𝒮 := fun b a => complexAnalyticDef_3 (fun p => aux_decl_215 l c₀ (sym (auxDef_10143 b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : AuxNs473 (g + g) (Fin m) => aux_decl_215 l c₀ (sym (auxDef_10143 b q.1)) a)
      (complex_analytic_lem_49 hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have aux_sym_1384 : ∀ b a (p : 𝒮), aux_sym_6737 p (U b a) = aux_sym_3191 (2 * l) (sym (auxDef_10143 b p.1.2.1)) a / aux_sym_9136 M (sym (auxDef_10143 b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, aux_sym_5827.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) h_step_17229 _ (hτ b p p.2).1).1
    have aux_sym_4725 : ∀ μ : aux_sym_6975 g → Fin 2, aux_sym_5827.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • aux_sym_106 μ)) := fun μ => by
      let c : aux_sym_6119 g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • aux_sym_106 μ) = aux_sym_6141 (cond b (I.u' c) (I.u c)) := aux_sym_1821 fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [aux_sym_1384, aux_sym_177, aux_sym_3191]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => aux_sym_5344 _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, aux_sym_106, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine of_ring_hom_sum_lem_2 (κ := aux_sym_6975 g → Fin 2) aux_sym_5827 (U b)
      (aux_sym_6397.aux_lem_13734 _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => aux_sym_1821 fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [aux_sym_1384, aux_sym_1384, e, aux_sym_6397.aux_eq_lem_15237 (sys p), aux_sym_6397.aux_eq_lem_6916, aux_sym_6397.aux_eq_lem_14873 (sys p) (b := 0) (aux_sym_251 ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((aux_sym_6975 g → Fin 2) → Fin 2) → (aux_sym_6975 g → Fin 2) → aux_sym_10665 𝒮 := fun s μ =>
        aux_sym_2745 𝒮 (aux_sym_10798 (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * aux_sym_251 (-a) (aux_sym_106 μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • aux_sym_106 μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • aux_sym_106 μ)) = 0 := aux_sym_1821 fun p => by
        obtain ⟨s, hs⟩ := aux_sym_3862 (sys p) (aux_sym_9136 M (sym (auxDef_10143 b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, aux_sym_1384]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (aux_lem_30028 h_step_17229 _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (aux_sym_4725 μ).mul _ ((aux_sym_4725 μ).mul _ (aux_sym_4725 μ))
  obtain ⟨h_step_31185, φ₀, e1, e2⟩ := aux_sym_5928.aux_sym_8060 p₀ hp₀
  have h_step_5858 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := aux_lem_20466 hT φ₀ (by rw [funext (iff_of_complex_option_lem_2.1 e1)]; exact h_step_5858)
  have h_step_23378 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (aux_sym_1568 T i)).trans (iff_of_complex_option_lem_2.1 e1 i)
  have h_step_18486 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := aux_lem_26030 hE hT.1 aux_sym_5827 (aux_sym_6737 ⟨p₀, hp₀⟩) j (by
    rw [h_step_26083]; exact aux_eq_lem_244 fun i => by rw [aux_eq_lem_2813, RingHom.comp_apply, aux_eq_lem_2813, h_step_23378])
  choose Z aux_sym_7014 aux_sym_619 using fun k => h1 _ (iC _ (aux_lem_30028 h_step_17229 k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : AuxStruct27 g L := ⟨Z, V false, V true, j, aux_decl_162 p₀.2, aux_decl_177 p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, complexDef_312 G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (aux_sym_6737 ⟨p, hp⟩)
    exact ⟨ψ, ⟨iff_of_complex_option_lem_2.2 fun i => hψ _ (aux_sym_10936 i) _ (h_step_23378 i), fun i => (hψ _ (iX i) _ (h_step_18486 i)).symm,
      fun k => hψ _ (iC _ (aux_lem_30028 h_step_17229 k)) _ (aux_sym_619 k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, aux_sym_619, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨iff_of_complex_option_lem_2.2 h_step_23378, fun i => (h_step_18486 i).symm, aux_sym_619, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_step_18486]; exact h_step_31185
  · obtain ⟨ψ, ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := aux_lem_20466 hT ψ (by rw [funext (iff_of_complex_option_lem_2.1 u1), e]; exact h_step_5858)
    obtain ⟨s, hs⟩ := aux_eq_lem_4319 hT j j' fun i => by rw [hj' _ (aux_sym_1568 T i), iff_of_complex_option_lem_2.1 u1 i, e, h_step_23378]
    have k : ∀ a ∈ aux_sym_4464 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (aux_mem_lem_1384 h)).trans (ha a h)),
      iff_of_complex_option_lem_2.2 fun i => (k _ (aux_sym_1568 T i)).trans (iff_of_complex_option_lem_2.1 u1 i), fun i => (aux_sym_8753 i).trans (k _ (hξ i)).symm,
      fun i => (k _ (aux_sym_7014 i)).trans (aux_sym_10939 i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end aux_sym_9078.aux_sym_6091.aux_sym_5800
