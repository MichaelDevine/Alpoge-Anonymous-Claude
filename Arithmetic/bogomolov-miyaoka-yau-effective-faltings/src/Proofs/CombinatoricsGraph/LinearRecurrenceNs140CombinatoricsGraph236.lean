import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Arithmetic2.MilnorWood.Order CoreArithmeticNs52

private lemma combinatorics_graph_prop_lem_236 {X : Type} [TopologicalSpace X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s)) : IsClopen s := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact fun core_arithmetic_eq_lem_9086 => hx (hy.1 core_arithmetic_eq_lem_9086)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact hy.2 hx

section CoreArithmeticNs3616

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma combinatorics_graph_eq_lem_1160 (hC : IsPrimeEqPred8) (ε : Fin (d + 2) → Sym2 V) : CoreArithmeticNs3616 1 ε ε :=
  (hC _ _ ε).1

private lemma CoreArithmeticNs3616.inv' (hC : IsPrimeEqPred8) {ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
    (h : CoreArithmeticNs3616 φ ε ε') : CoreArithmeticNs3616 φ⁻¹ ε' ε :=
  ((hC _ _ ε).2.1 φ ε' h).1

private lemma CoreArithmeticNs3616.trans' (hC : IsPrimeEqPred8) {ε ε' ε'' : Fin (d + 2) → Sym2 V}
    {φ ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (h : CoreArithmeticNs3616 φ ε ε') (h' : CoreArithmeticNs3616 ψ ε' ε'') :
    CoreArithmeticNs3616 (ψ * φ) ε ε'' :=
  ((hC _ _ ε).2.1 φ ε' h).2.1 ψ ε'' h'

end CoreArithmeticNs3616

variable {k d : ℕ}

private lemma cont_eq_lem_242 : Continuous (CoreArithmeticNs3170.poly_deriv_ne_zero_lem : CoreArithmeticNs3170 k d → ConvexMeasureNs18 d) :=
  ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def IsAbsEventuallyPred18 (Q : ArtinGaloisNs206 k d) (u : CoreArithmeticNs3170 k d) : Set (CoreArithmeticNs3170 k d) := {x | ∃ β, CoreArithmeticNs3616 β (Q.ε x) (Q.ε u)}

private lemma combinatorics_graph_eventually_lem_24 (hE : IsContEventuallyPred) (Q : ArtinGaloisNs206 k (d + 2)) (x : CoreArithmeticNs3170 k (d + 2)) :
    ∀ᶠ y in 𝓝 x, CoreArithmeticNs3616 (Q.R.K x.poly_deriv_ne_zero_lem y.poly_deriv_ne_zero_lem) (Q.ε x) (Q.ε y) :=
  (hE k d Q).1 x

private lemma combinatorics_graph_prop_lem_138 (hC : IsPrimeEqPred8) (hE : IsContEventuallyPred) (Q : ArtinGaloisNs206 k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)) :
    IsClopen (IsAbsEventuallyPred18 Q u) := by
  refine combinatorics_graph_prop_lem_236 fun x => ?_
  filter_upwards [combinatorics_graph_eventually_lem_24 hE Q x] with y hy
  simp only [IsAbsEventuallyPred18, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R.K x.poly_deriv_ne_zero_lem y.poly_deriv_ne_zero_lem, CoreArithmeticNs3616.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R.K x.poly_deriv_ne_zero_lem y.poly_deriv_ne_zero_lem)⁻¹, CoreArithmeticNs3616.trans' hC (CoreArithmeticNs3616.inv' hC hy) hβ⟩

private lemma combinatorics_graph_not_lem_68 (hW : IsCombinatoricsGraphMemPred) (hF : CoreArithmeticNs360) (Q : ArtinGaloisNs206 k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)) (v : Fin k) :
    ¬Closed2 (Q.ε u) .univ v := by
  intro core_arithmetic_eq_lem_15176
  have h_step_hyp_10214 : IsCombinatoricsGraphExistsPred4 (Q.ε u) := (Q.edges u).1
  have core_arithmetic_eq_lem_7230 : ∀ w, Closed2 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_step_hyp_10214.2 v w
    obtain ⟨n, hn, hn1⟩ := core_arithmetic_eq_lem_15176
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_step_hyp_33272 : combinatoricsGraphDef_16 (Q.ε u) v (coreArithmeticDef_36 .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (coreArithmeticDef_36 .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (coreArithmeticDef_36 .univ ^ n)).1 (coreArithmeticDef_36 .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (coreArithmeticDef_36 .univ ^ m)).1 (coreArithmeticDef_36 .univ ^ n)).2
    rw [h_step_hyp_33272, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_step_hyp_10214.1).2 core_arithmetic_eq_lem_7230
  have hc : 0 < cardDef_74 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold cardDef_74
    have : Nonempty (Quot fun v w => combinatoricsGraphDef_16 (Q.ε u) v (coreArithmeticDef_36 (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.genus
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private def combinatoricsGraphDef_174 (Q : ArtinGaloisNs206 k d) (u : CoreArithmeticNs3170 k d) (v : Fin k) (P : CombinatoricsGraphStruct2 (Q.ε u) v) (x y : CoreArithmeticNs3170 k d) : P.G :=
  open Classical in
  if x ∈ IsAbsEventuallyPred18 Q u ∧ y ∈ IsAbsEventuallyPred18 Q u then P.κ (Q.ε x) (Q.R.K x.poly_deriv_ne_zero_lem y.poly_deriv_ne_zero_lem) (Q.ε y) else 1

private lemma combinatorics_graph_prop_lem_346 (hC : IsPrimeEqPred8) (hE : IsContEventuallyPred) (Q : ArtinGaloisNs206 k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2))
    (v : Fin k) (P : CombinatoricsGraphStruct2 (Q.ε u) v) : IsCoreArithmeticNeZeroPred26 (combinatoricsGraphDef_174 Q u v P) := by
  have h_step_hyp_61992 := combinatorics_graph_prop_lem_138 hC hE Q u
  have hK := Q.R.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold combinatoricsGraphDef_174
    split_ifs with h
    · rw [hK.1 x.poly_deriv_ne_zero_lem]
      exact ((P.witt_subspace_eq_of_mvpoly_poly_lem_350 (Q.ε x) h.1).2.1 1 (combinatorics_graph_eq_lem_1160 hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ IsAbsEventuallyPred18 Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R.K x.poly_deriv_ne_zero_lem x''.poly_deriv_ne_zero_lem = Q.R.K x'.poly_deriv_ne_zero_lem x''.poly_deriv_ne_zero_lem * Q.R.K x.poly_deriv_ne_zero_lem x'.poly_deriv_ne_zero_lem := by
        filter_upwards [(cont_eq_lem_242.tendsto x).eventually (hK.2 x.poly_deriv_ne_zero_lem)] with x' h'
        exact (cont_eq_lem_242.tendsto x').eventually h'
      filter_upwards [h_step_hyp_61992.isOpen.mem_nhds hx, combinatorics_graph_eventually_lem_24 hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [h_step_hyp_61992.isOpen.mem_nhds hx', combinatorics_graph_eventually_lem_24 hE Q x', hk] with x'' hx'' norm_le_lem_26 core_arithmetic_eq_lem_1694
      simp only [combinatoricsGraphDef_174, hx, hx', hx'', and_self, ite_true]
      rw [core_arithmetic_eq_lem_1694]
      exact ((P.witt_subspace_eq_of_mvpoly_poly_lem_350 (Q.ε x) hx).1 _ _ hc1).1 _ _ norm_le_lem_26
    · have hO := h_step_hyp_61992.isClosed.isOpen_compl
      filter_upwards [hO.mem_nhds hx] with x' hx'
      filter_upwards [hO.mem_nhds hx'] with x'' hx''
      rw [Set.mem_compl_iff] at hx' hx''
      simp only [combinatoricsGraphDef_174, hx, hx', hx'', and_false, ite_false, mul_one]

@[reducible] private def combinatoricsGraphDef_572 (B G : Type) [Group G] : MulAction G (B × G) where
  smul g z := (z.1, z.2 * g⁻¹)
  one_smul z := by
    show (z.1, z.2 * (1 : G)⁻¹) = z
    simp
  mul_smul g h z := by
    show (z.1, z.2 * (g * h)⁻¹) = (z.1, z.2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

private lemma combinatorics_graph_prop_lem_1526 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hcov : @IsCoveringMap (B × G) B t _ Prod.fst)
    (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)) :
    letI := t; letI := combinatoricsGraphDef_572 B G; MatrixLinearNs54 G (Prod.fst : B × G → B) univ := by
  let _ : TopologicalSpace (B × G) := t
  let _ : MulAction G (B × G) := combinatoricsGraphDef_572 B G
  refine ⟨hcov.isCoveringMapOn, fun g => ?_, fun g z => rfl, fun x _ => ⟨(x, 1), rfl⟩, fun z z' _ hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨x, f⟩ := z
    show Tendsto (fun z : B × G => (z.1, z.2 * g⁻¹)) (𝓝 (x, f)) (𝓝 (x, f * g⁻¹))
    rw [hn, hn, tendsto_map'_iff]
    have e : ((fun z : B × G => (z.1, z.2 * g⁻¹)) ∘ fun x' => (x', K x x' • f)) =
        fun x' => (x', K x x' • (f * g⁻¹)) := by
      funext x'
      simp [smul_eq_mul, mul_assoc]
    rw [e]
    exact tendsto_map
  · obtain ⟨x, f⟩ := z
    obtain ⟨x', f'⟩ := z'
    have hx : x' = x := hz
    subst hx
    refine ⟨f'⁻¹ * f, ?_, fun g hg => ?_⟩
    · show (x', f * (f'⁻¹ * f)⁻¹) = (x', f')
      simp
    · have h2 : f * g⁻¹ = f' := congrArg Prod.snd (hg : (x', f * g⁻¹) = (x', f'))
      rw [← h2]
      group

private lemma combinatorics_graph_eventually_of_cont_lem {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x))
    (γ : ℝ → B × G) (hγ : @Continuous _ _ _ t γ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = K (γ θ).1 (γ θ').1 * (γ θ).2 := by
  have hmem : range (fun x' => (x', K (γ θ).1 x' • (γ θ).2)) ∈ @nhds _ t (γ θ) := by
    have e := hn (γ θ).1 (γ θ).2
    rw [Prod.mk.eta] at e
    rw [e]
    exact mem_map.2 (univ_mem' fun x' => mem_range_self x')
  filter_upwards [(@Continuous.tendsto _ _ _ t γ hγ θ).eventually_mem hmem] with θ' h_step_hyp_27092
  obtain ⟨x', hx'⟩ := h_step_hyp_27092
  rw [← hx']
  simp [smul_eq_mul]

private lemma combinatorics_graph_eq_lem_4820 {G : Type} [Group G] (L : ℝ → ℝ → G) (F F' : ℝ → G)
    (hF : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F θ' = L θ θ' * F θ) (hF' : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F' θ' = L θ θ' * F' θ)
    (h0 : F 0 = F' 0) (θ : ℝ) : F θ = F' θ := by
  have hs : IsClopen {θ | F θ = F' θ} := combinatorics_graph_prop_lem_236 fun θ => by
    filter_upwards [hF θ, hF' θ] with θ' h1 h2
    simp only [h1, h2, mul_left_cancel_iff]
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | F θ = F' θ} := by
    rw [h]
    exact mem_univ θ
  exact hθ

private lemma combinatorics_graph_prop_of_cont_lem_4 (hC : IsPrimeEqPred8) (hE : IsContEventuallyPred) (Q : ArtinGaloisNs206 k (d + 2)) (x : ℝ → CoreArithmeticNs3170 k (d + 2))
    (hx : Continuous x) (f : ℝ → MulAut (Order.CoreArithmeticNs212 (d + 2))) (hf : CoreArithmeticNs72 Q.R.K (fun θ => (x θ).poly_deriv_ne_zero_lem) f)
    (core_arithmetic_eq_zero_lem_46 : f 0 = 1) (θ : ℝ) : CoreArithmeticNs3616 (f θ) (Q.ε (x 0)) (Q.ε (x θ)) := by
  have hs : IsClopen {θ | CoreArithmeticNs3616 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := combinatorics_graph_prop_lem_236 fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (combinatorics_graph_eventually_lem_24 hE Q (x θ))] with θ' h1 h2
    show CoreArithmeticNs3616 (f θ') _ _ ↔ CoreArithmeticNs3616 (f θ) _ _
    rw [h1]
    constructor
    · intro h
      have h3 := CoreArithmeticNs3616.trans' hC h (CoreArithmeticNs3616.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact CoreArithmeticNs3616.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | CoreArithmeticNs3616 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    show CoreArithmeticNs3616 (f 0) _ _
    rw [core_arithmetic_eq_zero_lem_46]
    exact combinatorics_graph_eq_lem_1160 hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | CoreArithmeticNs3616 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem combinatorics_graph_eq_lem_3146 : IsCoreArithmeticEqPred560 := by
  intro hP h_step_hyp_31332 hE k d Q u v
  have hC := hP.carry
  obtain ⟨P⟩ := hP.group d (Fin k) (Q.ε u) v (Q.edges u).1 (combinatorics_graph_not_lem_68 hP.sum_eq_lem_1714 hP.val_fld_3850 Q u v)
  have h_step_hyp_13618 : IsClopen (IsAbsEventuallyPred18 Q u) := combinatorics_graph_prop_lem_138 hC hE Q u
  obtain ⟨t, hcov, hn⟩ := h_step_hyp_31332 (CoreArithmeticNs3170 k (d + 2)) P.G P.G (combinatoricsGraphDef_174 Q u v P)
    (combinatorics_graph_prop_lem_346 hC hE Q u v P)
  refine ⟨{
      G := P.G
      Z := CoreArithmeticNs3170 k (d + 2) × P.G
      top := t
      act := combinatoricsGraphDef_572 _ _
      π := Prod.fst
      principal := combinatorics_graph_prop_lem_1526 _ t hcov hn
      N := P.N
      residual := P.residual
      anti := P.anti
      free := P.free
      T := P.T
      polynomial_rings_eq_of_mvpoly_poly_lem_238 := P.act
      t₀ := P.pt (Q.ε u) 1
      c := P.c
      val_fld_2056 := P.val_fld_2056
      matrix_eq_lem_1508 := P.matrix_eq_lem_1508 }, IsAbsEventuallyPred18 Q u, ⟨1, combinatorics_graph_eq_lem_1160 hC _⟩, h_step_hyp_13618, ?_⟩
  intro x φ g hx hx0 hφ hg
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, hf2⟩ := hφ
  obtain ⟨γ, h_step_hyp_3590, h_mem_hyp_28, h_step_hyp_56298⟩ := hg
  have h_mem_hyp_2324 : ∀ θ, x θ ∈ IsAbsEventuallyPred18 Q u := by
    have h := (h_step_hyp_13618.preimage hx).eq_univ ⟨0, hx0⟩
    intro θ
    have : θ ∈ x ⁻¹' IsAbsEventuallyPred18 Q u := h ▸ mem_univ θ
    exact this
  have h_eq_hyp_1168 := combinatorics_graph_prop_of_cont_lem_4 hC hE Q x hx f hf core_arithmetic_eq_zero_lem_46
  have h_step_hyp_28838 := P.witt_subspace_eq_of_mvpoly_poly_lem_350 (Q.ε (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε (x 0)) (f θ) (Q.ε (x θ)) with h_step_hyp_57566
  have h_eventually_hyp_178 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = combinatoricsGraphDef_174 Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (combinatorics_graph_eventually_lem_24 hE Q (x θ))] with θ' h1 h2
    simp only [E, combinatoricsGraphDef_174, h_mem_hyp_2324 θ, h_mem_hyp_2324 θ', and_self, ite_true]
    rw [h1]
    exact (h_step_hyp_28838.1 (f θ) (Q.ε (x θ)) (h_eq_hyp_1168 θ)).1 _ _ h2
  have h_eventually_hyp_46 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = combinatoricsGraphDef_174 Q u v P (x θ) (x θ') * (γ θ).2 := by
    intro θ
    filter_upwards [combinatorics_graph_eventually_of_cont_lem _ t hn γ h_step_hyp_3590 θ] with θ' h
    have e1 : (γ θ).1 = x θ := h_mem_hyp_28 θ
    have e2 : (γ θ').1 = x θ' := h_mem_hyp_28 θ'
    rwa [e1, e2] at h
  have h_step_hyp_4904 : E 0 = 1 := by
    simp only [E, core_arithmetic_eq_zero_lem_46]
    exact (h_step_hyp_28838.2.1 1 (combinatorics_graph_eq_lem_1160 hC _)).2 fun _ _ => rfl
  have hFE : ∀ θ, (γ θ).2 = E θ * (γ 0).2 := fun θ =>
    combinatorics_graph_eq_lem_4820 (fun a b => combinatoricsGraphDef_174 Q u v P (x a) (x b)) (fun θ => (γ θ).2) (fun θ => E θ * (γ 0).2) h_eventually_hyp_46
      (fun θ => (h_eventually_hyp_178 θ).mono fun θ' h => by rw [h, mul_assoc]) (by simp [h_step_hyp_4904]) θ
  have h2 : γ (2 * Real.pi) = ((γ 0).1, (γ 0).2 * g⁻¹) := h_step_hyp_56298
  have hx2 : x (2 * Real.pi) = x 0 := by
    rw [← h_mem_hyp_28 (2 * Real.pi), ← h_mem_hyp_28 0]
    show (γ (2 * Real.pi)).1 = (γ 0).1
    rw [h2]
  have hφc : CoreArithmeticNs3616 φ (Q.ε (x 0)) (Q.ε (x 0)) := by
    have := h_eq_hyp_1168 (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2 * g) := by
          group
      _ = _ := by rw [← h]; group
  refine ⟨?_, ?_⟩
  · rw [← (h_step_hyp_28838.2.1 φ hφc), hg']
    constructor
    · intro h
      have := congrArg (fun y => (γ 0).2 * y * (γ 0).2⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      simp [h]
  · intro w n hw hφw
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε (x 0)) (φ w), fun s => ?_⟩
    have h1 := (h_step_hyp_28838.1 φ (Q.ε (x 0)) hφc).2 w hw
    have h3 := h_step_hyp_28838.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.matrix_eq_lem_1508 (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
