import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open aux_sym_5167.aux_sym_7962.Order AuxNs102

private lemma of_eventually_nhds_lem {X : Type} [TopologicalSpace X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s)) : IsClopen s := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact fun aux_sym_3988 => hx (hy.1 aux_sym_3988)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact hy.2 hx

section aux_sym_9908

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma aux_lem_6886 (hC : auxDef_1842) (ε : Fin (d + 2) → Sym2 V) : aux_sym_9908 1 ε ε :=
  (hC _ _ ε).1

private lemma aux_sym_9908.inv' (hC : auxDef_1842) {ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.aux_sym_348 (d + 2))}
    (h : aux_sym_9908 φ ε ε') : aux_sym_9908 φ⁻¹ ε' ε :=
  ((hC _ _ ε).2.1 φ ε' h).1

private lemma aux_sym_9908.trans' (hC : auxDef_1842) {ε ε' ε'' : Fin (d + 2) → Sym2 V}
    {φ ψ : MulAut (Order.aux_sym_348 (d + 2))} (h : aux_sym_9908 φ ε ε') (h' : aux_sym_9908 ψ ε' ε'') :
    aux_sym_9908 (ψ * φ) ε ε'' :=
  ((hC _ _ ε).2.1 φ ε' h).2.1 ψ ε'' h'

end aux_sym_9908

variable {k d : ℕ}

private lemma continuous_lem_147 : Continuous (aux_sym_8606.aux_decl_326 : aux_sym_8606 k d → AuxNs46 d) :=
  ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def aux_sym_9426 (Q : AuxStruct41 k d) (u : aux_sym_8606 k d) : Set (aux_sym_8606 k d) := {x | ∃ β, aux_sym_9908 β (Q.ε x) (Q.ε u)}

private lemma eventually_nhds_lem_6 (hE : eventuallyNhdsContinuousDef) (Q : AuxStruct41 k (d + 2)) (x : aux_sym_8606 k (d + 2)) :
    ∀ᶠ y in 𝓝 x, aux_sym_9908 (Q.R.K x.aux_decl_326 y.aux_decl_326) (Q.ε x) (Q.ε y) :=
  (hE k d Q).1 x

private lemma aux_lem_3558 (hC : auxDef_1842) (hE : eventuallyNhdsContinuousDef) (Q : AuxStruct41 k (d + 2)) (u : aux_sym_8606 k (d + 2)) :
    IsClopen (aux_sym_9426 Q u) := by
  refine of_eventually_nhds_lem fun x => ?_
  filter_upwards [eventually_nhds_lem_6 hE Q x] with y hy
  simp only [aux_sym_9426, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R.K x.aux_decl_326 y.aux_decl_326, aux_sym_9908.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R.K x.aux_decl_326 y.aux_decl_326)⁻¹, aux_sym_9908.trans' hC (aux_sym_9908.inv' hC hy) hβ⟩

private lemma aux_sym_8908 (hW : cardDef_3) (hF : AuxNs704) (Q : AuxStruct41 k (d + 2)) (u : aux_sym_8606 k (d + 2)) (v : Fin k) :
    ¬aux_sym_223 (Q.ε u) .univ v := by
  intro aux_sym_6589
  have h_step_8993 : auxDef_2301 (Q.ε u) := (Q.edges u).1
  have aux_sym_3246 : ∀ w, aux_sym_223 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_step_8993.2 v w
    obtain ⟨n, hn, hn1⟩ := aux_sym_6589
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_step_29316 : auxDef_106 (Q.ε u) v (aux_sym_160 .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (aux_sym_160 .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (aux_sym_160 .univ ^ n)).1 (aux_sym_160 .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (aux_sym_160 .univ ^ m)).1 (aux_sym_160 .univ ^ n)).2
    rw [h_step_29316, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_step_8993.1).2 aux_sym_3246
  have hc : 0 < finsetCardDef_55 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold finsetCardDef_55
    have : Nonempty (Quot fun v w => auxDef_106 (Q.ε u) v (aux_sym_160 (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.aux_sym_2928
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private def auxDef_2823 (Q : AuxStruct41 k d) (u : aux_sym_8606 k d) (v : Fin k) (P : SubgroupCardStruct (Q.ε u) v) (x y : aux_sym_8606 k d) : P.G :=
  open Classical in
  if x ∈ aux_sym_9426 Q u ∧ y ∈ aux_sym_9426 Q u then P.κ (Q.ε x) (Q.R.K x.aux_decl_326 y.aux_decl_326) (Q.ε y) else 1

private lemma aux_lem_7499 (hC : auxDef_1842) (hE : eventuallyNhdsContinuousDef) (Q : AuxStruct41 k (d + 2)) (u : aux_sym_8606 k (d + 2))
    (v : Fin k) (P : SubgroupCardStruct (Q.ε u) v) : auxDef_7880 (auxDef_2823 Q u v P) := by
  have h_step_54887 := aux_lem_3558 hC hE Q u
  have hK := Q.R.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold auxDef_2823
    split_ifs with h
    · rw [hK.1 x.aux_decl_326]
      exact ((P.aux_sym_8186 (Q.ε x) h.1).2.1 1 (aux_lem_6886 hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ aux_sym_9426 Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R.K x.aux_decl_326 x''.aux_decl_326 = Q.R.K x'.aux_decl_326 x''.aux_decl_326 * Q.R.K x.aux_decl_326 x'.aux_decl_326 := by
        filter_upwards [(continuous_lem_147.tendsto x).eventually (hK.2 x.aux_decl_326)] with x' h'
        exact (continuous_lem_147.tendsto x').eventually h'
      filter_upwards [h_step_54887.isOpen.mem_nhds hx, eventually_nhds_lem_6 hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [h_step_54887.isOpen.mem_nhds hx', eventually_nhds_lem_6 hE Q x', hk] with x'' hx'' aux_sym_514 aux_sym_969
      simp only [auxDef_2823, hx, hx', hx'', and_self, ite_true]
      rw [aux_sym_969]
      exact ((P.aux_sym_8186 (Q.ε x) hx).1 _ _ hc1).1 _ _ aux_sym_514
    · have hO := h_step_54887.isClosed.isOpen_compl
      filter_upwards [hO.mem_nhds hx] with x' hx'
      filter_upwards [hO.mem_nhds hx'] with x'' hx''
      rw [Set.mem_compl_iff] at hx' hx''
      simp only [auxDef_2823, hx, hx', hx'', and_false, ite_false, mul_one]

@[reducible] private def auxDef_11572 (B G : Type) [Group G] : MulAction G (B × G) where
  smul g z := (z.1, z.2 * g⁻¹)
  one_smul z := by
    show (z.1, z.2 * (1 : G)⁻¹) = z
    simp
  mul_smul g h z := by
    show (z.1, z.2 * (g * h)⁻¹) = (z.1, z.2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

private lemma of_nhds_lem_9 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hcov : @IsCoveringMap (B × G) B t _ Prod.fst)
    (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)) :
    letI := t; letI := auxDef_11572 B G; AuxNs186 G (Prod.fst : B × G → B) univ := by
  let _ : TopologicalSpace (B × G) := t
  let _ : MulAction G (B × G) := auxDef_11572 B G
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

private lemma eventually_nhds_eq_of_continuous_lem {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x))
    (γ : ℝ → B × G) (hγ : @Continuous _ _ _ t γ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = K (γ θ).1 (γ θ').1 * (γ θ).2 := by
  have hmem : range (fun x' => (x', K (γ θ).1 x' • (γ θ).2)) ∈ @nhds _ t (γ θ) := by
    have e := hn (γ θ).1 (γ θ).2
    rw [Prod.mk.eta] at e
    rw [e]
    exact mem_map.2 (univ_mem' fun x' => mem_range_self x')
  filter_upwards [(@Continuous.tendsto _ _ _ t γ hγ θ).eventually_mem hmem] with θ' h_step_23956
  obtain ⟨x', hx'⟩ := h_step_23956
  rw [← hx']
  simp [smul_eq_mul]

private lemma eq_of_eventually_nhds_lem_5 {G : Type} [Group G] (L : ℝ → ℝ → G) (F F' : ℝ → G)
    (hF : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F θ' = L θ θ' * F θ) (hF' : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F' θ' = L θ θ' * F' θ)
    (h0 : F 0 = F' 0) (θ : ℝ) : F θ = F' θ := by
  have hs : IsClopen {θ | F θ = F' θ} := of_eventually_nhds_lem fun θ => by
    filter_upwards [hF θ, hF' θ] with θ' h1 h2
    simp only [h1, h2, mul_left_cancel_iff]
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | F θ = F' θ} := by
    rw [h]
    exact mem_univ θ
  exact hθ

private lemma aux_lem_24121 (hC : auxDef_1842) (hE : eventuallyNhdsContinuousDef) (Q : AuxStruct41 k (d + 2)) (x : ℝ → aux_sym_8606 k (d + 2))
    (hx : Continuous x) (f : ℝ → MulAut (Order.aux_sym_348 (d + 2))) (hf : AuxNs136 Q.R.K (fun θ => (x θ).aux_decl_326) f)
    (aux_sym_706 : f 0 = 1) (θ : ℝ) : aux_sym_9908 (f θ) (Q.ε (x 0)) (Q.ε (x θ)) := by
  have hs : IsClopen {θ | aux_sym_9908 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := of_eventually_nhds_lem fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_nhds_lem_6 hE Q (x θ))] with θ' h1 h2
    show aux_sym_9908 (f θ') _ _ ↔ aux_sym_9908 (f θ) _ _
    rw [h1]
    constructor
    · intro h
      have h3 := aux_sym_9908.trans' hC h (aux_sym_9908.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact aux_sym_9908.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | aux_sym_9908 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    show aux_sym_9908 (f 0) _ _
    rw [aux_sym_706]
    exact aux_lem_6886 hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | aux_sym_9908 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem aux_lem_17094 : auxDef_2743 := by
  intro hP h_step_27643 hE k d Q u v
  have hC := hP.carry
  obtain ⟨P⟩ := hP.group d (Fin k) (Q.ε u) v (Q.edges u).1 (aux_sym_8908 hP.aux_sym_7360 hP.aux_sym_6439 Q u v)
  have h_step_12014 : IsClopen (aux_sym_9426 Q u) := aux_lem_3558 hC hE Q u
  obtain ⟨t, hcov, hn⟩ := h_step_27643 (aux_sym_8606 k (d + 2)) P.G P.G (auxDef_2823 Q u v P)
    (aux_lem_7499 hC hE Q u v P)
  refine ⟨{
      G := P.G
      Z := aux_sym_8606 k (d + 2) × P.G
      top := t
      act := auxDef_11572 _ _
      π := Prod.fst
      principal := of_nhds_lem_9 _ t hcov hn
      N := P.N
      residual := P.residual
      anti := P.anti
      free := P.free
      T := P.T
      aux_sym_2198 := P.act
      t₀ := P.pt (Q.ε u) 1
      c := P.c
      fld_912 := P.fld_912
      aux_sym_5559 := P.aux_sym_5559 }, aux_sym_9426 Q u, ⟨1, aux_lem_6886 hC _⟩, h_step_12014, ?_⟩
  intro x φ g hx hx0 hφ hg
  obtain ⟨f, hf, aux_sym_706, hf2⟩ := hφ
  obtain ⟨γ, h_step_3152, h_step_356, h_step_49831⟩ := hg
  have h_step_30220 : ∀ θ, x θ ∈ aux_sym_9426 Q u := by
    have h := (h_step_12014.preimage hx).eq_univ ⟨0, hx0⟩
    intro θ
    have : θ ∈ x ⁻¹' aux_sym_9426 Q u := h ▸ mem_univ θ
    exact this
  have h_step_6688 := aux_lem_24121 hC hE Q x hx f hf aux_sym_706
  have h_step_25479 := P.aux_sym_8186 (Q.ε (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε (x 0)) (f θ) (Q.ε (x θ)) with h_step_50942
  have h_step_44220 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = auxDef_2823 Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_nhds_lem_6 hE Q (x θ))] with θ' h1 h2
    simp only [E, auxDef_2823, h_step_30220 θ, h_step_30220 θ', and_self, ite_true]
    rw [h1]
    exact (h_step_25479.1 (f θ) (Q.ε (x θ)) (h_step_6688 θ)).1 _ _ h2
  have h_step_10400 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = auxDef_2823 Q u v P (x θ) (x θ') * (γ θ).2 := by
    intro θ
    filter_upwards [eventually_nhds_eq_of_continuous_lem _ t hn γ h_step_3152 θ] with θ' h
    have e1 : (γ θ).1 = x θ := h_step_356 θ
    have e2 : (γ θ').1 = x θ' := h_step_356 θ'
    rwa [e1, e2] at h
  have h_step_4308 : E 0 = 1 := by
    simp only [E, aux_sym_706]
    exact (h_step_25479.2.1 1 (aux_lem_6886 hC _)).2 fun _ _ => rfl
  have hFE : ∀ θ, (γ θ).2 = E θ * (γ 0).2 := fun θ =>
    eq_of_eventually_nhds_lem_5 (fun a b => auxDef_2823 Q u v P (x a) (x b)) (fun θ => (γ θ).2) (fun θ => E θ * (γ 0).2) h_step_10400
      (fun θ => (h_step_44220 θ).mono fun θ' h => by rw [h, mul_assoc]) (by simp [h_step_4308]) θ
  have h2 : γ (2 * Real.pi) = ((γ 0).1, (γ 0).2 * g⁻¹) := h_step_49831
  have hx2 : x (2 * Real.pi) = x 0 := by
    rw [← h_step_356 (2 * Real.pi), ← h_step_356 0]
    show (γ (2 * Real.pi)).1 = (γ 0).1
    rw [h2]
  have hφc : aux_sym_9908 φ (Q.ε (x 0)) (Q.ε (x 0)) := by
    have := h_step_6688 (2 * Real.pi)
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
  · rw [← (h_step_25479.2.1 φ hφc), hg']
    constructor
    · intro h
      have := congrArg (fun y => (γ 0).2 * y * (γ 0).2⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      simp [h]
  · intro w n hw hφw
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε (x 0)) (φ w), fun s => ?_⟩
    have h1 := (h_step_25479.1 φ (Q.ε (x 0)) hφc).2 w hw
    have h3 := h_step_25479.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.aux_sym_5559 (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring

end aux_sym_5167.aux_sym_7962.AuxNs5779
