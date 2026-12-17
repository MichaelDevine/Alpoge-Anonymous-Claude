import Proofs.Scheme.SchemeRingHomAlgHom7
import Proofs.Scheme.SchemeMvpolyMatrix2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero8

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5197

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {K F : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {ι κ : Type} [Finite ι] [Finite κ]
section

theorem eval_prod_eq_of_mvpoly_lem_6 {R S J σ : Type} [CommRing R] [CommRing S]
    (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def schemeRingHomDef_2 (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem aux_eq_lem_4655 (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    aux_sym_3936 P V s = schemeRingHomDef_2 h s := dite_eq_left h

theorem aux_eq_lem_2405 (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U)
    (s : Γ(Y, U)) :
    aux_sym_3936 P V (f.appLE U V k s) = aux_sym_3936 (P ≫ f) U s := by
  rw [aux_sym_3936, aux_sym_3936, dite_eq_left h,
    dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx =>
    k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem scheme_eq_of_ring_hom_lem {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    aux_sym_3936 (schemeRingHomDef_28 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [aux_sym_3936, dite_eq_left (show ⊤ ≤ schemeRingHomDef_28 e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem iff_of_scheme_lem_10 {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T}
    (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ aux_sym_3936 P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', aux_sym_3936, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem scheme_ring_hom_le_of_mvpoly_lem_2 {L : Type} [Field L] {X : Over (Spec (.of L))}
    (c : AuxNs1505 X ι)
    (t : T ⟶ Spec (.of auxDef_6726)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) auxDef_6726) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : auxDef_6726 →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = schemeRingHomDef_28 e → ⊤ ≤ P ⁻¹ᵁ V → aux_sym_3936 P V s =
        eval₂ e (fun s => aux_sym_3936 (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : auxDef_6726 →+* Γ(T, V) :=
    ((Scheme.ΓSpecIso (.of auxDef_6726)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [aux_eq_lem_4655 h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a =>
      (aux_eq_lem_4655 h _).symm.trans
        ((aux_eq_lem_2405 h t le_top _).trans ?_)
    rw [hP]
    exact scheme_eq_of_ring_hom_lem e a
  · exact funext fun s =>
      (aux_eq_lem_4655 h _).symm.trans (aux_eq_lem_2405 h _ _ _)

theorem scheme_eq_lem_59 (t : T ⟶ Spec (.of auxDef_6726)) [LocallyOfFiniteType t] :
    schemeDef_22 {P : Spec (.of auxDef_6726) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ :=
    of_scheme_ring_hom_lem_5 (RingHom.id auxDef_6726) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (ring_hom_eq_lem_86 auxDef_6726), k⟩

theorem eq_zero_of_scheme_lem_6 (t : T ⟶ Spec (.of auxDef_6726)) [LocallyOfFiniteType t]
    [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of auxDef_6726) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → aux_sym_3936 P V s = 0) :
      s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ :=
    scheme_eq_lem_59 t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (iff_of_scheme_lem_10 k' s).1 k (h P h1 k')

end

open scoped CategoryTheory.MonObj in
theorem eval_eq_zero_of_mvpoly_ring_hom_lem_4 {I : Type} [Finite I] (c : AuxNs1505 A.X I)
    {x : auxDef_4766 A → I → auxDef_6726} (hx : ∀ P, c.AuxNs3792 P.schemeRingHomDef (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) auxDef_6726} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : auxDef_6726 →+* R) (P Q : AuxNs5425 A (e.comp (algebraMap K auxDef_6726))) {y : Fin 3 → I →
      R}
    (hy : ∀ j, c.AuxNs3792 (![P, Q, P + Q] j).schemeRingHomDef (y j)) :
      eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : schemeAlgHomDef_10 A ⟶ Spec (.of auxDef_6726) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of auxDef_6726) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (schemeAlgHomDef_10 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : auxDef_6726 →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K auxDef_6726) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = schemeRingHomDef_28 e) {P Q : AuxNs5425 A i},
        schemeRingHomAlgHomDef_3 t ha s hs ≫ a = P.aux_sym_4280 →
      schemeRingHomAlgHomDef_3 t ha s hs ≫ b = Q.aux_sym_4280 → ∀ j, s ≫ f j = (![P, Q, P + Q] j).schemeRingHomDef := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (schemeRingHomAlgHomDef_3 t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j aux_sym_7167 aux_sym_4350 aux_sym_725 using hy
  obtain ⟨z, hz⟩ :=
    scheme_ring_hom_le_of_mvpoly_lem_2 (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := eq_zero_of_scheme_lem_6 t fun s hs hV => by
    have hs' : s ≫ t = schemeRingHomDef_28 (RingHom.id auxDef_6726) :=
      hs.trans (ring_hom_eq_lem_86 auxDef_6726).symm
    have k := hf (ring_hom_alg_hom_eq_lem_5 K) s hs' (P := auxDef_2455 _)
      (Q := auxDef_2455 _) rfl rfl
    generalize auxDef_2455 (schemeRingHomAlgHomDef_3 t (ring_hom_alg_hom_eq_lem_5 K) s hs' ≫ a) = P' at k
    generalize auxDef_2455 (schemeRingHomAlgHomDef_3 t (ring_hom_alg_hom_eq_lem_5 K) s hs' ≫ b) = Q' at k
    have m := fun i => AuxNs1505.AuxNs3792.aux_sym_7565 c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := eval_prod_eq_of_mvpoly_lem_6 (RingHom.id auxDef_6726) hp (fun i =>
      x (![P', Q', P' + Q'] i) (j i))
      fun s' => aux_sym_3936 (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (aux_sym_8918 e rfl P) (aux_sym_8918 e rfl Q)
    ((eq_of_ring_hom_alg_hom_lem_18 _ _ _).trans (eq_of_ring_hom_alg_hom_lem_18 _ _ _).symm)
  have hs : s ≫ t = schemeRingHomDef_28 e := (pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_18 _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_10 _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_10 _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ aux_sym_7167 i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, aux_eq_lem_4655 hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => aux_sym_725 s.1 s.2,
    eval_prod_eq_of_mvpoly_lem_6 e hp fun i => y i (j i), ← v, mul_zero]

theorem eval_eq_zero_of_mvpoly_ring_hom_lem_9 (c : AuxNs1505 A.X ι) {x : auxDef_4766 A → ι →
    auxDef_6726} (hx : ∀ P, c.AuxNs3792 P.schemeRingHomDef (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) auxDef_6726} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : auxDef_6726 →+* R) (P Q : AuxNs5425 A (e.comp (algebraMap K auxDef_6726))) {y : Fin 3 → ι →
      R}
    (hy : ∀ j, c.AuxNs3792 (![P, Q, P + Q] j).schemeRingHomDef (y j)) :
      eval₂ e (fun s => y s.1 s.2) p = 0 :=
  eval_eq_zero_of_mvpoly_ring_hom_lem_4 c hx hp h R e P Q hy

end aux_sym_4781.AuxNs5197

end

section

open aux_sym_4781.AuxNs125
namespace aux_sym_4781.AuxNs5197

open MvPolynomial Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {g : E → ι → ℂ}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem of_continuous_compact_lem_2 {K : Set E} (hK : IsCompact K) (aux_sym_1771 : ContinuousOn g K)
    (ne : ∀ k ∈ K, g k ≠ 0) :
    IsClosed (complexDef_217 K g) := by
  obtain ⟨m, m0, hm⟩ := hK.exists_forall_le' aux_sym_1771.norm (a := 0) fun k hk => norm_pos_iff.2 (ne k hk)
  refine isClosed_of_closure_subset fun v aux_sym_6589 => ?_
  have cp : IsCompact ((fun w : ℂ × E => w.1 • g w.2) ''
      Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
      (continuousOn_fst.smul (aux_sym_1771.comp continuousOn_snd fun _ hw => hw.2))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (t := (fun w : ℂ × E => w.1 • g w.2) ''
    Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) (by
      rintro _ ⟨hz, k, hk, c, rfl⟩
      refine ⟨(c, k), ⟨?_, hk⟩, rfl⟩
      have := (norm_lt_of_mem_ball hz).le
      rw [norm_smul] at this
      rw [mem_closedBall_zero_iff, le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left (hm k hk) (norm_nonneg _)).trans this) cp.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, aux_sym_6589⟩)
  exact ⟨w.2, hw.2, w.1, rfl⟩

omit [FiniteDimensional ℂ E] in
theorem eventually_nhds_eq_of_complex_lem_17 (h : AuxNs1930 U g)
    (h₁ : complexEventuallyNhdsDef_31 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {N : Set (ℂ × E)} (hN : N ∈ 𝓝 (1, u₀)) :
    ∀ᶠ z in 𝓝 (g u₀), z ∈ complexDef_217 U g → ∃ w ∈ N, w.1 • g w.2 = z := by
  obtain ⟨K, hK, KU, hc⟩ := h.aux_sym_1588
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne u₀ hu)
  have c1 : ContinuousAt (fun p : (ι → ℂ) × E => g p.2 i) (g u₀, u₀) :=
    (continuous_apply i).continuousAt.comp ((h.aux_sym_5420 u₀ hu).continuousAt.comp_of_eq continuousAt_snd
      rfl)
  have c2 : ContinuousAt (fun p : (ι → ℂ) × E => (p.1 i / g p.2 i, p.2)) (g u₀, u₀) :=
    (((continuous_apply i).comp continuous_fst).continuousAt.div c1 hi).prodMk continuousAt_snd
  have e := (c1.eventually_ne hi).and (c2.eventually_mem (by rwa [div_self hi]))
  rw [nhds_prod_eq, eventually_prod_iff] at e
  obtain ⟨pa, a, pb, b, e⟩ := e
  let B := {k ∈ K | ¬ ∃ w, pb w ∧ ∃ c : ℂ, g k = c • g w}
  have aux_sym_10372 : closure B ⊆ K := closure_minimal (fun _ h => h.1) hK.isClosed
  have cl := of_continuous_compact_lem_2 (hK.of_isClosed_subset isClosed_closure aux_sym_10372)
    (h.aux_sym_5420.continuousOn.mono (aux_sym_10372.trans KU)) fun k hk => h.ne k (KU (aux_sym_10372 hk))
  have n : g u₀ ∉ complexDef_217 (closure B) g := by
    rintro ⟨k, hk, c, e⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      exact h.ne u₀ hu (e.trans (zero_smul _ _))
    obtain ⟨w, aux_sym_3055, w', aux_sym_2416, aux_sym_9490⟩ := ((mem_closure_iff_frequently.1 hk).and_eventually
      (h₁ u₀ hu k (KU (aux_sym_10372 hk)) (fun _ => ⟨c⁻¹, (eq_inv_smul_iff₀ c0).2 e.symm⟩) _ b)).exists
    exact aux_sym_3055.2 ⟨w', aux_sym_2416, aux_sym_9490 ()⟩
  filter_upwards [a, cl.isOpen_compl.mem_nhds n] with z aux_sym_7014 aux_sym_619
  rintro ⟨u, hu, c, rfl⟩
  obtain ⟨k, hk, c', e₁⟩ := hc u hu
  rw [e₁, smul_smul] at aux_sym_7014 aux_sym_619 ⊢
  obtain ⟨w, aux_sym_3055, c'', e₂⟩ := not_not.1 fun d => aux_sym_619 ⟨k, subset_closure ⟨hk, d⟩, _, rfl⟩
  rw [e₂, smul_smul] at aux_sym_7014 ⊢
  obtain ⟨aux_sym_7858, aux_sym_755⟩ := e aux_sym_7014 aux_sym_3055
  exact ⟨_, aux_sym_755, by simp [mul_div_cancel_right₀ _ (show g w i ≠ 0 from aux_sym_7858)]⟩

theorem eval_ne_zero_of_mvpoly_poly_lem_2 {κ : Type} [Fintype κ]
    {Q : Polynomial (MvPolynomial κ ℂ)} (hQ : Q.Monic)
    {α : Type} {l : Filter α} {η : α → κ → ℂ} {t : α → ℂ} {p : (κ → ℂ) × ℂ}
    (h : Tendsto (fun a => (η a, t a)) l (𝓝 p)) {δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∃ᶠ a in l, (Q.map (eval (η a))).Separable ∧ Q.eval₂ (eval (η a)) (t a) = 0 ∧
      ∀ r ≠ t a, Q.eval₂ (eval (η a)) r = 0 → δ ≤ ‖t a - r‖) :
    Q.derivative.eval₂ (eval p.1) p.2 ≠ 0 := by
  classical
  intro c
  have h2 := (((complex_analytic_of_mvpoly_lem_10 Q.derivative p).continuousAt.tendsto.comp
    h).norm).eventually_lt_const
    (u := δ ^ (Q.natDegree - 1)) (by rw [c, norm_zero]; positivity)
  obtain ⟨a, ⟨a1, a2, a3⟩, aux_sym_6438⟩ := (h₁.and_eventually h2).exists
  have m := hQ.map (eval (η a))
  have sp := IsAlgClosed.splits (Q.map (eval (η a)))
  have r : t a ∈ (Q.map (eval (η a))).roots :=
    (Polynomial.mem_roots m.ne_zero).2 ((Polynomial.eval_map _ _).trans a2)
  rw [Function.comp_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map,
    sp.eval_root_derivative m r, ← hQ.natDegree_map (eval (η a)), sp.natDegree_eq_card_roots,
    ← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem r] at aux_sym_6438
  refine absurd aux_sym_6438 (not_lt.2 ?_)
  rw [← normHom_apply, map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate,
    ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hδ.le) fun x hx => ?_
  have := (Polynomial.nodup_roots a1).mem_erase_iff.1 hx
  exact a3 x this.1 ((Polynomial.eval_map _ _).symm.trans
    ((Polynomial.mem_roots m.ne_zero).1 this.2))

theorem complex_eventually_le_of_mvpoly_lem_5 (h : AuxNs1930 U g)
    (h₁ : complexEventuallyNhdsDef_31 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) {κ : Type}
    [Fintype κ] (L : (ι → ℂ) →L[ℂ] κ → ℂ) {Γ : (ℂ × E) ≃L[ℂ] κ → ℂ}
    (h_step_34631 : HasStrictFDerivAt (fun w : ℂ × E => L (w.1 • g w.2)) (Γ : ℂ × E →L[ℂ] _) (1, u₀))
    (k : MvPolynomial ι ℂ) {Q : ι → Polynomial (MvPolynomial κ ℂ)} (aux_sym_4884 : ∀ i, (Q i).Monic)
    (aux_sym_638 : ∀ i, ∀ z ∈ complexDef_217 U g, (Q i).eval₂ (eval (L z)) (z i) = 0)
    (t2 : ∀ z ∈ complexDef_217 U g, L z = L (g u₀) → z ≠ g u₀ → eval z k ≠ eval (g u₀) k) :
    ∃ δ > 0, ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), ∀ z ∈ complexDef_217 U g, L z = L (w.1 • g w.2) →
      eval z k ≠ eval (w.1 • g w.2) k → δ ≤ ‖eval (w.1 • g w.2) k - eval z k‖ := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨W, aux_sym_4170, aux_sym_10278, aux_sym_6529⟩ :=
    eventually_nhds_iff.1 (eventually_nhds_eq_of_complex_lem_17 h h₁ hu
    h_step_34631.eventually_left_inverse)
  have aux_sym_9065 := L.continuous
  have cp : IsCompact ((complexDef_217 U g ∩ L ⁻¹' Metric.closedBall (L (g u₀)) 1) \ W) := by
    choose C hC using fun i => dist_norm_eq_zero_of_mvpoly_lem (aux_sym_4884 i) (L (g u₀))
    exact ((isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((aux_lem_23736 h).inter (Metric.isClosed_closedBall.preimage aux_sym_9065)) fun z hz i _ =>
        mem_closedBall_zero_iff.2 (hC i _ hz.2 _ (aux_sym_638 i z hz.1))).diff aux_sym_10278
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1
    (cp.image (aux_sym_9065.prodMk (MvPolynomial.continuous_eval k))).isClosed.isOpen_compl
    (L (g u₀), eval (g u₀) k) (by
      rintro ⟨z, hz, e⟩
      exact t2 z hz.1.1 (congrArg Prod.fst e) (fun c => hz.2 (c ▸ aux_sym_6529)) (congrArg Prod.snd e))
  have aux_sym_410 : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using (complex_analytic_lem_4 h (w := (1, u₀)) hu).continuousAt.tendsto
  refine ⟨_, half_pos ε0, ?_⟩
  filter_upwards [h_step_34631.eventually_left_inverse, ((aux_sym_9065.tendsto _).comp aux_sym_410).eventually
    (Metric.ball_mem_nhds _ (lt_min ε0 one_pos)),
    (((MvPolynomial.continuous_eval k).tendsto _).comp aux_sym_410).eventually
      (Metric.ball_mem_nhds _ (half_pos ε0))] with w aux_sym_9490 aux_sym_4648 h_step_39768 z aux_sym_7014 aux_sym_619 hr
  have aux_sym_6603 : z ∉ W := fun c => by
    obtain ⟨w', a1, a2⟩ := aux_sym_4170 z c aux_sym_7014
    have a3 : h_step_34631.localInverse _ _ _ (L (w'.1 • g w'.2)) = w' := a1
    rw [a2, aux_sym_619, aux_sym_9490] at a3
    exact hr (by rw [← a2, a3])
  by_contra c
  replace aux_sym_4648 : dist (L (w.1 • g w.2)) (L (g u₀)) < min ε 1 := aux_sym_4648
  rw [lt_min_iff, ← aux_sym_619] at aux_sym_4648
  refine hε (a := (L z, eval z k)) ?_ ⟨z, ⟨⟨aux_sym_7014, aux_sym_4648.2.le⟩, aux_sym_6603⟩, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨aux_sym_4648.1, (dist_triangle_left _ _ (eval (w.1 • g w.2) k)).trans_lt ?_⟩
  rw [← add_halves ε]
  exact add_lt_add ((dist_eq_norm _ _).trans_lt (not_le.1 c)) h_step_39768

set_option maxHeartbeats 600000 in
theorem mvpoly_poly_ne_zero_lem_19 (h : AuxNs1930 U g)
    (h₁ : complexEventuallyNhdsDef_31 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ (L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ) (k : MvPolynomial ι ℂ)
      (j : MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ →ₐ[ℂ] MvPolynomial ι ℂ)
      (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)),
      (∀ η, ∃ (t : E) (c : ℂ), L.mulVec (fderiv ℂ g u₀ t + c • g u₀) = η) ∧
      (∀ i, j (X i) = ∑ l, C (L i l) * X l) ∧
      (∀ z ∈ complexDef_217 U g, eval z (P.eval₂ j.toRingHom k) = 0) ∧
      eval (g u₀) (P.derivative.eval₂ j.toRingHom k) ≠ 0 ∧
      ∀ (a b : MvPolynomial ι ℂ) (Q : Polynomial (MvPolynomial ι ℂ)),
        (∃ z ∈ complexDef_217 U g, eval z b ≠ 0) → Q.Monic →
        (∀ z ∈ complexDef_217 U g, eval z ((Q.scaleRoots b).eval a) = 0) →
        ∃ G : Polynomial _, ∀ z ∈ complexDef_217 U g,
          eval z (a * P.derivative.eval₂ j.toRingHom k - G.eval₂ j.toRingHom k * b) = 0 := by
  classical
  have := FiniteDimensional.complete ℂ E
  obtain ⟨L, L1, L2⟩ := mvpoly_poly_eq_zero_lem_17 h hu
  choose Q aux_sym_4884 aux_sym_6486 using L2
  let y : Fin (Module.finrank ℂ E + 1) → MvPolynomial ι ℂ := fun i => ∑ l, C (L i l) * X l
  have aux_sym_5223 : ∀ z P, eval z (aeval y P) = eval (L.mulVec z) P := fun z P => by
    rw [aeval_eval_eq_of_mvpoly_lem_75]
    simp [y]
    rfl
  have ey' : ∀ z (P : Polynomial _) k, eval z (P.eval₂ (aeval y).toRingHom k) =
      P.eval₂ (eval (L.mulVec z)) (eval z k) := fun z P k => by
    rw [Polynomial.hom_eval₂]
    exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext (aux_sym_5223 z))
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ complexDef_217 U g, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ complexDef_217 U g, eval z P = 0 := fun _ => Iff.rfl
  have x0 : g u₀ ∈ complexDef_217 U g := ⟨u₀, hu, 1, (one_smul _ _).symm⟩
  have : I.IsPrime :=
    ⟨(Ideal.ne_top_iff_one _).2 fun c => by
      simpa using c _ x0, eval_eq_zero_of_mvpoly_complex_lem_16 h⟩
  clear_value I

  let aux_sym_9593 := LinearMap.toContinuousLinearMap L.mulVecLin
  have aux_sym_624 := complex_analytic_lem_4 h (w := (1, u₀)) hu
  have aux_sym_5884 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := ((1 : ℂ), u₀))).smul
    ((h.aux_sym_5420 u₀ hu).differentiableAt.hasFDerivAt.comp ((1 : ℂ), u₀) hasFDerivAt_snd)).fderiv
  have h_step_34631 := aux_sym_9593.hasStrictFDerivAt.comp ((1 : ℂ), u₀) aux_sym_624.hasStrictFDerivAt
  have ap : ∀ w : ℂ × E, aux_sym_9593.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) w =
      L.mulVec (fderiv ℂ g u₀ w.2 + w.1 • g u₀) := fun w => by
    erw [aux_sym_5884]
    simp [aux_sym_9593, Matrix.mulVec_add, Matrix.mulVec_smul]
  generalize aux_sym_9593.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) = Γ at h_step_34631 ap
  have inj : Function.Injective Γ.toLinearMap := (injective_iff_map_eq_zero _).2 fun w e =>
    Prod.ext (L1 _ _ ((ap w).symm.trans e)).2 (L1 _ _ ((ap w).symm.trans e)).1
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [add_comm])).1 inj
  let Γ' := (LinearEquiv.ofBijective _ ⟨inj, sj⟩).toContinuousLinearEquiv
  replace h_step_34631 : HasStrictFDerivAt (fun w : ℂ × E => L.mulVec (w.1 • g w.2))
    (Γ' : ℂ × E →L[ℂ] _) (1, u₀) := h_step_34631
  have aux_sym_6170 : ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  have fr : ∀ D : MvPolynomial _ ℂ, D ≠ 0 →
      ∃ᶠ w : ℂ × E in 𝓝 (1, u₀), eval (L.mulVec (w.1 • g w.2)) D ≠ 0 := fun D hD => by
    have := frequently_nhds_ne_zero_of_mvpoly_lem_2 hD (L.mulVec ((1 : ℂ) • g u₀))
    rwa [← h_step_34631.map_nhds_eq_of_equiv, frequently_map] at this

  obtain ⟨R, _, _, _, π, hπ, z0⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
      (π : MvPolynomial ι ℂ →ₐ[ℂ] R), Function.Surjective π ∧ ∀ P, π P = 0 ↔ P ∈ I :=
    ⟨_, _, inferInstance, _, Ideal.Quotient.mkₐ ℂ I, Ideal.Quotient.mkₐ_surjective ℂ I,
      fun P => Ideal.Quotient.eq_zero_iff_mem⟩
  let _ := (π.comp (aeval y)).toRingHom.toAlgebra
  have am : ∀ P : MvPolynomial _ ℂ, algebraMap _ R P = π (aeval y P) := fun _ => rfl
  have aux_sym_9551 : ∀ (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)) k,
      π (P.eval₂ (aeval y).toRingHom k) = Polynomial.aeval (π k) P := fun P k =>
    Polynomial.hom_eval₂ P _ π.toRingHom k
  have : FaithfulSMul (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun P hP => by
      by_contra c
      obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := ((fr P c).and_eventually aux_sym_6170).exists
      exact aux_sym_3055 (aux_sym_5223 _ P ▸ (hI _).1 ((z0 _).1 hP) _ ⟨_, aux_sym_2416, _, rfl⟩))
  have : IsScalarTower ℂ (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    .of_algHom (π.comp (aeval y))
  have : Algebra.IsIntegral (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
      R := ⟨fun x => by
    obtain ⟨x, rfl⟩ := hπ x
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ
        (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)]
      exact isIntegral_algebraMap
    | add p q hp hq => exact map_add π p q ▸ hp.add hq
    | mul_X p i hp =>
      refine map_mul π p _ ▸ hp.mul ⟨Q i, aux_sym_4884 i, (aux_sym_9551 _ _).symm.trans ((z0 _).2 ((hI _).2 ?_))⟩
      rintro _ ⟨u, hu, c, rfl⟩
      rw [ey', eval_X]
      exact aux_sym_6486 i u hu c⟩
  have := Algebra.FiniteType.of_surjective π hπ
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ
    (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R
  have : Module.Finite (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    Algebra.IsIntegral.finite

  have aux_sym_638 : ∀ i, ∀ z ∈ complexDef_217 U g, (Q i).eval₂ (eval (L.mulVec z)) (z i) = 0 := by
    rintro i _ ⟨u, hu, c, rfl⟩
    exact aux_sym_6486 i u hu c
  have fin : {z ∈ complexDef_217 U g | L.mulVec z = L.mulVec (g u₀) ∧ z ≠ g u₀}.Finite :=
    (Set.Finite.pi' fun i =>
      (((Q i).map (eval (L.mulVec (g u₀)))).roots.toFinset).finite_toSet).subset
      fun z hz i => Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((aux_sym_4884 _).map _).ne_zero).2
        ((Polynomial.eval_map _ _).trans (hz.2.1 ▸ aux_sym_638 i z hz.1)))
  choose i hi using fun z : fin.toFinset => Function.ne_iff.1 (fin.mem_toFinset.1 z.2).2.2.symm
  obtain ⟨s, s1, s2⟩ : ∃ s : MvPolynomial ι ℂ, eval (g u₀) s ≠ 0 ∧ ∀ z : fin.toFinset,
    eval z s = 0 :=
    ⟨∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))), by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun z _ => by simpa [sub_eq_zero] using hi z,
      fun z => by rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ z) (by simp)]⟩
  obtain ⟨p, hp⟩ :=
    poly_aeval_ne_zero_lem_19 (A := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
    (π s)
  obtain ⟨p, rfl⟩ := hπ p
  obtain ⟨t, ht⟩ := (hp.union (Set.finite_iUnion (ι := fin.toFinset)
    (f := fun z => {t : ℕ | eval z.1 (s + t * p) = eval (g u₀) (s + t * p)}) fun z =>
      Set.Subsingleton.finite fun a ha b hb => by
        simp only [Set.mem_ofPred_eq, map_add, map_mul, map_natCast, s2] at ha hb
        refine Nat.cast_injective (R := ℂ) (mul_left_cancel₀ s1 ?_)
        linear_combination (b : ℂ) * ha - (a : ℂ) * hb)).exists_notMem
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, ← map_natCast π, ← map_mul, ← map_add,
    Set.mem_iUnion, not_exists] at ht
  obtain ⟨t1, t2⟩ := ht
  replace t2 : ∀ z : fin.toFinset, eval z.1 (s + t * p) ≠ eval (g u₀) (s + t * p) := t2
  generalize s + t * p = k at t1 t2
  have int := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
    (π k)
  have P0 : ∀ z ∈ complexDef_217 U g, eval z ((minpoly
      (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) (π k)).eval₂ (aeval y).toRingHom k) = 0 :=
    (hI _).1 ((z0 _).1 ((aux_sym_9551 _ _).trans (minpoly.aeval _ _)))
  refine ⟨L, k, aeval y, minpoly _ (π k), fun η => ?_, aeval_X y, P0, ?_, fun a b Q' hb hQ' e => ?_⟩
  · obtain ⟨w, hw⟩ := sj η
    exact ⟨w.2, w.1, (ap w).symm.trans hw⟩
  swap
  · obtain ⟨G, hG⟩ := t1 (π a) (π b) (Q'.map π.toRingHom)
      (fun c => hb.elim fun z hz => hz.2 ((hI _).1 ((z0 _).1 c) z hz.1)) (hQ'.map _) (by
        have := Polynomial.map_scaleRoots Q' b π.toRingHom (by simp [hQ'.leadingCoeff])
        refine (congrArg _ this.symm).trans ((Polynomial.eval_map_apply _ a).trans ?_)
        exact (z0 _).2 ((hI _).2 e))
    refine ⟨G, (hI _).1 ((z0 _).1 ?_)⟩
    rw [map_sub, map_mul, map_mul, aux_sym_9551, aux_sym_9551, ← hG, mul_comm, sub_self]
  obtain ⟨D, aux_sym_1531, sp⟩ :=
    ring_hom_complex_ne_zero_of_poly_lem (minpoly.monic int) (minpoly.irreducible int)
  obtain ⟨δ, δ0, hδ⟩ :=
    complex_eventually_le_of_mvpoly_lem_5 h h₁ hu aux_sym_9593 h_step_34631 k aux_sym_4884 aux_sym_638 fun z aux_sym_7014 aux_sym_619 aux_sym_2634 =>
    t2 ⟨z, fin.mem_toFinset.2 ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩⟩
  have aux_sym_410 : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using aux_sym_624.continuousAt.tendsto
  rw [ey']
  refine eval_ne_zero_of_mvpoly_poly_lem_2 (η := fun w : ℂ × E =>
    L.mulVec (w.1 • g w.2))
    (t := fun w => eval (w.1 • g w.2) k) (p := (L.mulVec (g u₀), eval (g u₀) k)) (minpoly.monic int)
    (((aux_sym_9593.continuous.tendsto _).comp aux_sym_410).prodMk_nhds
      (((MvPolynomial.continuous_eval k).tendsto _).comp aux_sym_410)) δ0
    (((fr D aux_sym_1531).and_eventually (aux_sym_6170.and hδ)).mono ?_)
  rintro w ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩
  refine ⟨sp _ aux_sym_3055, (ey' _ _ _).symm.trans (P0 _ ⟨_, aux_sym_2416, _, rfl⟩), fun r hr e => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := ring_hom_alg_hom_eq_of_eval_lem_2 _ _ e
  have e' : ∀ P, eval (fun i => ψ (π (X i))) P = ψ (π P) := fun P => DFunLike.congr_fun
    (ringHom_ext (f := eval fun i => ψ (π (X i))) (g := ψ.comp π.toRingHom) (fun c => by
      have := h1 (C c)
      rw [am, aeval_C, eval_C] at this
      exact (eval_C c).trans this.symm) fun i => by simp) P
  generalize (fun i => ψ (π (X i))) = z at e'
  have aux_sym_7014 : z ∈ complexDef_217 U g := by
    by_cases c : z = 0
    · exact ⟨u₀, hu, 0, c.trans (zero_smul _ _).symm⟩
    · exact h.complex_eq_of_mvpoly_eval_lem_9 c fun P hP => (e' P).trans (by
        rw [(z0 P).2 ((hI P).2 (by rintro _ ⟨u, hu, c, rfl⟩; exact hP u hu c)), map_zero])
  have aux_sym_619 : L.mulVec z = L.mulVec (w.1 • g w.2) := _root_.funext fun i => by
    have := (aux_sym_5223 z (X i)).symm.trans ((e' _).trans (h1 (X i)))
    rwa [eval_X, eval_X] at this
  obtain rfl : eval z k = r := (e' k).trans h2
  exact aux_sym_9490 z aux_sym_7014 aux_sym_619 hr

theorem mvpoly_complex_ne_zero_of_poly_lem_8 (h : AuxNs1930 U g)
    (h₁ : complexEventuallyNhdsDef_31 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {a b : MvPolynomial ι ℂ} (hb : ∃ u ∈ U, ∃ c : ℂ, eval (c • g u) b ≠ 0)
    {Q : Polynomial (MvPolynomial ι ℂ)} (hQ : Q.Monic)
    (h₂ : ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) b ≠ 0 →
      Q.eval₂ (eval (c • g u)) (eval (c • g u) a / eval (c • g u) b) = 0) :
    ∃ a' b' : MvPolynomial ι ℂ, eval (g u₀) b' ≠ 0 ∧
      ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) (a * b' - a' * b) = 0 := by
  obtain ⟨L, k, j, P, -, -, -, h3, h4⟩ := mvpoly_poly_ne_zero_lem_19 h h₁ hu
  obtain ⟨u, hu', c, hc⟩ := hb
  obtain ⟨G, hG⟩ :=
    h4 a b Q ⟨_, ⟨u, hu', c, rfl⟩, hc⟩ hQ ((eval_eq_zero_of_mvpoly_complex_lem_16 h (P := b) (by
    rintro _ ⟨u, hu, c, rfl⟩
    rw [map_mul]
    by_cases d : eval (c • g u) b = 0
    · rw [d, zero_mul]
    · have := Polynomial.scaleRoots_eval₂_mul (p := Q) (eval (c • g u))
        (eval (c • g u) a / eval (c • g u) b) b
      rw [mul_div_cancel₀ _ d, Polynomial.eval₂_at_apply, h₂ u hu c d, mul_zero] at this
      rw [this, mul_zero])).resolve_left fun d => hc (d _ ⟨u, hu', c, rfl⟩))
  exact ⟨_, _, h3, fun u hu c => hG _ ⟨u, hu, c, rfl⟩⟩

end aux_sym_4781.AuxNs5197

end
