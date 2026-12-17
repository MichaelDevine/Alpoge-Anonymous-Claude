import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeMvpolyIdeal3
import Proofs.Scheme.SchemeRingHomAlgHom5

namespace aux_sym_1701

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AuxNs1944 AuxNs372
variable {K F : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {ι κ : Type} [Finite ι] [Finite κ]
namespace SchemeMvpolyNs3

theorem aux_sym_226 {R S J σ : Type} [CommRing R] [CommRing S] (e : S →+* R) {π : σ → J}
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

noncomputable def aux_sym_9821 (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem aux_sym_4299 (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) : ev P V s = aux_sym_9821 h s := dif_pos h

theorem aux_eq_lem_6503 (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  rw [ev, ev, dif_pos h, dif_pos (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx => k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem aux_sym_5272 {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (schemeRingHomDef_27 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ schemeRingHomDef_27 e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem aux_iff_lem_1543 {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T} (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ ev P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem scheme_ring_hom_le_of_mvpoly_lem {L : Type} [Field L] {X : Over (Spec (.of L))} (c : AuxStruct9 X ι)
    (t : T ⟶ Spec (.of aux_sym_4014)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) aux_sym_4014) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : aux_sym_4014 →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = schemeRingHomDef_27 e → ⊤ ≤ P ⁻¹ᵁ V → ev P V s =
        eval₂ e (fun s => ev (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : aux_sym_4014 →+* Γ(T, V) := ((Scheme.ΓSpecIso (.of aux_sym_4014)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [aux_sym_4299 h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => (aux_sym_4299 h _).symm.trans ((aux_eq_lem_6503 h t le_top _).trans ?_)
    rw [hP]
    exact aux_sym_5272 e a
  · exact funext fun s => (aux_sym_4299 h _).symm.trans (aux_eq_lem_6503 h _ _ _)

theorem scheme_eq_lem_15 (t : T ⟶ Spec (.of aux_sym_4014)) [LocallyOfFiniteType t] :
    auxDef_4963 {P : Spec (.of aux_sym_4014) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ := aux_decl_413 (RingHom.id aux_sym_4014) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (aux_sym_6736.aux_eq_lem_3547 aux_sym_4014), k⟩

theorem aux_eq_zero_lem_13 (t : T ⟶ Spec (.of aux_sym_4014)) [LocallyOfFiniteType t] [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of aux_sym_4014) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → ev P V s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ := scheme_eq_lem_15 t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (aux_iff_lem_1543 k' s).1 k (h P h1 k')

end SchemeMvpolyNs3

open SchemeMvpolyNs3 aux_sym_6736

open scoped CategoryTheory.MonObj in
theorem SchemeMvpolyNs3.eval_eq_zero_of_mvpoly_ring_hom_lem {I : Type} [Finite I] (c : AuxStruct9 A.X I) {x : AuxStruct92 A → I → aux_sym_4014} (hx : ∀ P, c.aux_sym_6738 P.aux_decl_92 (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) aux_sym_4014} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : aux_sym_4014 →+* R) (P Q : aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) {y : Fin 3 → I → R}
    (hy : ∀ j, c.aux_sym_6738 (![P, Q, P + Q] j).aux_decl_92 (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : aux_sym_2528 A ⟶ Spec (.of aux_sym_4014) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of aux_sym_4014) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (aux_sym_2528 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : aux_sym_4014 →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K aux_sym_4014) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = schemeRingHomDef_27 e) {P Q : aux_sym_3628 A i}, aux_sym_7916 t ha s hs ≫ a = P.hom →
      aux_sym_7916 t ha s hs ≫ b = Q.hom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).aux_decl_92 := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (aux_sym_7916 t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j aux_sym_7167 aux_sym_4350 aux_sym_725 using hy
  obtain ⟨z, hz⟩ := scheme_ring_hom_le_of_mvpoly_lem (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := aux_eq_zero_lem_13 t fun s hs hV => by
    have hs' : s ≫ t = schemeRingHomDef_27 (RingHom.id aux_sym_4014) := hs.trans (aux_eq_lem_3547 aux_sym_4014).symm
    have k := hf (aux_sym_5118 K) s hs' (P := auxDef_44 _) (Q := auxDef_44 _) rfl rfl
    generalize auxDef_44 (aux_sym_7916 t (aux_sym_5118 K) s hs' ≫ a) = P' at k
    generalize auxDef_44 (aux_sym_7916 t (aux_sym_5118 K) s hs' ≫ b) = Q' at k
    have m := fun i => AuxStruct9.aux_sym_6738.aux_sym_7565 c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := aux_sym_226 (RingHom.id aux_sym_4014) hp (fun i => x (![P', Q', P' + Q'] i) (j i))
      fun s' => ev (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (aux_decl_349 e rfl P) (aux_decl_349 e rfl Q)
    ((eq_of_ring_hom_alg_hom_lem_17 _ _ _).trans (eq_of_ring_hom_alg_hom_lem_17 _ _ _).symm)
  have hs : s ≫ t = schemeRingHomDef_27 e := (pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_17 _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_6 _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_6 _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ aux_sym_7167 i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, aux_sym_4299 hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => aux_sym_725 s.1 s.2,
    aux_sym_226 e hp fun i => y i (j i), ← v, mul_zero]

theorem eval_eq_zero_of_mvpoly_ring_hom_lem_7 (c : AuxStruct9 A.X ι) {x : AuxStruct92 A → ι → aux_sym_4014} (hx : ∀ P, c.aux_sym_6738 P.aux_decl_92 (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) aux_sym_4014} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : aux_sym_4014 →+* R) (P Q : aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) {y : Fin 3 → ι → R}
    (hy : ∀ j, c.aux_sym_6738 (![P, Q, P + Q] j).aux_decl_92 (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 :=
  eval_eq_zero_of_mvpoly_ring_hom_lem c hx hp h R e P Q hy

end aux_sym_1701
