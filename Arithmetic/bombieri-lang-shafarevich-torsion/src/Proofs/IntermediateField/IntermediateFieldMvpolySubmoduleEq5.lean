import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNe
import Proofs.Galois.GaloisIntermediateFieldNumberField11

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs5688.aux_sym_3064

open Filter Topology aux_sym_1422 aux_sym_8266
open aux_sym_2662.Z (hyp)
open AuxNs4326 (aux_sym_7125 aux_sym_212 auxDef_10493 aux_sym_92 aux_decl_254)

noncomputable section

theorem aux_eq_lem_7652 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((aux_sym_7125 C x : ℕ) : ℕ∞) = aux_sym_2662.aux_sym_332 C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem le_of_intermediate_field_lem_12 {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : aux_sym_7125 C c ≤ aux_sym_7125 C P := by
  have h1 := aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_24910 C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((aux_sym_7125 C c : ℕ) : ℕ∞) ≤ (aux_sym_7125 C P : ℕ) := by
    rw [aux_eq_lem_7652, aux_eq_lem_7652, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem aux_lem_4536 {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem aux_lem_16176 {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem aux_lem_17668 {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : aux_sym_2662.Z.aux_sym_348 F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem eventually_iff_lem_16 {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : aux_sym_2662.Z.aux_sym_348 F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := aux_lem_17668 f fun _ => 0

theorem mvpoly_aeval_eq_of_ring_hom_lem_2 {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (aux_sym_2662.Z.aux_sym_348 F)]
    [Subsingleton (R →+* aux_sym_2662.Z.aux_sym_348 F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (aux_sym_212 v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (aux_sym_212 v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem le_of_mvpoly_eventually_lem {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    aux_sym_7125 ℚ (aux_sym_212 w) ≤ aux_sym_7125 ℚ (aux_sym_212 v) :=
  AuxNs4326.aux_sym_7320.aux_lem_16185.1 ℚ _ _ ι _ _ fun G hG => by
    rw [mvpoly_aeval_eq_of_ring_hom_lem_2, eventually_iff_lem_16] at hG ⊢
    exact h G hG

theorem eq_of_ring_hom_eventually_lem_2 {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    aux_sym_7125 ℚ (aux_sym_212 w) = aux_sym_7125 ℚ (aux_sym_212 v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (le_of_mvpoly_eventually_lem v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (le_of_mvpoly_eventually_lem w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem aux_eq_zero_lem_1357 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : aux_sym_7125 C p = 0 := by
  simp [aux_sym_7125, aux_sym_2662.aux_sym_332, Set.range_eq_empty]

theorem le_of_intermediate_field_alg_hom_lem {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : aux_sym_7125 C P + aux_sym_7125 ℚ c ≤ aux_sym_7125 ℚ P := by
  classical
  have h3 : AuxNs4326.aux_sym_9569 (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold AuxNs4326.aux_sym_9569 AuxNs4326.aux_sym_6281
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := AuxNs4326.aux_sym_7320.aux_lem_16185.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have aux_sym_10106 : aux_sym_7125 ℚ (Sum.elim P c) ≤ aux_sym_7125 ℚ P := le_of_intermediate_field_lem_12 _ _ (Sum.rec (fun i => aux_lem_4536 (aux_lem_16176 P i)) h1)
  have h7 : aux_sym_7125 C P ≤ aux_sym_7125 C (Sum.elim Empty.elim (Sum.elim P c)) := le_of_intermediate_field_lem_12 _ _
    fun i => aux_lem_4536 (aux_lem_16176 (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, aux_eq_zero_lem_1357] at h4
  omega

variable {E : aux_sym_6597} {s : ℕ} {κ : Fin s → ℂ}

theorem of_subfield_complex_lem_14 (ac : auxDef_8036 E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → aux_sym_5734 E)
    {P : ι → aux_sym_4230 E} (hP : ∀ i, auxDef_1764 F (P i)) : auxDef_1764 F (aux_decl_262 a P) :=
  Finset.sum_induction _ (auxDef_1764 F) (fun u v hu aux_sym_6589 => ((ac.2.2.1 F hF u v 0).2.1 hu).2 aux_sym_6589)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem aux_eq_lem_11946 (σ : aux_sym_4746 κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem aux_eq_lem_6974 (ac : auxDef_8036 E κ) (σ : aux_sym_4746 κ) {ι : Type} (P : ι → aux_sym_4230 E) (i : ι ⊕ ι) :
    co (aux_sym_10310 σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (aux_eq_lem_11946 σ) (P i) 0 0).2.1, (ac.1 _ (aux_eq_lem_11946 σ) (P i) 0 0).2.2.1]

theorem aux_eq_lem_3691 {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → aux_sym_4230 E) (i : ι) :
    aux_decl_262 (Pi.single i 1) P = P i := by
  unfold aux_decl_262
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem submodule_complex_eq_lem_3 {ι : Type} [Fintype ι] (a : ι → aux_sym_5734 E) (z : ι → ℂ) :
    aux_decl_262 a (fun i => (Submodule.Quotient.mk (z i) : aux_sym_4230 E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (submoduleComplexDef_3 E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem aux_le_lem_3545 {n : ℕ} {A B : Submodule (aux_sym_5734 E) (Fin n → aux_sym_5734 E)} (aux_sym_6691 : aux_sym_7296 E) (h : A ≤ B) : aux_sym_4806 A ≤ aux_sym_4806 B :=
  (aux_sym_6691.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem complex_lem_41 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AuxNs358 E κ → eventuallyDef_11 E → aux_sym_8862 E κ := by
  rintro E s κ bs aux_sym_1112 wz n P0 aux_sym_989 ⟨σ, η, hG, hO⟩
  have hb := (aux_sym_1112.1 n P0 aux_sym_989).1 σ
  have t1 : auxDef_8030 η ≤ auxDef_8030 fun m => aux_sym_10310 (σ m) (P0 m) := (le_of_mvpoly_eventually_lem _ _ hG).trans (eq_of_ring_hom_eventually_lem_2 (fun m => co (P0 m))
    (fun m => co (aux_sym_10310 (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => aux_eq_lem_6974 bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => aux_sym_10310 (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, auxDef_5336 (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.aux_sym_6691.1 (Fin n) (submoduleEventuallyDef η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : auxDef_8030 (fun m => auxDef_11542 b (η m)) = auxDef_8030 fun m => auxDef_11542 b (P m) :=
    eq_of_ring_hom_eventually_lem_2 _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have aux_sym_9222 : auxDef_10493 aux_sym_4014 (fun m => co (η m)) + auxDef_8030 (fun m => auxDef_11542 b (η m)) ≤ auxDef_8030 η := by
    let _ := AuxNs4326.aux_sym_4859 aux_sym_4014 ℂ
    refine le_of_intermediate_field_alg_hom_lem (C := aux_sym_2662.Z.aux_sym_348 aux_sym_4014) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (aux_sym_212 fun m => co (η m))))
        (aux_sym_2662.Z.aux_sym_348 ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, auxDef_1764 F (hat fun m => aux_decl_262 (b l) (η m)) := fun l => by
        have aux_sym_10106 := of_subfield_complex_lem_14 bs.act F (fun i => ⟨aux_sym_2662.Z.ringHomComplexFilterDef (κ i), mem_algebraicClosure_iff.2
          (((bs.aux_sym_10288.1 i).algHom aux_sym_2662.Z.ringHomComplexFilterDef.toRatAlgHom).tower_top _), h3 _ (bs.aux_sym_10288.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (aux_lem_4536 (aux_lem_16176 _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (aux_lem_4536 (aux_lem_16176 _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [aux_decl_262, ← map_smul, ← map_sum] at aux_sym_10106
        rwa [show (fun m => aux_decl_262 (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : aux_sym_4014, algebraMap aux_sym_4014 ℂ u = co (auxDef_11542 b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (aux_lem_17668 _ _).mpr hu⟩
  have aux_sym_9739 : aux_sym_4806 (submoduleEventuallyDef η) < n := (h2.and hO).exists.elim fun m hm => (aux_le_lem_3545 bs.aux_sym_6691 hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, aux_sym_7858⟩, aux_sym_755⟩, aux_sym_6595⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b aux_sym_9739 hi)).exists
  have aux_sym_7625 := (aux_le_lem_3545 bs.aux_sym_6691 (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (aux_sym_2064 (P m)))).trans aux_sym_7858.2.1
  omega

end

end AuxNs5688.aux_sym_3064
