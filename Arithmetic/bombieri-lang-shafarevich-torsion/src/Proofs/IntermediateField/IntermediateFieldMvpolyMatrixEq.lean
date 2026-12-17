import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyExists2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.aux_sym_8303
open MvPolynomial IntermediateField AuxNs Matrix aux_sym_10004.AuxNs3998 aux_sym_10004.W
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 auxDef_3446 Lift aux_sym_7939 auxDef_12274 auxDef_692)
noncomputable section

theorem aux_sym_177 {κ W : Type} [Field κ] [Field W] [Algebra κ W] {Ψ : W →ₐ[κ] W} {w y : Fin 2 → W} {c : W} (c0 : c ≠ 0)
    (h : Ψ ∘ w = c • y) : Ψ (w 0 / w 1) = y 0 / y 1 :=
  (map_div₀ Ψ _ _).trans ((congrArg₂ (· / ·) (congrFun h 0) (congrFun h 1)).trans (mul_div_mul_left _ _ c0))

theorem aux_lem_24696 : auxDef_11216 := by
  intro _ aux_sym_5256 aux_sym_6342 base aux_sym_6944 root κ Ω _ _ _ _ _ _ f d2 kt h_step_25607 b m ι q φ n aux_sym_9845 g ⟨M₀, h0, h3⟩
  haveI := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  haveI := aux_decl_184 g.aux_sym_9845
  choose φ' hφ using fun j => aux_decl_171 (φ j) (g.aux_sym_4140 j)
  obtain rfl := _root_.funext hφ
  obtain ⟨W, _, _, _, w, hw⟩ := aux_sym_10583.D.aux_sym_296 (k := Ω) (ι := Fin 2) Ideal.isPrime_bot
  replace hw : AlgebraicIndependent Ω w := (RingHom.injective_iff_ker_eq_bot _).2 hw
  letI : Algebra κ W := ((algebraMap Ω W).comp (algebraMap κ Ω)).toAlgebra
  haveI : IsScalarTower κ Ω W := .of_algebraMap_eq' rfl
  haveI := charZero_of_injective_algebraMap (algebraMap Ω W).injective
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → W, t = (aux_sym_378 M₀ h0).aux_sym_387 w := ⟨_, rfl⟩
  have it : AlgebraicIndependent Ω t := ht ▸ aux_lem_15056 _ hw
  have K := aux_sym_110 aux_sym_5256 h_step_25607.subtype g.aux_sym_1457 h0 h3 hw ht
  have p0 := (g.aux_sym_1457.pr 0).2
  have mem : auxDef_76 f b (map (algebraMap Ω W) (q 0)) := aux_lem_9096 (ring_hom_of_alg_hom_lem aux_sym_5256 (IsScalarTower.toAlgHom κ Ω W) g.aux_sym_1457)
  have ev : eval (aux_sym_283 (ι 0) t) (map (algebraMap Ω W) (q 0)) = 0 :=
    (eval_map _ _ _).trans ((aux_eq_lem_13378 t _).symm.trans (by rw [p0.on, map_zero]))
  have aux_sym_9982 : AlgebraicIndependent κ (aux_sym_283 (ι 0) t) := algebraicIndependent_iff.2 fun G e => g.gen G (aux_lem_13051 p0
    (it.eq_zero_of_aeval_eq_zero _ ((aux_eq_lem_13378 t _).trans ((aeval_map_algebraMap Ω _ G).trans e))))
  have aux_sym_3843 : ∀ (L : Type) [Field L] [Algebra Ω L] (s : Fin 2 → L), aux_sym_283 (fun i => (aux_sym_378 M₀ h0).pull (ι 0 i)) s =
    aux_sym_283 (ι 0) ((aux_sym_378 M₀ h0).aux_sym_387 s) := fun L _ _ s => _root_.funext fun i => (aux_sym_378 M₀ h0).aeval_eq_lem_87 s _
  have co := fun l Ψ a ψ c => aux_sym_3150 (f := f) (l := l) (Ψ := Ψ) (ψ := ψ) (c := c)
    (fun i => (aux_sym_378 M₀ h0).aux_lem_10327 (p0.hom.1 i)) (Nat.mul_pos one_pos p0.aux_sym_233) hw a
  rw [aux_sym_3843, ← ht] at co
  generalize aux_sym_283 (ι 0) t = x at K ev aux_sym_9982 co
  generalize map (algebraMap Ω W) (q 0) = Q at K mem ev
  obtain ⟨Φ, hΦ⟩ := aux_sym_10583.D.aux_decl_416 (k := κ) (y := x) (y' := f.aux_sym_387 x) (((RingHom.injective_iff_ker_eq_bot _).1 aux_sym_9982).trans
    ((RingHom.injective_iff_ker_eq_bot _).1 (aux_lem_15056 f aux_sym_9982)).symm)
  have am : ∀ (σ : W →ₐ[κ] W) (G : aux_sym_328 κ 2), σ ∘ G.aux_sym_387 x = G.aux_sym_387 (σ ∘ x) := fun σ G =>
    _root_.funext fun _ => comp_aeval_apply _ _ _
  have aux_sym_9569 : ∀ l, ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) ∘ x = (f.pow l).aux_sym_387 x := fun l => by
    induction l with
    | zero => exact (f.aux_eq_lem_9012 0 x).symm
    | succ l ih => rw [aux_sym_328.aux_eq_lem_8236, aux_sym_328.aux_eq_lem_12705, ← ih, ← am, ← hΦ, pow_succ]; rfl
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_sym_6342 κ W f d2 b x aux_sym_9982
  obtain ⟨l, aux_sym_7933, hl⟩ := aux_sym_2416 Φ (congrFun hΦ) Φ.bijective
  have hx := aux_sym_9569 l
  have hq : Q ∣ up W (f.pow l) (aux_decl_78 _ Q) := (hl Q mem ev).1
  generalize ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) = Ψ at hx hq
  have x0 := aux_sym_9982.ne_zero 0
  obtain ⟨U, fin, K0⟩ := K 0
  replace K0 := fun (σ : W →ₐ[κ] W) (h : ∀ a ∈ aux_sym_138 x ∪ aux_decl_138 Q, σ a = a) => K0 σ (σ (x 0) / x 0)
    (div_ne_zero ((_root_.map_ne_zero σ).2 x0) x0) (_root_.funext fun i => by
      rw [f.aux_eq_lem_9012, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
        ← h _ (.inl ⟨i, 0, rfl⟩), ← map_mul, mul_div_cancel₀ _ x0]; rfl)
    ((ne_zero_of_alg_hom_lem_5 σ mem.1.ne_zero fun c e => h c (.inr e)).elim fun c e => by rw [aux_lem_32589, e.2]; exact dvd_mul_left _ _)
  have aux_sym_1524 : w 0 / w 1 ∈ aux_decl_224 κ (aux_sym_138 x) := aux_lem_26977 (Set.union_subset (aux_lem_17425 _) fun c e => aux_sym_6566.2 ((aux_sym_3055 Q mem ev).1 c e))
    (aux_sym_6566.2 (of_alg_hom_lem_146 (fin.subset (by
      rintro _ ⟨σ, rfl⟩
      exact (K0 (σ.restrictScalars κ).toAlgHom fun c e => σ.commutes ⟨c, subset_adjoin _ _ e⟩).1))))
  obtain ⟨-, h_step_41925, -, c₀, z₀, k₀⟩ := K0 (.id κ W) fun _ _ => rfl
  obtain ⟨_, -, K1⟩ := K l
  obtain ⟨-, h_step_39495, d₁, c₁, z₁, k₁⟩ := K1 Ψ 1 one_ne_zero (hx.trans (one_smul _ _).symm) hq
  obtain ⟨_, -, K2⟩ := K (l + l)
  obtain ⟨-, h_step_52831, -, c₂, z₂, k₂⟩ := K2 (Ψ.comp Ψ) 1 one_ne_zero (by
    rw [one_smul, aux_sym_328.aux_eq_lem_181, aux_sym_328.aux_eq_lem_12705, ← hx, ← am, ← hx]; rfl) (by
    have := map_dvd (aux_decl_78 Ψ) hq
    rw [eq_of_alg_hom_lem_134, MvPolynomial.map_map] at this
    rw [aux_sym_328.aux_eq_lem_181, aux_eq_lem_13959]
    exact hq.trans (map_dvd _ this))
  have dl : 2 ≤ (f.pow l).d := f.aux_eq_lem_5288 l ▸ d2.trans (Nat.le_self_pow aux_sym_7933.ne' _)
  have aux_sym_8463 : Transcendental κ (w 0 / w 1) := (aux_sym_6519 hw).of_tower_top κ
  obtain ⟨L, _, _, _, j, x, ψ, rfl, li, hj, sj⟩ := aux_decl_105 (f.pow l) aux_sym_9982 hx
  obtain ⟨u, hu⟩ := sj (aux_lem_26977 (aux_lem_15491 _) aux_sym_1524)
  have h_step_54024 : u ∈ aux_decl_224 κ (aux_sym_138 x) := (aux_sym_9434 j).1 (by rwa [eq_of_alg_hom_lem_103, hu])
  have h_step_37429 : Transcendental κ u := fun h => aux_sym_8463 (hu ▸ h.algHom j)
  by_cases h : ψ u ∈ aux_decl_224 κ {u}
  · obtain ⟨θ, c, e1, e2⟩ := aux_sym_6495 (κ := κ) hw ((aux_sym_378 M₀ h0).auxDef_36 (aux_decl_370 h_step_25607.subtype h_step_39495)) (by
      have := (aux_sym_9434 j).2 h
      rwa [Set.image_singleton, hj, hu, aux_sym_177 z₁ k₁, ht, ← aux_sym_328.aux_eq_lem_12705] at this)
    obtain ⟨R, r1, r2, aux_sym_1252⟩ := co l Ψ hx θ (c / c₁) (by
      rw [e2, k₁, aux_sym_328.aux_eq_lem_12705, ← ht, smul_smul, div_mul_cancel₀ _ z₁]) aux_sym_7933 (dl.trans_eq (e1.trans ((one_mul _).trans d₁)).symm)
      fun y => by
        rw [← hu, aux_iff_lem_1920, aux_iff_lem_1920]
        exact base κ L (f.pow l) dl x ψ u ⟨li, aux_sym_6566.1 h_step_54024, h_step_37429, aux_sym_6566.1 h⟩ y
    have z := g.fx l θ R M₀⁻¹ r1 (isUnit_nonsing_inv_det _ h0.isUnit).ne_zero fun s => by
      have := r2 (M₀⁻¹ *ᵥ s)
      rwa [aux_sym_3843, eq_of_matrix_det_lem_74, mulVec_mulVec, mul_nonsing_inv _ h0.isUnit, one_mulVec] at this
    exact (aux_lem_13696 aux_sym_8463 (aux_lem_26977 (aux_lem_15491 _) aux_sym_1524) fun y => aux_sym_1252 y fun s P hP => by rw [z P hP, map_zero]).elim
  have x0 := li.ind.ne_zero 0
  refine root κ _ kt f.d _ l f.F (f.pow l).F aux_sym_9845 ⟨d2, f.hom, f.aux_sym_8135⟩ aux_sym_7933 (_root_.funext (f.aux_eq_lem_9012 l))
    (aux_sym_6944 κ _ (Fin 2) L kt _ _ x ψ ![ψ u, u] aux_sym_9845 ⟨dl, (f.pow l).hom, (f.pow l).aux_sym_8135⟩ li (fun r hr => ?_)
      (aux_lem_12873 j (aux_sym_8060 it h_step_25607.subtype g.aux_sym_8060 ?_)))
  · rw [range_cons, range_cons_empty, Set.singleton_union]
    refine aux_sym_6566.1 (aux_sym_105 (mt aux_lem_22276.1 h_step_37429) h (Set.Subset.trans ?_ (aux_lem_26977 (aux_subset_lem_108 x0))))
    rintro _ (rfl | rfl | rfl)
    exacts [aux_lem_17425 _ hr, aux_lem_26977 (aux_subset_lem_52 (f.pow l) x0) (by
      have := (aux_sym_9434 ψ).2 h_step_54024
      rwa [eq_of_alg_hom_lem_103, show ψ ∘ x = (f.pow l).aux_sym_387 x from _root_.funext li.app] at this), h_step_54024]
  · have e1 : j (ψ u) = _ := (hj u).trans ((congrArg Ψ hu).trans (aux_sym_177 z₁ k₁))
    exact Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨h_step_39495, e1⟩, h_step_41925, hu.trans (aux_sym_177 z₀ k₀)⟩, Fin.forall_fin_two.2
      ⟨⟨h_step_52831, (hj _).trans ((congrArg Ψ ((hj u).trans (congrArg Ψ hu))).trans (aux_sym_177 z₂ k₂))⟩, h_step_39495, e1⟩⟩

end
end aux_sym_10004.aux_sym_8303
