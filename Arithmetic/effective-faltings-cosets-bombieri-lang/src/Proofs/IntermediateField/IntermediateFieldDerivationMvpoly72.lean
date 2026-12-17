module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly67

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs4813

theorem lin_indep_lem_62 {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem le_of_submodule_lin_indep_lem {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (aux_sym_6589 : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v aux_sym_6589 (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

theorem le_of_intermediate_field_derivation_lem_2 {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M]
    [Algebra L M] [IsScalarTower E L M] {n : Type} [Finite n] {ξ : n → L}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L))
    (hW : Function.Injective W) (w : Fin r → Fin g → M)
    (hw : ∀ D, (fun a => algebraMap L M (W D a)) ∈ Submodule.span M (Set.range w)) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := L) hξ
  obtain ⟨b, -⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range W)
  have htm : t ≤ m := by
    refine le_of_submodule_lin_indep_lem (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [aux_sym_2720 _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have h_step_37784 : m ≤ r := by
    refine le_of_submodule_lin_indep_lem (K := M) (v := fun s a => algebraMap L M (e s a))
      (lin_indep_lem_62 (σ := σ) fun s s' => ?_) w fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hw D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans h_step_37784

theorem aux_mem_lem_1580 {E K M : Type} [CommRing E] [Field K] [Field M] [Algebra E K] [Algebra E M]
    (f : K →ₐ[E] M) {g n : ℕ} (u : Fin n → Fin g → K) {v : Fin g → K} (aux_sym_6589 : v ∈ Submodule.span K (Set.range u)) :
    (fun a => f (v a)) ∈ Submodule.span M (Set.range fun t a => f (u t a)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 aux_sym_6589
  refine (Submodule.mem_span_range_iff_exists_fun M).2 ⟨fun t => f (c t), ?_⟩
  funext a
  simp [Finset.sum_apply, map_sum, map_mul]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem submodule_mem_of_derivation_alg_hom_lem (ω : AuxNs3590 ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) {n : ℕ} {y : Fin n → K} (hy : IsTranscendenceBasis E y)
    (bas : Fin n → Derivation E K K) (aux_sym_2060 : ∀ i j, bas i (y j) = if i = j then 1 else 0)
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.aux_sym_42 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun t a => j (ω.aux_sym_42 a o ξ (bas t))) := by
  classical
  let _ : Algebra K M := j.toRingHom.toAlgebra
  have : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have aux_sym_4200 := AuxNs6160.alg_hom_sum_eq_of_derivation_lem_3 (M := M) hy bas aux_sym_2060 D
  have hsum : (fun a => ω.aux_sym_42 a o (fun l => j (ξ l)) D) =
      ∑ t, D (j (y t)) • fun a => algebraMap K M (ω.aux_sym_42 a o ξ (bas t)) := by
    funext a
    simp only [AuxNs3590.aux_sym_42, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ t, D (j (y t)) * algebraMap K M (bas t (ξ l)) := fun l => aux_sym_4200 (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem aux_lem_19632 {ω : AuxNs3590 ρ} {E K K' : Type} [Field E] [Field K] [Field K'] [Algebra k E] [Algebra k K]
    [Algebra k K'] [Algebra E K] [Algebra E K'] [IsScalarTower k E K'] (G : ω.AuxNs4382) (hρ : AuxNs70 ρ)
    {P : G.AuxStruct13 K} {p : G.AuxStruct13 E} (h : P.AuxNs3351 E p) :
    P.AuxNs3351 E (G.map hρ (IsScalarTower.toAlgHom k E K') p) := by
  intro q e hq h0
  have hm := G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k E K') (AuxNs3590.AuxStruct13.aux_lem_21389 p)
  obtain ⟨u, -, hrep⟩ := hm.aux_lem_11091 (AuxNs3590.AuxStruct13.aux_lem_21389 (G.map hρ (IsScalarTower.toAlgHom k E K') p))
  rw [hrep, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K') (p.1.rep l)) q = algebraMap E K' (aeval p.1.rep q) :=
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Algebra.ofId E K') _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

variable (S : AuxNs1802) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem submodule_alg_hom_mem_of_derivation_lem {P : S.G.AuxStruct13 K} {δ : S.G.AuxStruct13 L} (aux_sym_8854 : S.AuxNs5559 P δ) {m p : ℕ}
    {e : Fin m → Fin S.ω.g → S.E} {lam : Fin p → Fin S.ω.g → S.E}
    (hN : ∀ v, (∃ D, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e))
    (aux_sym_6910 : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)))
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (j : L →ₐ[S.E] M)
    (D : Derivation S.E M M) :
    S.derivationDef_128 D (S.G.map S.homogeneous (j.restrictScalars S.k) δ) ∈
      Submodule.span M (Set.range fun s a => algebraMap S.E M (e s a)) := by
  have hδ : ∀ (D' : Derivation S.E L L) i, ∑ a, lam i a • S.derivationDef_128 D' δ a = 0 := by
    intro D' i
    refine aux_sym_8854 (lam i) (fun v aux_sym_6589 => ?_) D'
    have h1 := (aux_sym_6910 S.E v).2 (by simpa using (hN v).1 aux_sym_6589)
    simpa only [smul_eq_mul] using h1 i
  have aux_sym_6589 := (S.derivation_submodule_iff_of_alg_hom_lem j (fun _ : Unit => δ)
    (fun _ => S.derivationDef_128 D (S.G.map S.homogeneous (j.restrictScalars S.k) δ))).1 ⟨D, fun _ => rfl⟩
  have hv' := Submodule.mem_map_of_mem (f := (LinearMap.proj () : (Unit → Fin S.ω.g → M) →ₗ[M] _)) aux_sym_6589
  rw [Submodule.map_span] at hv'
  refine Submodule.span_le.2 ?_ hv'
  rintro _ ⟨_, ⟨D', rfl⟩, rfl⟩
  refine (aux_sym_6910 M _).1 fun i => ?_
  have := congrArg j (hδ D' i)
  simpa only [LinearMap.proj_apply, map_sum, map_smul, AlgHom.map_smul_of_tower, map_zero] using this

theorem aux_lem_20632 {P : S.G.AuxStruct13 K} {δ : S.G.AuxStruct13 L} (hgen : S.AuxNs48 P) (aux_sym_8854 : S.AuxNs5559 P δ)
    {c c' : S.G.AuxStruct13 S.E} (hc : δ.AuxNs3351 S.E c) (hc' : δ.AuxNs3351 S.E c') :
    (P - S.const K c).AuxNs3351 S.E (P - S.const K c') := by
  classical
  obtain ⟨o, ξ, hξ, hP, h_step_41060⟩ := hgen
  obtain ⟨m, p, e, lam, -, hN, aux_sym_6910⟩ := S.submodule_lin_indep_iff_lem P
  obtain ⟨n, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := K) h_step_41060
  obtain ⟨bas, aux_sym_2060⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (C := K) (K := K) hy
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E K L
  have hci : S.ω.auxDef_5983 o fun l => i (ξ l) :=
    ⟨hξ.1, by simp [hξ.2.1], fun i' =>
      (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (i.restrictScalars S.k) ξ (S.ρ i')).trans (by rw [hξ.2.2 i', map_zero])⟩
  have h_step_48818 : ∀ s, (fun a => algebraMap S.E M (e s a)) ∈
      Submodule.span M (Set.range fun t a => i (S.ω.aux_sym_42 a o ξ (bas t))) := by
    intro s
    obtain ⟨D, hD⟩ := (hN (e s)).2 (Submodule.subset_span ⟨s, rfl⟩)
    have aux_sym_6589 : ∀ a, S.ω.aux_sym_42 a o ξ D = algebraMap S.E K (e s a) := fun a =>
      (S.G.aux_lem_11449 S.homogeneous a (D.restrictScalars S.k) hP hξ).symm.trans (congrFun hD a)
    have h3 : (fun a => algebraMap S.E M (e s a)) = fun a => i (S.ω.aux_sym_42 a o ξ D) := by
      funext a
      rw [aux_sym_6589 a, i.commutes]
    rw [h3]
    simpa only [AlgHom.id_apply] using
      aux_mem_lem_1580 i _ (submodule_mem_of_derivation_alg_hom_lem S.ω o ξ hy (fun t => bas t) aux_sym_2060 (AlgHom.id S.E K) D)
  have h_step_40482 : P.AuxNs3351 S.E P := fun _ _ _ h => h
  have S1 := S.G.of_alg_hom_lem_202 S.homogeneous i j hi h_step_40482 (aux_lem_19632 (K' := K) S.G S.homogeneous hc)
  have aux_sym_7370 := S.G.of_alg_hom_lem_202 S.homogeneous i j hi h_step_40482 (aux_lem_19632 (K' := K) S.G S.homogeneous hc')
  obtain ⟨b, δ', x, h_step_14344, hx, h_step_53108, hxc, -⟩ := S1.aux_lem_7012 S.homogeneous
  have h_step_12858 : IntermediateField.adjoin S.E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← h_step_41060]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin S.E (Set.range x)
    let aux_sym_10451 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    let aux_sym_7006 : Fin (S.r + 1) → F := fun l => algebraMap S.E F ((-c).1.rep l)
    have hPx : (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c).AuxNs346
        fun l => (F.val.restrictScalars S.k) (aux_sym_10451 l) := hx
    have hsy : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (-c)).AuxNs346
        fun l => (F.val.restrictScalars S.k) (aux_sym_7006 l) :=
      S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (AuxNs3590.AuxStruct13.aux_lem_21389 (-c))
    obtain ⟨z, hz, -⟩ := S.G.exists_of_alg_hom_lem_9 (F.val.restrictScalars S.k) Subtype.val_injective
      (F.val.restrictScalars S.k) aux_sym_10451 aux_sym_7006 hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨u, -, h_step_55988⟩ := hz.aux_lem_11091 hP
    have ho : u * ((z o : F) : K) = 1 := by
      have := congrFun h_step_55988 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have huF : u ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_step_55988 l]
    exact mul_mem huF (z l).2
  have h_step_44582 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤ n := by
    let F := IntermediateField.adjoin S.E (Set.range δ')
    let h_step_45728 : Fin (S.r + 1) → F := fun l => ⟨δ' l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    have h_step_10737 : IntermediateField.adjoin S.E (Set.range h_step_45728) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have aux_sym_10160 : S.ω.auxDef_5983 b h_step_45728 := ⟨h_step_53108.1, Subtype.ext h_step_53108.2.1, fun i' => Subtype.val_injective
      ((AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (F.val.restrictScalars S.k) h_step_45728 (S.ρ i')).symm.trans (h_step_53108.2.2 i'))⟩
    let W := AuxNs6160.auxDef_9988 (E := S.E) S.ω b h_step_45728
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := S.spanning F b h_step_45728 aux_sym_10160 (D.restrictScalars S.k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range h_step_45728)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_step_10737 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range h_step_45728)))
    obtain ⟨o', ζ, h_step_42071, hζ⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous δ
    have h_step_40949 : S.ω.auxDef_5983 o' fun l => j (ζ l) :=
      ⟨h_step_42071.1, by simp [h_step_42071.2.1], fun i' =>
        (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (j.restrictScalars S.k) ζ (S.ρ i')).trans (by rw [h_step_42071.2.2 i', map_zero])⟩
    have h_step_48323 : ∀ D, (fun a => algebraMap F M (W D a)) ∈
        Submodule.span M (Set.range fun t a => i (S.ω.aux_sym_42 a o ξ (bas t))) := by
      intro D
      obtain ⟨D₂, h_step_1551⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (C := F) (K := M) D
      have h_step_8187 := S.G.aux_lem_17408 S.homogeneous (i.restrictScalars S.k) hP
      have h_step_21208 := S.G.aux_lem_17408 S.homogeneous (j.restrictScalars S.k) hζ
      have aux_sym_7047 : (fun a => algebraMap F M (W D a)) =
          (fun a => S.ω.aux_sym_42 a o (fun l => i (ξ l)) D₂) - fun a => S.ω.aux_sym_42 a o' (fun l => j (ζ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (S.G.invariant M _ _ _ _ δ' o o' b h_step_8187 h_step_21208 h_step_14344 hci h_step_40949 h_step_53108 a (D₂.restrictScalars S.k))
        simp only [W, AuxNs6160.auxDef_9988, LinearMap.coe_mk, AddHom.coe_mk, AuxNs3590.aux_sym_42, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (F.val.restrictScalars S.k) h_step_45728 _).symm
        · exact (h_step_1551 (h_step_45728 l)).symm
      rw [aux_sym_7047]
      refine Submodule.sub_mem _ (submodule_mem_of_derivation_alg_hom_lem S.ω o ξ hy (fun t => bas t) aux_sym_2060 i D₂) ?_
      have h1 := submodule_alg_hom_mem_of_derivation_lem S aux_sym_8854 hN aux_sym_6910 j D₂
      have h2 : S.derivationDef_128 D₂ (S.G.map S.homogeneous (j.restrictScalars S.k) δ) =
          fun a => S.ω.aux_sym_42 a o' (fun l => j (ζ l)) D₂ :=
        funext fun a => S.G.aux_lem_11449 S.homogeneous a _ h_step_21208 h_step_40949
      rw [h2] at h1
      exact Submodule.span_le.2 (Set.range_subset_iff.2 h_step_48818) h1
    exact le_of_intermediate_field_derivation_lem_2 h_step_10737 W hW _ h_step_48323
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) := by
    rw [h_step_12858, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact h_step_44582
  exact (S1.of_intermediate_field_lem_3 h_step_14344 hx h_step_53108.2.1 hxc.2.1 ht).trans aux_sym_7370

end AuxNs4813

theorem aux_lem_10315 : AuxNs4813 := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen aux_sym_8854 c hc c' hc'
  rw [AuxNs1802.aux_iff_lem_1318]
  intro p hp
  have h2 := S.G.aux_lem_16721 S.homogeneous (AuxNs4813.aux_lem_20632 S hgen aux_sym_8854 hc hc') (-c)
  have h3 := S.G.aux_lem_16721 S.homogeneous (show P.AuxNs3351 S.E p from hp) (-(c - c'))
  simp only [AuxNs1802.const, map_neg, sub_neg_eq_add, sub_add_cancel, S.G.aux_eq_lem_282 S.homogeneous] at h2 h3
  show P.AuxNs3351 S.E (p + (c - c'))
  refine h2.trans ?_
  convert h3 using 2
  rw [map_sub]
  abel_nf

end AuxNs3019.AuxNs3294
