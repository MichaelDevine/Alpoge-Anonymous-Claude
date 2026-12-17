module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective3
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq8
import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq46

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem option_aeval_eq_of_mvpoly_lem_15 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem aux_lem_29959 {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, aux_sym_9536 g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (AuxNs4688.aux_sym_6781 hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem exists_of_intermediate_field_lem (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.auxDef_5983 o ξ) (h_step_48506 : ∀ l, ξ l ∈ K) : ∃ P : S.G.AuxStruct13 K, P.AuxNs346 fun l => ⟨ξ l, h_step_48506 l⟩ := by
  refine AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, h_step_48506 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem aux_lem_9416 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_23698 : AuxNs4747 G) (S : AuxNs1802) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.AuxNs1184 g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (aux_sym_7894 : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, aux_sym_9536 m (fun t : T' => W t) (W i)) (hspec : AuxNs2546 S.E W aux_sym_7894)
    (h_step_7366 : ∀ h : MvPolynomial ι ℤ, aux_sym_388 (G^[50] m) h → aeval W h ≠ 0 → aeval aux_sym_7894 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (h_step_22518 : Fin (S.r + 1) → ι) (h_step_42550 : S.G.AuxStruct13 Ω₁)
    (h_step_55213 : h_step_42550.AuxNs346 fun l => W (h_step_22518 l)) (h_step_14003 : S.ω.auxDef_5983 o fun l => W (h_step_22518 l)) (x : S.G.AuxStruct13 S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.AuxNs346 w) (h_step_42629 : ∀ l, aux_sym_7894 (h_step_22518 l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : AuxNs1889 e ξ T w) :
    ∃ (h_step_565 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.AuxStruct13 Ω₁), Q₀.AuxNs346 h_step_565 ∧ S.ω.auxDef_5983 o h_step_565 ∧ S.aux_sym_2671 (h_step_42550 - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.derivationDef_128 D h_step_42550 a = 0) → ∀ l, D (h_step_565 l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.derivationDef_128 D h_step_42550 = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (h_step_22518 t)) ∧ ∀ l, aux_sym_9536 g (fun t : T => W (h_step_22518 t)) (h_step_565 l) := by
  classical
  obtain ⟨h_step_24241, h_step_39708, h_step_1164, h_step_56110⟩ := Ψ.sized
  have h_step_40784 : G m ≤ G^[50] m := by
    have h := hG.aux_sym_3857 (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_step_51875 : AuxNs1889 (G m) W T' aux_sym_7894 := of_mvpoly_finset_lem_15 hspec hind fun h hb => h_step_7366 h (hb.mono h_step_40784)
  have h_step_51250 : W (h_step_22518 o) = 1 := h_step_14003.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (h_step_22518 o) - 1) (by simp [h_step_51250])
    rw [← h_step_42629 o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.aux_sym_2671 P := (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_39708 hxw h_step_24241.2.1 hwo).2 hgen.1
  have hPs : P.AuxNs3351 S.E h_step_42550 :=
    h_step_23698 S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' aux_sym_7894 hcard hind h_step_51875 h_step_42550 x (fun l => X (h_step_22518 l))
      (fun l => W (h_step_22518 l)) (by simpa using h_step_55213) (by simpa [h_step_42629] using hxw) h_step_55213 (fun l => hsize (h_step_22518 l)) hx
  have h_step_3791 : AuxNs2546 S.E ξ fun l => W (h_step_22518 l) :=
    (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_39708 h_step_55213 h_step_24241.2.1 h_step_51250).1 hPs
  have h_step_36468 : AlgebraicIndependent ℚ fun t : T => W (h_step_22518 t) := by
    by_contra h_step_32633
    have h_step_29488 : AlgebraicIndependent ℚ fun t : T' => W t := (S.aux_iff_lem_1309 _).1 hind
    have aux_sym_9871 : AuxNs1828.AuxStruct302 { K := Ω₁, τ := T', y := fun t : T' => W t, indep := h_step_29488 } m
        (fun t : T => W (h_step_22518 t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := (hT.1.2.2.1 : AuxNs32.auxDef_230 G) _ m T _ aux_sym_9871 h_step_32633
    refine hgen.2 ⟨H, h_step_8519, h_step_53716.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => h_step_22518 t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact h_step_21811)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, h_step_42629] using h1
  have h_step_15053 : AlgebraicIndependent S.E fun t : T => W (h_step_22518 t) := (S.aux_iff_lem_1309 _).2 h_step_36468
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have h_step_48506 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have h_step_39752 : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    aux_lem_29959 h_step_1164 Ψ.aux_sym_10975.2.2
  obtain ⟨f, hf⟩ := aux_eq_lem_4518 ξ (fun l => W (h_step_22518 l)) T
    (fun l => AuxNs4688.aux_sym_6781 h_step_1164 (h_step_56110 l)) h_step_3791 h_step_15053 K h_step_48506 hK
  obtain ⟨aux_sym_7290, hPK⟩ := exists_of_intermediate_field_lem S K h_step_24241 h_step_48506
  obtain ⟨aux_sym_4436, h_step_21179⟩ := exists_of_intermediate_field_lem S K Ψ.aux_sym_10975.1 h_step_39752
  have h_step_44488 : S.G.map S.homogeneous (K.val.restrictScalars S.k) aux_sym_7290 = P :=
    (S.G.aux_lem_17408 S.homogeneous _ hPK).ext h_step_39708
  have h_step_52439 : S.G.map S.homogeneous (K.val.restrictScalars S.k) aux_sym_4436 = Ψ.Q :=
    (S.G.aux_lem_17408 S.homogeneous _ h_step_21179).ext Ψ.aux_sym_10975.2.1
  have h_step_24632 : h_step_42550.AuxNs346 fun l => f ⟨ξ l, h_step_48506 l⟩ := by simpa only [hf] using h_step_55213
  have h_step_46511 : S.G.map S.homogeneous (f.restrictScalars S.k) aux_sym_7290 = h_step_42550 :=
    (S.G.aux_lem_17408 S.homogeneous _ hPK).ext h_step_24632
  obtain ⟨Q₀, h_step_38679⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) aux_sym_4436 = Q₀ := ⟨_, rfl⟩
  have h_step_5307 : Q₀.AuxNs346 fun l => f ⟨Ψ.η l, h_step_39752 l⟩ := h_step_38679 ▸ S.G.aux_lem_17408 S.homogeneous _ h_step_21179
  refine ⟨fun l => f ⟨Ψ.η l, h_step_39752 l⟩, Q₀, h_step_5307, ⟨Ψ.aux_sym_10975.1.1, ?_, AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 S.homogeneous h_step_5307⟩,
    ?_, fun D hD l => ?_, fun v => ?_, h_step_36468, fun l => ?_⟩
  · change f ⟨Ψ.η o, h_step_39752 o⟩ = 1
    rw [show (⟨Ψ.η o, h_step_39752 o⟩ : K) = 1 from Subtype.ext Ψ.aux_sym_10975.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (aux_sym_7290 - aux_sym_4436) := by
      rw [map_sub, h_step_44488, h_step_52439]
    have h2 : h_step_42550 - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (aux_sym_7290 - aux_sym_4436) := by
      rw [map_sub, h_step_46511, h_step_38679]
    rw [h2, S.eq_of_alg_hom_lem_17, ← Ψ.fld_1642, h1, S.eq_of_alg_hom_lem_17]
  · exact aux_lem_10770 S K f h_step_39708 h_step_24241 h_step_48506 Ψ.lam ⟨Ψ.η l, h_step_39752 l⟩ (fun D' hD' => Ψ.aux_sym_1057 D' hD' l) h_step_24632 D hD
  · have e1 := S.derivation_alg_hom_iff_lem_2 K.val aux_sym_7290 v
    rw [h_step_44488] at e1
    have e2 := S.derivation_alg_hom_iff_lem_2 f aux_sym_7290 v
    rw [h_step_46511] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := Ψ.aux_sym_10975.2.2 l
    refine ⟨H, h_step_8519, h_step_53716, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, h_step_39752 l⟩ : K) fun t => ⟨ξ t, h_step_48506 t⟩) H = 0 :=
      Subtype.val_injective ((option_aeval_eq_of_mvpoly_lem_15 K.val.toRingHom _ _ H).trans h_step_21811)
    have h := option_aeval_eq_of_mvpoly_lem_15 f.toRingHom (⟨Ψ.η l, h_step_39752 l⟩ : K) (fun t : T => ⟨ξ t, h_step_48506 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end AuxNs3019.AuxNs3294.AuxNs4625
