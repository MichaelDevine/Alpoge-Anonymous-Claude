module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.MvPolynomial.MvpolyLinIndepAlgHom2
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq46
public import Proofs.IntermediateField.IntermediateFieldSubalgebraFinset

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4688
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3590

variable (S : AuxNs1802) {K₀ L : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aux_lem_4060 {P : S.G.AuxStruct13 K₀} (hP : S.aux_sym_2671 P = Set.univ) (M : Type) [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.AuxStruct13 M) : P.AuxNs3351 S.E X := by
  rw [← AuxNs1802.aux_iff_lem_537, hP]
  intro q e hq h_step_17180
  exact (AuxNs1802.aux_iff_lem_537 S X X).2 (fun q e hq h0 => h0) q e hq fun p _ => h_step_17180 p (Set.mem_univ p)

private theorem alg_hom_ne_zero_lem_44 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, aux_sym_5952⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J aux_sym_5952 => h J aux_sym_5952)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

theorem aux_exists_lem_169 (δ : S.G.AuxStruct13 L) : ∃ e : S.G.AuxStruct13 S.E, δ.AuxNs3351 S.E e := by
  classical
  obtain ⟨o, b, hbc, hb⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous δ
  let A : Subalgebra S.E L := Algebra.adjoin S.E (Set.range b)
  haveI : Algebra.FiniteType S.E A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨(Set.finite_range b).toFinset, by simp [A]⟩
  obtain ⟨ψ, -⟩ := alg_hom_ne_zero_lem_44 (E := S.E) (A := A) (one_ne_zero (α := A))
  let aux_sym_5053 : Fin (S.r + 1) → A := fun l => ⟨b l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  have hρ : ∀ i, aeval (fun l => ψ (aux_sym_5053 l)) (S.ρ i) = 0 := fun i => by
    have h0 : aeval aux_sym_5053 (S.ρ i) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (A.val.restrictScalars S.k) aux_sym_5053 (S.ρ i)).symm.trans (hbc.2.2 i)
    exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (ψ.restrictScalars S.k) aux_sym_5053 (S.ρ i)).trans (by rw [h0, map_zero])
  have hbo : aux_sym_5053 o = 1 := Subtype.ext hbc.2.1
  obtain ⟨e, he⟩ : ∃ e : S.G.AuxStruct13 S.E, e.AuxNs346 fun l => ψ (aux_sym_5053 l) :=
    AuxStruct13.aux_sym_4080 S.homogeneous hρ ⟨o, hbc.1, by simp [hbo]⟩
  exact ⟨e, AuxStruct13.aux_sym_1130 A.val Subtype.val_injective ψ aux_sym_5053 hb he⟩

theorem aeval_mem_lem_8 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (F : IntermediateField S.E K) {n : Type} (v : n → K) (aux_sym_6589 : ∀ s, v s ∈ F) (p : MvPolynomial n S.k) :
    aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (aux_sym_6589 i)

theorem intermediate_field_alg_hom_le_lem {g : ℕ} (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZc : S.ω.auxDef_5983 h_step_41578 ζ) (aux_sym_5944 : Z.AuxNs346 ζ)
    (h_step_12450 : AlgebraicIndependent S.E fun t : T₀ => ζ t) (h_step_44884 : ∀ l, aux_sym_9536 g (fun t : T₀ => ζ t) (ζ l))
    (h_step_18853 : S.aux_sym_2671 Z = Set.univ) (δ : S.G.AuxStruct13 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hbc : S.ω.auxDef_5983 o b) (hb : δ.AuxNs346 b)
    (aux_sym_6026 : AlgebraicIndependent S.E fun t : T => b t) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (aux_sym_10735 : Fin (S.r + 1) → Ω)
      (t : Finset (Fin (S.r + 1))),
      (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z + S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).AuxNs346 aux_sym_10735 ∧
      aux_sym_10735 h_step_41578 = 1 ∧ AuxNs2546 S.E ζ aux_sym_10735 ∧ AuxNs2546 S.E aux_sym_10735 ζ ∧ t ⊆ T₀ ∧ T.card ≤ t.card ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => aux_sym_10735 s) fun s : t => i₀ (ζ s)) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => aux_sym_10735 s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => aux_sym_10735 s) fun s : t => i₀ (ζ s)))) (i₁ (b l))) ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K₂, _, _, _, _, j₀, j₁, hinj⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E K₀ L
  haveI : IsScalarTower S.k S.E (AlgebraicClosure K₂) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k K₂ (AlgebraicClosure K₂), IsScalarTower.algebraMap_apply S.k S.E K₂,
      ← IsScalarTower.algebraMap_apply S.E K₂ (AlgebraicClosure K₂)]
  let ι₂ : K₂ →ₐ[S.E] AlgebraicClosure K₂ := IsScalarTower.toAlgHom S.E K₂ _
  let i₀ : K₀ →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₀
  let i₁ : L →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₁
  have h_step_25234 : Function.Injective (Algebra.TensorProduct.productMap i₀ i₁) := by
    have e : Algebra.TensorProduct.productMap i₀ i₁ = ι₂.comp (Algebra.TensorProduct.productMap j₀ j₁) :=
      Algebra.TensorProduct.ext' fun a c => by simp [i₀, i₁]
    rw [e]
    exact ι₂.toRingHom.injective.comp hinj
  set Z' := S.G.map S.homogeneous (i₀.restrictScalars S.k) Z with hZ'
  set δ' := S.G.map S.homogeneous (i₁.restrictScalars S.k) δ with aux_sym_5513
  obtain ⟨e, he⟩ := aux_exists_lem_169 S δ
  have h_step_27986 : ∀ p : S.G.AuxStruct13 S.E, (Z' + δ').AuxNs3351 S.E p := fun p => by
    have h1 : Z.AuxNs3351 S.E (p - e) := by
      have : p - e ∈ S.aux_sym_2671 Z := by rw [h_step_18853]; trivial
      exact this
    have h2 : (-δ).AuxNs3351 S.E (-e) := by simpa using AuxNs1802.aux_lem_25160 S he (-1)
    have h3 := AuxNs3590.AuxNs4382.of_alg_hom_lem_202 S.G S.homogeneous i₀ i₁ h_step_25234 h1 h2
    simpa [map_neg, sub_neg_eq_add] using h3
  have hxu : S.aux_sym_2671 (Z' + δ') = Set.univ := Set.eq_univ_of_forall h_step_27986
  have h_step_48475 : (Z' + δ').AuxNs3351 S.E Z := aux_lem_4060 S hxu K₀ Z
  have h_step_52480 : Z.AuxNs3351 S.E (Z' + δ') := aux_lem_4060 S h_step_18853 _ _
  have hx0 : (Z' + δ').1.rep h_step_41578 ≠ 0 :=
    h_step_48475.aux_sym_356 (AuxStruct13.aux_lem_21389 _) aux_sym_5944 (by rw [hZc.2.1]; exact one_ne_zero)
  set aux_sym_10735 := ((Z' + δ').1.rep h_step_41578)⁻¹ • (Z' + δ').1.rep with h_step_32124
  have hxh : (Z' + δ').AuxNs346 aux_sym_10735 := (AuxStruct13.aux_lem_21389 _).smul (inv_ne_zero hx0)
  have hxo : aux_sym_10735 h_step_41578 = 1 := by simp [aux_sym_10735, hx0]
  have h_step_7928 : AuxNs2546 S.E ζ aux_sym_10735 := (AuxStruct13.mvpoly_aeval_iff_lem_9 aux_sym_5944 hxh hZc.2.1 hxo).1 h_step_52480
  have h_step_48369 : AuxNs2546 S.E aux_sym_10735 ζ := (AuxStruct13.mvpoly_aeval_iff_lem_9 hxh aux_sym_5944 hxo hZc.2.1).1 h_step_48475
  have hyi := AuxNs4208.aux_lem_1474 i₀ i₁ h_step_25234 h_step_12450 aux_sym_6026
  let ζ' : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₁ (b l)
  have hxi : AlgebraicIndependent S.E fun s : T₀ => aux_sym_10735 s := by
    rw [algebraicIndependent_iff] at h_step_12450 ⊢
    intro q hq
    apply h_step_12450 q
    have h := h_step_48369 (rename Subtype.val q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hxs : ∀ l, aux_sym_9536 g (fun s : T₀ => aux_sym_10735 s) (aux_sym_10735 l) := fun l => by
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := h_step_44884 l
    refine ⟨H, h_step_8519, h_step_53716, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_step_7928 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) H))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_step_21811)
    rw [aeval_map_algebraMap, aeval_rename, ← e aux_sym_10735] at h1
    exact h1
  have h_step_48955 : ∀ l, aux_sym_9536 g (fun s : T₀ => ζ' s) (ζ' l) := fun l => by
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := h_step_44884 l
    refine ⟨H, h_step_8519, h_step_53716, ?_⟩
    have h := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (i₀.restrictScalars ℤ)
      (fun o : Option T₀ => o.elim (ζ l) fun s : T₀ => ζ s) H
    rw [h_step_21811, map_zero] at h
    have e : (fun o : Option T₀ => o.elim (ζ' l) fun s : T₀ => ζ' s) =
        fun o => (i₀.restrictScalars ℤ) (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  have h_step_31018 : AlgebraicIndependent S.E fun s : T₀ => ζ' s := hyi.comp Sum.inl Sum.inl_injective
  let B : Set (AlgebraicClosure K₂) := Set.range (fun s : T₀ => aux_sym_10735 s) ∪ ζ' '' ↑T₀
  have h_step_33645 : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin S.E B) a := fun a ha =>
    isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin _ _ ha⟩ : IntermediateField.adjoin S.E B)
  have hxa : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (aux_sym_10735 l) := fun l =>
    intermediate_field_lem_41 B _ (by rintro a ⟨s, rfl⟩; exact h_step_33645 _ (Or.inl ⟨s, rfl⟩))
      (aux_sym_6781 hxi (hxs l))
  have h_step_29215 : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (ζ' l) := fun l =>
    intermediate_field_lem_41 B _ (by rintro a ⟨s, rfl⟩; exact h_step_33645 _ (Or.inr ⟨s, s.2, rfl⟩))
      (aux_sym_6781 h_step_31018 (h_step_48955 l))
  let F : IntermediateField S.E (AlgebraicClosure K₂) :=
    IntermediateField.adjoin S.E (Set.range aux_sym_10735 ∪ Set.range ζ')
  have hbF : ∀ l, b₁ l ∈ F := by
    have h_step_37559 : Z'.AuxNs346 ζ' := S.G.aux_lem_17408 S.homogeneous _ aux_sym_5944
    have h_step_48979 : δ'.AuxNs346 b₁ := S.G.aux_lem_17408 S.homogeneous _ hb
    obtain ⟨j, l₀, hjl⟩ := S.G.complete _ (Z' + δ') Z' _ _ hxh h_step_37559
    have hw : (Z' + δ' - Z').AuxNs346 fun m => aeval (Sum.elim aux_sym_10735 ζ') (S.G.law j m) :=
      S.G.sound _ (Z' + δ') Z' _ _ hxh h_step_37559 j l₀ hjl
    rw [add_sub_cancel_left] at hw
    have h_step_35565 : ∀ m, aeval (Sum.elim aux_sym_10735 ζ') (S.G.law j m) ∈ F := fun m =>
      aeval_mem_lem_8 S F _ (by
        rintro (s | s)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨s, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, rfl⟩)) _
    obtain ⟨u, -, hu⟩ := hw.aux_lem_11091 h_step_48979
    have hu' : u = (aeval (Sum.elim aux_sym_10735 ζ') (S.G.law j o))⁻¹ := by
      have := congrFun hu o
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h1 : b₁ o = 1 := by simp [b₁, hbc.2.1]
      rw [h1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    intro l
    rw [show b₁ l = u * aeval (Sum.elim aux_sym_10735 ζ') (S.G.law j l) from by
      have := congrFun hu l; simpa using this, hu']
    exact mul_mem (inv_mem (h_step_35565 o)) (h_step_35565 l)
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (b₁ l) := fun l =>
    intermediate_field_lem_41 B (Set.range aux_sym_10735 ∪ Set.range ζ')
      (by rintro a (⟨m, rfl⟩ | ⟨m, rfl⟩); exacts [hxa m, h_step_29215 m])
      (isAlgebraic_algebraMap (⟨b₁ l, hbF l⟩ : F))
  obtain ⟨t, h_step_55072, h_step_41242, hva, hcard⟩ := aux_lem_5432 (fun s : T₀ => aux_sym_10735 s) ζ' T₀
    (Sum.elim (fun s : T₀ => ζ' s) fun s : T => b₁ s) hxi hyi
    (by rintro (s | s); exacts [h_step_33645 _ (Or.inr ⟨s, s.2, rfl⟩), hba s])
  refine ⟨AlgebraicClosure K₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₀, i₁, aux_sym_10735,
    t, hxh, hxo, h_step_7928, h_step_48369, h_step_55072, ?_, h_step_41242, fun l => ⟨hva _ (h_step_29215 l), hva _ (hba l)⟩, hyi⟩
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

end AuxNs3019.AuxNs3294.AuxNs4688
