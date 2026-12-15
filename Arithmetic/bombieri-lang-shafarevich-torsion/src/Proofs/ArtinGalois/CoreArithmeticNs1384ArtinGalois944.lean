import Proofs.AbelianHeights.AbelianHeightsNs356AbelianHeights818
import Proofs.SchemesCurves.CoreArithmeticNs1384Algebraic2
import Proofs.MatrixLinear.CoreArithmeticNs2522PrimeExistsPred52
import Proofs.CoreArithmetic.CoreArithmeticNs120ComputableEq736
import Proofs.MatrixLinear.CoreArithmeticNs1526IdealAbsMem
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic584
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart32
import Proofs.CoreArithmetic.CoreArithmeticNs2522SumLe468
import Proofs.SchemesCurves.CoreArithmeticNs2522AbsLe20

namespace CoreArithmeticNs1384

open CategoryTheory AlgebraicGeometry MonObj NumberField IntermediateField Height Module Matrix SchemesCurvesGaloisNs4 CoreArithmeticNs2522
  CoreArithmeticNs120 CoreArithmeticNs1526

def artinGaloisDef_944 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * CoreArithmeticNs120.abelianHeightsDef_6 b n (abelianHeightsDef_378 b n (artinGaloisDef_182 e C b))

def IsComputableEqPred : Prop := CMFieldProperties ∧ ∀ e C, (WittSubspaceNs424.PolynomialRingsNs780 e C → PolynomialRingsNs100 (coreArithmeticDef_1784 e C) ∧
  Torsion2 (torsionBound e C) ∧ Count2 (artinGaloisDef_944 e C) ∧ IsMatrixIffPred fun T => coreArithmeticDef_1296 T e C) ∧
    (Computable e → Computable₂ C →
      Computable (coreArithmeticDef_1784 e C) ∧ Computable₂ (torsionBound e C) ∧ Computable₂ (artinGaloisDef_944 e C))

variable {K : Ground} {A B : AbelianVariety K} {b n m g : ℕ}

abbrev AbelianVariety.abelianHeightsDef_818 {F : Type} [Field F] (A : AbelianVariety F) : SchemesCurvesNs602 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev IsAbelianHeightsIffPred16 (A : SchemesCurvesNs602 K) : AbelianVariety K := ⟨.mk A.X, A.proper, A.integral⟩

theorem core_arithmetic_iff_lem_70 {w} : A.ArtinGaloisNs3078 w ↔ SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A.abelianHeightsDef_818 w :=
  AbelianHeightsNs356.core_arithmetic_iff_lem_70 (A := AbelianHeightsNs356.IsAbelianHeightsIffPred16 A.abelianHeightsDef_818)

theorem core_arithmetic_iff_lem_972 [NumberField K] {δ : 𝓞 K} : A.AbsStruct18 b δ ↔ CoreArithmeticNs2522.AbsStruct18 b (δ : K) A.abelianHeightsDef_818 :=
  AbelianHeightsNs356.core_arithmetic_iff_lem_972 (A := AbelianHeightsNs356.IsAbelianHeightsIffPred16 A.abelianHeightsDef_818)

theorem core_arithmetic_iff_lem_938 {o Z} : A.ConvexMeasureConeNs22 o Z ↔ ∃ c : CoreArithmeticNs2522.WittSubspaceNs1084 A.X (Fin m),
    c.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 A.abelianHeightsDef_818).artinGaloisDef_16 o ∧
      ∀ y, (∃ P : CoreArithmeticNs1034 A.abelianHeightsDef_818, c.SchemesCurvesNs414 P.artinGaloisDef_16 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem abelian_heights_eq_lem_2760 (h : Isomorphic A.abelianHeightsDef_818 B.abelianHeightsDef_818) : Nonempty (A.toGrp ≅ B.toGrp) :=
  AbelianHeightsNs356.abelian_heights_eq_lem_2760 (A := AbelianHeightsNs356.IsAbelianHeightsIffPred16 A.abelianHeightsDef_818) (B := AbelianHeightsNs356.IsAbelianHeightsIffPred16 B.abelianHeightsDef_818) h

theorem artin_galois_prop_lem_1018 {o} {Z : Set (Fin m → _)} (h : A.ConvexMeasureConeNs22 o Z) (h' : B.ConvexMeasureConeNs22 o Z) :
    Isomorphic A.abelianHeightsDef_818 B.abelianHeightsDef_818 :=
  have ⟨c, o₁, h⟩ := core_arithmetic_iff_lem_938.1 h
  have ⟨c', o₂, h'⟩ := core_arithmetic_iff_lem_938.1 h'
  schemes_curves_prop_lem_506 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂

theorem artin_galois_eq_lem_9964 (f : A.toGrp ≅ B.toGrp) : A.primeSpectrumDef_2 = B.primeSpectrumDef_2 := by
  have e : A.X.left ≅ B.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso f)
  unfold AbelianVariety.primeSpectrumDef_2
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]

theorem artin_galois_eq_lem_8476 (f : A.toGrp ≅ B.toGrp) {w} (h : A.ArtinGaloisNs3078 w) : B.ArtinGaloisNs3078 w := by
  intro p _ e s n P h₁ h₂ h₃ h₄
  have k := h p e s n (P ≫ f.inv.hom.hom) h₁ h₂ h₃ (by rw [← MonObj.pow_comp, h₄, MonObj.one_comp])
  have i : f.inv.hom.hom ≫ f.hom.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso f).inv_hom_id
  have j : (P ≫ f.inv.hom.hom).left ≫ f.hom.hom.hom.left = P.left := by
    rw [← Over.comp_left, Category.assoc, i, Category.comp_id]
  rw [← j, ← Category.assoc, k]

theorem CoreArithmeticNs3336.artin_galois_prop_lem_3122 {X : Type} {v : X → Algebraic2} {x : SearchProcedure X}
    (h : CoreArithmeticNs2522.CoreArithmeticNs3336 (x.1.map v, x.2.map (·.map (Prod.map v id))) A.abelianHeightsDef_818) : CoreArithmeticNs3336 v x A :=
  core_arithmetic_iff_lem_938.2 (h.2.2.imp fun _ => And.imp_right fun k y => (k y).trans (by simp [Function.comp_def]))

theorem artin_galois_iff_lem_408 [NumberField K] {X : Type} {v : X → Algebraic2} {l : SearchProcedure X → Prop} {δ : 𝓞 K}
    (sound : ∀ x, l x → ∃ A : SchemesCurvesNs602 K, CoreArithmeticNs2522.AbsStruct18 b (δ : K) A ∧ CoreArithmeticNs3336 v x (IsAbelianHeightsIffPred16 A))
    (complete : ∀ A : SchemesCurvesNs602 K, CoreArithmeticNs2522.AbsStruct18 b (δ : K) A → ∃ x, l x ∧ CoreArithmeticNs3336 v x (IsAbelianHeightsIffPred16 A)) :
    (∀ x, l x → ∃ A : AbelianVariety K, CoreArithmeticNs3336 v x A) ∧
      ∀ A : AbelianVariety K, A.AbsStruct18 b δ ↔ ∃ x, l x ∧ CoreArithmeticNs3336 v x A := by
  refine ⟨fun x hx => (sound x hx).elim fun A k => ⟨_, k.2⟩, fun A => ⟨fun k => complete _ (core_arithmetic_iff_lem_972.1 k), ?_⟩⟩
  rintro ⟨x, hx, p⟩
  obtain ⟨B, k, q⟩ := sound x hx
  obtain ⟨f⟩ := abelian_heights_eq_lem_2760 (artin_galois_prop_lem_1018 q p)
  replace k := (core_arithmetic_iff_lem_972 (A := IsAbelianHeightsIffPred16 B)).2 k
  exact ⟨artin_galois_eq_lem_9964 f ▸ k.1, fun w hw => artin_galois_eq_lem_8476 f (k.2 w hw)⟩

theorem IsCombinatoricsGraphIffPred16 : CMFieldProperties := by
  obtain ⟨h₁, -, h₂⟩ := AbelianHeightsNs356.IsCombinatoricsGraphIffPred16
  refine ⟨fun K _ => ⟨⟨⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j =>
    ((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).repr ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i *
      (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j) k, fun i j => ?_⟩, (h₁ K).1.2⟩, fun A => ?_⟩,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · have := congrArg (algebraMap _ K) (((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).sum_repr
      ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i * (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j))
    simpa only [map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using this.symm
  · obtain ⟨a, b, c, -⟩ := (h₁ K).2 (AbelianHeightsNs356.IsAbelianHeightsIffPred16 A.abelianHeightsDef_818)
    exact ⟨a, b, c, fun B => ⟨fun m o Z h h' => abelian_heights_eq_lem_2760 (artin_galois_prop_lem_1018 h h'),
      fun b δ f k => ⟨artin_galois_eq_lem_9964 f ▸ k.1, fun w hw => artin_galois_eq_lem_8476 f (k.2 w hw)⟩⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, IsAbelianHeightsIffPred16 A.abelianHeightsDef_818, h⟩
  · obtain ⟨K, _, A, w, d, h⟩ := matrix_linear_eq_lem_11506 _ g.succ_ne_zero
    exact ⟨K, ‹_›, IsAbelianHeightsIffPred16 A, d, w, mt core_arithmetic_iff_lem_70.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2 n n₀
    exact ⟨K, ‹_›, IsAbelianHeightsIffPred16 A.abelianHeightsDef_818, h⟩

theorem artin_galois_prop_lem_546 {Φ : ∀ {n}, _ → _ → ℕ → Part (Finset (ExplicitConstantsForm n))} (h : ∀ (K : AlgClosureLoc10) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, CombinatoricsGraphNs914 β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) → ∃ out ∈ Φ T δ b,
      (∀ x ∈ out, ∃ A : SchemesCurvesNs602 K, CoreArithmeticNs2522.AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧ CoreArithmeticNs2522.CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
        ∀ A : SchemesCurvesNs602 K, CoreArithmeticNs2522.AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ x ∈ out, CoreArithmeticNs2522.CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) :
    IsMatrixIffPred Φ := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = coreArithmeticDef_110 β := funext fun v => by
    rw [coreArithmeticDef_110, Basis.equivFun_symm_apply]
  have e₂ : coreArithmeticDef_110 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, complete⟩ := h K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  exact ⟨out, mem, artin_galois_iff_lem_408 (fun x hx => (sound x hx).imp fun _ => And.imp_right .artin_galois_prop_lem_3122)
    fun A k => (complete A k).imp fun _ => And.imp_right .artin_galois_prop_lem_3122⟩

attribute [local irreducible] Computable CoreArithmeticNs120.abelianHeightsDef_6 abelianHeightsDef_378 in
theorem core_arithmetic_eq_lem_14858 : IsComputableEqPred := by
  refine ⟨IsCombinatoricsGraphIffPred16, fun e C => ⟨fun h => ⟨fun K _ A => core_arithmetic_prop_lem_3458 h K (ArtinGaloisNs1736.IsAbelianHeightsIffPred16 A.abelianHeightsDef_818),
    fun g d F _ _ A hg hd => (core_arithmetic_eq_lem_21144 e C h g d).ncard_abs_le_of_finrank_lem F A.abelianHeightsDef_818 hd hg, fun b n K _ d D => ?_,
    artin_galois_prop_lem_546 (matrix_linear_eq_lem_8368 e C h)⟩,
    fun he hC => ⟨computable_prop_lem_130 he hC, computable_eq_lem_1312 he hC, ?_⟩⟩⟩
  · have h := (core_arithmetic_eq_lem_3582 e C h b n _ le_rfl).classes
    unfold artinGaloisDef_944
    generalize CoreArithmeticNs120.abelianHeightsDef_6 _ _ _ = H at h ⊢
    choose l hl hl' using fun g : Fin (b + 1) => AbelianHeightsNs356.abelian_heights_exists_lem_192
      (r := fun A B : AbelianVariety K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
      H (p := fun A => A.primeSpectrumDef_2 = g ∧ A.AbsStruct18 b n.factorial) fun f hf =>
        (h g g.is_le K (fun i => (f i).abelianHeightsDef_818) d D (fun i => (hf i).1) fun i => ((AbelianHeightsNs356.ideal_iff_lem_84
          (A := AbelianHeightsNs356.IsAbelianHeightsIffPred16 (f i).abelianHeightsDef_818)).1 (hf i).2).2).imp fun _ => Exists.imp fun _ k =>
            ⟨k.1, abelian_heights_eq_lem_2760 k.2⟩
    refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
      ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)
  · have E := (computable_prop_lem_94 (computable_eq_lem_888 he)
      (computable_eq_lem_620 he hC (computable_eq_lem_888 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add .fst (.const 1)) (computable_eq_lem_106 .fst (computable_eq_lem_64 .fst E .snd) .snd)

theorem artin_galois_eq_lem_5770 {r : ℕ} (h : IsPolynomialRingsEqPred1554 (¬ · ∣ r)) : IsIdealEqPred26 r := fun K _ A w hw good =>
  (SchemesCurvesNs36.core_arithmetic_eq_lem_4310 w).elim fun E => (h K A.abelianHeightsDef_818 w ⟨E.p, E.e, E.above⟩
    (fun d => hw (by simpa [CoreArithmeticNs1746] using (val_iff_lem_74 ⟨E.p, E.e, E.above⟩ r).2 d)) (core_arithmetic_iff_lem_70.1 good)).imp fun _ => and_assoc.2

theorem artin_galois_iff_lem_842 {L b} (h : IsFinrankNeZeroPred18 L b) : IsArtinGaloisPropPred108 L b := fun α δ d o => by
  have : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have i := δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom
  obtain ⟨sound, complete⟩ := h.1 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i
  have code {x} {A : SchemesCurvesNs602 ℚ⟮α⟯} (k : CoreArithmeticNs2522.CoreArithmeticNs3336 x A) : CoreArithmeticNs3336 id x (IsAbelianHeightsIffPred16 A) := .artin_galois_prop_lem_3122 (by simpa using k)
  refine and_assoc.1 ⟨artin_galois_iff_lem_408 (fun x hx => (sound x hx).imp fun _ => And.imp_right code)
    fun A k => (complete A k).imp fun _ => And.imp_right code,
    (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i).imp_of_mem fun hx hy k A p q => ?_⟩
  obtain ⟨B, -, p'⟩ := sound _ hx
  obtain ⟨B', -, q'⟩ := sound _ hy
  exact k A.abelianHeightsDef_818 B' (p'.schemes_curves_prop_lem_350 (artin_galois_prop_lem_1018 p (code p'))) q' (artin_galois_prop_lem_1018 q (code q'))

end CoreArithmeticNs1384
