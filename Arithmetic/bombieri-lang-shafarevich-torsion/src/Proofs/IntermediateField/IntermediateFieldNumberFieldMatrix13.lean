import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix2
import Proofs.Scheme.SchemeIntermediateFieldNumberField2
import Proofs.NumberField.NumberFieldMatrixLinearMap10
import Proofs.Computability.ComputableListSum5
import Proofs.NumberField.NumberFieldMatrixDetEq5
import Proofs.Computability.ComputableList4
import Proofs.NumberField.NumberFieldRingHomAlgHom
import Proofs.Scheme.SchemeNumberFieldMvpoly
import Proofs.Computability.ComputableFinsetList2
import Proofs.Finset.FinsetSumLe2
import Proofs.Scheme.SchemeNumberFieldFinrankLe

namespace AuxNs2426

open CategoryTheory AlgebraicGeometry MonObj NumberField IntermediateField Height Module Matrix SchemeGaloisNs AuxNs4304
  AuxNs237 AuxNs2639

def auxDef_7885 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * AuxNs237.auxDef_137 b n (auxDef_5756 b n (auxDef_1357 e C b))

def auxDef_255 : Prop := aux_sym_8238 ∧ ∀ e C, (AuxNs2565.AuxNs2475 e C → AuxNs403 (auxDef_8483 e C) ∧
  AuxNs219 (auxDef_661 e C) ∧ AuxNs20 (auxDef_7885 e C) ∧ auxDef_269 fun T => finsetDef_204 T e C) ∧
    (Computable e → Computable₂ C →
      Computable (auxDef_8483 e C) ∧ Computable₂ (auxDef_661 e C) ∧ Computable₂ (auxDef_7885 e C))

variable {K : aux_decl_563} {A B : AuxNs6036 K} {b n m g : ℕ}

abbrev AuxNs6036.auxDef_13534 {F : Type} [Field F] (A : AuxNs6036 F) : AuxNs4256 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev auxDef_12814 (A : AuxNs4256 K) : AuxNs6036 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem aux_iff_lem_128 {w} : A.AuxNs6688 w ↔ SchemeGaloisNs.AuxNs6688 A.auxDef_13534 w :=
  AuxNs4337.aux_iff_lem_128 (A := AuxNs4337.auxDef_12814 A.auxDef_13534)

theorem aux_iff_lem_1946 [NumberField K] {δ : 𝓞 K} : A.aux_decl_507 b δ ↔ AuxNs4304.aux_decl_507 b (δ : K) A.auxDef_13534 :=
  AuxNs4337.aux_iff_lem_1946 (A := AuxNs4337.auxDef_12814 A.auxDef_13534)

theorem aux_iff_lem_1882 {o Z} : A.AuxNs5943 o Z ↔ ∃ c : AuxNs4304.AuxNs6103 A.X (Fin m),
    c.AuxNs2941 (0 : AuxStruct92 A.auxDef_13534).aux_decl_92 o ∧
      ∀ y, (∃ P : AuxStruct92 A.auxDef_13534, c.AuxNs2941 P.aux_decl_92 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem aux_nonempty_lem_97 (h : AuxNs6453 A.auxDef_13534 B.auxDef_13534) : Nonempty (A.toGrp ≅ B.toGrp) :=
  AuxNs4337.aux_nonempty_lem_97 (A := AuxNs4337.auxDef_12814 A.auxDef_13534) (B := AuxNs4337.auxDef_12814 B.auxDef_13534) h

theorem aux_lem_10325 {o} {Z : Set (Fin m → _)} (h : A.AuxNs5943 o Z) (h' : B.AuxNs5943 o Z) :
    AuxNs6453 A.auxDef_13534 B.auxDef_13534 :=
  have ⟨c, o₁, h⟩ := aux_iff_lem_1882.1 h
  have ⟨c', o₂, h'⟩ := aux_iff_lem_1882.1 h'
  aux_lem_10412 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂

theorem aux_eq_lem_15691 (f : A.toGrp ≅ B.toGrp) : A.aux_decl_432 = B.aux_decl_432 := by
  have e : A.X.left ≅ B.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso f)
  unfold AuxNs6036.aux_decl_432
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]

theorem aux_lem_26787 (f : A.toGrp ≅ B.toGrp) {w} (h : A.AuxNs6688 w) : B.AuxNs6688 w := by
  intro p _ e s n P h₁ h₂ h₃ h₄
  have k := h p e s n (P ≫ f.inv.hom.hom) h₁ h₂ h₃ (by rw [← MonObj.pow_comp, h₄, MonObj.one_comp])
  have i : f.inv.hom.hom ≫ f.hom.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso f).inv_hom_id
  have j : (P ≫ f.inv.hom.hom).left ≫ f.hom.hom.hom.left = P.left := by
    rw [← Over.comp_left, Category.assoc, i, Category.comp_id]
  rw [← j, ← Category.assoc, k]

theorem AuxNs5676.aux_lem_33490 {X : Type} {v : X → aux_sym_335} {x : AuxNs44 X}
    (h : AuxNs4304.AuxNs5676 (x.1.map v, x.2.map (·.map (Prod.map v id))) A.auxDef_13534) : AuxNs5676 v x A :=
  aux_iff_lem_1882.2 (h.2.2.imp fun _ => And.imp_right fun k y => (k y).trans (by simp [Function.comp_def]))

theorem aux_lem_16486 [NumberField K] {X : Type} {v : X → aux_sym_335} {l : AuxNs44 X → Prop} {δ : 𝓞 K}
    (sound : ∀ x, l x → ∃ A : AuxNs4256 K, AuxNs4304.aux_decl_507 b (δ : K) A ∧ AuxNs5676 v x (auxDef_12814 A))
    (complete : ∀ A : AuxNs4256 K, AuxNs4304.aux_decl_507 b (δ : K) A → ∃ x, l x ∧ AuxNs5676 v x (auxDef_12814 A)) :
    (∀ x, l x → ∃ A : AuxNs6036 K, AuxNs5676 v x A) ∧
      ∀ A : AuxNs6036 K, A.aux_decl_507 b δ ↔ ∃ x, l x ∧ AuxNs5676 v x A := by
  refine ⟨fun x hx => (sound x hx).elim fun A k => ⟨_, k.2⟩, fun A => ⟨fun k => complete _ (aux_iff_lem_1946.1 k), ?_⟩⟩
  rintro ⟨x, hx, p⟩
  obtain ⟨B, k, q⟩ := sound x hx
  obtain ⟨f⟩ := aux_nonempty_lem_97 (aux_lem_10325 q p)
  replace k := (aux_iff_lem_1946 (A := auxDef_12814 B)).2 k
  exact ⟨aux_eq_lem_15691 f ▸ k.1, fun w hw => aux_lem_26787 f (k.2 w hw)⟩

theorem aux_sym_4681 : aux_sym_8238 := by
  obtain ⟨h₁, -, h₂⟩ := AuxNs4337.aux_sym_4681
  refine ⟨fun K _ => ⟨⟨⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j =>
    ((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).repr ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i *
      (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j) k, fun i j => ?_⟩, (h₁ K).1.2⟩, fun A => ?_⟩,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · have := congrArg (algebraMap _ K) (((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).sum_repr
      ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i * (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j))
    simpa only [map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using this.symm
  · obtain ⟨a, b, c, -⟩ := (h₁ K).2 (AuxNs4337.auxDef_12814 A.auxDef_13534)
    exact ⟨a, b, c, fun B => ⟨fun m o Z h h' => aux_nonempty_lem_97 (aux_lem_10325 h h'),
      fun b δ f k => ⟨aux_eq_lem_15691 f ▸ k.1, fun w hw => aux_lem_26787 f (k.2 w hw)⟩⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, auxDef_12814 A.auxDef_13534, h⟩
  · obtain ⟨K, _, A, w, d, h⟩ := aux_lem_27268 _ g.succ_ne_zero
    exact ⟨K, ‹_›, auxDef_12814 A, d, w, mt aux_iff_lem_128.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2 n n₀
    exact ⟨K, ‹_›, auxDef_12814 A.auxDef_13534, h⟩

theorem of_number_field_lem_17 {Φ : ∀ {n}, _ → _ → ℕ → Part (Finset (AuxNs2861 n))} (h : ∀ (K : AuxStruct297) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, AuxNs5886 β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) → ∃ out ∈ Φ T δ b,
      (∀ x ∈ out, ∃ A : AuxNs4256 K, AuxNs4304.aux_decl_507 b (auxDef_281 β δ) A ∧ AuxNs4304.AuxNs5676 (x.aux_decl_158 β) A) ∧
        ∀ A : AuxNs4256 K, AuxNs4304.aux_decl_507 b (auxDef_281 β δ) A → ∃ x ∈ out, AuxNs4304.AuxNs5676 (x.aux_decl_158 β) A) :
    auxDef_269 Φ := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : aux_sym_335)) = auxDef_281 β := funext fun v => by
    rw [auxDef_281, Basis.equivFun_symm_apply]
  have e₂ : auxDef_281 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, complete⟩ := h K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  exact ⟨out, mem, aux_lem_16486 (fun x hx => (sound x hx).imp fun _ => And.imp_right .aux_lem_33490)
    fun A k => (complete A k).imp fun _ => And.imp_right .aux_lem_33490⟩

attribute [local irreducible] Computable AuxNs237.auxDef_137 auxDef_5756 in
theorem aux_lem_19243 : auxDef_255 := by
  refine ⟨aux_sym_4681, fun e C => ⟨fun h => ⟨fun K _ A => aux_lem_29489 h K (AuxNs3857.auxDef_12814 A.auxDef_13534),
    fun g d F _ _ A hg hd => (aux_lem_27316 e C h g d).aux_le_lem_121 F A.auxDef_13534 hd hg, fun b n K _ d D => ?_,
    of_number_field_lem_17 (aux_lem_19746 e C h)⟩,
    fun he hC => ⟨computable_lem_675 he hC, computable_lem_856 he hC, ?_⟩⟩⟩
  · have h := (aux_lem_4666 e C h b n _ le_rfl).classes
    unfold auxDef_7885
    generalize AuxNs237.auxDef_137 _ _ _ = H at h ⊢
    choose l hl hl' using fun g : Fin (b + 1) => AuxNs4337.aux_le_lem_10553
      (r := fun A B : AuxNs6036 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
      H (p := fun A => A.aux_decl_432 = g ∧ A.aux_decl_507 b n.factorial) fun f hf =>
        (h g g.is_le K (fun i => (f i).auxDef_13534) d D (fun i => (hf i).1) fun i => ((AuxNs4337.aux_iff_lem_1260
          (A := AuxNs4337.auxDef_12814 (f i).auxDef_13534)).1 (hf i).2).2).imp fun _ => Exists.imp fun _ k =>
            ⟨k.1, aux_nonempty_lem_97 k.2⟩
    refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
      ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)
  · have E := (computable_lem_417 (computable_lem_569 he)
      (computable_lem_395 he hC (computable_lem_569 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.add .fst (.const 1)) (computable_lem_44 .fst (computable_lem_20 .fst E .snd) .snd)

theorem aux_lem_18459 {r : ℕ} (h : numberFieldDef_214 (¬ · ∣ r)) : numberFieldDef_195 r := fun K _ A w hw good =>
  (AuxNs372.aux_nonempty_lem_14 w).elim fun E => (h K A.auxDef_13534 w ⟨E.p, E.e, E.above⟩
    (fun d => hw (by simpa [aux_sym_4569] using (aux_iff_lem_249 ⟨E.p, E.e, E.above⟩ r).2 d)) (aux_iff_lem_128.1 good)).imp fun _ => and_assoc.2

theorem aux_lem_31901 {L b} (h : numberFieldFinrankListDef_5 L b) : finrankListDef L b := fun α δ d o => by
  have : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have i := δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom
  obtain ⟨sound, complete⟩ := h.1 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i
  have code {x} {A : AuxNs4256 ℚ⟮α⟯} (k : AuxNs4304.AuxNs5676 x A) : AuxNs5676 id x (auxDef_12814 A) := .aux_lem_33490 (by simpa using k)
  refine and_assoc.1 ⟨aux_lem_16486 (fun x hx => (sound x hx).imp fun _ => And.imp_right code)
    fun A k => (complete A k).imp fun _ => And.imp_right code,
    (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i).imp_of_mem fun hx hy k A p q => ?_⟩
  obtain ⟨B, -, p'⟩ := sound _ hx
  obtain ⟨B', -, q'⟩ := sound _ hy
  exact k A.auxDef_13534 B' (p'.aux_lem_7345 (aux_lem_10325 p (code p'))) q' (aux_lem_10325 q (code q'))

end AuxNs2426
