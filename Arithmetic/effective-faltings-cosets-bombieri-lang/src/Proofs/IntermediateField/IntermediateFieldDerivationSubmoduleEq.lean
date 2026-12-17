module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly107

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5537
open Module

variable {E L : Type} [Field E] [Field L] [Algebra E L] {g : ℕ} (w : Derivation E L L →ₗ[L] (Fin g → L))

theorem derivation_eq_lem_24 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u : Derivation E L L} (hs : ∃ s : Derivation E L L, (fun i => D (w u i)) = w s) :
    ∃ s : Derivation E L L, (fun i => u (w D i)) = w s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun i => ?_⟩
  have h1 := hC D u i
  have h2 : D (w u i) = w s i := congrFun hs i
  rw [map_sub, Pi.sub_apply, ← h1, ← h2]
  ring

theorem derivation_iff_lem (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D : Derivation E L L} :
    AuxNs2099 (⇑w) D ↔ ∀ t : Derivation E L L, ∃ s : Derivation E L L, (fun i => t (w D i)) = w s :=
  ⟨fun hD t => derivation_eq_lem_24 w hC (hD t), fun hD u => derivation_eq_lem_24 w hC (hD u)⟩

theorem of_derivation_lem_230 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u s : Derivation E L L} (hD : AuxNs2099 (⇑w) D) (hu : AuxNs2099 (⇑w) u)
    (hs : (fun i => D (w u i)) = w s) : AuxNs2099 (⇑w) s := by
  rw [derivation_iff_lem w hC] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨aux_sym_7098, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + aux_sym_7098, funext fun i => ?_⟩
  have e1 : t (w u i) = w s1 i := congrFun h1 i
  have e2 : D (w s1 i) = w s2 i := congrFun h2 i
  have aux_sym_7858 : ⁅t, D⁆ (w u i) = w aux_sym_7098 i := congrFun h3 i
  have aux_sym_4847 : D (w u i) = w s i := congrFun hs i
  rw [map_add, Pi.add_apply, ← aux_sym_4847, ← e2, ← e1, ← aux_sym_7858, Derivation.commutator_apply]
  ring

def derivationSubmoduleDef_2 : Submodule L (Derivation E L L) where
  carrier := {D | AuxNs2099 (⇑w) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun i => by simp [← congrFun hs i, ← congrFun hs' i]⟩
  zero_mem' u := ⟨0, funext fun i => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun i => by simp [← congrFun hs i]⟩

theorem of_intermediate_field_derivation_lem_2 [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (h_step_55487 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0)
    (C : IntermediateField E L) (hN : ∀ D : Derivation E L L, AuxNs2099 (⇑w) D ↔ ∀ f ∈ C, D f = 0)
    (h_step_20122 : ∀ f, (∀ D : Derivation E L L, AuxNs2099 (⇑w) D → D f = 0) → f ∈ C) :
    derivationSubmoduleAlgHomDef (⇑w) (AuxNs2099 (⇑w)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule L (Fin g → L), W = (derivationSubmoduleDef_2 w).map w := ⟨_, rfl⟩
  have h_step_23287 : ∀ x, x ∈ W ↔ ∃ D : Derivation E L L, AuxNs2099 (⇑w) D ∧ w D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E L L, AuxNs2099 (⇑w) D → ∀ x ∈ W, (fun i => D (x i)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (h_step_23287 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (h_step_23287 _).2 ⟨s, of_derivation_lem_230 w hC hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, h_step_26873⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    h_step_20122 _ fun D hD => AuxNs1822.eq_zero_of_derivation_sum_lem_2 he hδ h_step_26873 D (hstab D hD) s a
  have h_step_12634 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨AuxStruct54, h_step_21322⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := L) D'
    obtain ⟨aux_sym_10697, h_step_42100⟩ : ∃ f : Fin g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have h_step_27173 : ∀ a, D' (aux_sym_10697 a) = -μ a := by
      intro a
      rw [h_step_42100, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have h_step_35436 : ∀ x ∈ W, ∑ a, algebraMap C L (aux_sym_10697 a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (h_step_26873 x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [h_step_42100, map_sub, map_sum, apply_ite (algebraMap C L), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : L, s0 = ∑ a, algebraMap C L (aux_sym_10697 a) * w AuxStruct54 a := ⟨_, rfl⟩
    have key : ∀ v : Derivation C L L, v s0 = ∑ a, μ a • w (v.restrictScalars E) a := by
      intro v
      set aux_sym_7866 : Derivation E L L := v.restrictScalars E with h_step_20144
      have h_step_22665 : ∀ f ∈ C, aux_sym_7866 f = 0 := fun f hf => v.map_algebraMap ⟨f, hf⟩
      have h_step_54789 : AuxNs2099 (⇑w) aux_sym_7866 := (hN aux_sym_7866).2 h_step_22665
      have h_step_42392 : AuxNs2099 (⇑w) ⁅aux_sym_7866, AuxStruct54⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, h_step_22665 f hf, map_zero, sub_zero]
        have : AuxStruct54 f = algebraMap C L (D' ⟨f, hf⟩) := h_step_21322 ⟨f, hf⟩
        rw [this]
        exact h_step_22665 _ (SetLike.coe_mem _)
      have hw1 := h_step_35436 _ ((h_step_23287 _).2 ⟨aux_sym_7866, h_step_54789, rfl⟩)
      have aux_sym_5848 := h_step_35436 _ ((h_step_23287 _).2 ⟨_, h_step_42392, rfl⟩)
      have aux_sym_2202 : ∀ a, v (algebraMap C L (aux_sym_10697 a) * w AuxStruct54 a) =
          AuxStruct54 (algebraMap C L (aux_sym_10697 a) * w aux_sym_7866 a) + μ a • w aux_sym_7866 a +
            algebraMap C L (aux_sym_10697 a) * w ⁅aux_sym_7866, AuxStruct54⁆ a := by
        intro a
        have hc : v (w AuxStruct54 a) - AuxStruct54 (w aux_sym_7866 a) = w ⁅aux_sym_7866, AuxStruct54⁆ a := hC aux_sym_7866 AuxStruct54 a
        have hl : AuxStruct54 (algebraMap C L (aux_sym_10697 a)) = -algebraMap C L (μ a) := by rw [h_step_21322, h_step_27173, map_neg]
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => aux_sym_2202 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, aux_sym_5848, map_zero, zero_add, add_zero]
    have h0 := h_step_55487 C s0 μ key
    obtain ⟨D, hD, h_step_41706⟩ := (h_step_23287 _).1 (he t)
    obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D (fun f => (hN D).1 hD _ f.2)
    have h_step_50115 : v.restrictScalars E = D := Derivation.ext fun x => aux_sym_6589 x
    have h1 := h0 v
    rw [key, h_step_50115] at h1
    have hsum : ∑ a, μ a • w D a = algebraMap C L (D' ⟨e t j, heC t j⟩) := by
      have aux_sym_7719 : ∀ a, w D a = e t a := fun a => congrFun h_step_41706 a
      simp only [aux_sym_7719, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C L).injective (h1.trans (map_zero _).symm)
  choose e' aux_sym_7719 using fun s a => AuxNs1822.alg_hom_eq_lem_324 (C := C)
    (IntermediateFieldDerivationNs38.of_derivation_lem_247 (K := C) fun D' => h_step_12634 D' s a)
  have hee : ∀ s, (fun a => algebraMap E L (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C L, aux_sym_7719]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := h_step_26873 _ ((h_step_23287 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span L (Set.range fun j a => algebraMap E L (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E L (e' s a)) ∈ (W : Set (Fin g → L))
      rw [hee s]
      exact he s
    exact (h_step_23287 t).1 (hle ht)

theorem intermediate_field_ring_hom_eq_zero_of_derivation_lem [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (h_step_55487 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0) :
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin g → E, (∀ v : Fin g → E, (∃ D, w D = fun i => algebraMap E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L), (∀ j, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (t j) ∧
          IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j) := by
  classical
  obtain ⟨m, e, σ, he, hδ, h_step_26873⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range w)
  set Y : Finset L := Finset.univ.image fun p : Fin m × Fin g => e p.1 p.2
  have h_step_52113 : ∀ s a, e s a ∈ Y := fun s a => Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · intro τ hτ y hy
    obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨D, hD⟩ := he s
    obtain ⟨D', hD'⟩ := hτ D
    have hmem : (fun i => τ (e s i)) ∈ LinearMap.range w := ⟨D', by rw [← hD', hD]⟩
    have h := congrFun (h_step_26873 _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, apply_ite τ, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  · intro μ hμ
    have hst : ∀ D : Derivation E L L, AuxNs2099 (⇑w) D ↔ ∀ s a, D (e s a) = 0 := by
      intro D
      constructor
      · intro hD
        refine AuxNs1822.eq_zero_of_derivation_sum_lem_2 he hδ h_step_26873 D ?_
        rintro x ⟨u, rfl⟩
        obtain ⟨s, hs⟩ := hD u
        exact ⟨s, hs.symm⟩
      · intro hD u
        obtain ⟨s, hs⟩ := AuxNs1822.mem_of_derivation_sum_lem he h_step_26873 D hD (LinearMap.mem_range_self _ u)
        exact ⟨s, hs.symm⟩
    set F := IntermediateField.adjoin E (Y : Set L)
    haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
    have h_step_735 : ∀ s a, e s a ∈ F := fun s a => IntermediateField.subset_adjoin E _ (h_step_52113 s a)
    have h_step_12104 : ∀ D : Derivation E L L, AuxNs2099 (⇑w) D ↔ ∀ y ∈ Y, D y = 0 := by
      intro D
      rw [hst]
      constructor
      · intro hD y hy
        obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact hD s a
      · intro hD s a
        exact hD _ (h_step_52113 s a)
    let C : IntermediateField E L := (algebraicClosure F L).restrictScalars E
    have hN : ∀ D : Derivation E L L, AuxNs2099 (⇑w) D ↔ ∀ f ∈ C, D f = 0 := by
      intro D
      rw [h_step_12104]
      constructor
      · intro hD f hf
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
        exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := (Y : Set L)) hD hf
      · intro hD y hy
        apply hD
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin E _ hy⟩ : F)
    have h_step_20122 : ∀ f, (∀ D : Derivation E L L, AuxNs2099 (⇑w) D → D f = 0) → f ∈ C := by
      intro f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      refine IntermediateFieldDerivationNs38.of_derivation_lem_247 fun D => ?_
      refine hf (D.restrictScalars E) ((h_step_12104 _).2 fun y hy => ?_)
      exact D.map_algebraMap ⟨y, IntermediateField.subset_adjoin E _ hy⟩
    obtain ⟨m', c, hc⟩ := of_intermediate_field_derivation_lem_2 w hC h_step_55487 C hN h_step_20122
    let φ : (Fin g → L) →ₗ[L] L := ∑ i, algebraMap E L (μ i) • LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, μ i • x i := fun x => by
      simp [φ, Algebra.smul_def]
    have aux_sym_6647 : ∀ D, AuxNs2099 (⇑w) D → ∑ i, μ i • w D i = 0 := by
      intro D hD
      have hle : Submodule.span L (Set.range fun j a => algebraMap E L (c j a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        obtain ⟨aux_sym_7535, -, h_step_17915⟩ := (hc _).2 (Submodule.subset_span ⟨j, rfl⟩)
        have h := hμ (c j) ⟨aux_sym_7535, h_step_17915⟩
        change φ _ = 0
        rw [hφ]
        simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
      have h := hle ((hc (w D)).1 ⟨D, hD, rfl⟩)
      rw [LinearMap.mem_ker, hφ] at h
      exact h
    obtain ⟨N, y, hy⟩ : ∃ (N : ℕ) (y : Fin N → F), IsTranscendenceBasis E y := by
      have hgen : IntermediateField.adjoin E
          (Set.range fun p : (Y : Set L) => (⟨p, IntermediateField.subset_adjoin E _ p.2⟩ : F)) = ⊤ := by
        apply F.lift_injective
        rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
        refine congrArg (IntermediateField.adjoin E) ?_
        ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact p.2
        · intro hx
          exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := F) (K := F) hgen
    obtain ⟨b, hb⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := L) hy
    choose u hu using fun j => IntermediateFieldDerivationNs38.aux_lem_544 (K := L) (b j)
    have huy : ∀ j k, u j (y k : L) = if j = k then 1 else 0 := fun j k => by
      rw [← hb j k, ← hu j]
      rfl
    have h_step_41040 : ∀ D : Derivation E L L, (∀ k, D (y k : L) = 0) → AuxNs2099 (⇑w) D := by
      intro D hD
      rw [hst]
      intro s a
      have h := IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D.compAlgebraMap F) (S := Set.range y)
        (x := ⟨e s a, h_step_735 s a⟩) (by rintro _ ⟨k, rfl⟩; exact hD k) (hy.isAlgebraic_field.isAlgebraic _)
      simpa [Derivation.compAlgebraMap_apply] using h
    refine ⟨N, fun j => ∑ i, μ i • w (u j) i, fun j => (y j : L), fun j => ⟨?_, ?_⟩, fun D => ?_⟩
    · refine IntermediateFieldDerivationNs38.of_derivation_lem_247 (E := F) fun D => ?_
      set h_step_52887 : Derivation E L L := D.restrictScalars E
      have h_step_12033 : ∀ k, h_step_52887 (y k : L) = 0 := fun k => D.map_algebraMap (y k)
      have h_step_42392 : AuxNs2099 (⇑w) ⁅h_step_52887, u j⁆ := h_step_41040 _ fun k => by
        rw [Derivation.commutator_apply, huy, h_step_12033, map_zero, sub_zero]
        split_ifs <;> simp
      have h1 := aux_sym_6647 h_step_52887 (h_step_41040 h_step_52887 h_step_12033)
      have h2 := aux_sym_6647 _ h_step_42392
      show h_step_52887 (∑ i, μ i • w (u j) i) = 0
      have h4 : ∀ i, h_step_52887 (μ i • w (u j) i) = μ i • (u j (w h_step_52887 i)) + μ i • w ⁅h_step_52887, u j⁆ i := fun i => by
        rw [Derivation.map_smul, ← smul_add]
        congr 1
        rw [← hC h_step_52887 (u j) i]
        ring
      rw [map_sum, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, h2, add_zero]
      have h3 : ∑ i, μ i • u j (w h_step_52887 i) = u j (∑ i, μ i • w h_step_52887 i) := by
        rw [map_sum]
        simp only [Derivation.map_smul]
      rw [h3, h1, map_zero]
    · exact isAlgebraic_algebraMap (y j)
    · set D' : Derivation E L L := D - ∑ j, D (y j : L) • u j with hD'
      have h_step_38042 : ∀ k, D' (y k : L) = 0 := fun k => by
        simp [hD', huy]
      have h := aux_sym_6647 D' (h_step_41040 D' h_step_38042)
      have hw : w D' = w D - ∑ j, D (y j : L) • w (u j) := by
        rw [hD', map_sub, map_sum]
        simp only [map_smul]
      rw [hw] at h
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_sub,
        Finset.sum_sub_distrib] at h
      rw [sub_eq_zero] at h
      rw [h]
      simp only [Finset.smul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring

end AuxNs3019.AuxNs3294.AuxNs5537
