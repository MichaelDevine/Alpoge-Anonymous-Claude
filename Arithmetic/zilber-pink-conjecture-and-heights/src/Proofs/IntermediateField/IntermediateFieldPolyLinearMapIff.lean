import Proofs.NumberField.NumberFieldMvpolyMatrixEq37
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Polynomial aux_sym_6671.AuxNs6498 Subring aux_sym_1752

theorem iff_of_ring_hom_subgroup_lem (V : ValuationSubring ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (A : Finset aux_sym_4014) (h : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → σ ∈ G) :
    ∃ a : aux_sym_4014, a.1 ∈ V ∧ ∀ σ, σ ∈ G ↔ σ a = a := by
  classical
  obtain ⟨a, -, -, k⟩ := aux_lem_10096 V A
  haveI := (aux_lem_19883 (G := G) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (aux_sym_1647 a))).fintype
  let P : aux_sym_4014[X] := ∏ w : MulAction.orbit G a.1, (X - .C ⟨w.1, let ⟨g, e⟩ := w.2; e ▸ (aux_sym_273 g a).2⟩)
  have e : P.map (algebraMap aux_sym_4014 ℂ) = ∏ w : MulAction.orbit G a.1, (X - .C w.1) := by simp [P, Polynomial.map_prod]
  obtain ⟨b, m, u, w⟩ := aux_lem_10096 V P.coeffs
  refine ⟨b, m, fun σ => ⟨fun s => ?_, fun s => ?_⟩⟩
  · refine IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField fun q => by simp) |>.2 ?_ u
    rintro _ ⟨c, t, rfl⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 t
    have := (aux_lem_6079 (G := G) (C := FixedPoints.subring ℂ G) (fun _ u => u) (fun w : MulAction.orbit G a.1 => X - .C w.1)
      (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) n).2 ⟨σ, s⟩
    rwa [← e, coeff_map] at this
  · have : (P.map (algebraMap aux_sym_4014 ℂ)).map σ.toRingHom = P.map (algebraMap aux_sym_4014 ℂ) := Polynomial.ext fun n => by
      rw [coeff_map, coeff_map]
      by_cases z : P.coeff n = 0
      · simp [z]
      · exact w σ s _ (coeff_mem_coeffs z)
    have := congrArg (eval (σ a)) this
    simp only [e, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
    obtain ⟨⟨_, g, rfl⟩, -, t⟩ := Finset.prod_eq_zero_iff.1 (this.symm.trans (Finset.prod_eq_zero
      (Finset.mem_univ ⟨a.1, MulAction.mem_orbit_self _⟩) (sub_self _)))
    simpa using G.mul_mem g.2 (h (g.1⁻¹ * σ) (k _ (g.1.symm_apply_eq.2 (sub_eq_zero.1 t))))
theorem le_of_subring_complex_lem (aux_sym_3403 : matrixRingHomDef_5) {F : Type} [Field F] [Algebra aux_sym_4014 F] {S : Subring F} {n : ℕ} {t : Fin n → S} (h : aux_sym_10607 t) {W : Subring ℂ}
    (e : (Int.castRingHom W).Etale) (q : ∀ a ∈ W, a ∈ aux_sym_4014) : (inclusion (le_sup_left : S ≤ S ⊔ aux_sym_2745 F W)).Etale := by
  letI := (inclusion (le_sup_left : S ≤ S ⊔ aux_sym_2745 F W)).toAlgebra
  obtain ⟨aux_sym_4826, -, -, -, nm⟩ := aux_sym_3403 n S t h
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul S ↥(S ⊔ aux_sym_2745 F W) := (faithfulSMul_iff_algebraMap_injective _ _).2 (inclusion_injective _)
  obtain ⟨_, aux_sym_8806⟩ := aux_lem_6382 (R := S) (((algebraMap aux_sym_4014 F).comp (W.subtype.codRestrict aux_sym_4014 fun x => q _ x.2)).codRestrict (S ⊔ aux_sym_2745 F W)
    fun x => le_sup_right (a := S) (aux_sym_3826 x.2)) e Empty.elim (fun T u _ => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := (sup_le (fun y m => ⟨_, T.algebraMap_mem ⟨y, m⟩, rfl⟩) (aux_le_lem_7038 fun c m => ⟨_, u ⟨c, m⟩, rfl⟩) :
        S ⊔ aux_sym_2745 F W ≤ T.toSubring.map (S ⊔ aux_sym_2745 F W).subtype) x.2
      exact (Subtype.ext e : y = x) ▸ r) fun i => i.elim
  haveI := Algebra.FinitePresentation.of_finiteType.1 aux_sym_8806
  exact RingHom.etale_algebraMap.2 AuxNs6506.aux_lem_28211

theorem aux_sym_5807 (aux_sym_6495 : auxDef_2625) (dec : auxDef_650) (aux_sym_3403 : matrixRingHomDef_5) : AuxNs4880 := by
  intro D C s K W l H N A p hp v P M j E lv aux_sym_1175 hE
  classical
  haveI := A.fin.1
  obtain ⟨-, d2, d3⟩ := dec p v.V hp.out v.lt
  obtain ⟨h, e1, e2⟩ := P.aux_sym_4369 M lv aux_sym_1175 j
  generalize hB : W.S j ⊔ W.B v.V.toSubring M (W.i j) = B at *
  have aux_sym_3452 : B ≤ W.AuxNs34 M := hB ▸ sup_le (A.aux_le_lem_10060 lv.2) inf_le_left
  let G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B)) :=
    { carrier := {g | AuxNs399 v.V g.1 ∧ aux_sym_7954 C g.1 M ∧ ∀ b : B, W.aux_sym_8668 g.1 M 1 b (g.2 b)}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b =>
        A.aux_lem_3477 lv w.2.1 u.2.1 (aux_sym_3452 (Subtype.prop _)) (w.2.2 b) (u.2.2 _)⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, .aux_sym_169, fun b => A.complex_lem_33 lv.1 (aux_sym_3452 b.2)⟩
      inv_mem' := fun {g} u => ⟨u.1.symm, u.2.1.symm lv, fun b =>
        A.aux_lem_2776 (P.aux_sym_35 u.1) lv u.2.1 (aux_sym_3452 b.2) (by simpa using u.2.2 (g.2.symm b))⟩ }
  have un : ∀ g ∈ G, ∀ (b : B) a, W.aux_sym_8668 g.1 M 1 b a → (g.2 b).1 = a := fun g u b a w =>
    let ⟨_, _, _, k⟩ := A.aux_iff_lem_334 (P.aux_sym_35 u.1) lv u.2.1; ((k _ (aux_sym_3452 b.2) _).1 (u.2.2 b)).symm.trans ((k _ (aux_sym_3452 b.2) _).1 w)
  have ex : ∀ σ, AuxNs399 v.V σ → aux_sym_7954 C σ M → ∃ Ψ, (σ, Ψ) ∈ G := fun σ d m => by
    obtain ⟨_, Ψ, c, k⟩ := A.aux_iff_lem_334 (P.aux_sym_35 d) lv m
    have f := fun a => A.aux_sym_764 (a := a) (j := j) c (P.aux_sym_35 d)
    have st : ∀ Φ : W.F →+* W.F, (∀ a ∈ W.S j, Φ a = a) → (∀ a ∈ W.B v.V.toSubring M (W.i j), Φ a ∈ W.B v.V.toSubring M (W.i j)) →
        B ≤ B.comap Φ := fun Φ u w => hB.ge.trans (sup_le (fun a m => (congrArg (· ∈ B) (u a m)).mpr (hB.le (mem_of_subring_lem m)))
          fun a m => hB.le (mem_of_subring_lem_2 (w a m)))
    exact ⟨Ψ.restrict B B fun a => ⟨@st Ψ f (fun _ => (c.B d lv).2) a, fun m => Ψ.symm_apply_apply a ▸ st Ψ.symm
      (fun a m => Ψ.symm_apply_eq.2 (f a m).symm) (fun a m => (c.B d lv).1 ((Ψ.apply_symm_apply a).symm ▸ m)) m⟩,
      d, m, fun b => (k _ (aux_sym_3452 b.2) _).2 rfl⟩
  have aux_sym_3 : ∀ σ, AuxStruct101 v.V σ → aux_sym_7954 C σ M := fun σ i => let ⟨y, y', u, a, b, _⟩ := P.aux_sym_8025 σ M i lv aux_sym_1175; ⟨y, y', u, a, b⟩
  obtain ⟨S, le, aux_sym_4369, sp, fx⟩ := aux_sym_6495 p v.V W.F _ B h _ _ G (E.subtype (· ∈ B)) hp.out v.lt (A.aux_sym_4369 j).1 e1 e2
    (fun σ i => ex σ (d2 σ i).1 (aux_sym_3 σ i)) (fun g u => ⟨u.1, fun b => ⟨fun m => Subtype.ext (un g u b _ (m.elim (A.aux_lem_25545 (P.aux_sym_35 u.1) lv)
      fun m => (hE _ (Finset.mem_subtype.1 m)).2 _ u.1)), fun i => by
        obtain ⟨_, _, w, q, c, r⟩ := P.aux_sym_8025 _ M i lv aux_sym_1175
        obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (P.aux_sym_35 u.1) q
        let I := (Ideal.span {(p : B)}).radical
        obtain ⟨x, m, e⟩ := (hB.ge.trans (sup_le (fun a m => ⟨⟨a, hB.le (mem_of_subring_lem m)⟩, congrArg (Ideal.Quotient.mk I)
          (Subtype.ext (un g u _ _ (A.aux_lem_25545 (P.aux_sym_35 u.1) lv m))), rfl⟩) fun a m => ⟨⟨a, hB.le (mem_of_subring_lem_2 m)⟩, Ideal.Quotient.eq.2 (by
            obtain ⟨n, z⟩ := r Ψ t _ a m
            refine ⟨n, Ideal.mem_span_singleton.2 ⟨⟨_, hB.le (mem_of_subring_lem_2 z)⟩, Subtype.ext ?_⟩⟩
            have := un g u ⟨a, hB.le (mem_of_subring_lem_2 m)⟩ _ (((t.lv M lv a).2 m.1).aux_decl_314 (aux_lem_4726 c))
            have p0 : (p : W.F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
            simp [this, mul_div_cancel₀ _ p0]), rfl⟩) :
          B ≤ (((Ideal.Quotient.mk I).comp g.2.toRingHom).eqLocus (Ideal.Quotient.mk I)).map B.subtype) b.2
        exact (Subtype.ext e : x = b) ▸ Ideal.Quotient.eq.1 m,
      fun c c' e w => un g u b _ (w ▸ (Subtype.ext e : c' = aux_sym_273 g.1 c) ▸ A.alg_hom_lem_137 c)⟩⟩)
    fun b => (A.aux_sym_10587 M lv _ (aux_sym_3452 b.2)).imp fun _ k g u w => Subtype.ext (un g u b _ (k _ w).2)
  have aux_sym_6682 : S ≤ B := le_sup_left.trans sp.le
  have aux_sym_3994 := ((aux_sym_3403 _ _ _ (A.aux_sym_4369 j).1).2.2.2.1 S (inclusion le)).1.2 aux_sym_4369
  obtain ⟨t, ht⟩ := (aux_sym_3403 _ _ _ aux_sym_3994).2.1.out
  obtain ⟨k, hk⟩ := (inferInstance : Module.Finite ℚ K).fg_top
  choose o ho using fun a : S => A.aux_sym_10587 M lv _ (aux_sym_3452 (aux_sym_6682 a.2))
  let G₁ : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | aux_sym_34 K σ ∧ aux_sym_7954 C σ M ∧ ∀ a ∈ S, W.aux_sym_8668 σ M 1 a a}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b m =>
        A.aux_lem_3477 lv w.2.1 u.2.1 (aux_sym_3452 (aux_sym_6682 m)) (w.2.2 b m) (u.2.2 b m)⟩
      one_mem' := ⟨fun _ _ => rfl, .aux_sym_169, fun b m => A.complex_lem_33 lv.1 (aux_sym_3452 (aux_sym_6682 m))⟩
      inv_mem' := fun u => ⟨u.1.symm, u.2.1.symm lv, fun b m => A.aux_lem_2776 u.1 lv u.2.1 (aux_sym_3452 (aux_sym_6682 m)) (u.2.2 b m)⟩ }
  obtain ⟨a, aux_sym_7835, ha⟩ := iff_of_ring_hom_subgroup_lem v.V G₁ ((insert 1 t).biUnion o ∪ k.image fun x : K =>
      ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom K.val)⟩) fun σ u => by
    have f : aux_sym_34 K σ := fun x m => DFunLike.congr_fun (LinearMap.ext_on hk (f := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (g := K.val.toLinearMap) fun x m => u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) ⟨x, m⟩
    have w := fun b m => ho b σ fun c r => u c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, m, r⟩))
    obtain ⟨T, hT⟩ := A.subring_iff_lem_4 f lv
    exact ⟨f, (w 1 (Finset.mem_insert_self _ _)).1, fun b m => (hT b (aux_sym_3452 (aux_sym_6682 m))).1 (Algebra.adjoin_le
      (S := subalgebraOfSubring (T.comap S.subtype)) (fun x r => (hT _ (aux_sym_3452 (aux_sym_6682 x.2))).2 (w x (Finset.mem_insert_of_mem r)).2)
        (ht.ge (trivial : (⟨b, m⟩ : S) ∈ ⊤)))⟩
  have dg : ∀ σ, AuxNs399 v.V σ → aux_sym_7954 C σ M → σ ∈ G₁ := fun σ d m => ⟨P.aux_sym_35 d, m, fun b r => by
    obtain ⟨Ψ, u⟩ := ex σ d m
    simpa only [(fx ⟨b, aux_sym_6682 r⟩).2 r _ u] using u.2.2 ⟨b, aux_sym_6682 r⟩⟩
  obtain ⟨O, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := (d3 {a.1} (by simpa using aux_sym_1647 a)).1 (by simpa using ⟨aux_sym_7835, fun σ i => (ha σ).1 (dg σ (d2 σ i).1 (aux_sym_3 σ i))⟩)
  have cl : ∀ L : Subfield ℂ, a.1 ∈ L → ∀ x ∈ O, x ∈ L := fun L u x m => Subfield.closure_le.2 (by simpa using u) (aux_sym_6212 m).2
  have aux_sym_6407 : S ⊔ aux_sym_2745 W.F O ≤ B := (sup_le_sup_left (aux_le_lem_7153 fun x m => (aux_sym_6212 m).1) _).trans sp.le
  have gi : ∀ σ ∈ G₁, ∀ b ∈ S ⊔ aux_sym_2745 W.F O, W.aux_sym_8668 σ M 1 b b := fun σ u b m => by
    obtain ⟨T, hT⟩ := A.subring_iff_lem_4 u.1 lv
    refine (hT b (aux_sym_3452 (aux_sym_6407 m))).1 (sup_le (fun x r => (hT x (aux_sym_3452 (aux_sym_6682 r))).2 (u.2.2 x r)) (aux_le_lem_7038 fun c r => (hT _ (aux_le_lem_8342 (aux_sym_3826 r))).2 ?_) m)
    simpa only [(Subtype.ext (cl (σ.toRingHom.eqLocusField (.id ℂ)) ((ha σ).1 u) _ r) : aux_sym_273 σ c = c)] using A.alg_hom_lem_137 (σ := σ) (M := M) c
  have fs : ∀ σ, W.auxDef_241 (S ⊔ aux_sym_2745 W.F O) σ → σ ∈ G₁ := fun σ u => (ha σ).2 (u a (mem_of_subring_lem_2 (aux_sym_3826 (aux_sym_2337 _ (Finset.mem_singleton_self _)))))
  exact ⟨S ⊔ aux_sym_2745 W.F O, ⟨le.trans le_sup_left, RingHom.Etale.stableUnderComposition _ _ aux_sym_4369 (le_of_subring_complex_lem aux_sym_3403 aux_sym_3994 aux_sym_9003 (cl aux_sym_4014.toSubfield a.2)),
    (le_sup_right.trans hB.le).trans (sp.ge.trans (sup_le_sup_right le_sup_left _)), A.aux_lem_2761 P.aux_sym_344 lv (le.trans le_sup_left) (aux_sym_6407.trans hB.ge),
    fun σ => ⟨fun u => (fs σ u).2.1, fun u => u.elim (fun u => gi σ (fs σ u)) fun d b m y y' w z q c =>
      gi σ (dg σ d ⟨y, y', w, q, c⟩) b m y y' w z q c⟩⟩, aux_sym_6407, fun b m =>
        mem_of_subring_lem ((fx ⟨b, (hE b m).1⟩).1 (Finset.mem_subtype.2 m))⟩

end aux_sym_6671.aux_sym_2206
