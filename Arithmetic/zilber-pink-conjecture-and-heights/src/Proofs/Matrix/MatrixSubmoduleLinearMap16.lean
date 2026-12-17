import Proofs.Matrix.MatrixSubmoduleLinearMap10
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module
open Filter Topology
open NormedSpace (exp)
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}

theorem aux_lem_3184 (h : D.aux_sym_5787 U y) : D.aux_sym_5787 (D.aux_sym_5619 U) y :=
  ⟨h.1, fun z a w b => aux_iff_lem_1823.2 fun x c => by rw [aux_sym_211, aux_iff_lem_1823.1 a x c, aux_iff_lem_1823.1 b x c, aux_eq_zero_lem_1359, zero_mulVec,
    mulVec_zero, add_zero], fun z a => aux_iff_lem_1689.2 fun x c => by
      rw [aux_sym_211, aux_iff_lem_1689.1 (aux_sym_7515 a) x c, mulVec_zero, add_zero, aux_eq_lem_10312 x, aux_eq_lem_14178, neg_mulVec,
        aux_iff_lem_1689.1 (aux_sym_7515 a) _ (aux_sym_10238 h.2.2 x c), neg_zero]⟩
theorem aux_eq_zero_lem_1726 (h : D.aux_sym_1508 U = ⊥) : ∀ x ∈ aux_sym_4713 U, ∀ z ∈ aux_sym_4713 U, ad D.L ℝ x *ᵥ z = 0 :=
  fun x a z b => aux_iff_lem_1689.1 (aux_sym_2070.2 (fun w c => aux_iff_lem_1823.2 fun v e =>
    h.le (Submodule.subset_span ⟨v, e, w, c, rfl⟩)) b) x a
theorem aux_iff_lem_1408 (h : y ∈ D.X) : D.aux_sym_3590 y ↔ aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y = ⊥ := by
  have M := aux_lem_32166 h
  refine ⟨fun c => eq_bot_iff.2 fun w a => neg_eq_zero.1 (by
    rw [← aux_eq_lem_12914 h a.2, aux_eq_zero_lem_1726 c.2 y M.2.2 w a.1, mulVec_zero]), fun c => ⟨h, Submodule.span_eq_bot.2 ?_⟩⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  refine aux_iff_lem_1823.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ aux_sym_4713 U}) ⟨(aux_lem_3184 (aux_lem_4423 M)).2.1, aux_iff_lem_1689.2 fun w e => ?_⟩ b) x a
  rw [aux_eq_lem_10312, neg_eq_zero]
  exact c.le ⟨aux_sym_10238 (aux_lem_4423 M).2.2 w e, w, rfl⟩

section
open scoped Matrix.Norms.Operator
theorem exp_mem_of_submodule_lem {n : ℕ} {V : Submodule ℝ (aux_sym_3583 n ℝ)} {A : aux_sym_5046 n ℝ} (h : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp A *ᵥ v ∈ V := by
  let S : Subalgebra ℝ (aux_sym_5046 n ℝ) := ⟨⟨⟨⟨{A | ∀ v ∈ V, A *ᵥ v ∈ V}, fun a b v c => by
    rw [← mulVec_mulVec]; exact a _ (b v c)⟩, fun v c => (one_mulVec v).symm ▸ c⟩, fun a b v c =>
    (add_mulVec _ _ v).symm ▸ add_mem (a v c) (b v c), fun v _ => (zero_mulVec v).symm ▸ zero_mem V⟩, fun r v c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r c⟩
  exact NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem exp_eq_of_linear_map_lem_2 {n : ℕ} (a : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_5046 n ℝ) (P : aux_sym_5046 n ℝ) (y : aux_sym_3583 n ℝ) : ∃ f : aux_sym_3583 n ℝ →L[ℝ] aux_sym_3583 n ℝ,
    (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧ HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : aux_sym_5046 n ℝ →L[ℝ] aux_sym_3583 n ℝ →L[ℝ] aux_sym_3583 n ℝ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : aux_sym_5046 n ℝ →L[ℝ] aux_sym_5046 n ℝ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  exact ⟨_, fun v => by simp [B, add_comm]; rfl, ((B.hasStrictFDerivAt.comp 0 (h1.comp 0
    a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩
end

theorem eventually_nhds_eq_zero_of_submodule_lem {V : Submodule ℝ (aux_sym_3583 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) {O} (o : O ∈ 𝓝 y) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ x ∈ O, x ∈ D.X ∧ x ∈ V ∧ ad D.L ℝ t *ᵥ x = 0 := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := exp_eq_of_linear_map_lem_2 (aux_sym_5248 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  obtain ⟨g, -, g2⟩ := exp_eq_of_linear_map_lem_2 (aux_sym_5248 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) 0 y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← aux_eq_lem_15803, zero_mulVec, add_zero, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, aux_eq_lem_10312 (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2 g2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  have e0 : exp (ad D.L ℝ (ad D.L ℝ y *ᵥ 0)) = 1 := by rw [mulVec_zero, aux_eq_zero_lem_1359, NormedSpace.exp_zero]
  simp only [map_zero, e0, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, aux_eq_zero_lem_1359,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine ((ContinuousAt.comp (f := V.subtypeL) (x := 0) g2.continuousAt V.subtypeL.continuous.continuousAt).eventually_mem
    (by simpa [aux_eq_zero_lem_1359] using o)).mono fun v a => ?_
  have k := exp_mem_of_submodule_lem (s _ (s y m v v.2))
  refine ⟨_, a, exp_mem_lem_9 _ h, k y m, ?_⟩
  rw [hπ _ (by exact k _ (add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))))]
  refine ((exp_lem_16 _).aux_sym_1028 _ _).symm.trans ?_
  rw [aux_eq_lem_10312 (_ + _), mulVec_add, mulVec_add, aux_sym_6513, aux_eq_lem_12914 (x := ad D.L ℝ y *ᵥ _) h ⟨_, rfl⟩]
  simp

theorem aux_lem_13045 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) : F.auxDef_6035 := by
  refine fun D => ⟨?_, fun y h => (aux_iff_lem_1408 h).trans (by
    rw [← Submodule.finrank_eq_zero, finrank_eq_lem_40 (aux_lem_4423 (aux_lem_32166 h)), AuxStruct54.sd]; omega), fun U y h =>
      mem_closure_iff_nhds.2 fun O o => ?_⟩
  · have : Countable (aux_sym_5898 D.n) := Function.Surjective.countable
      (f := fun s : Finset (aux_sym_3583 D.n ℚ) => Submodule.span ℚ (s : Set (aux_sym_3583 D.n ℚ))) fun U => IsNoetherian.noetherian U
    refine Set.MapsTo.countable_of_injOn (Set.mapsTo_univ D.aux_decl_364 _) (fun x a y b e => ?_) Set.countable_univ
    obtain ⟨c, c1, c2⟩ := aux_sym_271 hc co b.1 a.1
    have M := aux_lem_32166 b.1
    exact sub_eq_zero.1 ((c2 ⊥ (fun _ _ z k => (congrArg _ k).trans (mulVec_zero _)) fun z k =>
      (congrArg _ k).trans (mulVec_zero _)).2 (((aux_iff_lem_1408 b.1).1 b).le ⟨(c2 _ (aux_lem_13239 M.2.1) (aux_lem_13239 M.2.1 y M.2.2)).1
        (sub_mem (e ▸ (aux_lem_32166 a.1).2.2) M.2.2), c1⟩))
  have c : Continuous (ad D.L ℝ) := (aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional
  obtain ⟨p, p1, q, aux_sym_1323, aux_sym_9366⟩ := eventually_prod_iff.1 (nhds_prod_eq.ge ((((c.comp continuous_fst).add (continuous_const.add
    ((c.comp continuous_snd).pow 2))).matrix_det.continuousAt (x := (y, y))).eventually_ne (det_ne_zero_of_right_inverse
      (A := ad D.L ℝ y + (1 + ad D.L ℝ y ^ 2)) (B := 1 + ad D.L ℝ y ^ 2 - ad D.L ℝ y) (by
        linear_combination (norm := noncomm_ring) ad D.L ℝ y * (connectedComponentIn_subset _ _ h.1).1))))
  have d : y ∈ closure (aux_sym_8218 '' (U : Set (aux_sym_3583 D.n ℚ))) := by
    refine Submodule.span_induction (fun _ a => subset_closure a) (subset_closure ⟨0, U.zero_mem,
      funext fun _ => Rat.cast_zero⟩) (fun _ _ _ _ a b => map_mem_closure₂ continuous_add a b ?_)
      (fun t _ _ a => map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_) h.2.2
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, add_mem a b, aux_eq_lem_16176 u v⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, U.smul_mem t b, funext fun _ => Rat.cast_mul _ _⟩
  have f := eventually_nhds_eq_zero_of_submodule_lem h.1 (aux_lem_13239 h.2.1) h.2.2 (inter_mem o aux_sym_1323)
  rw [nhds_subtype_eq_comap, eventually_comap] at f
  obtain ⟨_, ⟨t1, t2⟩, t, aux_sym_9222, rfl⟩ := mem_closure_iff_nhds.1 d _ (p1.and f)
  obtain ⟨x, ⟨x0, x1⟩, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := t2 ⟨_, aux_sym_7515 aux_sym_9222⟩ rfl
  refine ⟨x, x0, ⟨aux_sym_9368, sub_mem aux_sym_9616 h.2.2⟩, (aux_iff_lem_1408 aux_sym_9368).2 (eq_bot_iff.2 fun w a => eq_zero_of_mulVec_eq_zero (aux_sym_9366 t1 x1) ?_)⟩
  have z : ∀ w, w ∈ aux_sym_4713 (Submodule.comap (ad D.L ℚ t).mulVecLin ⊥) ↔ ad D.L ℝ (aux_sym_8218 t) *ᵥ w = 0 := fun w => by
    rw [comap_iff_of_matrix_lem, aux_eq_lem_11692, eq_bot_iff.2 (aux_lem_31391.2 fun v (e : v = 0) => e ▸ funext fun _ => Rat.cast_zero),
      Submodule.mem_bot]
  show (ad D.L ℝ (aux_sym_8218 t) + (1 + ad D.L ℝ x ^ 2)) *ᵥ w = 0
  rw [add_mulVec, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, aux_eq_lem_12914 aux_sym_9368 a.2, add_neg_cancel, add_zero]
  refine (z w).1 (aux_sym_2070.2 (sInf_le (s := {U | D.Sub U ∧ x ∈ aux_sym_4713 U}) ⟨fun u b v e => ?_, (z x).2 aux_sym_647⟩) a.1)
  replace b : ad D.L ℚ t *ᵥ u = 0 := b
  replace e : ad D.L ℚ t *ᵥ v = 0 := e
  show ad D.L ℚ t *ᵥ ad D.L ℚ u *ᵥ v = 0
  rw [aux_sym_211, b, e, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]

end aux_sym_6671.L
