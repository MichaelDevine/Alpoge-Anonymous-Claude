import Proofs.Matrix.MatrixComplexNormIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : AuxStruct54} {y b : aux_sym_3583 D.n ℝ} {w : aux_sym_3583 D.n ℂ}

theorem complex_eq_lem_427 (h : y ∈ aux_sym_8060 D.L) (e : D.aux_sym_905 y *ᵥ w = -I • w) : aux_sym_10576 D.L (D.e2 w) ∧ D.e2 w * aux_sym_7377 (-ad D.L ℂ w) = 1 := by
  have k := complex_eq_lem_507 (L := D.L) (aux_sym_135 y) w
  rw [show aux_decl_427 D.L (aux_sym_135 y) *ᵥ w = w by rw [aux_decl_427, smul_mulVec, show ad D.L ℂ (aux_sym_135 y) *ᵥ w = _ from e, smul_smul]; simp] at k
  have c := aux_lem_30361 h
  unfold AuxNs307 at c
  have := (aux_decl_171 (H := -aux_decl_427 D.L (aux_sym_135 y)) (W := ad D.L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  exact ⟨complex_lem_91 this, aux_eq_lem_1726 this⟩
theorem iff_of_submodule_lem_19 (h : y ∈ aux_sym_8060 D.L) (m : b ∈ aux_sym_3452 D.L y) {U : Submodule ℝ (aux_sym_3583 D.n ℝ)} (s : Lie.Sub D.L U)
    (t : ∀ x ∈ U, ad D.L ℝ y *ᵥ x ∈ U) : aux_sym_4184 D.L y b - y ∈ U ↔ b ∈ U := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · let V := Submodule.span ℂ (aux_sym_135 '' (U : Set (aux_sym_3583 D.n ℝ)))
    have k : ∀ z, (∀ x ∈ U, ad D.L ℝ z *ᵥ x ∈ U) → ∀ v ∈ V, D.pm z *ᵥ v ∈ V := fun z a v q => by
      have : ∀ v ∈ V, D.aux_sym_905 z *ᵥ v ∈ V := (Submodule.span_le (p := V.comap (D.aux_sym_905 z).mulVecLin)).2
        (Set.image_subset_iff.2 fun x c => Submodule.subset_span ⟨_, a x c, (aux_eq_lem_7300 z x).symm⟩)
      rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact V.smul_mem _ (sub_mem (V.smul_mem _ (this v q)) (this _ (this v q)))
    have aux_sym_5336 := k y t
    have aux_sym_5555 := k (aux_sym_4184 D.L y b) fun x c => by
      rw [← sub_add_cancel (aux_sym_4184 D.L y b) y, aux_sym_5935, add_mulVec]; exact add_mem (s _ d x c) (t x c)
    have u := (det_ne_zero_lem_32 h m).isUnit
    obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (D.pm (aux_sym_4184 D.L y b) * D.pm y +
      (1 - D.pm (aux_sym_4184 D.L y b)) * (1 - D.pm y)).mulVecLin.restrict (p := V) (q := V) fun v q => by
        rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
        exact add_mem (aux_sym_5555 _ (aux_sym_5336 v q)) (sub_mem (sub_mem q (aux_sym_5336 v q)) (aux_sym_5555 _ (sub_mem q (aux_sym_5336 v q)))))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (congrArg Subtype.val e)))
      ⟨_, aux_sym_5555 _ (Submodule.subset_span ⟨_, neg_mem d, rfl⟩)⟩
    replace q : _ *ᵥ v.1 = D.pm (aux_sym_4184 D.L y b) *ᵥ aux_sym_135 (-(aux_sym_4184 D.L y b - y)) := congrArg Subtype.val q
    rw [neg_sub, aux_lem_28124, map_sub, mulVec_sub, ← aux_lem_28124, ← aux_lem_28124, (eq_of_complex_lem_859 (D := D) (y := aux_sym_4184 D.L y b)
      ((aux_sym_6513 _).trans (zero_smul ℂ _).symm)).1, mul_zero, mul_zero, sub_zero, mul_zero, zero_smul, sub_zero] at q
    rw [← aux_eq_lem_8471 y b, ← aux_eq_lem_4620 h m, AuxStruct54.co, ← q, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
    refine Submodule.span_induction (p := fun v _ => ∀ c : ℂ, (fun i => ((c • v) i).re) ∈ U) ?_ (fun c => ?_) (fun v v' _ _ a a' c => ?_)
      (fun c' v _ a c => ?_) v.2 I
    · rintro _ ⟨x, a, rfl⟩ c
      exact Set.mem_of_eq_of_mem (funext fun i => by simp [aux_sym_135]) (U.smul_mem c.re a)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) U.zero_mem
    · rw [smul_add]; exact add_mem (a c) (a' c)
    · rw [smul_smul]; exact a _
  · obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (1 - ad D.L ℝ b).mulVecLin.restrict (p := U) (q := U) fun v q => by
        rw [mulVecLin_apply, sub_mulVec, one_mulVec]; exact sub_mem q (s b d v q))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_lem_37 m)) (congrArg Subtype.val e)))
      ⟨_, U.smul_mem (-2) (t b d)⟩
    replace q : (1 - ad D.L ℝ b) *ᵥ v.1 = (-2 : ℝ) • ad D.L ℝ y *ᵥ b := congrArg Subtype.val q
    rw [← (aux_iff_lem_883 (y' := v.1 + y) m).2 (by rw [mulVec_add, q, sub_mulVec, add_mulVec, aux_eq_lem_10312 b]; module), add_sub_cancel_right]
    exact v.2

theorem aux_lem_25823 : Lie.aux_sym_8163 := fun n L J h => by
  let D : AuxStruct54 := ⟨n, L, J, h⟩
  have x : J ∈ D.X := mem_connectedComponentIn h
  rw [aux_eq_lem_3024 (D := D) h]
  refine ⟨⟨fun b m => (aux_lem_2630 h).1.ge ⟨b, m, rfl⟩, fun b m b' m' e => ?_, (aux_lem_2630 h).1.le⟩, convex_lem_10,
    (compact_le_lem_2 h).isBounded.subset fun b m => ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, (aux_lem_2630 h).2, ?_, fun y m => ?_,
    fun b m => ?_⟩
  · rw [← aux_eq_lem_8471 (D := D) J b, ← aux_eq_lem_4620 h m, show aux_sym_4184 D.L J b = aux_sym_4184 D.L J b' from e, aux_eq_lem_4620 h m', aux_eq_lem_8471]
  · have := finrank_eq_lem_40 (D := D) (U := ⊤) ⟨x, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
    rw [AuxStruct54.aux_sym_5355, show aux_sym_4713 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => aux_lem_29828, top_inf_eq] at this
    exact (aux_lem_31058 D J x).2.1 ▸ this
  · obtain ⟨b, q, rfl⟩ := (aux_lem_2630 h).1.le m
    obtain ⟨Y, p, e, -⟩ := exp_eq_zero_lem_11 h q
    exact ⟨Y, (aux_iff_lem_679 (D := D)).2 p, ⟨IsUnit.of_mul_eq_one _ (aux_eq_lem_7269 _), exp_lem_16 Y⟩, e⟩
  obtain ⟨a, i⟩ := complex_eq_lem_427 (D := D) h (aux_eq_lem_15311 m.1)
  obtain ⟨t1, t2⟩ := aux_lem_22097 x m
  refine ⟨⟨IsUnit.of_mul_eq_one _ i, a⟩, fun B f => ⟨t1, ?_, (rank_mul_eq_right_of_isUnit_det _ (of B)
    (isUnit_det_of_right_inverse i)).trans f.2.2⟩, fun U => iff_of_submodule_lem_19 (D := D) h m⟩
  ext k j
  have u : aux_sym_10408 L (aux_sym_135 J) fun k => B k j := (aux_eq_lem_15987 D J ▸ (aux_iff_lem_705 (D := D) h).2 (funext fun k => by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_106]; exact congrFun₂ f.2.1 k j) :)
  have := (aux_iff_lem_705 (aux_sym_10142 t1)).1 ((congrArg (· *ᵥ _) (aux_eq_lem_15987 D _)).trans
    ((aux_sym_10408.aux_sym_1626 (aux_lem_30361 (aux_sym_10142 t1)) (a.aux_sym_3044 i (aux_lem_30361 h)) (aux_eq_lem_15987 D _ ▸ t2 :) _).2 (a.up i u)))
  rw [AuxStruct54.aux_sym_905, complex_eq_lem_106] at this
  exact congrFun this k


end aux_sym_6671.L
