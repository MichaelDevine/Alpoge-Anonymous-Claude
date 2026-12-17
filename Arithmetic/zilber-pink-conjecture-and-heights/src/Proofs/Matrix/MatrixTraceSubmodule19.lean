import Proofs.Matrix.MatrixTraceDerivLe
import Proofs.Matrix.MatrixSubmoduleLinearMap16
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs2770
open Matrix Filter Topology aux_sym_6671.L NormedSpace
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {r : ℝ}
theorem aux_sym_8595 (x : aux_sym_3583 D.n ℝ) : Continuous (aux_decl_218 D.L x) := (N.MatrixComplexNs6.aux_lem_21744.2 D).1.matrix_mulVec continuous_const
theorem aux_sym_1924 : Continuous (aux_sym_2332 (R := ℝ) D.L) := continuous_const.add (((N.MatrixComplexNs6.aux_decl_296 D).pow 2).const_smul (2 : ℝ))
theorem continuous_lem_73 (x : aux_sym_3583 D.n ℝ) : Continuous (aux_sym_7581 D.L x) := (continuous_const.mul aux_sym_1924).matrix_trace
theorem aux_lem_13470 {g : aux_sym_5046 D.n ℚ} (m : g ∈ aux_sym_10825 D) : aux_sym_9710 D g := by
  have k : ∀ {g : aux_sym_5046 D.n ℚ}, g.rank = D.n ↔ IsUnit g := fun {g} => ⟨fun e => mulVec_surjective_iff_isUnit.1
    (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit g u).trans (Fintype.card_fin _)⟩
  induction m using Submonoid.closure_induction with
  | mem g m => exact m.elim fun _ m => m.elim fun _ m => m.1
  | one => exact ⟨⟨k.2 isUnit_one, rfl, fun x => by rw [one_mulVec, one_mul, mul_one], fun y hy =>
      ((congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)).symm ▸ hy⟩, fun x _ => one_mulVec x⟩
  | mul a b _ _ p q => exact ⟨⟨k.2 ((k.1 p.1.1).mul (k.1 q.1.1)), rfl, aux_sym_10576.mul p.1.2.2.1 q.1.2.2.1, fun y hy =>
      ((congrArg (· *ᵥ y) (aux_eq_lem_15563 a b)).trans (mulVec_mulVec y _ _).symm).symm ▸ p.1.2.2.2 _ (q.1.2.2.2 y hy)⟩,
      fun x h => by rw [← mulVec_mulVec, q.2 x h, p.2 x h]⟩
def auxDef_191 : Prop := ∀ (D : AuxStruct54) y, D.aux_sym_3590 y → exp (ad D.L ℝ (Real.pi • y)) ∈ closure (aux_sym_4062 '' {a | aux_sym_9710 D a})
theorem aux_sym_3463 (e : nhdsNormExpDef_2) : auxDef_191 := fun D y m => (e D y m).2.elim fun _ k =>
  closure_mono (Set.image_mono fun _ i => aux_lem_13470 (k.1 i)) (k.2.2.2.1 _)
variable (h : x ∈ D.X)
include h
theorem aux_mem_lem_487 (sp : auxDef_191) : aux_sym_2332 D.L x ∈ closure (aux_sym_4062 '' {a | aux_sym_9710 D a}) := closure_closure.le (map_mem_closure aux_sym_1924
  ((aux_lem_13045 aux_lem_25823 aux_lem_31058 D).2.2 ⊤ x ⟨h, fun _ _ _ _ => trivial, aux_lem_29828⟩) fun y m =>
    mulVec_injective (funext (exp_eq_lem_71 (aux_sym_10142 m.2.1))) ▸ sp D y m.2)
theorem aux_lem_2143 : y ∈ aux_sym_3452 D x r ↔ y ∈ D.X ∧ aux_sym_7581 D.L x y < r := by
  rw [aux_sym_7581, ← nonsing_inv_mul_cancel_left _ (aux_sym_2332 D.L x * aux_sym_2332 D.L y) (aux_lem_13689 (aux_sym_10142 h)).det_pos.ne'.isUnit, aux_sym_154 (aux_sym_10142 h)]
  rfl
theorem aux_sym_5331 (hy : y ∈ D.X) : ∃ Y, aux_sym_8204 D.L x Y ∧ y = aux_decl_218 D.L x Y := by
  obtain ⟨b, q, rfl⟩ := (aux_lem_2630 (aux_sym_10142 h)).1.le (aux_eq_lem_12938 h ▸ hy)
  exact (exp_eq_zero_lem_11 (aux_sym_10142 h) q).imp fun _ k => ⟨k.1, k.2.1⟩
theorem compact_le_lem_6 (r : ℝ) : IsCompact {Y | aux_sym_8204 D.L x Y ∧ aux_sym_7581 D.L x (aux_decl_218 D.L x Y) ≤ r} :=
  aux_sym_1588 (aux_lem_13689 (aux_sym_10142 h)) (r - D.n) ((isClosed_eq (by fun_prop) continuous_neg).inter
    (isClosed_le ((continuous_lem_73 x).comp (aux_sym_8595 x)) continuous_const)) fun _ m => le_sub_iff_add_le'.2 ((low (aux_sym_10142 h) m.1).trans m.2)
theorem compact_le_lem_5 (r : ℝ) : IsCompact {y ∈ D.X | aux_sym_7581 D.L x y ≤ r} := by
  convert (compact_le_lem_6 h r).image (aux_sym_8595 x) using 1
  refine Set.ext fun y => ⟨fun m => ?_, ?_⟩
  · obtain ⟨Y, p, rfl⟩ := aux_sym_5331 h m.1
    exact ⟨Y, ⟨p, m.2⟩, rfl⟩
  · rintro ⟨Y, m, rfl⟩
    exact ⟨exp_mem_lem_9 Y h, m.2⟩
theorem aux_sym_281 {S : Set (aux_sym_3583 D.n ℝ)} (a : S ⊆ D.X) (b : x ∈ S)
    (c : ∀ Y, aux_sym_8204 D.L x Y → aux_decl_218 D.L x Y ∈ S → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → aux_decl_218 D.L x (t • Y) ∈ S) : ContractibleSpace S := by
  have h0 := aux_sym_10142 h
  have c1 : Continuous fun Y : D.pp x => aux_decl_218 D.L x Y := (aux_sym_8595 x).comp continuous_subtype_val
  have e : IsClosedEmbedding fun Y : D.pp x => aux_decl_218 D.L x Y := .of_continuous_injective_isClosedMap c1
    (fun Y Y' e => Subtype.ext (inj h0 ((aux_iff_lem_1958 h0).1 Y.2) ((aux_iff_lem_1958 h0).1 Y'.2) e))
    (isProperMap_iff_isCompact_preimage.2 ⟨c1, fun K hK => by
      obtain ⟨r, hr⟩ := (hK.image (continuous_lem_73 x)).bddAbove
      exact ((D.pp x).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (compact_le_lem_6 h r)).of_isClosed_subset (hK.isClosed.preimage c1) fun Y m => ⟨(aux_iff_lem_1958 h0).1 Y.2, hr ⟨_, m, rfl⟩⟩⟩).isClosedMap
  have := (starConvex_zero_iff.2 fun Y m t t0 t1 => c _ ((aux_iff_lem_1958 h0).1 Y.2) m t t0 t1 :
    StarConvex ℝ 0 ((fun Y : D.pp x => aux_decl_218 D.L x Y) ⁻¹' S)).contractibleSpace ⟨0, show aux_decl_218 D.L x 0 ∈ S from aux_lem_1161.symm ▸ b⟩
  exact (e.isEmbedding.homeomorphOfSubsetRange fun y m => (aux_sym_5331 h (a m)).elim fun Y k =>
    ⟨⟨Y, (aux_iff_lem_1958 h0).2 k.1⟩, k.2.symm⟩).symm.contractibleSpace
theorem den (sp : auxDef_191) (hy : y ∈ D.X) : y ∈ closure ((fun a => aux_sym_4062 a *ᵥ x) '' {a | aux_sym_9710 D a}) := by
  obtain ⟨Y, p, rfl⟩ := aux_sym_5331 h hy
  have q := (aux_lem_23029 p 2⁻¹).ex (aux_sym_10142 h)
  have := map_mem_closure (f := (· *ᵥ x)) (t := (fun a => aux_sym_4062 a *ᵥ x) '' {a | aux_sym_9710 D a}) (by fun_prop)
    (aux_mem_lem_487 (exp_mem_lem_9 ((2⁻¹ : ℝ) • Y) h) sp) (by
      rintro _ ⟨a, m, rfl⟩
      exact ⟨a, m, rfl⟩)
  beta_reduce at this
  rwa [q.1.aux_sym_2332 (aux_eq_lem_7269 _), mul_assoc, ← q.2.1, ← mul_assoc, ← mulVec_mulVec, aux_eq_lem_13542,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← aux_sym_5935, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
    one_smul] at this
theorem aux_lem_8929 (l : D.n < r) : ContractibleSpace (aux_sym_3452 D x r) :=
  have k := (aux_eq_lem_15267 (aux_sym_10142 h)).trans_lt l
  aux_sym_281 h (fun _ m => m.1) ((aux_lem_2143 h).2 ⟨h, k⟩) fun _ p m _ t0 t1 =>
    (aux_lem_2143 h).2 ⟨exp_mem_lem_9 _ h, conv (aux_sym_10142 h) p (aux_sym_10142 h) k ((aux_lem_2143 h).1 m).2 t0 t1⟩
omit h
theorem aux_decl_65 (sp : auxDef_191) : matrixNhdsIUnionDef := fun D c h => by
  have h0 := aux_sym_10142 h
  refine ⟨fun r l => aux_lem_8929 h (by exact_mod_cast l),
    aux_sym_281 h le_rfl h fun Y _ _ _ _ _ => exp_mem_lem_9 _ h, fun c' h' r => isPreconnected_of_forall_pair fun x m y m' => ?_,
    fun U hU => ?_⟩
  · obtain ⟨Y, p, rfl⟩ := aux_sym_5331 m.1.1 m'.1.1
    have k : ∀ {c}, c ∈ D.X → x ∈ aux_sym_3452 D c r → aux_decl_218 D.L x Y ∈ aux_sym_3452 D c r → ∀ t ∈ Set.Icc (0 : ℝ) 1, aux_decl_218 D.L x (t • Y) ∈ aux_sym_3452 D c r :=
      fun h a b t i => (aux_lem_2143 h).2 ⟨exp_mem_lem_9 _ a.1, conv (aux_sym_10142 a.1) p (aux_sym_10142 h) ((aux_lem_2143 h).1 a).2 ((aux_lem_2143 h).1 b).2 i.1 i.2⟩
    exact ⟨(fun t : ℝ => aux_decl_218 D.L x (t • Y)) '' Set.Icc 0 1, Set.image_subset_iff.2 fun t i => ⟨k h m.1 m'.1 t i, k h' m.2 m'.2 t i⟩,
      ⟨0, Set.left_mem_Icc.2 zero_le_one, (congrArg _ (zero_smul _ _)).trans aux_lem_1161⟩,
      ⟨1, Set.right_mem_Icc.2 zero_le_one, congrArg _ (one_smul _ _)⟩,
      isPreconnected_Icc.image _ ((aux_sym_8595 x).comp (by fun_prop)).continuousOn⟩
  obtain ⟨r₀, aux_sym_7933, sub⟩ : ∃ r₀ : ℝ, D.n < r₀ ∧ aux_sym_3452 D c r₀ ⊆ U := by
    obtain ⟨V, o, m, sub⟩ := mem_nhdsWithin.1 hU
    obtain ⟨r, l, k⟩ := ((compact_le_lem_5 h (D.n + 1)).diff o).exists_forall_le' (continuous_lem_73 c).continuousOn (a := D.n) fun y i => by
      obtain ⟨Y, p, rfl⟩ := aux_sym_5331 h i.1.1
      exact (lt_add_of_pos_right _ ((aux_lem_13689 h0).dotProduct_mulVec_pos fun e => i.2 (by rwa [e, aux_lem_1161]))).trans_le (low h0 p)
    refine ⟨min r (D.n + 1), lt_min l (lt_add_one _), fun y i => sub ⟨by_contra fun j => ?_, i.1⟩⟩
    have := lt_min_iff.1 ((aux_lem_2143 h).1 i).2
    exact this.1.not_ge (k y ⟨⟨i.1, this.2.le⟩, j⟩)
  obtain ⟨r₁, l1, aux_sym_1247⟩ := exists_between aux_sym_7933
  obtain ⟨l, aux_sym_2187, aux_sym_3490⟩ : ∃ l : ℝ, l ^ 2 * D.n < r₁ ∧ 1 < l :=
    ((((by fun_prop : Continuous fun l : ℝ => l ^ 2 * D.n).tendsto' 1 D.n (by simp)).eventually_lt_const l1).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 1))).exists
  have aux_sym_8218 : Continuous (aux_sym_9137 D.L) := (continuous_const.mul aux_sym_1924).neg
  have k : ∀ x ∈ {y ∈ D.X | aux_sym_7581 D.L c y ≤ r₁}, ∃ a, (aux_sym_9710 D a ∧ aux_sym_4062 a *ᵥ c ∈ aux_sym_3452 D c r₀) ∧
      ∀ᶠ z in 𝓝 x, z ∈ D.X → (l • aux_sym_9137 D.L z - aux_sym_9137 D.L (aux_sym_4062 a *ᵥ c)).PosDef := fun x m => by
    have he : ∀ {z w}, z ∈ D.X → w ∈ D.X → (l • aux_sym_9137 D.L z - aux_sym_9137 D.L w).IsHermitian := fun a b =>
      ((aux_lem_13689 (aux_sym_10142 a)).smul (zero_lt_one.trans aux_sym_3490)).1.sub (aux_lem_13689 (aux_sym_10142 b)).1
    obtain ⟨_, ⟨a, q, rfl⟩, a1, a2⟩ := ((mem_closure_iff_frequently.1 (den h sp m.1)).and_eventually
      ((((continuous_lem_73 c).tendsto x).eventually_lt_const (m.2.trans_lt aux_sym_1247)).and (eventually_nhds_of_continuous_lem_3 (M := fun w => l • aux_sym_9137 D.L x - aux_sym_9137 D.L w)
        (continuous_const.sub aux_sym_8218) (by
          convert (aux_lem_13689 (aux_sym_10142 m.1)).smul (sub_pos.2 aux_sym_3490) using 1
          rw [sub_smul, one_smul])))).exists
    have a3 := q.1.2.2.2 c h
    exact ⟨a, ⟨q, (aux_lem_2143 h).2 ⟨a3, a1⟩⟩, (eventually_nhds_of_continuous_lem_3 (M := fun z => l • aux_sym_9137 D.L z - aux_sym_9137 D.L (aux_sym_4062 a *ᵥ c))
      ((aux_sym_8218.const_smul l).sub continuous_const) (a2 (he m.1 a3))).mono fun z i j => i (he j a3)⟩
  choose! a a1 a2 using k
  obtain ⟨t, t1, t2⟩ := (compact_le_lem_5 h r₁).elim_nhds_subcover _ a2
  refine ⟨r₀, l, aux_sym_7933, aux_sym_3490, sub, insert 1 (a '' t), (t.finite_toSet.image _).insert _, Set.mem_insert _ _, ?_, fun r hr y m => ?_⟩
  · rintro _ (rfl | ⟨x, m, rfl⟩)
    exacts [⟨aux_lem_13470 (one_mem _), by rw [aux_eq_lem_4667, one_mulVec]; exact (aux_lem_2143 h).2 ⟨h, (aux_eq_lem_15267 h0).trans_lt aux_sym_7933⟩⟩, a1 x (t1 x m)]
  obtain ⟨hy, m⟩ := (aux_lem_2143 h).1 m
  rcases lt_or_ge (aux_sym_7581 D.L c y) r with i | i
  · exact Set.mem_biUnion (Set.mem_insert _ _) ⟨y, (aux_lem_2143 h).2 ⟨hy, i⟩, by rw [aux_eq_lem_4667, one_mulVec]⟩
  obtain ⟨z, hz, aux_sym_7014, aux_sym_619⟩ : ∃ z ∈ D.X, aux_sym_7581 D.L c z = r₁ ∧ r₁ * aux_sym_7581 D.L z y ≤ D.n * aux_sym_7581 D.L c y := by
    obtain ⟨Y, p, rfl⟩ := aux_sym_5331 h hy
    obtain ⟨s, j, e⟩ := intermediate_value_Icc zero_le_one (f := fun s : ℝ => aux_sym_7581 D.L c (aux_decl_218 D.L c (s • Y)))
      ((continuous_lem_73 c).comp ((aux_sym_8595 c).comp (by fun_prop))).continuousOn (show r₁ ∈ _ by
        simp only [zero_smul, one_smul, aux_lem_1161, aux_eq_lem_15267 h0]
        exact ⟨l1.le, by linarith⟩)
    exact ⟨_, exp_mem_lem_9 _ h, e, e ▸ aux_le_lem_3807 h0 p j.1 j.2⟩
  obtain ⟨x, j, e⟩ := Set.mem_iUnion₂.1 (t2 ⟨hz, aux_sym_7014.le⟩)
  have q := (a1 x (t1 x j)).1.1
  obtain ⟨w, hw, rfl⟩ := (matrix_subset_lem q).2 hy
  refine Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨x, j, rfl⟩) ⟨w, (aux_lem_2143 h).2 ⟨hw, ?_⟩, rfl⟩
  obtain ⟨g, u⟩ := (mulVec_injective_iff_isUnit.1 (matrix_subset_lem q).1.1).exists_right_inv
  have h1 := aux_sym_8424 (aux_lem_13689 (aux_sym_10142 hy)) (T := l • (aux_sym_2332 D.L (aux_sym_4062 (a x) *ᵥ w) * aux_sym_2332 D.L z) -
    aux_sym_2332 D.L (aux_sym_4062 (a x) *ᵥ w) * aux_sym_2332 D.L (aux_sym_4062 (a x) *ᵥ c)) (by
      rw [mul_sub, mul_smul_comm, aux_sym_154 (aux_sym_10142 hy), aux_sym_154 (aux_sym_10142 hy)]
      exact (e hz).posSemidef)
  have h2 : (aux_sym_2332 D.L (aux_sym_4062 (a x) *ᵥ w) * aux_sym_2332 D.L (aux_sym_4062 (a x) *ᵥ c)).trace = aux_sym_7581 D.L c w := by
    rw [aux_sym_10576.aux_sym_2332 (aux_eq_lem_6556 q.2.2) u, aux_sym_10576.aux_sym_2332 (aux_eq_lem_6556 q.2.2) u, mul_assoc, ← mul_assoc g, ← mul_assoc g, mul_eq_one_comm.1 u,
      one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, trace_mul_comm, aux_sym_7581]
  rw [trace_sub, trace_smul, h2, trace_mul_comm, smul_eq_mul, ← aux_sym_7581, sub_nonneg] at h1
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have aux_sym_10256 := zero_le_one.trans aux_sym_3490.le
  refine lt_of_mul_lt_mul_left (a := r₁) ?_ (n0.trans l1.le)
  linarith [mul_le_mul_of_nonneg_left h1 (n0.trans l1.le), mul_le_mul_of_nonneg_left aux_sym_619 aux_sym_10256,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg aux_sym_10256 n0), mul_lt_mul_of_pos_right aux_sym_2187 (n0.trans_lt (aux_sym_7933.trans_le hr))]
end aux_sym_6671.aux_sym_2962.AuxNs2770
