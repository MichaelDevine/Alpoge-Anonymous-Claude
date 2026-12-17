import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixDetComplex32

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module
open Complex Filter Topology
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {x y b : aux_sym_3583 D.n ℝ}

variable (D y) in
def linearMapComplexDef_46 : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℂ where
  toFun := Lie.aux_sym_6817 D.L y
  map_add' a b := funext fun i => by simp [Lie.aux_sym_6817, Lie.aux_sym_1028, aux_sym_135, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.aux_sym_6817, Lie.aux_sym_1028, aux_sym_135, mulVec_smul]; ring
theorem aux_eq_lem_12278 (b : aux_sym_3583 D.n ℝ) (i) : (Lie.aux_sym_6817 D.L y b i).re = b i := by
  simp [Lie.aux_sym_6817, aux_sym_135]
theorem aux_injective_lem_319 : Function.Injective (Lie.aux_sym_6817 D.L y) :=
  fun a b e => funext fun i => by rw [← aux_eq_lem_12278 (y := y) a, e, aux_eq_lem_12278]
theorem aux_eq_lem_9350 (u v : aux_sym_3583 D.n ℝ) : D.aux_sym_905 y *ᵥ (aux_sym_135 u + I • aux_sym_135 v) = aux_sym_135 (ad D.L ℝ y *ᵥ u) + I • aux_sym_135 (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, AuxStruct54.aux_sym_905, complex_eq_lem_106, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759]
theorem aux_eq_lem_2934 (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.aux_sym_6817 D.L y b = Lie.aux_sym_6817 D.L y b := by
  rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.aux_sym_6817, Lie.aux_sym_1028, aux_eq_lem_9350, aux_eq_lem_9350, aux_eq_lem_12914 h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [aux_sym_135]; ring) (by simp [aux_sym_135]; ring)
theorem iff_of_nhds_lem (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (ch : N.aux_sym_8136) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨aux_sym_5336, -, -, -, -, -, aux_sym_5555⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • linearMapComplexDef_46 D y b := by
    rw [AuxStruct54.co, show D.pm y *ᵥ aux_sym_135 y = 0 by rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      AuxStruct54.aux_sym_905, aux_sym_6513, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • linearMapComplexDef_46 D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (linearMapComplexDef_46 D y) t b ▸ aux_eq_lem_2934 h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, aux_sym_9368⟩, aux_sym_9616⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := aux_sym_5336.surjOn ((co D y h).1.ge aux_sym_9368)
  obtain rfl := aux_injective_lem_319 ((((co D y h).2.2 c c1).1.symm.trans aux_sym_9616).trans (map_smul (linearMapComplexDef_46 D y) t b).symm)
  exact ⟨_, x1, aux_sym_9368, fun W w w' => ((aux_sym_5555 _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem aux_lt_lem_592 (h : y ∈ D.X) {w : aux_sym_3583 D.n ℝ} (aux_sym_6643 : w ≠ 0) :
    w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos aux_sym_6643
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem aux_le_lem_1167 (h : D.aux_sym_5787 U y) (a : x ∈ D.X) : D.aux_sym_5355 U x ≤ D.aux_sym_5355 U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨aux_sym_10238 h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := aux_lt_lem_592 h.1 z0
  have h2 := aux_lt_lem_592 a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [aux_eq_lem_12914 a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem aux_lem_1286 (h : D.aux_sym_5787 U y) (a : x ∈ D.aux_sym_179 U y) : D.aux_sym_5787 U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, aux_sym_5935, add_mulVec]
  exact add_mem (aux_lem_13239 h.2.1 _ a.2 _ (aux_sym_7515 c)) (h.2.2 z c)⟩
theorem aux_subset_lem_134 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) {V : aux_sym_5898 D.n} (h : D.aux_sym_5787 U y) (h' : D.aux_sym_5787 V y) (l : aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 V) :
    D.aux_sym_179 U y ⊆ D.aux_sym_179 V y := by
  intro x a
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_271 hc co h.1 a.1
  exact ⟨a.1, (aux_sym_6691 _ (aux_lem_13239 h'.2.1) (aux_sym_10238 h'.2.2)).2 (l ⟨(aux_sym_6691 _ (aux_lem_13239 h.2.1) (aux_sym_10238 h.2.2)).1 a.2, aux_sym_8407⟩)⟩

theorem aux_lem_27623 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (ch : N.aux_sym_8136) : F.aux_sym_10759 := by
  refine fun D U y h => ⟨fun x a => ⟨aux_lem_1286 h a, (aux_le_lem_1167 h a.1).antisymm (aux_le_lem_1167 (aux_lem_1286 h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 aux_sym_9003 aux_sym_6212 f k s => ?_⟩
  · have l : aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, aux_sym_9368⟩ := iff_of_nhds_lem hc co ch h.1 univ_mem a.2
      exact ⟨(aux_sym_9368 _ (aux_lem_13239 h'.2.1) (aux_sym_10238 h'.2.2)).1 (s ⟨x1, (aux_sym_9368 _ (aux_lem_13239 h.2.1) (aux_sym_10238 h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (aux_subset_lem_134 hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [finrank_eq_lem_40 h, finrank_eq_lem_40 h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z aux_sym_5336 aux_sym_5555 using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.aux_sym_5787 (V S) y ∧ S = D.aux_sym_179 (V S) y := fun S a c =>
    have m := (aux_sym_5555 S a).le c
    ⟨aux_lem_1286 (aux_sym_5336 S a) m, (aux_sym_5555 S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((aux_sym_4713 (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((aux_sym_5555 S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((aux_sym_5555 S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (aux_sym_4713 (V S)).comap (aux_sym_4713 U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, aux_sym_9616⟩, x1, aux_sym_9368⟩ := iff_of_nhds_lem hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (aux_sym_9003.mem_nhds aux_sym_6212) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (aux_sym_9368 _ (aux_lem_13239 h.2.1) (aux_sym_10238 h.2.2)).2 b.2.1⟩
      obtain ⟨n1, aux_sym_6544⟩ := n S a (aux_sym_9616 S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, aux_sym_9616 S a c⟩),
        (aux_sym_9368 _ (aux_lem_13239 n1.2.1) (aux_sym_10238 n1.2.2)).1 (aux_sym_6544.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (aux_subset_lem_134 hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end aux_sym_6671.L
