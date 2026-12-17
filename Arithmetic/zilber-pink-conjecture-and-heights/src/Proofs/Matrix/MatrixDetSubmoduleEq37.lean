import Proofs.Matrix.MatrixLinearMapComplexEq10
import Proofs.MvPolynomial.MvpolyPolyMatrix84
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4
import Proofs.Matrix.MatrixSubmoduleLinearMap117
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.aux_sym_7638
open Matrix Set aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
variable {D : AuxStruct54} {T : aux_sym_6157} (o : AuxNs895 T D) {y : aux_sym_3583 D.n ℝ} {f : T.R} {j : ℕ}

theorem aux_lem_7875 (y : aux_sym_3583 D.n ℝ) : AuxNs6498.aux_sym_79 (1 : aux_sym_5046 D.n ℚ) y = y := (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_lem_27299 (h : T.aux_sym_235 j f) : D.aux_sym_8435 fun y => T.ev (o.sec y) f := by
  obtain ⟨A, a, b⟩ := T.aux_sym_10587 f
  obtain ⟨M, m, c⟩ := (o.op A).1 a
  exact ((o.aux_sym_4243 M j _ m).2 ⟨1, 1, fun _ => f, fun _ => ⟨h, fun g γ u e => b g (c g γ u e)⟩, fun y _ => by simp⟩).1.1
theorem aux_sym_92 (h : T.aux_sym_235 j f) (s : ℂˣ) (x) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem aux_mem_lem_2020 (x) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem aux_eq_lem_5864 (s : ℂˣ) (x) : o.pr (s • x) = o.pr x := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm
theorem aux_lem_7137 (x) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2020 o x)).1
theorem aux_sym_3038 (m : T.aux_sym_6412) {x} {s : ℂ} {w : m.κ → ℂ} (h : ∀ i, T.ev x (m.z i) = s * w i) : s ≠ 0 := fun z =>
  (m.aux_sym_8220 x).choose_spec.1 (by rw [map_mul, h, z, zero_mul, zero_mul])

section
variable {R : Type} [Field R] {x : aux_sym_3583 D.n R}
variable (D) in
def aux_sym_1921 (x : aux_sym_3583 D.n R) : aux_sym_5046 D.n R := (1 - ad D.L R x)⁻¹ * (1 + ad D.L R x)
variable (D) in
def aux_sym_1797 (R : Type) [Field R] : Set (aux_sym_3583 D.n R) := {x | (1 - ad D.L R x).det * (1 + ad D.L R x).det ≠ 0}
theorem aux_mem_lem_2129 (h : x ∈ aux_sym_1797 D R) : -x ∈ aux_sym_1797 D R := by
  rwa [aux_sym_1797, mem_setOf, aux_eq_lem_14178, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
theorem aux_lem_18201 (h : x ∈ aux_sym_1797 D R) {w : aux_sym_5046 D.n R} (c : Commute (ad D.L R x) w) : Commute (1 - ad D.L R x)⁻¹ w := by
  have u := (left_ne_zero_of_mul h).isUnit
  have := congrArg (fun M => (1 - ad D.L R x)⁻¹ * M * (1 - ad D.L R x)⁻¹) ((Commute.one_left w).sub_left c).eq
  simp only [← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  rw [mul_assoc, mul_nonsing_inv _ u, mul_one] at this
  exact this.symm
theorem aux_eq_lem_12740 (h : x ∈ aux_sym_1797 D R) : aux_sym_1921 D x * aux_sym_1921 D (-x) = 1 := by
  rw [aux_sym_1921, aux_sym_1921, aux_eq_lem_14178, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, mul_nonsing_inv_cancel_left _ _ (right_ne_zero_of_mul h).isUnit,
    nonsing_inv_mul _ (left_ne_zero_of_mul h).isUnit]
theorem aux_lem_7636 {𝔱} (ρ : aux_sym_9152 D 𝔱) (φ : R →+* ℂ) (h : x ∈ aux_sym_1797 D R) : L.aux_sym_10576 D.L (aux_sym_1921 D x) := fun u => ext_iff_mulVec.2 fun v => by
  have n := (left_ne_zero_of_mul h).isUnit
  have e : ∀ w, aux_sym_1921 D x *ᵥ (1 - ad D.L R x) *ᵥ w = (1 + ad D.L R x) *ᵥ w := fun w => by
    rw [aux_sym_1921, (aux_lem_18201 h ((Commute.one_right _).add_right (.refl _))).eq, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ n]
  have s : ∀ w, ∃ w', (1 - ad D.L R x) *ᵥ w' = w := fun w => ⟨_⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ n, one_mulVec]⟩
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (s u) (s v)
  have z : ad D.L R x *ᵥ ad D.L R (ad D.L R x *ᵥ u) *ᵥ ad D.L R x *ᵥ v = 0 := funext fun i => (map_eq_zero φ).1 (by
    have := aux_sym_5908.aux_sym_5416 (e := ρ.e) ρ.wt (φ ∘ x) (φ ∘ u) (φ ∘ v)
    simp only [aux_sym_8411.aux_lem_20762] at this
    exact congrFun this i)
  have t : (1 + ad D.L R x) *ᵥ ad D.L R ((1 - ad D.L R x) *ᵥ u) *ᵥ (1 - ad D.L R x) *ᵥ v =
      (1 - ad D.L R x) *ᵥ ad D.L R ((1 + ad D.L R x) *ᵥ u) *ᵥ (1 + ad D.L R x) *ᵥ v := by
    simp only [add_mulVec, sub_mulVec, one_mulVec, aux_sym_5935, aux_sym_6328, mulVec_add, mulVec_sub, z, aux_sym_211 (L := D.L) x u v]
    abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, aux_sym_1921, ← mulVec_mulVec, t, mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec]
end
theorem aux_eq_lem_3959 {x : aux_sym_3583 D.n ℚ} (h : aux_sym_8218 x ∈ aux_sym_1797 D ℝ) : x ∈ aux_sym_1797 D ℚ ∧ aux_sym_4062 (aux_sym_1921 D x) = aux_sym_1921 D (aux_sym_8218 x) := by
  have a : 1 - ad D.L ℝ (aux_sym_8218 x) = (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x) := by rw [map_sub, map_one, aux_eq_lem_11692]; rfl
  have b : 1 + ad D.L ℝ (aux_sym_8218 x) = (Rat.castHom ℝ).mapMatrix (1 + ad D.L ℚ x) := by rw [map_add, map_one, aux_eq_lem_11692]; rfl
  have c : x ∈ aux_sym_1797 D ℚ := fun z => h (by rw [a, b, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, z, map_zero])
  refine ⟨c, ?_⟩
  rw [aux_sym_1921, aux_sym_1921, a, b, inv_eq_left_inv ((map_mul (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x)⁻¹ _).symm.trans (by
    rw [nonsing_inv_mul _ (left_ne_zero_of_mul c).isUnit, map_one])), ← map_mul]
  rfl
theorem continuous_lem_83 : Continuous (ad D.L ℝ) := (aux_sym_8411.aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional
theorem continuous_lem_152 (y : aux_sym_3583 D.n ℝ) : ContinuousOn (fun x => aux_sym_1921 D x *ᵥ y) (aux_sym_1797 D ℝ) := by
  simp only [aux_sym_1921, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_mulVec]
  exact ((continuous_const.sub continuous_lem_83).matrix_det.continuousOn.inv₀ fun x h => left_ne_zero_of_mul h).smul
    (((continuous_const.sub continuous_lem_83).matrix_adjugate.matrix_mul (continuous_const.add continuous_lem_83)).matrix_mulVec
      continuous_const).continuousOn
theorem aux_lem_27365 : (0 : aux_sym_3583 D.n ℝ) ∈ connectedComponentIn (aux_sym_1797 D ℝ) 0 := mem_connectedComponentIn (by simp [aux_sym_1797, aux_eq_zero_lem_1359])
theorem aux_mem_lem_2340 {𝔱} (ρ : aux_sym_9152 D 𝔱) (h : y ∈ D.X) {x} (a : x ∈ connectedComponentIn (aux_sym_1797 D ℝ) 0) : aux_sym_1921 D x *ᵥ y ∈ D.X :=
  have s := connectedComponentIn_subset (aux_sym_1797 D ℝ) 0
  (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image _ ((continuous_lem_152 y).mono s)).subset_connectedComponentIn
    (F := aux_sym_8060 D.L) ⟨0, aux_lem_27365, by simp [aux_sym_1921, aux_eq_zero_lem_1359]⟩ (image_subset_iff.2 fun x b => aux_sym_10576.aux_sym_8060 (aux_lem_7636 ρ Complex.ofRealHom (s b)) (aux_eq_lem_12740 (s b))
      (connectedComponentIn_subset _ _ h)) ⟨x, a, rfl⟩)
theorem aux_mem_lem_2538 {x} (a : x ∈ connectedComponentIn (aux_sym_1797 D ℝ) 0) : -x ∈ connectedComponentIn (aux_sym_1797 D ℝ) 0 :=
  (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn (F := aux_sym_1797 D ℝ)
    ⟨0, aux_lem_27365, neg_zero⟩ (image_subset_iff.2 fun _ b => aux_mem_lem_2129 (connectedComponentIn_subset _ _ b)) ⟨_, a, rfl⟩
theorem aux_exists_lem_452 {𝔱} (ρ : aux_sym_9152 D 𝔱) {x} (a : aux_sym_8218 x ∈ connectedComponentIn (aux_sym_1797 D ℝ) 0) : ∃ d, AuxNs6498.aux_sym_10430 D D d (aux_sym_1921 D x) := by
  have s := connectedComponentIn_subset (aux_sym_1797 D ℝ) 0
  have h : ∀ x, aux_sym_8218 x ∈ connectedComponentIn (aux_sym_1797 D ℝ) 0 → D.Hom D (aux_sym_1921 D x) := fun x a =>
    ⟨aux_lem_7636 ρ (Rat.castHom ℂ) (aux_eq_lem_3959 (s a)).1, fun y b => (congrArg (· *ᵥ y ∈ D.X) (aux_eq_lem_3959 (s a)).2).mpr (aux_mem_lem_2340 ρ b a)⟩
  have i := aux_eq_lem_12740 (aux_eq_lem_3959 (s a)).1
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (aux_sym_1921 D x q.1 q.2).den * (aux_sym_1921 D (-x) q.2 q.1).den, Finset.prod_pos fun q _ =>
    mul_pos (Rat.den_pos _) (Rat.den_pos _), h x a, _, h (-x) (mem_of_eq_of_mem (funext fun _ => Rat.cast_neg _) (aux_mem_lem_2538 a)),
      mul_eq_one_comm.1 i, i, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (aux_sym_1921 D x q.1 q.2).den * (aux_sym_1921 D (-x) q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩

theorem aux_lem_1216 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hc : Lie.aux_sym_8163) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (ho : AuxStruct23.complexContinuousNormDef_2) : auxDef_13972 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 aux_sym_7414 is => by
  have aux_sym_3129 := b.1.1
  have mt : D.aux_decl_364 D.y₀ ≤ 𝔱 := sInf_le b.1.2
  obtain ⟨a, e, v, -⟩ := is.aux_sym_7313
  obtain ⟨s, v⟩ := v (o.sec D.y₀)
  rw [aux_lem_7875, (o.sc _ aux_sym_3129).1] at v
  obtain ⟨k, aux_sym_5270 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 ((C.base M M0 aux_sym_7414).1.model.ne _ aux_sym_3129)
  have p := (aux_eq_lem_5864 o (Units.mk0 _ (mul_ne_zero (aux_sym_3038 m v) (pow_ne_zero (a + 1) aux_sym_5270)))⁻¹ _).trans (o.sc _ aux_sym_3129).1
  refine ⟨_, p, fun i => ?_, fun d f aux_sym_3724 h => by_contra fun aux_sym_1305 => ?_⟩
  · refine (congrArg (· ∈ aux_sym_4014) ?_).mp (prod_mem (t := Finset.univ) fun j _ => aux_sym_2902.AuxStruct26.aux_lem_6553 a2 aux_sym_1033 aux_sym_9575 C M0 aux_sym_7414
      ⟨aux_sym_3129, Submodule.span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (b.2.1 u).1 (mt d) w (mt f))⟩ (e i j) k)
    have := aux_sym_3038 m v
    rw [aux_sym_92 (m.aux_sym_7014 i), v, Finset.prod_div_distrib]
    simp
    field_simp
  generalize (_ : ℂˣ) • o.sec D.y₀ = x at p h
  have aux_sym_6682 := connectedComponentIn_subset (aux_sym_1797 D ℝ) 0
  have z := EqOn.of_subset_closure (f := fun u => T.ev (o.sec (aux_sym_1921 D u *ᵥ D.y₀)) f) (g := fun _ => 0)
    (s := connectedComponentIn (aux_sym_1797 D ℝ) 0 ∩ range aux_sym_8218) (by
    rintro _ ⟨u, w, rfl⟩
    obtain ⟨g, q⟩ := (o.inj.2 _).2 (aux_exists_lem_452 ρ u)
    have c : Commute (ad D.L ℚ w) (AuxNs6498.aux_sym_3395 ρ.ω) := Commute.sum_left _ _ _ fun i _ => Commute.smul_left (by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.aux_sym_5619.2.1 (Pi.single i 1))
      rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by simp [ad, Pi.single_apply]; rfl] at this
      exact this.symm) _
    have := h g (q ▸ (aux_lem_18201 (aux_eq_lem_3959 (aux_sym_6682 u)).1 c).mul_left ((Commute.one_left _).add_left c))
    obtain ⟨r, t⟩ := aux_lem_7137 o (g • x)
    rw [t, aux_sym_92 aux_sym_3724, o.eqv, p, q, show AuxNs6498.aux_sym_79 (aux_sym_1921 D w) D.y₀ = _ from congrArg (· *ᵥ D.y₀) (aux_eq_lem_3959 (aux_sym_6682 u)).2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ r.ne_zero))
    ((((ho D).2.1 _ (aux_lem_27299 o aux_sym_3724)).1).comp ((continuous_lem_152 _).mono aux_sym_6682) fun u => aux_mem_lem_2340 ρ aux_sym_3129) continuousOn_const inter_subset_left
    (Dense.open_subset_closure_inter (s := range aux_sym_8218) (DenseRange.piMap fun _ => Rat.denseRange_cast) (IsOpen.connectedComponentIn (F := aux_sym_1797 D ℝ)
      (isOpen_ne_fun ((continuous_const.sub continuous_lem_83).matrix_det.mul (continuous_const.add continuous_lem_83).matrix_det) continuous_const)))
  refine (T.ind {f} (LinearIndepOn.singleton aux_sym_1305)).ne_zero (mem_singleton f) (funext fun x => ?_)
  obtain ⟨h1, h2, -⟩ := hc _ _ _ D.mem
  obtain ⟨r, t⟩ := aux_lem_7137 o x
  obtain ⟨u, u1, aux_sym_8753⟩ := h1.surjOn (aux_mem_lem_2020 o x)
  show T.ev x f = 0
  rw [t, aux_sym_92 aux_sym_3724, ← aux_sym_8753]
  refine mul_eq_zero_of_right _ (z (h2.isPreconnected.subset_connectedComponentIn ⟨zero_mem _, ?_⟩ (fun w q => ?_) u1))
  · rw [aux_eq_zero_lem_1359, sq, mul_zero, sub_zero, mul_one]; exact D.mem.2
  · have := q.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ w ^ 2 = (1 - ad D.L ℝ w) * (1 + ad D.L ℝ w) by noncomm_ring, det_mul, det_mul] at this
    exact right_ne_zero_of_mul this
end aux_sym_6671.AuxNs64.aux_sym_7638
