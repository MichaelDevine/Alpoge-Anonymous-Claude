import Proofs.NumberField.NumberFieldPolyMatrix37
import Proofs.Matrix.MatrixLinearMapSubgroup2
import Proofs.Matrix.MatrixSubmoduleLinearMap10
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixSubgroupComplex13

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.Ab
open Matrix
open L (aux_sym_10576 aux_sym_7426 aux_lem_8125)
open aux_sym_7836 (aux_sym_10647 aux_sym_3395)
open W (aux_sym_816 AuxNs79 auxDef_194)
open aux_sym_2639 (AuxNs5727 auxDef_150 AuxNs3273 aux_sym_4818 aux_sym_235 aux_sym_98 aux_decl_816 aux_decl_267 complexSumDef_51 auxDef_11254 auxDef_5943)
open aux_sym_10665 (auxDef_10560)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {M N d d' : ℕ} {x y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {a g : aux_sym_5566 D.n} {γ : aux_sym_5527 D.n}
  {Ξ h_step_14826 : Set (aux_sym_3583 D.n ℝ)} {δ : aux_sym_5566 D.n × aux_sym_5566 D.n}

theorem aux_eq_lem_8987 (g h : aux_sym_5566 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (g * h).1 y = aux_sym_816 g.1 (aux_sym_816 h.1 y) :=
  (congrArg (· *ᵥ y) (L.aux_eq_lem_15563 g.1 h.1)).trans (mulVec_mulVec _ _ _).symm
theorem aux_eq_lem_5061 (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (1 : aux_sym_5566 D.n).1 y = y := (congrArg (· *ᵥ y) L.aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_eq_lem_9037 (g : aux_sym_5566 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 g⁻¹.1 (aux_sym_816 g.1 y) = y := by rw [← aux_eq_lem_8987, inv_mul_cancel, aux_eq_lem_5061]
theorem aux_eq_lem_5956 (γ : aux_sym_5527 D.n) : aux_sym_4062 (aux_sym_9587 γ).1 = aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_9582 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (aux_sym_9587 γ).1 y = aux_sym_47 γ y := congrArg (· *ᵥ y) (aux_eq_lem_5956 γ)
theorem aux_sym_369 (h : D.Hom D g.1) : D.AuxNs199 D g.1 := ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _), rfl, h⟩
def aux_sym_4730 (D : AuxStruct54) : Subgroup (aux_sym_5566 D.n) where
  carrier := {g | D.Hom D g.1}
  one_mem' := ⟨fun x => by simp, fun y m => Set.mem_of_eq_of_mem (aux_eq_lem_5061 y) m⟩
  mul_mem' a b := ⟨aux_sym_10576.mul a.1 b.1, fun y m => Set.mem_of_eq_of_mem (aux_eq_lem_8987 _ _ y) (a.2 _ (b.2 y m))⟩
  inv_mem' {g} a := ⟨aux_sym_10576.aux_decl_130 a.1 g.mul_inv, fun y m => by
    obtain ⟨z, b, rfl⟩ := (L.matrix_subset_lem (aux_sym_369 a)).2 m
    exact Set.mem_of_eq_of_mem (aux_eq_lem_9037 g z) b⟩
theorem aux_sym_2672 : Q D ≤ aux_sym_4730 D := inf_le_right.trans ((Subgroup.closure_le _).2 subset_rfl)
theorem aux_sym_10111 (h : M ∣ N) : D.aux_sym_5807 N ≤ D.aux_sym_5807 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem aux_sym_9938 (h : γ ∈ D.aux_sym_5807 M) (m : y ∈ D.X) : aux_sym_47 γ y ∈ D.X := (((aux_lem_8125 D M).1 γ).1 h).1.2.le ⟨y, m, rfl⟩

def aux_sym_4831 (δ : aux_sym_5566 D.n × aux_sym_5566 D.n) (y : aux_sym_3583 D.n ℝ) : Prop := aux_sym_816 δ.1.1 y = y ∧ aux_sym_816 δ.2.1 y = y
def aux_decl_102 (δ : aux_sym_5566 D.n × aux_sym_5566 D.n) : Fin 2 → aux_sym_5046 D.n ℚ := ![δ.1.1, δ.2.1]
theorem aux_sym_4831.aux_sym_4629 (h : aux_sym_4831 δ y) (g : aux_sym_5566 D.n) : aux_sym_4831 (g * δ.1 * g⁻¹, g * δ.2 * g⁻¹) (aux_sym_816 g.1 y) :=
  ⟨by rw [aux_eq_lem_8987, aux_eq_lem_8987, aux_eq_lem_9037, h.1], by rw [aux_eq_lem_8987, aux_eq_lem_8987, aux_eq_lem_9037, h.2]⟩
theorem aux_lem_10803 {v : aux_sym_3583 D.n ℚ} : v ∈ aux_decl_816 (aux_decl_102 δ) ↔ ∀ j, aux_decl_102 δ j *ᵥ v = v := by
  simp only [aux_decl_816, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem aux_eq_lem_9374 {α : aux_sym_5046 D.n ℚ} (h : ∀ v ∈ U, α *ᵥ v = v) (m : y ∈ aux_sym_4713 U) : aux_sym_816 α y = y :=
  (L.aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 α).mulVecLin .id)).2 (fun v a => (L.eq_of_matrix_lem_481 _ v).trans (congrArg aux_sym_8218 (h v a))) m
theorem aux_iff_lem_936 : y ∈ aux_sym_4713 (aux_decl_816 (aux_decl_102 δ)) ↔ aux_sym_4831 δ y :=
  ⟨fun h => ⟨aux_eq_lem_9374 (fun _ a => aux_lem_10803.1 a 0) h, aux_eq_lem_9374 (fun _ a => aux_lem_10803.1 a 1) h⟩, fun h => L.aux_lem_33201.2 fun φ => aux_lem_10803.2
    (Fin.forall_fin_two.2 ⟨(L.eq_of_matrix_linear_map_lem_13 φ _ y).symm.trans (congrArg (φ ∘ ·) h.1), (L.eq_of_matrix_linear_map_lem_13 φ _ y).symm.trans (congrArg (φ ∘ ·) h.2)⟩)⟩
theorem aux_iff_lem_1432 (h : aux_sym_4831 δ x) : y ∈ D.aux_sym_179 (aux_decl_816 (aux_decl_102 δ)) x ↔ y ∈ D.X ∧ aux_sym_4831 δ y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (aux_iff_lem_936.2 h)).trans aux_iff_lem_936
theorem aux_lem_1043 (h : x ∈ D.X) : D.aux_sym_5787 ⊤ x := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
theorem aux_eq_lem : aux_sym_4713 ⊤ ⊓ D.pp x = D.pp x := inf_eq_right.2 fun _ _ => L.aux_lem_29828
theorem aux_lem_241 (s : auxDef_194 D) (h : a ∈ aux_sym_4730 D) (a1 : a ≠ 1) (n : D.aux_sym_5787 U x) (f : ∀ v ∈ U, a.1 *ᵥ v = v) : D.aux_sym_5355 U x < aux_sym_3558 D.L D.y₀ := by
  by_contra c
  have t := aux_lem_1043 n.1
  have t0 := aux_lem_1043 (aux_sym_10665.P.aux_sym_4150 (D := D))
  have de : D.aux_sym_5355 ⊤ D.y₀ = aux_sym_3558 D.L D.y₀ := by rw [AuxStruct54.aux_sym_5355, aux_eq_lem]; rfl
  have b := L.aux_le_lem_1167 t0 n.1
  have e : aux_sym_4713 U ⊓ D.pp x = D.pp x := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    have := L.finrank_eq_lem_40 t
    rw [aux_eq_lem] at this
    rw [this, L.finrank_eq_lem_40 n]; omega)
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = ad D.L ℝ x := ⟨_, rfl⟩
  have aux_sym_8014 : J ^ 3 = -J := aux_sym_5952 ▸ (aux_sym_10665.P.aux_sym_283 n.1).1
  have aux_sym_5761 : aux_sym_4062 a.1 * J = J := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec]
    exact aux_eq_lem_9374 f (inf_eq_right.1 e ⟨_, by rw [aux_sym_5952]; rfl⟩)
  have dec : ∀ z, ∃ k p, z = k + J *ᵥ p ∧ ad D.L ℝ k * J = J * ad D.L ℝ k := fun z => ⟨z + J *ᵥ J *ᵥ z, -(J *ᵥ z),
    by rw [mulVec_neg, add_neg_cancel_right], (sub_eq_zero.1 (by
      rw [aux_sym_5952, ← L.aux_eq_lem_5927, ← aux_sym_5952, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_three', aux_sym_8014, neg_mulVec, add_neg_cancel, L.aux_eq_zero_lem_1359])).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (aux_sym_3583 D.n ℝ), ∀ c, c ∈ C ↔ ad D.L ℝ c * J = 0 :=
    ⟨LinearMap.ker (LinearMap.mulRight ℝ J ∘ₗ L.aux_sym_5248 D.L ℝ), fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : aux_sym_5898 D.n, ∀ c, c ∈ I ↔ aux_sym_8218 c ∈ C :=
    ⟨(C.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  rcases s.2 I (fun z c m => by
    obtain ⟨k, p, e1, e2⟩ := dec (aux_sym_8218 z)
    rw [hI, hC] at m ⊢
    rw [← L.aux_eq_lem_7051, e1, L.aux_sym_5935, add_mulVec, L.aux_eq_lem_10312 (J *ᵥ p), mulVec_mulVec, m, zero_mulVec, neg_zero, add_zero, L.aux_eq_lem_5927, sub_mul,
      mul_assoc, mul_assoc, e2, ← mul_assoc (ad D.L ℝ (aux_sym_8218 c)), m, mul_zero, zero_mul, sub_zero]) with rfl | rfl
  · refine a1 (Units.ext (ext_of_mulVec_single fun i => (sub_eq_zero.1 ((hI _).2 ((hC _).2 ?_))).trans (one_mulVec _).symm))
    obtain ⟨k, p, e1, e2⟩ := dec (aux_sym_8218 (Pi.single i 1))
    rw [show ∀ u v : aux_sym_3583 D.n ℚ, aux_sym_8218 (u - v) = aux_sym_8218 u - aux_sym_8218 v from fun _ _ => funext fun _ => Rat.cast_sub _ _, ← L.eq_of_matrix_lem_481, e1, mulVec_add,
      mulVec_mulVec, aux_sym_5761, add_sub_add_right_eq_sub, L.aux_sym_6328, sub_mul, e2, sub_eq_zero, ← aux_sym_5761, ← mul_assoc, ← L.aux_eq_lem_6556 h, mul_assoc, e2,
      mul_assoc]
  · have aux_sym_4350 := (hC x).1 (L.aux_lem_31391.2 (fun c m => (hI c).1 m) L.aux_lem_29828)
    rw [← aux_sym_5952] at aux_sym_4350
    rw [pow_three, aux_sym_4350, mul_zero, zero_eq_neg, aux_sym_5952] at aux_sym_8014
    have b' := L.aux_le_lem_1167 t t0.1
    have z := L.finrank_eq_lem_40 t0
    rw [AuxStruct54.aux_sym_5355.eq_1 D ⊤ x, aux_eq_lem, AuxStruct54.pp, aux_sym_8014, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at b'
    rw [aux_eq_lem, Nat.le_zero.1 b', mul_zero, Submodule.finrank_eq_zero, AuxStruct54.pp, LinearMap.range_eq_bot] at z
    exact s.1 (L.aux_eq_zero_lem_300 D.mem (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact LinearMap.congr_fun z _))

theorem aux_lem_9753 : auxDef_150 D Γ ∅ 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ m => m.elim⟩
theorem aux_lem_29909 (h : auxDef_150 D Γ Ξ d) (s : h_step_14826 ⊆ Ξ) (l : d ≤ d') : auxDef_150 D Γ h_step_14826 d' :=
  let ⟨m, U, x, e, a, b, c⟩ := h; ⟨m, U, x, e, a.trans l, b, fun y n => c y (s n)⟩
theorem aux_lem_548 (h : AuxNs3273 D Γ U x d) : auxDef_150 D Γ (aux_sym_1032 Γ (D.aux_sym_179 U x)) d :=
  ⟨1, fun _ => U, fun _ => x, fun _ => d, by simp, fun _ => h, fun _ m => ⟨0, m⟩⟩
theorem aux_lem_12377 (h : auxDef_150 D Γ Ξ d) (h' : auxDef_150 D Γ h_step_14826 d') : auxDef_150 D Γ (Ξ ∪ h_step_14826) (d + d') := by
  obtain ⟨m, U, x, e, a, b, c⟩ := h
  obtain ⟨m', U', x', e', a', b', c'⟩ := h'
  refine ⟨m + m', Fin.append U U', Fin.append x x', Fin.append e e', ?_, Fin.addCases (fun i => ?_) fun i => ?_, fun y n => n.elim
    (fun n => (c y n).elim fun i k => ⟨i.castAdd m', ?_⟩) fun n => (c' y n).elim fun i k => ⟨i.natAdd m, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  all_goals first | exact k | exact add_le_add a a' | apply b | apply b'
theorem card_mem_of_finset_lem_2 {ι : Type} (s : Finset ι) {F : ι → Set (aux_sym_3583 D.n ℝ)} (h : ∀ i ∈ s, auxDef_150 D Γ (F i) d) :
    auxDef_150 D Γ {y | ∃ i ∈ s, y ∈ F i} (s.card * d) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_lem_29909 aux_lem_9753 (by simp) (Nat.zero_le _)
  | cons i s n k =>
    refine aux_lem_29909 (aux_lem_12377 (k fun j m => h j (Finset.mem_cons_of_mem m)) (h i (Finset.mem_cons_self _ _))) (fun y ⟨j, m, b⟩ => ?_)
      (by rw [Finset.card_cons, add_one_mul])
    exact (Finset.mem_cons.1 m).elim (fun e => .inr (e ▸ b)) fun m => .inl ⟨j, m, b⟩

variable (D) in
def AuxStruct23 (W : Set (aux_sym_3583 D.n ℝ)) : Subgroup (aux_sym_5527 D.n) where
  carrier := {γ | γ ∈ D.aux_sym_5807 3 ∧ aux_sym_47 γ '' W = W}
  one_mem' := ⟨one_mem _, L.aux_sym_324 W⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [L.aux_sym_10662, b.2, a.2]⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, (congrArg _ a.2.symm).trans (by rw [← L.aux_sym_10662, inv_mul_cancel, L.aux_sym_324])⟩

variable (cn : auxDef_10560)
include cn
theorem aux_lem_24660 (h : g ∈ aux_sym_4730 D) {S : aux_sym_5046 D.n ℤ} (e : g.1 = aux_sym_3395 (1 + 3 • S)) : g ∈ (D.aux_sym_5807 3).map aux_sym_9587 := by
  have k := congrArg det (aux_sym_10576.aux_sym_9261 h.1 g.mul_inv)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (L.det_ne_zero_lem_7 D.mem), e, aux_sym_3395, ← Int.cast_det, ← Int.cast_mul] at k
  have k' := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, e'⟩ := (isUnit_iff_isUnit_det _).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  obtain rfl : aux_sym_9587 γ = g := Units.ext (by rw [e, ← e']; rfl)
  exact ⟨γ, Subgroup.subset_closure ⟨aux_sym_2962.K.aux_lem_11536 cn (aux_eq_lem_5956 γ ▸ aux_sym_2962.K.aux_lem_963 (aux_sym_369 h)),
    fun i j => ⟨S i j, by rw [e', add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩⟩, rfl⟩
theorem aux_sym_3750 (m : x ∈ D.X) (aux_sym_3759 : 0 < N) : ∃ t : Finset (aux_sym_5566 D.n), t.card ≤ (3 * N ^ 2) ^ (D.n * D.n) ∧
    ∀ a ∈ aux_sym_4730 D, aux_sym_10647 N a.1 → aux_sym_816 a.1 x = x → a ∈ t := by
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  choose! A B hA hB using fun (a : aux_sym_5566 D.n) (h : aux_sym_10647 N a.1) => h.2.2
  have inj : Set.InjOn (fun a i j => (A a i j : ZMod (3 * N ^ 2))) {a ∈ aux_sym_4730 D | aux_sym_10647 N a.1 ∧ aux_sym_816 a.1 x = x} := fun a u b v e => by
    choose S hS using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    have aux_sym_10678 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
    have e1 : b.1 = a.1 + (3 * N : ℚ) • aux_sym_3395 (of S) := smul_right_injective _ aux_sym_10678 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hS i j)
      simp only [smul_add, ← hA a u.2.1, ← hA b v.2.1]
      simp only [aux_sym_3395, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast at this
      linear_combination this)
    obtain ⟨γ, l, e2⟩ := aux_lem_24660 cn (mul_mem (inv_mem u.1) v.1) (S := B a * of S) (by
      change _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_add, map_one, map_nsmul, map_mul, Units.val_mul, e1, mul_add, Units.inv_mul]
      change _ = 1 + 3 • (aux_sym_3395 _ * aux_sym_3395 _)
      rw [hB a u.2.1, coe_units_inv, mul_smul_comm, smul_mul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat])
    have := congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 aux_lem_8125 dvd_rfl m ⟨γ, l⟩ (by
      rw [← aux_eq_lem_9582, e2, aux_eq_lem_8987, v.2.2]
      exact (congrArg _ u.2.2.symm).trans (aux_eq_lem_9037 a x)))
    exact inv_mul_eq_one.1 (e2.symm.trans ((congrArg aux_sym_9587 this).trans (map_one _)))
  have fin := Set.Finite.of_injOn (Set.mapsTo_univ _ _) inj Set.finite_univ
  refine ⟨fin.toFinset, (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fin.coe_toFinset.symm ▸ inj)).trans_eq ?_, fun a u v w => fin.mem_toFinset.2 ⟨u, v, w⟩⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

variable (up : auxDef_11254) (aux_sym_4243 : auxDef_5943) {w r Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (E : AuxNs79 D 3 w z Δ) (lv : AuxNs5727 D Γ M)
include up aux_sym_4243 E lv
section
variable (n : D.aux_sym_5787 U x) (pr : D.aux_sym_5355 U x < aux_sym_3558 D.L D.y₀) (dg : aux_sym_4818 D (D.aux_sym_5807 3) U x d)
include n pr dg
theorem card_of_finset_lem_8 (h : g ∈ aux_sym_4730 D) (s : Finset (aux_sym_5527 D.n)) (c : ∀ γ ∈ AuxStruct23 D (D.aux_sym_179 U x), ∃ a ∈ s, a ∈ D.aux_sym_5807 3 ∧ g * aux_sym_9587 (γ * a⁻¹) * g⁻¹ ∈ Γ.map aux_sym_9587) :
    auxDef_150 D Γ (aux_sym_1032 Γ (aux_sym_816 g.1 '' D.aux_sym_179 U x)) (s.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  obtain ⟨Γ', h'⟩ : ∃ Γ' : Subgroup (aux_sym_5527 D.n), ∀ γ, γ ∈ Γ' ↔ γ ∈ D.aux_sym_5807 3 ∧ g * aux_sym_9587 γ * g⁻¹ ∈ Γ.map aux_sym_9587 :=
    ⟨D.aux_sym_5807 3 ⊓ ((Γ.map aux_sym_9587).comap (MulAut.conj g).toMonoidHom).comap aux_sym_9587, fun _ => Iff.rfl⟩
  obtain ⟨q, q0, hq⟩ := aux_sym_2962.K.conj cn aux_lem_8125 (aux_sym_369 h)
  have l' : AuxNs5727 D Γ' (M * q) := ⟨Nat.mul_pos lv.1 q0, lv.2.1.mul_right q, fun β b => (h' β).2 ⟨aux_sym_10111 (lv.2.1.mul_right q) b, by
    obtain ⟨β', b', e⟩ := hq M β b
    rw [← aux_eq_lem_5956, ← aux_eq_lem_5956, ← L.aux_eq_lem_15563, ← L.aux_eq_lem_15563] at e
    exact ⟨β', lv.2.2.1 b', eq_mul_inv_of_mul_eq (Units.ext (Matrix.map_injective Rat.cast_injective e))⟩⟩, fun β b => ((h' β).1 b).1⟩
  have u := up D w r z Δ Γ' _ U x d s E l' n dg fun γ a b =>
    (c γ ⟨a, b⟩).imp fun t k => ⟨k.1, (h' _).2 ⟨mul_mem a (inv_mem k.2.1), k.2.2⟩⟩
  obtain ⟨n', e1, e2, -⟩ := L.aux_lem_25332 D D _ U x (aux_sym_369 h) n
  rw [show aux_sym_816 g.1 '' D.aux_sym_179 U x = _ from e1, mul_left_comm, ← mul_assoc]
  refine aux_lem_548 ⟨n', e2 ▸ pr, show aux_sym_235 (aux_sym_98 D Γ) (D.aux_sym_179 _ _) (D.aux_sym_5355 _ _) _ from ?_⟩
  rw [e2, ← e1]
  intro k f hf
  obtain ⟨t, t0, e⟩ := u k _ fun i => (aux_sym_4243 D).2.2 _ Γ Γ' k _ (aux_sym_369 h) (lv.2.2.2.trans (aux_sym_10111 (one_dvd 3)))
    (l'.2.2.2.trans (aux_sym_10111 (one_dvd 3))) (fun γ b => ((h' γ).1 b).2.imp fun γ' k => ⟨k.1, congrArg Units.val (mul_eq_of_eq_mul_inv k.2)⟩) (hf i)
  refine ⟨t, t0, Set.forall_mem_image.2 fun y m => ?_⟩
  have := e y m
  simp only [← mul_div_assoc, ← Finset.sum_div] at this
  refine (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ ?_)
  rw [show aux_sym_10278.aux_sym_9701 g.1 = (aux_sym_4062 g.1).map Complex.ofReal from Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm]
  exact (aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_963 (aux_sym_369 h)) m.1).1
theorem aux_sym_10276 (Ω : Finset (aux_sym_5566 D.n ⧸ Γ.map aux_sym_9587)) : ∀ 𝒜 : Set (aux_sym_5566 D.n), (∀ g ∈ 𝒜, g ∈ aux_sym_4730 D ∧ ∀ γ ∈ AuxStruct23 D (D.aux_sym_179 U x), ↑(aux_sym_9587 γ * g) ∈ Ω) →
    auxDef_150 D Γ {y | ∃ g ∈ 𝒜, y ∈ aux_sym_816 g⁻¹.1 '' D.aux_sym_179 U x} (Ω.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  classical
  refine Ω.strongInductionOn fun Ω ih 𝒜 h => ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨g, m⟩
  · exact aux_lem_29909 aux_lem_9753 (by simp) (Nat.zero_le _)
  obtain ⟨P, hP⟩ : ∃ P : aux_sym_5566 D.n ⧸ Γ.map aux_sym_9587 → Prop, ∀ o, P o ↔ ∃ γ ∈ AuxStruct23 D (D.aux_sym_179 U x), ↑(aux_sym_9587 γ * g) = o := ⟨_, fun _ => Iff.rfl⟩
  choose! c c1 c2 using fun o => (hP o).1
  have a := card_of_finset_lem_8 cn up aux_sym_4243 E lv n pr dg (inv_mem (h g m).1) ((Ω.filter P).image fun o => (c o)⁻¹) fun γ b => by
    have p := (hP _).2 ⟨_, inv_mem b, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(h g m).2 _ (inv_mem b), p⟩), inv_mem (c1 _ p).1, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p).symm
  have b := ih (Ω.filter (¬ P ·)) (Finset.filter_ssubset.2 ⟨_, (h g m).2 1 (one_mem _), not_not.2 ((hP _).2 ⟨1, one_mem _, rfl⟩)⟩)
    {a ∈ 𝒜 | ¬ P a} fun a u => ⟨(h a u.1).1, fun γ v => Finset.mem_filter.2 ⟨(h a u.1).2 γ v, fun p => u.2 ((hP _).2
      ⟨_, mul_mem (inv_mem v) (c1 _ p), QuotientGroup.eq.2 (by
        simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p))⟩)⟩⟩
  refine aux_lem_29909 (aux_lem_12377 a b) (fun y ⟨a, u, v⟩ => (em (P a)).imp (fun p => ?_) fun p => ⟨a, ⟨u, p⟩, v⟩) ?_
  · obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := QuotientGroup.eq.1 (c2 _ p).symm
    rw [← (c1 _ p).2] at v
    obtain ⟨_, ⟨y, v, rfl⟩, rfl⟩ := v
    exact ⟨β, aux_sym_8407, _, ⟨y, v, rfl⟩, by rw [← aux_eq_lem_9582, ← aux_eq_lem_9582, ← aux_eq_lem_8987, ← aux_eq_lem_8987, aux_sym_6691, mul_assoc, mul_inv_cancel_right]⟩
  · rw [← add_mul, ← Finset.card_filter_add_card_filter_not (s := Ω) P]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right Finset.card_image_le _)
end
omit E lv

theorem aux_sym_547 (fx : complexSumDef_51) : complexFinsetCardDef_5 := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | aux_sym_3759
  · exact aux_lem_29909 aux_lem_9753 (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have aux_sym_838 : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ aux_sym_4831 (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => aux_sym_1032 (D.aux_sym_5807 (3 * N ^ 2)) (D.aux_sym_179 (aux_decl_816 (aux_decl_102 (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.aux_sym_7570 (aux_decl_816 (aux_decl_102 (δ i))) (x i) ∧ aux_sym_4818 D (D.aux_sym_5807 3) (aux_decl_816 (aux_decl_102 (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => aux_decl_102 (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨aux_sym_2672 (h1 _ g t).1, (h1 _ g t).2, v.1⟩, aux_sym_2672 (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (aux_sym_10111 (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, auxDef_150 D Γ {y | ∃ δ, aux_sym_4831 δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ aux_sym_816 g⁻¹.1 '' D.aux_sym_179 (aux_decl_816 (aux_decl_102 δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := aux_sym_3750 cn m aux_sym_3759
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, aux_sym_4831 δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (aux_sym_2672 (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (aux_sym_2672 (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine aux_lem_29909 (card_mem_of_finset_lem_2 ((t ×ˢ t).filter fun δ => aux_sym_4831 δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ aux_sym_816 g⁻¹.1 '' D.aux_sym_179 (aux_decl_816 (aux_decl_102 δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have aux_sym_10648 := L.aux_lem_4423 (d2 0).1
    refine aux_lem_29909 (aux_sym_10276 cn up aux_sym_4243 E lv aux_sym_10648 (aux_lem_241 E.pos.1 (aux_sym_2672 (h1 _ _ u₀).1) (h _ _ u₀).2.1 aux_sym_10648 fun _ a => aux_lem_10803.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨aux_sym_2672 (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ aux_sym_838 (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, aux_sym_2778, y2⟩ := v.2.ge ((aux_iff_lem_1432 f).2 ⟨m, f⟩)
    have := ((aux_iff_lem_1432 f).1 aux_sym_2778).2.aux_sym_4629 (aux_sym_9587 γ)
    rw [aux_eq_lem_9582, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (aux_sym_3583 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ aux_sym_4831 δ x ∧ (𝒢 δ).Nonempty) ∧
      aux_sym_1032 (D.aux_sym_5807 (3 * N ^ 2)) (D.aux_sym_179 (aux_decl_816 (aux_decl_102 δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 aux_sym_9368 using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (aux_sym_3583 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((aux_sym_9368 _ (v i)).symm.trans (e.trans (aux_sym_9368 _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((aux_sym_4243 D).1 _).aux_sym_2745 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((aux_iff_lem_1432 (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine aux_lem_29909 (card_mem_of_finset_lem_2 fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : aux_sym_4831 δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (aux_sym_9368 _ v).le ⟨1, one_mem _, _, (aux_iff_lem_1432 (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (aux_sym_10665.P.aux_sym_324 _).symm⟩
  have := ((aux_iff_lem_1432 f).1 b).2.aux_sym_4629 (aux_sym_9587 γ)
  rw [aux_eq_lem_9582, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, aux_sym_10111 (dvd_mul_right _ _) a, rfl⟩, _,
    (aux_iff_lem_1432 this).2 ⟨aux_eq_lem_9582 γ x ▸ aux_sym_9938 a m, f.aux_sym_4629 _⟩, by rw [_root_.mul_inv_rev, aux_eq_lem_8987, aux_eq_lem_9037]⟩
end aux_sym_6671.aux_sym_6929.Ab
