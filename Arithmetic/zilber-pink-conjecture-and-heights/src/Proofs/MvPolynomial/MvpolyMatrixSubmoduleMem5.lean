import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix61
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldMatrixTraceEq
import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.General.AuxLemmas1636
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixExists3
import Proofs.Matrix.MatrixTraceSubmoduleEq14
import Proofs.Matrix.MatrixSubmoduleLinearMapIff13
import Proofs.Matrix.MatrixSubmoduleLinearMap96

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.Q
open aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_8566 aux_sym_6671.Top.AuxNs5526 Matrix MvPolynomial aux_sym_4729.K aux_sym_5021
variable {D H : AuxStruct54} {U : aux_sym_5898 D.n} {y z : aux_sym_3583 D.n ℝ} {α : Matrix (Fin D.n) (Fin H.n) ℚ} {R : ℕ}

theorem aux_lem_8565 {x x'} (a : x ∈ U) (b : x' ∈ U) : ad D.L ℚ x *ᵥ x' ∈ D.aux_sym_1508 U := Submodule.subset_span ⟨x, a, x', b, rfl⟩
theorem aux_sym_5441 (h : D.Sub U) : D.aux_sym_1508 U ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, a, x', b, rfl⟩; exact h x a x' b)
theorem aux_lem_26601 : ∀ x ∈ aux_sym_4713 U, ∀ x' ∈ aux_sym_4713 U, ad D.L ℝ x *ᵥ x' ∈ aux_sym_4713 (D.aux_sym_1508 U) := mem_of_submodule_lem_51 fun _ a _ b => aux_sym_7515 (aux_lem_8565 a b)
theorem aux_lem_12003 (h : D.aux_sym_7570 U y) : D.aux_sym_5787 (D.aux_sym_1508 U) y :=
  ⟨h.1, fun _ a _ b => aux_lem_8565 (aux_sym_5441 h.2.1 a) (aux_sym_5441 h.2.1 b), fun _ a => aux_lem_26601 y h.2.2 _ (aux_sym_7515 (aux_sym_5441 h.2.1 a))⟩
theorem aux_decl_456 (h : D.aux_sym_7570 U y) {x} (a : x ∈ U) : ∃ v ∈ D.aux_sym_1508 U, ∀ u ∈ U, ad D.L ℚ u *ᵥ x = ad D.L ℚ u *ᵥ v := by
  obtain ⟨v, v1, v2⟩ := eq_zero_of_submodule_lem_9 (D.aux_sym_1508 U) (fun w => aux_sym_122.aux_sym_5360 (aux_lem_12003 h)) x
  refine ⟨v, v1, fun u b => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (aux_sym_122.aux_sym_5360 (aux_lem_4423 h)
    (h.2.1 u b _ (sub_mem a (aux_sym_5441 h.2.1 v1))) fun c q => ?_))⟩
  rw [aux_eq_lem_8861, v2 _ (aux_lem_8565 b q), neg_zero]
theorem aux_sym_4684 (h : D.aux_sym_7570 U y) : D.aux_sym_1508 (D.aux_sym_1508 U) = D.aux_sym_1508 U := (aux_sym_5441 (aux_lem_12003 h).2.1).antisymm (Submodule.span_le.2 (by
  rintro _ ⟨x, a, x', b, rfl⟩
  obtain ⟨v, v1, v2⟩ := aux_decl_456 h a
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_decl_456 h b
  rw [aux_sym_2416 x a, aux_eq_lem_10312, v2 w (aux_sym_5441 h.2.1 aux_sym_3055)]
  exact neg_mem (aux_lem_8565 aux_sym_3055 v1)))
theorem aux_sym_4418 (h : D.aux_sym_7570 U y) (hq : ∀ x, α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α) (hr : ∀ x, aux_sym_4062 α * ad H.L ℝ x = ad D.L ℝ (aux_sym_4062 α *ᵥ x) * aux_sym_4062 α)
    (e : D.aux_sym_1508 U = Submodule.map α.mulVecLin ⊤) (z : ad D.L ℝ (y - aux_sym_4062 α *ᵥ H.y₀) * aux_sym_4062 α = 0) :
    aux_sym_3340 H D α (y - aux_sym_4062 α *ᵥ H.y₀) ∧ aux_sym_108 D.L D.y₀ U = (aux_sym_4062 α *ᵥ · + (y - aux_sym_4062 α *ᵥ H.y₀)) '' H.X := by
  have x0 : H.y₀ ∈ H.X := mem_connectedComponentIn H.mem
  have aux_sym_5652 : ∀ x, x ∈ aux_sym_4713 (D.aux_sym_1508 U) ↔ ∃ z, aux_sym_4062 α *ᵥ z = x := fun x => by
    rw [e, aux_lem_7492]; exact exists_congr fun z => and_iff_right aux_lem_29828
  have le : ∀ x, aux_sym_4062 α *ᵥ x ∈ aux_sym_4713 U := fun x => aux_sym_2070.2 (aux_sym_5441 h.2.1) ((aux_sym_5652 _).2 ⟨x, rfl⟩)
  have k : ∀ Y, aux_sym_4062 α *ᵥ NormedSpace.exp (ad H.L ℝ Y) *ᵥ H.y₀ + (y - aux_sym_4062 α *ᵥ H.y₀) = NormedSpace.exp (ad D.L ℝ (aux_sym_4062 α *ᵥ Y)) *ᵥ y := fun Y => by
    have := aux_eq_lem_8174 (V := ⊤) (A := ad H.L ℝ Y) (y := H.y₀) (α := aux_sym_4062 α) (A' := ad D.L ℝ (aux_sym_4062 α *ᵥ Y)) (y' := y) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by
        rw [aux_sym_6328, Matrix.sub_mul, sub_eq_zero, ← hr] at z
        rw [aux_eq_lem_10312, aux_eq_lem_10312 (aux_sym_4062 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec, z])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    rw [← this]; abel
  have mem : ∀ x ∈ H.X, aux_sym_4062 α *ᵥ x + (y - aux_sym_4062 α *ᵥ H.y₀) ∈ D.X := fun x p => by
    obtain ⟨Y, -, -, rfl⟩ := exp_eq_of_submodule_lem (V := ⊤) x0 (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial
    exact k Y ▸ exp_mem_lem_9 _ h.1
  refine ⟨⟨hq, ⟨z, Top.U.linear_map_iff_lem_11.2 fun φ ψ => ?_⟩, mem⟩, Set.Subset.antisymm (fun x p => ?_)
    (Set.image_subset_iff.2 fun x p => ⟨mem x p, add_mem (le x) (sub_mem h.2.2 (le _))⟩)⟩
  · have m := aux_lem_33201.1 (sub_mem h.2.2 (le H.y₀))
    obtain ⟨v, v1, v2⟩ := aux_decl_456 h (m ψ)
    obtain ⟨w, o⟩ := (aux_sym_5652 _).1 (aux_sym_7515 v1)
    rw [v2 _ (m φ), ← aux_eq_lem_3564, ← o, mulVec_mulVec, z, zero_mulVec]
    exact funext fun _ => map_zero φ
  · obtain ⟨Y, a, b, rfl⟩ := exp_eq_of_submodule_lem h.1 (aux_lem_13239 h.2.1) (aux_lem_13239 h.2.1 y h.2.2) p.1 (sub_mem p.2 h.2.2)
    obtain ⟨Y, rfl⟩ := (aux_sym_5652 Y).1 (neg_mem_iff.1 (aux_iff_lem_1984.1 b ▸ aux_lem_26601 y h.2.2 _ (aux_lem_13239 h.2.1 y h.2.2 Y a)))
    exact ⟨_, exp_mem_lem_9 Y x0, k Y⟩
theorem aux_sym_4565 (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (sp : auxDef_11408) : auxDef_13932 := fun F g aux_sym_9323 sub D R U sd u s ⟨y, aux_sym_2778⟩ => by
  have sl := (aux_iff_lem_965.1 sd).1
  obtain ⟨-, -, u1, -, -, m, φ, p1, p2, aux_sym_838⟩ := (aux_sym_9323 D R U U sl).2.2.2 u
  have aux_sym_5652 : ∀ x, x ∈ aux_sym_4713 U ↔ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x := fun x => by
    rw [aux_eq_lem_6078 aux_sym_838, aux_lem_7492, aux_eq_lem_14906]; exact exists_congr fun z => and_iff_right aux_lem_29828
  have := AuxNs366.aux_lem_6265.aux_sym_6872 g sd.1
  have : aux_sym_4596 (aux_sym_6872 g sd.1) D 0 := ⟨sd⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) m 0 := ⟨p1.ge.trans (φ.rank_le_height.trans sd.2.1.1)⟩
  have : aux_sym_8737 ℝ (aux_sym_6872 g sd.1) (φ.map (Int.cast : ℤ → ℝ)) 1 := ⟨fun j => aux_sym_2284 (Int.castRingHom ℝ) (p2 j.1 j.2.1)⟩
  obtain ⟨y, ⟨aux_sym_2778, y2⟩, h_step_28263⟩ := (aux_sym_3388.aux_le_lem_6270 (S := fun x => x ∈ D.X ∧ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x) (aux_sym_3013 g sd.1 60)
    (aux_sym_5 (aux_sym_6872 g sd.1) _ 60) (aux_lem_13881 (aux_sym_6872 g sd.1) 60) ⟨aux_sym_2778.1, (aux_sym_5652 y).1 aux_sym_2778.2⟩).1
  have h : D.aux_sym_7570 U y := ⟨aux_sym_2778, s, (aux_sym_5652 y).2 y2⟩
  replace h_step_28263 : aux_sym_8288 (F^[61] R) y := (aux_sym_1496.1 h_step_28263).mono ((aux_sym_5572 g _).trans (Function.iterate_succ_apply' F 60 R).ge)
  obtain ⟨H, φ, inj, hom, la, z⟩ := aux_lem_28615 aux_sym_10256 sp (aux_lem_12003 h) (aux_sym_4684 h)
  have e : D.aux_sym_1508 U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (aux_eq_lem_6078 la).trans (Submodule.map_top _)
  have hq := aux_eq_lem_1586 hom ℚ
  rw [← aux_eq_lem_14906] at z
  obtain ⟨H', β, β', ψ, aux_sym_8407, -, -, -, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029⟩ := sub D H _ (φ.map Int.cast) y (sl.mono (up g R 0 61)) (AuxNs3076.aux_sym_332 (linear_map_eq_of_matrix_lem_2 inj)) hq
    (e ▸ u1.mono (up g R 1 61)) h_step_28263 z
  rw [← e] at h_step_40029
  have hom' : ∀ x, ψ.map (Int.cast : ℤ → ℚ) * ad H'.L ℚ x = ad D.L ℚ (ψ.map (Int.cast : ℤ → ℚ) *ᵥ x) * ψ.map (Int.cast : ℤ → ℚ) := fun x => by
    rw [aux_sym_3940, Matrix.mul_assoc, aux_sym_8407.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]
  have l : ∀ k, k ≤ 38 → F^[k] (F^[61] R) ≤ aux_sym_8270 F R := fun k l => (Function.iterate_add_apply F k 61 R).ge.trans (up g R _ 99)
  obtain ⟨s1, s2⟩ := aux_iff_lem_965.1 aux_sym_7089
  refine ⟨H', ψ.map Int.cast, _, aux_lem_32202 (l 1 (by omega)) aux_sym_7089, (aux_sym_4226.map (Int.castRingHom ℚ)).mono (l 1 (by omega)), aux_sym_1496.2 fun k =>
    AuxNs924.aux_sym_8505 (aux_lem_21782 g (aux_sym_8675 g s1.1) (h_step_28263.mono (up g _ 0 2) k) (of_matrix_card_lem_8 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1)
      ((aux_sym_4226.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) s2 k)) (l 3 (by omega)), aux_sym_4418 h hom' (fun x => ?_) (aux_eq_lem_6078 h_step_40029) ?_⟩
  · induction (aux_lem_29828 : x ∈ aux_sym_4713 ⊤) using Submodule.span_induction with
    | mem _ h => obtain ⟨x, -, rfl⟩ := h; rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← aux_eq_lem_15563, hom']
    | zero => simp [aux_eq_zero_lem_1359]
    | add x y _ _ a b => rw [aux_sym_5935, mulVec_add, aux_sym_5935, Matrix.mul_add, Matrix.add_mul, a, b]
    | smul c x _ a => rw [aux_sym_8511, mulVec_smul, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, a]
  · rw [aux_sym_3940, aux_eq_lem_15563, ← mulVec_mulVec, ← Matrix.mul_assoc, show aux_sym_4062 β *ᵥ _ = _ from aux_sym_9087]
    exact (congrArg (· * aux_sym_4062 β) z).trans (Matrix.zero_mul _)

theorem aux_eq_lem_13908 {t : aux_sym_5527 D.n} (a : auxDef_4889 D.L D.y₀ t) (h : aux_sym_3340 H D α z) :
    aux_sym_3340 H D (aux_sym_7426 ℚ t * α) (aux_sym_47 t z) ∧ ∀ x, aux_sym_4062 (aux_sym_7426 ℚ t * α) *ᵥ x + aux_sym_47 t z = aux_sym_47 t (aux_sym_4062 α *ᵥ x + z) := by
  have e : aux_sym_4062 (aux_sym_7426 ℚ t) = aux_sym_7426 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, aux_sym_4062 (aux_sym_7426 ℚ t * α) *ᵥ x + aux_sym_47 t z = aux_sym_47 t (aux_sym_4062 α *ᵥ x + z) := fun x => by
    rw [aux_eq_lem_15563, e, ← mulVec_mulVec]; exact (mulVec_add _ _ _).symm
  refine ⟨⟨fun x => by rw [Matrix.mul_assoc, h.lie, ← Matrix.mul_assoc, aux_eq_lem_13218 a, mulVec_mulVec, Matrix.mul_assoc], ⟨?_, Top.U.linear_map_iff_lem_11.2 fun φ ψ => ?_⟩,
    fun x u => k x ▸ a.2.le ⟨_, h.mem x u, rfl⟩⟩, k⟩
  · rw [aux_eq_lem_15563, e, ← Matrix.mul_assoc, show ad D.L ℝ (aux_sym_47 t z) * aux_sym_7426 ℝ t = _ from (aux_eq_lem_13218 a z).symm, Matrix.mul_assoc, h.aux_sym_5619.1, Matrix.mul_zero]
  · rw [show aux_sym_47 t z = aux_sym_4062 (aux_sym_7426 ℚ t) *ᵥ z from e ▸ rfl, eq_of_matrix_linear_map_lem_13, eq_of_matrix_linear_map_lem_13, mulVec_mulVec, ← aux_eq_lem_13218 a, ← mulVec_mulVec, Top.U.linear_map_iff_lem_11.1 h.aux_sym_5619.2,
      mulVec_zero]
variable (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : B.aux_sym_7322)
include lv
theorem aux_sym_4329 {M Γ} (M0 : 0 < M) (u : D.aux_sym_5807 M ≤ Γ) (v : Γ ≤ D.aux_sym_5807 1) : AuxNs326 D.L D.y₀ Γ := let ⟨_, T, _, h⟩ := aux_sym_4729.F.index (D := D) lv M0
  ⟨fun _ g => AuxStruct23.aux_decl_416 lv (v g), T, T.finite_toSet, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩
include aux_sym_4243 aux_sym_1793
theorem aux_sym_158 (n1 : aux_sym_9078.F.aux_sym_10678) : auxDef_10406 := fun D M Γ M0 u v S V W o l => by
  obtain ⟨n, -⟩ := aux_sym_1793 D Γ (aux_sym_4329 lv M0 u v)
  obtain ⟨-, -, -, aux_sym_6544, aux_sym_1186⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, Set.subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  have e : auxDef_14139 D.L D.y₀ Γ = aux_sym_9078.F.auxDef_14139 D.X (AuxStruct23.aux_sym_3597 D Γ) := by
    unfold auxDef_14139; rw [show aux_sym_223 D.L D.y₀ Γ = _ from funext fun W => propext (aux_sym_4243 D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = aux_sym_9078.F.dim D.X (AuxStruct23.aux_sym_3597 D Γ) := by unfold dim aux_decl_20; rw [e]; rfl
  have p := (aux_sym_1186 W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, AuxNs5216 D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨S, l.1.1, b.trans Set.inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, AuxNs5216 D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := aux_sym_6544 _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold aux_sym_3781 at *
  omega
theorem aux_sym_2835 (aux_sym_10622 : auxDef_4396) (aux_sym_6886 : AuxStruct23.auxDef_11677) : auxDef_9853 := fun F g re aux_sym_4565 D C M R sd aux_sym_6833 l Γ u v S ⟨B, aux_sym_8407, aux_sym_6691, e⟩ => by
  obtain ⟨Y, nm, rfl, -⟩ := aux_sym_6833.aux_sym_376 aux_sym_6833
  have g' := g.toAuxStruct114
  have aux_sym_6786 : aux_sym_5784 R (Submodule.span ℚ (aux_sym_7755 '' B)) := Submodule.span_mono (Set.forall_mem_image.2 fun a h => ⟨Submodule.subset_span ⟨a, h, rfl⟩,
    fun i => AuxNs924.aux_lem_17504 (by exact_mod_cast aux_sym_8407 a h i) (aux_sym_5021.aux_sym_6691 sd.1)⟩)
  change D.Sub (Submodule.span ℚ (aux_sym_7755 '' B)) at aux_sym_6691
  change S = aux_sym_1032 Γ (aux_sym_108 D.L D.y₀ (Submodule.span ℚ (aux_sym_7755 '' B))) at e
  generalize Submodule.span ℚ (aux_sym_7755 '' B) = U at *
  subst e
  have b := aux_sym_3013 g' sd.1
  rcases (aux_sym_108 D.L D.y₀ U).eq_empty_or_nonempty with o | o
  · refine ⟨{1}, fun P p => p ▸ ⟨totalDegree_one.le.trans (Nat.zero_le _), fun m => ?_⟩, by simp [o, aux_sym_1032]⟩
    classical
    rw [coeff_one]
    split_ifs
    exacts [aux_lem_14744 (b 99), AuxNs924.aux_sym_738 (aux_sym_5021.aux_sym_6691 (b 99))]
  have c := (aux_sym_10622 D M _ _ _ l.1 l.2.1 ((Y.C D).base M l.1 l.2.1).1 _).2 (And.imp_right (fun e => AuxStruct23.of_subgroup_lem_10.2 fun γ h => AuxStruct23.of_subgroup_lem_10.1 e γ (u h))
    (((aux_sym_6886 D Γ v).2.1 _).1 ((aux_sym_4243 D Γ v _).1 ((aux_sym_1793 D Γ (aux_sym_4329 lv l.1 u v)).2.2.1 _ ⟨U, aux_sym_6691, o, rfl⟩).1)))
  obtain ⟨H, α, z, h1, h2, h3, h4, h5⟩ := aux_sym_4565 D R U sd aux_sym_6786 aux_sym_6691 o
  have n := (Fintype.card_fin _).trans_le (sd.2.1.1.trans (aux_sym_4613 g' R))
  have aux_sym_1247 : AuxNs34 M (F^[2] R) := ⟨l.1, l.2.1, l.2.2.trans (up g' R 0 2)⟩
  have aux_sym_8365 := aux_lem_32202 (up g' R 0 2) sd
  have aux_sym_8936 := aux_lem_32202 (up g' R 1 2) h1
  have r1 := (nm.nm D M _ aux_sym_8365 aux_sym_1247).r.trans (g.aux_sym_1305 _)
  have d : aux_sym_7604 (A 30 (F^[3] R)) (complexDef_366 (aux_sym_1032 Γ (aux_sym_108 D.L D.y₀ U)) ((Y.C D).θ M) ((Y.C D).θ M)) := by
    rintro _ _ _ q w ⟨_, ⟨γ, a, x, m, rfl⟩, s, s', s0, s1, rfl⟩
    obtain ⟨t, t1, t2, aux_sym_9222⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (v a)
    obtain ⟨x, x1, rfl⟩ := h5.le m
    obtain ⟨p1, p2⟩ := aux_eq_lem_13908 (AuxStruct23.aux_decl_416 lv t2) h4
    have sg : aux_sym_10453 (F R) t.1 := fun i j => AuxNs924.aux_lem_17504 (t1 i j).1 (aux_sym_5021.aux_sym_6691 (b 1))
    have := AuxNs366.aux_lem_10622.aux_sym_10768 (b 3)
    have : aux_sym_2733 (aux_sym_10768 (b 3)) ((Y.C D).r M) 0 := ⟨r1⟩
    have : aux_sym_2733 (aux_sym_10768 (b 3)) ((Y.C H).r M) 0 := ⟨(nm.nm H M _ aux_sym_8936 aux_sym_1247).r.trans (g.aux_sym_1305 _)⟩
    have : aux_sym_2733 (aux_sym_10768 (b 3)) (F (F^[2] R)) 0 := ⟨le_rfl⟩
    have dg := aux_sym_4729.F.aux_lem_16257 (nm.aux_sym_8744 H D (aux_sym_7426 ℚ t * α) (aux_sym_47 t z) M M _ aux_sym_8936 aux_sym_8365 aux_sym_1247 aux_sym_1247 (aux_lem_2140 g' (b 1) n (sg.map (Int.castRingHom ℚ)) h2)
      (aux_sym_1496.2 (of_matrix_card_lem_8 g' (b 1) n (sg.map (Int.castRingHom ℝ)) (aux_sym_1496.1 h3))) p1) (g.aux_sym_1305 _)
    simp only [p2] at dg
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 (b 3)) dg).comp
    obtain ⟨k, aux_sym_5270, aux_sym_5336⟩ := (((Y.C D).base M l.1 l.2.1).1.sep _ (AuxStruct23.aux_sym_9938 lv t2 m.1) _ (AuxStruct23.aux_sym_9938 lv (v a) m.1)).2
      ⟨_, aux_sym_4729.F.aux_sym_2804 lv t t2 _ aux_sym_9222, by rw [← AuxStruct23.aux_sym_10662, inv_mul_cancel_right, mul_inv_cancel_left]⟩
    obtain ⟨_, ⟨x', aux_sym_9368, _, j, -, aux_sym_3336, i⟩, c, c0, i'⟩ := (aux_sym_10488 (aux_sym_10768 (b 3)) 30 : aux_sym_7604 _ fun p : (_ → ℂ) × (_ → ℂ) => ∃ a, complexDef_366 H.X ((Y.C H).θ M)
      (fun x => (Y.C D).θ M (aux_sym_47 t (aux_sym_4062 α *ᵥ x + z))) (a, p.1) ∧ ∃ c : ℂ, ¬ c = 0 ∧ p.2 = c • p.1) _ _ _ q w
      ⟨_, ⟨x, x1, 1, s * k, one_ne_zero, mul_ne_zero s0 aux_sym_5270, Prod.ext rfl (by rw [mul_smul, ← aux_sym_5336])⟩, s' / s, div_ne_zero s1 s0, by
        rw [smul_smul, div_mul_cancel₀ _ s0]⟩
    replace i := congrArg Prod.snd i
    exact ⟨_, ⟨t, by simpa using mul_mem a (inv_mem (u aux_sym_9222)), _, h5.ge ⟨x', aux_sym_9368, rfl⟩, rfl⟩, j, c * j, aux_sym_3336, mul_ne_zero c0 aux_sym_3336,
      Prod.ext i (i'.trans (by rw [mul_smul]; exact congrArg _ i))⟩
  obtain ⟨T, t, e⟩ := c
  refine ⟨{G | AuxNs30 (A 11 (A 30 (F^[3] R))) G ∧ ∀ y ∈ aux_sym_1032 Γ (aux_sym_108 D.L D.y₀ U), ∀ s : ℂ, s ≠ 0 → eval (s • (Y.C D).θ M y) G = 0},
    fun P p => aux_sym_6412.of_mvpoly_lem_194 p.1 ?_, Set.Subset.antisymm (fun y a => ⟨(e.le a).1, fun P p => aux_sym_6412.eval_eq_zero_of_mvpoly_complex_lem_9 (p.2 y a)⟩) fun y a => e.ge ⟨a.1, fun f o => ?_⟩⟩
  · rw [AuxNs4961.aux_eq_lem_6854]
    exact (aux_sym_4136 g' (n := 5) (by omega) _).trans ((Function.iterate_add_apply F 5 3 R).ge.trans (up g' R 8 99))
  · obtain ⟨j, P, p, -, rfl⟩ := t o
    exact aux_sym_4729.F.aux_sym_5444 (AuxNs366.aux_sym_5331 ℂ) AuxNs366.aux_sym_407 (AuxNs4961.aux_sym_7269 (b 3)) le_rfl (AuxNs4961.aux_sym_151 r1) d _ (fun G x w => one_smul ℂ ((Y.C D).θ M y) ▸ a.2 G ⟨x, w⟩ 1) j P p
      fun y w => (e.le w).2 _ o

end aux_sym_4729.Q
