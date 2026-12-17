import Proofs.NumberField.NumberFieldMvpolyMatrix124
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Z.AuxNs34
open Matrix aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.aux_sym_2902
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138)
variable {n M q : ℕ} {D : AuxStruct54} {α β δ S : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n} {x y : aux_sym_3583 D.n ℝ}

abbrev aux_sym_7081 (n : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev aux_sym_10380 (n : ℕ) : Subring (aux_sym_5046 n ℚ) := (aux_sym_7081 n).range
theorem aux_lem_11936 : Function.Injective (aux_sym_7081 n) := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
theorem aux_lem_22820 {A B : aux_sym_5046 n ℤ} : aux_sym_2711 M A B ↔ ∃ S ∈ aux_sym_10380 n, aux_sym_7081 n A = aux_sym_7081 n B + M • S := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨S, s⟩, e⟩ i j => ?_⟩
  · choose S hS using h
    have : A = B + M • of S := Matrix.ext fun i j => (eq_add_of_sub_eq' (hS i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
    exact ⟨_, ⟨of S, rfl⟩, by rw [this, map_add, map_nsmul]⟩
  · obtain rfl : A = B + M • S := aux_lem_11936 (by rw [e, map_add, map_nsmul, s])
    exact ⟨S i j, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩
theorem aux_mem_lem_2426 {A : aux_sym_5046 n ℚ} (h : ∀ i j, (A i j).den ∣ q) : q • A ∈ aux_sym_10380 n := by
  choose c hc using h
  refine ⟨of fun i j => (A i j).num * c i j, Matrix.ext fun i j => ?_⟩
  change (((A i j).num * c i j : ℤ) : ℚ) = q • A i j
  rw [nsmul_eq_mul, hc i j]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring
theorem aux_lem_13046 {A : aux_sym_5046 n ℚ} (p : 0 < q) (h : q • A ∈ aux_sym_10380 n) (i j) : (A i j).den ∣ q := by
  obtain ⟨B, e⟩ := h
  have : A i j = Rat.divInt (B i j) q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 p.ne'), mul_comm, ← nsmul_eq_mul]
    exact (congrFun₂ e i j).symm
  rw [this]
  exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
theorem aux_eq_lem_12967 {A B : aux_sym_5046 n ℚ} (p : 0 < q) (h : q • A = q • B) : A = B :=
  (aux_decl_336 p).1 (by rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul])
theorem det_lem_54 (h : D.AuxNs199 D α) : IsUnit α.det := Ne.isUnit fun z =>
  ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (matrix_subset_lem h).1.2)).ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem aux_lem_32542 (u : IsUnit α.det) (h : aux_sym_10576 D.L α) (m : ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y ∈ D.X) : D.AuxNs199 D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem aux_lem_29333 (α β : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) : aux_sym_192 D (α * β) y = aux_sym_192 D α (aux_sym_192 D β y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec _ _ _).symm
theorem aux_sym_1759 (y : aux_sym_3583 D.n ℝ) : aux_sym_192 D 1 y = y := (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_eq_lem_9447 (γ : aux_sym_5527 D.n) : aux_sym_4062 (aux_sym_5088 γ) = aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_7574 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_192 D (aux_sym_5088 γ) y = aux_sym_47 γ y := congrArg (· *ᵥ y) (aux_eq_lem_9447 γ)
theorem aux_sym_5080 (h : D.AuxNs199 D α) (m : y ∈ D.X) : aux_sym_192 D α y ∈ D.X := h.2.2.2 y m
theorem aux_lem_20394 : D.AuxNs199 D 1 := aux_lem_32542 (by simp) (fun x => by simp) fun y m => Set.mem_of_eq_of_mem (aux_sym_1759 y) m
theorem aux_lem_28435 (h : D.AuxNs199 D α) (h' : D.AuxNs199 D β) : D.AuxNs199 D (α * β) :=
  aux_lem_32542 (by rw [det_mul]; exact (det_lem_54 h).mul (det_lem_54 h')) (aux_sym_10576.mul h.2.2.1 h'.2.2.1) fun y m => by
    change aux_sym_192 D _ y ∈ _
    rw [aux_lem_29333]; exact aux_sym_5080 h (aux_sym_5080 h' m)
theorem aux_lem_29732 (h : D.AuxNs199 D α) : D.AuxNs199 D α⁻¹ :=
  aux_lem_32542 (isUnit_nonsing_inv_det _ (det_lem_54 h)) (aux_sym_10576.aux_decl_130 h.2.2.1 (mul_nonsing_inv _ (det_lem_54 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (matrix_subset_lem h).2 m
    change aux_sym_192 D _ (aux_sym_192 D α z) ∈ _
    rwa [← aux_lem_29333, nonsing_inv_mul _ (det_lem_54 h), aux_sym_1759]
theorem aux_eq_lem_16247 (h : D.AuxNs199 D α) : αᵀ * aux_sym_9261 D.L ℚ * α = aux_sym_9261 D.L ℚ := aux_sym_10576.aux_sym_9261 h.2.2.1 (mul_nonsing_inv _ (det_lem_54 h))
theorem aux_lem_24660 (h : D.AuxNs199 D δ) (s : S ∈ aux_sym_10380 D.n) (e : δ = 1 + M • S) : ∃ γ ∈ D.aux_sym_5807 M, aux_sym_5088 γ = δ := by
  obtain ⟨B, rfl⟩ : δ ∈ aux_sym_10380 D.n := by rw [e]; exact add_mem (one_mem _) (nsmul_mem s _)
  have k := congrArg det (aux_eq_lem_16247 h)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_7 D.mem), ← RingHom.map_det, ← map_mul] at k
  have k' : B.det * B.det = 1 := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  have mp : ∀ y : aux_sym_3583 D.n ℤ, aux_sym_7081 _ (ad D.L ℤ y) = ad D.L ℚ (aux_sym_7755 y) := fun y =>
    Matrix.ext fun _ _ => by simp [ad, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => aux_lem_11936 ?_, ?_⟩, aux_lem_22820.2 ⟨S, s, by rwa [map_one]⟩⟩, rfl⟩
  · rw [map_mul, map_mul, mp, mp, aux_eq_lem_11509]
    exact h.2.2.1 _
  · rw [← funext (aux_eq_lem_7574 γ)]
    exact (Set.image_subset_iff.2 h.2.2.2).antisymm (matrix_subset_lem h).2
theorem aux_lem_10051 (h : γ ∈ D.aux_sym_5807 M) : D.AuxNs199 D (aux_sym_5088 γ) := (aux_lem_8125 D M).2 γ (((aux_lem_8125 D M).1 γ).1 h).1
theorem aux_sym_8451 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_2711 M γ.1 1 := (((aux_lem_8125 D M).1 γ).1 h).2
theorem aux_lem_26490 {N : ℕ} (h : γ ∈ D.aux_sym_5807 N) (c : aux_sym_2711 M γ.1 1) : γ ∈ D.aux_sym_5807 M :=
  Subgroup.subset_closure ⟨(((aux_lem_8125 D N).1 γ).1 h).1, c⟩
theorem aux_sym_3705 (h : γ ∈ D.aux_sym_5807 M) (m : y ∈ D.X) : aux_sym_47 γ y ∈ D.X := aux_eq_lem_7574 γ y ▸ aux_sym_5080 (aux_lem_10051 h) m
theorem aux_lem_29948 {A : aux_sym_5046 n ℤ} (h : aux_sym_2711 M A 1) : ∃ S ∈ aux_sym_10380 n, aux_sym_7081 n A = 1 + M • S := by simpa only [map_one] using aux_lem_22820.1 h
theorem aux_sym_4255 (h : D.AuxNs199 D α) (a : q • α ∈ aux_sym_10380 D.n) (a' : q • α⁻¹ ∈ aux_sym_10380 D.n) (d : 3 * q ^ 2 ∣ M) {A : aux_sym_5046 D.n ℤ} (c : aux_sym_2711 M A 1) :
    ∃ S ∈ aux_sym_10380 D.n, α * aux_sym_7081 _ A * α⁻¹ = 1 + 3 • S := by
  obtain ⟨S, s, e⟩ := aux_lem_29948 c
  obtain ⟨k, rfl⟩ := d
  refine ⟨_, nsmul_mem (mul_mem (mul_mem a s) a') k, ?_⟩
  rw [e, mul_add, add_mul, mul_one, mul_nonsing_inv _ (det_lem_54 h)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem aux_sym_7976 : auxDef_3731 := fun D q q0 => by
  obtain ⟨d, A, -, d0, hA, -⟩ := aux_lt_lem_165 (aux_sym_9261 D.L ℚ)⁻¹ (aux_sym_9261 D.L ℚ)⁻¹
  have aux_sym_9284 := Nat.mul_pos d0 q0
  have aux_sym_5336 : ∀ α, aux_sym_8996 D q α → (d * q) • α ∈ aux_sym_10380 D.n ∧ (d * q) • α⁻¹ ∈ aux_sym_10380 D.n := fun α h => by
    obtain ⟨B, e⟩ := aux_mem_lem_2426 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (aux_mem_lem_2426 h.2) d, A * Bᵀ * aux_sym_9261 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, show aux_sym_7081 _ A = d • (aux_sym_9261 D.L ℚ)⁻¹ from hA.trans (Nat.cast_smul_eq_nsmul _ _ _),
      show aux_sym_7081 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show aux_sym_7081 _ (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (aux_sym_9261 D.L ℚ)⁻¹ * αᵀ * aux_sym_9261 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, aux_eq_lem_16247 h.1, nonsing_inv_mul _ (det_ne_zero_lem_7 D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : aux_sym_8996 D q 1 := ⟨aux_lem_20394, aux_lem_13046 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at aux_sym_9284 aux_sym_5336
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (aux_sym_5336 α h).1
  choose r r1 r2 using fun t : aux_sym_5046 D.n (ZMod (3 * Q ^ 2)) => show ∃ β, aux_sym_8996 D q β ∧ ∀ α, aux_sym_8996 D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, aux_sym_8996 D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (aux_sym_5046 D.n (ZMod (3 * Q ^ 2)))
  have aux_sym_5555 : ∀ i, aux_sym_8996 D q ((Fin.cons 1 (r ∘ e.symm) : Fin (a + 1) → aux_sym_5046 D.n ℚ) i) := Fin.cases o fun i => r1 _
  refine ⟨a, 3 * Q ^ 2, Fin.cons 1 (r ∘ e.symm), by positivity, rfl, fun M M0 m => ⟨M0, ⟨Q, m, fun i =>
    ⟨⟨(aux_sym_5555 i).1, aux_lem_13046 aux_sym_9284 (aux_sym_5336 _ (aux_sym_5555 i)).1⟩, aux_lem_29732 (aux_sym_5555 i).1, aux_lem_13046 aux_sym_9284 (aux_sym_5336 _ (aux_sym_5555 i)).2⟩⟩, fun i γ g => ?_⟩, fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := aux_sym_4255 (aux_sym_5555 i).1 (aux_sym_5336 _ (aux_sym_5555 i)).1 (aux_sym_5336 _ (aux_sym_5555 i)).2 m (aux_sym_8451 g)
    obtain ⟨δ, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_28435 (aux_sym_5555 i).1 (aux_lem_10051 g)) (aux_lem_29732 (aux_sym_5555 i).1)) s c
    exact ⟨δ, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (aux_sym_5555 i).1)]⟩
  · obtain ⟨S, s, c⟩ := aux_lem_22820.1 (aux_lem_1067.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, Function.comp_apply, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := aux_eq_lem_12967 aux_sym_9284 (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (M := 3) (aux_lem_28435 h.1 (aux_lem_29732 b.1)) (mul_mem s (aux_sym_5336 β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (det_lem_54 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    exact ⟨δ, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 b.1)]⟩

theorem aux_lem_26092 {κ : Type} {u v : κ → ℂ} (h : aux_sym_5591 u v) (a b : κ) : v b / v a = u b / u a := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem aux_lem_28682 {κ : Type} {u v : κ → ℂ} (h : aux_sym_5591 u v) (a : κ) : v a ≠ 0 ↔ u a ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_ne_zero_iff_left s0
theorem aux_sym_4935 {κ : Type} {u v : κ → ℂ} {a : κ} (u0 : u a ≠ 0) (v0 : v a ≠ 0) (h : ∀ b, v b / v a = u b / u a) : aux_sym_5591 u v :=
  ⟨v a / u a, div_ne_zero v0 u0, funext fun b => ((div_eq_iff v0).1 (h b)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩
theorem aux_lem_1605 {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) (g : γ ∈ D.aux_sym_5807 M) (m : y ∈ D.X) :
    aux_sym_5591 (θ y) (θ (aux_sym_47 γ y)) := (h.sep _ m _ (aux_sym_3705 g m)).2 ⟨γ, g, rfl⟩
theorem aux_sym_162 {a : ℕ} {𝒜 : Fin a → aux_sym_5046 D.n ℚ} (h : AuxNs5727 M 𝒜) : 3 ∣ M := h.2.1.elim fun _ k => (dvd_mul_right _ _).trans k.1
theorem aux_sym_5404 (C : D.AuxNs171) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1

theorem aux_sym_7594 (hk : aux_sym_7685) (pc : aux_sym_5976) : AuxNs6879 := by
  rintro D C M a 𝒜 σ x x' u L aux_sym_2634 aux_sym_10683 m c c₀ (j | ⟨i, s, t⟩)
  · exact (map_div₀ σ _ _).trans (aux_lem_26092 ((C.ex M σ L.1 (aux_sym_162 L) aux_sym_10683).2 _ _ _ m c).2.2 c₀ j).symm
  obtain ⟨M0, ⟨q, ⟨k, hM⟩, hq⟩, -⟩ := L
  obtain ⟨⟨I, a1⟩, I', a2⟩ := hq i
  change σ (C.θ 3 (aux_sym_192 D (𝒜 i) x) t / C.θ 3 (aux_sym_192 D (𝒜 i) x) s) = C.θ 3 (aux_sym_192 D (𝒜 i) x') t / C.θ 3 (aux_sym_192 D (𝒜 i) x') s
  generalize 𝒜 i = α at I I' a1 a2
  have w := C.wf _ _ _ _ m
  obtain ⟨z, v, m', c'⟩ := (C.ex 3 σ three_pos dvd_rfl aux_sym_2634).1 _ (aux_sym_5080 I w.1)
  obtain ⟨β, J, ⟨d, A, B, d0, hA, hB, l⟩, rfl, -⟩ := hk D D (auxDef_13783 C) (auxDef_13783 C) σ α x x' z u v (pc D D C C) I m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have aux_sym_3759 := Nat.mul_pos d0 M0
  have c1 : aux_sym_2711 M (u' (d * M)) 1 := by
    have := aux_sym_6724 (aux_sym_6933 (A := u' (d * M))) (aux_lem_30736 (aux_lem_4726 (w.2.2.2.1 _ _ aux_sym_3759 (dvd_mul_left M d))) c)
    rw [mul_one] at this
    exact aux_lem_30736 (aux_lem_4726 this) (aux_sym_9260 (dvd_mul_left _ _) (e _ aux_sym_3759))
  obtain ⟨S, s1, e1⟩ := aux_sym_4255 I (aux_mem_lem_2426 a1) (aux_mem_lem_2426 a2) ⟨k, hM⟩ c1
  obtain ⟨V, s2, e2⟩ := aux_lem_29948 (aux_lem_30736 (aux_lem_4726 ((C.wf _ _ _ _ m').2.2.2.1 3 _ aux_sym_3759
    (((dvd_mul_right _ _).trans ⟨k, hM⟩).mul_left d))) c')
  obtain ⟨R', aux_sym_7098, aux_sym_7858⟩ := aux_lem_29948 (aux_lem_21845 (e _ aux_sym_3759))
  obtain ⟨R, aux_sym_9858, aux_sym_755⟩ := aux_lem_22820.1 (l _ aux_sym_3759)
  have hB' : aux_sym_7081 _ B = d • β := hB.trans (Nat.cast_smul_eq_nsmul _ _ _)
  rw [map_mul] at aux_sym_7858
  rw [map_mul, map_mul, show aux_sym_7081 _ A = d • α from hA.trans (Nat.cast_smul_eq_nsmul _ _ _), hB', mul_smul_comm,
    smul_mul_assoc, mul_smul, ← smul_add] at aux_sym_755
  have aux_sym_6595 : β = aux_sym_7081 _ (v (d * M)) * α * aux_sym_7081 _ (u' (d * M)) - M • (R * aux_sym_7081 _ (u' (d * M)) + aux_sym_7081 _ B * R') := by
    rw [aux_eq_lem_12967 d0 aux_sym_755, add_mul, mul_assoc β, aux_sym_7858, hB', mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨δ, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (M := 3) (aux_lem_28435 J I') (sub_mem (add_mem s2 (mul_mem ⟨v (d * M), rfl⟩ s1)) (nsmul_mem (mul_mem
      (add_mem (mul_mem aux_sym_9858 ⟨u' (d * M), rfl⟩) (mul_mem ⟨B, rfl⟩ aux_sym_7098)) (aux_mem_lem_2426 a2)) (q * k))) (by
    refine (congrArg (· * α⁻¹) aux_sym_6595).trans ?_
    generalize R * aux_sym_7081 _ (u' (d * M)) + aux_sym_7081 _ B * R' = W
    beta_reduce
    rw [sub_mul, mul_assoc _ α, mul_assoc _ (α * _), e1, mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    generalize aux_sym_7081 _ (v (d * M)) * S = W'
    rw [e2, hM]
    module)
  have p := aux_lem_1605 (aux_sym_5404 C) aux_sym_8407 (aux_sym_5080 I w.2.1)
  rw [← aux_eq_lem_7574, aux_sym_6691, ← aux_lem_29333, nonsing_inv_mul_cancel_right _ _ (det_lem_54 I)] at p
  exact (map_div₀ σ _ _).trans ((aux_lem_26092 ((C.ex 3 σ three_pos dvd_rfl aux_sym_2634).2 _ _ _ m' c').2.2 s t).symm.trans (aux_lem_26092 p s t))

end aux_sym_6671.Z.AuxNs34
