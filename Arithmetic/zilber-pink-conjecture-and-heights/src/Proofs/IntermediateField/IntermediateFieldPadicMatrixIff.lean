import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix
open aux_sym_2639 (aux_sym_5717 aux_sym_8252)

theorem zmod_iff_lem_7 {n : ℕ} (N : ℕ) (A B : aux_sym_5046 n ℤ) :
    aux_sym_2711 N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem aux_eq_lem_15867 (D : AuxStruct54) (M : ℕ) (γ : aux_sym_5527 D.n) (h : γ ∈ D.aux_sym_5807 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ aux_sym_2711 M γ.1 1 := by
  unfold AuxStruct54.aux_sym_5807 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [zmod_iff_lem_7] at hx hy ⊢
      rw [Units.val_mul, map_mul, hx.2, hy.2, map_one, mul_one]
  | inv x _ hx =>
    refine ⟨fun a => ?_, ?_⟩
    · have h1 := hx.1 ((x⁻¹).1 *ᵥ a)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h3 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (x⁻¹).1 * ad D.L ℤ a = (x⁻¹).1 * (ad D.L ℤ a * x.1) * (x⁻¹).1 := by
            rw [Matrix.mul_assoc (x⁻¹).1, Matrix.mul_assoc (ad D.L ℤ a), h3, Matrix.mul_one]
        _ = (x⁻¹).1 * (x.1 * ad D.L ℤ ((x⁻¹).1 *ᵥ a)) * (x⁻¹).1 := by rw [h1]
        _ = ad D.L ℤ ((x⁻¹).1 *ᵥ a) * (x⁻¹).1 := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    · rw [zmod_iff_lem_7] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem det_ne_zero_of_zmod_lem_6 {n : ℕ} (S : aux_sym_5046 n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
    (hS : (Int.castRingHom (ZMod 3)).mapMatrix S = (m : ZMod 3) • (1 : aux_sym_5046 n (ZMod 3))) : S.det ≠ 0 := by
  intro h0
  have h1 : ((S.det : ℤ) : ZMod 3) = ((m : ZMod 3)) ^ n := by
    have := RingHom.map_det (Int.castRingHom (ZMod 3)) S
    rw [hS, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    simpa using this
  rw [h0, Int.cast_zero] at h1
  have hm : (m : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
  exact pow_ne_zero n hm h1.symm

theorem eq_zero_of_det_lem {n : ℕ} (A S : aux_sym_5046 n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem eq_zero_of_zmod_lem_45 {n : ℕ} (Y : aux_sym_5046 n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem aux_eq_lem_6697 {n : ℕ} (δ : aux_sym_5527 n) (h1 : aux_sym_2711 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : aux_sym_5046 n ℤ, δ.1 = 1 + (3 : ℤ) • B := by
    refine ⟨Matrix.of fun i j => (δ.1 - 1) i j / 3, ?_⟩
    ext i j
    have := Int.mul_ediv_cancel' (h1 i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_ofNat] at this ⊢
    rw [this, Matrix.sub_apply]; ring
  have aux_sym_6589 : δ.1 ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  rw [hB] at aux_sym_6589
  have hE : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
    have h_step_256 : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = (1 + (3 : ℤ) • B) ^ 3 - 1 := by noncomm_ring
    rw [aux_sym_6589, sub_self] at h_step_256
    exact (smul_eq_zero.mp h_step_256).resolve_left (by norm_num)
  have hd : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2 : aux_sym_5046 n ℤ).det ≠ 0 := by
    apply det_ne_zero_of_zmod_lem_6 _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, eq_zero_of_zmod_lem_45, eq_zero_of_zmod_lem_45, map_one]; simp
  have hB0 := eq_zero_of_det_lem _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem aux_lt_lem_548 {n : ℕ} (γ : aux_sym_5527 n) (h1 : aux_sym_2711 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply aux_eq_lem_6697
        · rw [zmod_iff_lem_7] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := det_ne_zero_of_zmod_lem_6 (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [zmod_iff_lem_7, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (eq_zero_of_det_lem _ _ hd hS))

theorem aux_eq_lem_12418 {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R] (x z : aux_sym_3583 n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_15228 {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R] (t : R) (x : aux_sym_3583 n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem eq_of_ring_hom_lem_335 {n : ℕ} (L : MatrixSumStruct n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : aux_sym_3583 n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def linearMapDef_23 {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R] : aux_sym_3583 n R →ₗ[R] aux_sym_5046 n R where
  toFun := ad L R
  map_add' := aux_eq_lem_12418 L R
  map_smul' := aux_eq_lem_15228 L R

theorem aux_lem_1411 {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R] (γ : aux_sym_5046 n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : aux_sym_3583 n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (linearMapDef_23 L R) =
      (LinearMap.mulRight R g).comp ((linearMapDef_23 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, linearMapDef_23, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : aux_sym_3583 n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : aux_sym_3583 n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : aux_sym_3583 n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, eq_of_ring_hom_lem_335, eq_of_ring_hom_lem_335, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [linearMapDef_23] using this

theorem trace_eq_lem_39 {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R] (x z : aux_sym_3583 n R) :
    x ⬝ᵥ (aux_sym_9261 L R *ᵥ z) = (ad L R x * ad L R z).trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast).trace = ((L.c i * L.c j).trace : R) := by
    intro i j
    change ((Int.castRingHom R).mapMatrix (L.c i) * (Int.castRingHom R).mapMatrix (L.c j)).trace = _
    rw [← map_mul]; simp [Matrix.trace, Matrix.diag, map_sum, RingHom.mapMatrix_apply]
  unfold aux_sym_9261 ad
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ht]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem aux_lem_28564 (D : AuxStruct54) (δ : aux_sym_5527 D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : aux_sym_3583 D.n ℝ) (hy : aux_sym_47 δ y = y) (x : aux_sym_3583 D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.aux_sym_6532 y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.aux_sym_6532 y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h_step_10155 := aux_lem_1411 D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [h_step_10155, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [h_step_10155, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (aux_sym_9261 D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (aux_sym_9261 D.L ℝ *ᵥ v) := by
    intro u v
    rw [trace_eq_lem_39, trace_eq_lem_39, hconj, hconj]
    have : g * ad D.L ℝ u * gi * (g * ad D.L ℝ v * gi) = g * (ad D.L ℝ u * ad D.L ℝ v * gi) := by
      have h2 : gi * g = 1 := mul_eq_one_comm.mp h1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (ad D.L ℝ u * ad D.L ℝ v) gi g, mul_eq_one_comm.mp h1, Matrix.mul_one]
  have aux_sym_514 : g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  unfold AuxStruct54.aux_sym_6532
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show (1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ (g *ᵥ x) = g *ᵥ ((1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ x) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, aux_sym_514], hB]

theorem norm_le_lem_136 {n : ℕ} (P : aux_sym_5046 n ℝ) (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : aux_sym_3583 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  have aux_sym_9943 : Continuous fun x : aux_sym_3583 n ℝ => x ⬝ᵥ (P *ᵥ x) := by fun_prop
  have hpos : ∀ x : aux_sym_3583 n ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx => by
    simpa using hP.dotProduct_mulVec_pos hx
  have hhom : ∀ (t : ℝ) (x : aux_sym_3583 n ℝ), (t • x) ⬝ᵥ (P *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t x; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  by_cases aux_sym_8036 : (Metric.sphere (0 : aux_sym_3583 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, aux_sym_2099⟩ := (isCompact_sphere (0 : aux_sym_3583 n ℝ) 1).exists_isMinOn aux_sym_8036 aux_sym_9943.continuousOn
    have h_step_48903 : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨_, hpos x₀ h_step_48903, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : aux_sym_3583 n ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have := aux_sym_2099 hu
      simp only [Set.mem_setOf_eq] at this
      rw [hhom] at this
      have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      calc x₀ ⬝ᵥ (P *ᵥ x₀) * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ (P *ᵥ x))) * ‖x‖ ^ 2 := by gcongr
        _ = x ⬝ᵥ (P *ᵥ x) := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · exfalso; apply aux_sym_8036; refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

theorem aux_lt_lem_464 {n : ℕ} (γ : aux_sym_5527 n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : aux_sym_5046 n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem aux_eq_lem_12852 (D : AuxStruct54) (γ : aux_sym_5527 D.n) (hγ : γ ∈ D.aux_sym_5807 3) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) (h : aux_sym_47 γ y = y) :
    γ = 1 := by
  have h3 := (aux_eq_lem_15867 D 3 γ hγ).2
  have h_step_31441 : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := norm_le_lem_136 (D.aux_sym_6532 y) h_step_31441.2
  have aux_sym_5406 : ∀ k : ℕ, aux_sym_47 (γ ^ k) y = y := by
    intro k; induction k with
    | zero => simp [aux_sym_47]
    | succ k ih =>
      have h' : γ.1.map (Int.castRingHom ℝ) *ᵥ y = y := h
      have ih' : (γ ^ k).1.map (Int.castRingHom ℝ) *ᵥ y = y := ih
      rw [pow_succ]; unfold aux_sym_47
      show ((γ ^ k).1 * γ.1).map (Int.castRingHom ℝ) *ᵥ y = y
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h', ih']
  set T : ℝ := ∑ j, (Pi.single j 1 : aux_sym_3583 D.n ℝ) ⬝ᵥ (D.aux_sym_6532 y *ᵥ Pi.single j 1) / c
  have hb : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ ⌈T⌉₊ := by
    intro k i j
    have hl := (aux_eq_lem_15867 D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := aux_lem_28564 D (γ ^ k) hl y (aux_sym_5406 k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have h_step_41242 : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have h_step_48820 : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : aux_sym_3583 D.n ℝ) ⬝ᵥ (D.aux_sym_6532 y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : aux_sym_3583 D.n ℝ) ⬝ᵥ (D.aux_sym_6532 y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := norm_le_lem_136 (D.aux_sym_6532 y) h_step_31441.2
          exact lt_of_lt_of_le (mul_pos hc (by simp)) this)) hc.le) (Finset.mem_univ j)
    have hsq : ((γ ^ k).1 i j : ℝ) ^ 2 ≤ T := by
      rw [← h_step_41242]
      calc v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [le_div_iff₀ hc]; linarith
        _ ≤ T := hj
    have hz : |((γ ^ k).1 i j)| ≤ ((γ ^ k).1 i j) ^ 2 := by
      by_cases ha : (γ ^ k).1 i j = 0
      · simp [ha]
      · have := Int.one_le_abs ha; nlinarith [sq_abs ((γ ^ k).1 i j)]
    have h_step_27280 : (|((γ ^ k).1 i j)| : ℝ) ≤ ⌈T⌉₊ := by
      calc (|((γ ^ k).1 i j)| : ℝ) ≤ (((γ ^ k).1 i j) ^ 2 : ℤ) := by exact_mod_cast hz
        _ ≤ T := by push_cast; exact hsq
        _ ≤ ⌈T⌉₊ := Nat.le_ceil T
    exact_mod_cast h_step_27280
  obtain ⟨m, hm, h_step_23577⟩ := aux_lt_lem_464 γ _ hb
  exact aux_lt_lem_548 γ h3 m hm h_step_23577

section canon
variable {D : AuxStruct54} (C : D.AuxNs171)

theorem aux_lem_15835 {n : ℕ} (N : ℕ) (A B : aux_sym_5046 n ℤ) (hA : aux_sym_2711 N A 1) (hB : aux_sym_2711 N B 1) : aux_sym_2711 N (A * B) 1 := by
  rw [zmod_iff_lem_7] at *; rw [map_mul, hA, hB, map_one, mul_one]

theorem aux_sym_9050 {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : aux_sym_5046 n ℤ) (hA : aux_sym_2711 M A B) : aux_sym_2711 N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem aux_lem_25571 {n : ℕ} (N : ℕ) (A B E : aux_sym_5046 n ℤ) (h1 : aux_sym_2711 N A B) (h2 : aux_sym_2711 N B E) : aux_sym_2711 N A E := by
  rw [zmod_iff_lem_7] at *; rw [h1, h2]

theorem aux_lem_2212 {n : ℕ} (N : ℕ) (A B : aux_sym_5046 n ℤ) (h1 : aux_sym_2711 N A B) : aux_sym_2711 N B A := by
  rw [zmod_iff_lem_7] at *; rw [h1]

theorem aux_le_lem_10181 (M : ℕ) (h : 3 ∣ M) : D.aux_sym_5807 M ≤ D.aux_sym_5807 3 := by
  unfold AuxStruct54.aux_sym_5807; apply Subgroup.closure_mono
  intro γ hγ; exact ⟨hγ.1, aux_sym_9050 3 M h _ _ hγ.2⟩

theorem aux_eq_lem_9637 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by
  unfold aux_sym_47
  show (γ⁻¹).1.map (Int.castRingHom ℝ) *ᵥ (γ.1.map (Int.castRingHom ℝ) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one] <;> simp

theorem of_ring_hom_complex_lem_22 {κ : Type} (x : κ → ℂ) (hx : x ≠ 0) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ i j, σ (x i / x j) = x i / x j) : aux_sym_9078.aux_sym_5591 x (fun i => σ (x i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h_step_6372 : σ (x j) ≠ 0 := by simpa using hj
  refine ⟨σ (x j) / x j, div_ne_zero h_step_6372 hj, ?_⟩
  funext i
  have h := hσ i j
  rw [map_div₀] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at h ⊢
  linear_combination h

theorem of_complex_lem_279 {κ : Type} (x y z : κ → ℂ) (h1 : aux_sym_9078.aux_sym_5591 x y) (h2 : aux_sym_9078.aux_sym_5591 y z) : aux_sym_9078.aux_sym_5591 x z := by
  obtain ⟨s, hs, rfl⟩ := h1; obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem of_ring_hom_complex_lem_55 (σ : ℂ ≃+* ℂ) (y : aux_sym_3583 D.n ℝ) (u u' : ℕ → aux_sym_5046 D.n ℤ) (hu : C.AuxNs1714 σ y y u)
    (hu' : C.AuxNs1714 σ y y u') (N : ℕ) (hN : 0 < N) : aux_sym_2711 N (u N) (u' N) := by
  obtain ⟨u'', h'', hinv⟩ := C.inv σ y y u' hu'
  have hm := C.mul σ σ.symm y y y u u'' hu h''
  rw [RingEquiv.self_trans_symm] at hm
  have hy := (C.wf _ _ _ _ hu).1
  obtain ⟨γ, hγ, h_step_10538, hcg⟩ := (C.one y hy y _).mp hm
  have h1 : γ = 1 := aux_eq_lem_12852 D γ hγ y hy h_step_10538.symm
  subst h1
  have e1 := hcg N hN; have e2 := hinv N hN
  rw [zmod_iff_lem_7] at e1 e2 ⊢
  rw [map_mul, Units.val_one] at e1; rw [map_mul, map_one] at e2
  have aux_sym_7858 := mul_eq_one_comm.mp e2
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N) = (Int.castRingHom (ZMod N)).mapMatrix (u' N) *
        ((Int.castRingHom (ZMod N)).mapMatrix (u'' N) * (Int.castRingHom (ZMod N)).mapMatrix (u N)) := by
          rw [← mul_assoc, aux_sym_7858, one_mul]
    _ = _ := by rw [e1, map_one, mul_one]

theorem exists_of_ring_hom_complex_lem_6 (σ : ℂ ≃+* ℂ) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) (M : ℕ) (hM : 0 < M) (h3 : 3 ∣ M)
    (hζ : σ (C.ζ M) = C.ζ M) (hr : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) :
    ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_2711 M (u M) 1 := by
  obtain ⟨hex, hconj⟩ := C.ex M σ hM h3 hζ
  obtain ⟨y', u, hu, hcg⟩ := hex y hy
  have hc := hconj y y' u hu hcg
  have hb := (C.base M hM h3).1
  have hθ : C.θ M y ≠ 0 := hb.model.ne y hy
  have hp : aux_sym_9078.aux_sym_5591 (C.θ M y) (C.θ M y') := of_complex_lem_279 _ _ _ (of_ring_hom_complex_lem_22 _ hθ σ hr) hc.2.2
  obtain ⟨γ, hγ, hy'⟩ := (hb.sep y hy y' hc.2.1).mp hp
  have h_step_30693 : γ⁻¹ ∈ D.aux_sym_5807 3 := aux_le_lem_10181 M h3 (Subgroup.inv_mem _ hγ)
  have hr' : C.AuxNs1714 (RingEquiv.refl ℂ) y' y (fun _ => (γ⁻¹).1) :=
    (C.one y' hc.2.1 y _).mpr ⟨γ⁻¹, h_step_30693, by rw [hy', aux_eq_lem_9637], fun N _ => fun i j => by simp⟩
  have hm := C.mul σ (RingEquiv.refl ℂ) y y' y u _ hu hr'
  have e : σ.trans (RingEquiv.refl ℂ) = σ := RingEquiv.ext fun _ => rfl
  rw [e] at hm
  exact ⟨_, hm, aux_lem_15835 M _ _ (aux_eq_lem_15867 D M _ (Subgroup.inv_mem _ hγ)).2 hcg⟩

theorem eq_of_complex_lem_55 (k : E.AuxStruct297) (σ : aux_sym_2949 k) (a : ℂ) (ha : a ∈ k) : σ.1 a = a := by
  have := (mem_fixingSubgroup_iff aux_sym_5908).mp σ.2 a ha
  exact this

theorem aux_exists_lem_325 (k : E.AuxStruct297) (y : aux_sym_3583 D.n ℝ) (hk : C.AuxStruct101 k y) (σ : aux_sym_2949 k) : ∃ u, C.AuxNs1714 σ.1 y y u ∧ aux_sym_2711 3 (u 3) 1 :=
  exists_of_ring_hom_complex_lem_6 C σ.1 y hk.1 3 (by norm_num) dvd_rfl (eq_of_complex_lem_55 k σ _ hk.2.2.1)
    (fun i j => eq_of_complex_lem_55 k σ _ (hk.2.2.2 i j))

end canon

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev idealRingHomPrimeDef_2 (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem norm_iff_lem_28 (j : ℕ) (a b : ℤ_[l]) : idealRingHomPrimeDef_2 l j a = idealRingHomPrimeDef_2 l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem aux_eq_lem_9563 (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : idealRingHomPrimeDef_2 l j (a : ℤ_[l]) = idealRingHomPrimeDef_2 l j b := by
  rw [norm_iff_lem_28, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem aux_lt_lem_1254 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem aux_eq_zero_lem_737 (a : ℤ_[l]) (h : ∀ j, idealRingHomPrimeDef_2 l j a = idealRingHomPrimeDef_2 l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (norm_iff_lem_28 j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ aux_lt_lem_1254)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem aux_eq_lem_732 {n : ℕ} (A B : aux_sym_5046 n ℤ_[l]) (h : ∀ j, (idealRingHomPrimeDef_2 l j).mapMatrix A = (idealRingHomPrimeDef_2 l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply aux_eq_zero_lem_737; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem aux_lem_11530 {n : ℕ} (j : ℕ) (A B : aux_sym_5046 n ℤ) (h : aux_sym_2711 (l ^ j) A B) :
    (idealRingHomPrimeDef_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (idealRingHomPrimeDef_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply aux_eq_lem_9563; simpa [Matrix.sub_apply] using h a b

theorem aux_eq_lem_13472 (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, idealRingHomPrimeDef_2 l j z = idealRingHomPrimeDef_2 l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (aux_lt_lem_1254 (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (norm_iff_lem_28 j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem aux_eq_lem_14736 {n : ℕ} (v : ℕ → aux_sym_5046 n ℤ) (aux_sym_6589 : ∀ j j', j ≤ j' → aux_sym_2711 (l ^ j) (v j) (v j')) :
    ∃ Z : aux_sym_5046 n ℤ_[l], ∀ j, (idealRingHomPrimeDef_2 l j).mapMatrix Z = (idealRingHomPrimeDef_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, idealRingHomPrimeDef_2 l j z = idealRingHomPrimeDef_2 l j (v j a b) := fun a b =>
    aux_eq_lem_13472 (fun j => v j a b) (fun j j' h => by
      have := aux_sym_6589 j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z aux_sym_5944 using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using aux_sym_5944 a b j

theorem norm_le_lem_64 (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
    ∀ x : ℤ_[l], ‖x‖ ≤ (l : ℝ) ^ (-(e : ℤ)) → ‖(x : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨e, t, ht, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l (Fact.out : l.Prime).ne_one
  refine ⟨e, dvd_rfl, ⟨t, hNe⟩, fun x hx => ?_⟩
  have aux_sym_1982 : ‖(t : ℤ_[l])‖ = 1 := by
    have h1 : ¬ ‖((t : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast ht
    have h2 := PadicInt.norm_le_one (t : ℤ_[l])
    rw [Int.cast_natCast] at h1; linarith [not_lt.mp h1]
  have : ‖(N : ℤ_[l])‖ = (l : ℝ) ^ (-(e : ℤ)) := by
    rw [hNe, Nat.cast_mul, norm_mul, aux_sym_1982, mul_one, Nat.cast_pow, PadicInt.norm_p_pow]
  rw [← PadicInt.norm_def, ← PadicInt.coe_natCast, ← PadicInt.norm_def, this]; exact hx

end padic

section aux_sym_2134
variable {n : ℕ} (L : MatrixSumStruct n)

def auxDef_9331 (R : Type) [CommRing R] (g : aux_sym_5046 n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem eq_of_ring_hom_lem_259 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : aux_sym_3583 n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem eq_of_ring_hom_lem_188 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : aux_sym_5046 n R) (v : aux_sym_3583 n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem iff_of_ring_hom_lem_15 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : aux_sym_5046 n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      auxDef_9331 L S (f.mapMatrix g) i := by
  unfold auxDef_9331
  rw [map_mul, map_mul, ← eq_of_ring_hom_lem_335, ← eq_of_ring_hom_lem_335, eq_of_ring_hom_lem_188, eq_of_ring_hom_lem_259]

theorem aux_eq_lem_603 (R : Type) [CommRing R] (g : aux_sym_5046 n R) (hb : ∀ i, auxDef_9331 L R g i) (x : aux_sym_3583 n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (linearMapDef_23 L R) =
      (LinearMap.mulRight R g).comp ((linearMapDef_23 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, linearMapDef_23, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [linearMapDef_23] using this
end aux_sym_2134

section build
variable {D : AuxStruct54} (C : D.AuxNs171) (k : E.AuxStruct297) (y : aux_sym_3583 D.n ℝ) (hk : C.AuxStruct101 k y)

def auxDef_11001 (σ : aux_sym_2949 k) : ℕ → aux_sym_5046 D.n ℤ := Classical.choose (aux_exists_lem_325 C k y hk σ)

theorem aux_lem_6311 (σ : aux_sym_2949 k) : C.AuxNs1714 σ.1 y y (auxDef_11001 C k y hk σ) :=
  (Classical.choose_spec (aux_exists_lem_325 C k y hk σ)).1

theorem le_of_prime_lem_6 (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) :
    ∀ j j', j ≤ j' → aux_sym_2711 (l ^ j) (auxDef_11001 C k y hk σ (l ^ j)) (auxDef_11001 C k y hk σ (l ^ j')) := fun j j' h =>
  (C.wf _ _ _ _ (aux_lem_6311 C k y hk σ)).2.2.2.1 (l ^ j) (l ^ j')
    (pow_pos (Fact.out : l.Prime).pos _) (pow_dvd_pow l h)

def primeDef_81 (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) : aux_sym_5046 D.n ℤ_[l] :=
  Classical.choose (aux_eq_lem_14736 (fun j => auxDef_11001 C k y hk σ (l ^ j)) (le_of_prime_lem_6 C k y hk l σ))

theorem of_prime_lem_172 {n : ℕ} (l j : ℕ) [Fact l.Prime] (A : aux_sym_5046 n ℤ) :
    (idealRingHomPrimeDef_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((idealRingHomPrimeDef_2 l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem eq_of_prime_lem_52 (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) (u : ℕ → aux_sym_5046 D.n ℤ) (hu : C.AuxNs1714 σ.1 y y u) (j : ℕ) :
    (idealRingHomPrimeDef_2 l j).mapMatrix (primeDef_81 C k y hk l σ) = (idealRingHomPrimeDef_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (u (l ^ j))) := by
  have hs := (Classical.choose_spec (aux_eq_lem_14736 (fun j => auxDef_11001 C k y hk σ (l ^ j)) (le_of_prime_lem_6 C k y hk l σ))) j
  exact hs.trans (aux_lem_11530 j _ _ (of_ring_hom_complex_lem_55 C σ.1 y _ _ (aux_lem_6311 C k y hk σ) hu (l ^ j) (pow_pos (Fact.out : l.Prime).pos _)))

theorem eq_of_prime_lem_99 (l : ℕ) [Fact l.Prime] (σ τ : aux_sym_2949 k) :
    primeDef_81 C k y hk l (σ * τ) = primeDef_81 C k y hk l σ * primeDef_81 C k y hk l τ := by
  have hm : C.AuxNs1714 (σ * τ).1 y y (fun N => auxDef_11001 C k y hk σ N * auxDef_11001 C k y hk τ N) :=
    C.mul τ.1 σ.1 y y y _ _ (aux_lem_6311 C k y hk τ) (aux_lem_6311 C k y hk σ)
  apply aux_eq_lem_732; intro j
  rw [eq_of_prime_lem_52 C k y hk l _ _ hm j]; simp only [map_mul]
  rw [eq_of_prime_lem_52 C k y hk l σ _ (aux_lem_6311 C k y hk σ) j, eq_of_prime_lem_52 C k y hk l τ _ (aux_lem_6311 C k y hk τ) j]

theorem eq_of_prime_lem_133 (l : ℕ) [Fact l.Prime] : primeDef_81 C k y hk l 1 = 1 := by
  have hm : C.AuxNs1714 (1 : aux_sym_2949 k).1 y y (fun _ => 1) :=
    (C.one y hk.1 y _).mpr ⟨1, Subgroup.one_mem _, by simp [aux_sym_47], fun N _ => fun i j => by simp⟩
  apply aux_eq_lem_732; intro j
  rw [eq_of_prime_lem_52 C k y hk l _ _ hm j]; simp

theorem of_prime_lem_89 (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) (i : Fin D.n) : auxDef_9331 D.L ℤ_[l] (primeDef_81 C k y hk l σ) i := by
  unfold auxDef_9331
  apply aux_eq_lem_732; intro j
  rw [iff_of_ring_hom_lem_15, eq_of_prime_lem_52 C k y hk l σ _ (aux_lem_6311 C k y hk σ) j, of_prime_lem_172, ← iff_of_ring_hom_lem_15, ← of_prime_lem_172,
    ← of_prime_lem_172]
  exact aux_lem_11530 j _ _ ((C.wf _ _ _ _ (aux_lem_6311 C k y hk σ)).2.2.2.2 (l ^ j)
    (pow_pos (Fact.out : l.Prime).pos _) (Pi.single i 1)).1

def padicPrimeDef (l : ℕ) [Fact l.Prime] : aux_sym_2949 k →* aux_sym_5046 D.n ℚ_[l] where
  toFun σ := (PadicInt.Coe.ringHom).mapMatrix (primeDef_81 C k y hk l σ)
  map_one' := by simp only [eq_of_prime_lem_133, map_one]
  map_mul' σ τ := by simp only [eq_of_prime_lem_99, map_mul]

theorem eq_of_prime_lem_50 (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) (a b : Fin D.n) :
    padicPrimeDef C k y hk l σ a b = ((primeDef_81 C k y hk l σ a b : ℤ_[l]) : ℚ_[l]) := rfl

theorem of_prime_lem_126 (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) : aux_sym_5717 D.L (padicPrimeDef C k y hk l σ) := by
  have h1 : padicPrimeDef C k y hk l σ * padicPrimeDef C k y hk l σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : padicPrimeDef C k y hk l σ⁻¹ * padicPrimeDef C k y hk l σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨⟨⟨⟨_, _, h1, h2⟩, rfl⟩, fun x => ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · apply aux_eq_lem_603
    intro i
    exact (iff_of_ring_hom_lem_15 D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (of_prime_lem_89 C k y hk l σ i))
  · rw [eq_of_prime_lem_50, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  · rw [Matrix.inv_eq_right_inv h1, eq_of_prime_lem_50, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _

theorem norm_of_prime_lem (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) (u : ℕ → aux_sym_5046 D.n ℤ) (hu : C.AuxNs1714 σ.1 y y u) (N : ℕ) (hN : 0 < N) :
    aux_sym_8252 ‖(N : ℚ_[l])‖ (padicPrimeDef C k y hk l σ - E.aux_sym_274 (l := l) (aux_sym_7836.aux_sym_3395 (u N))) := by
  obtain ⟨e, -, hle, hnorm⟩ := norm_le_lem_64 (l := l) N hN
  intro a b
  have h_step_1308 : (padicPrimeDef C k y hk l σ - E.aux_sym_274 (l := l) (aux_sym_7836.aux_sym_3395 (u N)) : aux_sym_5046 D.n ℚ_[l]) a b =
      ((primeDef_81 C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
    rw [Matrix.sub_apply, eq_of_prime_lem_50]
    simp [E.aux_sym_274, aux_sym_7836.aux_sym_3395, Matrix.map_apply]
  rw [h_step_1308]
  apply hnorm
  have h1 : ‖primeDef_81 C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    have := congrFun (congrFun (eq_of_prime_lem_52 C k y hk l σ u hu e) a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    exact (norm_iff_lem_28 e _ _).mp this
  have h2 : ‖((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    rw [PadicInt.norm_int_le_pow_iff_dvd]
    have := (C.wf _ _ _ _ hu).2.2.2.1 (l ^ e) N hN hle a b
    rw [Matrix.sub_apply] at this; exact_mod_cast this
  have : primeDef_81 C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) =
      (primeDef_81 C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])) + ((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l]) := by
    push_cast; ring
  rw [this]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)

end build

section aux_sym_10587

theorem aux_lem_4018 {D : AuxStruct54} : Countable (aux_sym_5527 D.n) := by
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  exact Function.Injective.countable (f := Units.val) fun a b h => Units.ext h

theorem aux_mem_lem_1896 (k : E.AuxStruct297) (σ : aux_sym_5908) (h : ∀ a ∈ k, σ a = a) : σ ∈ aux_sym_2949 k :=
  (mem_fixingSubgroup_iff aux_sym_5908).mpr fun a ha => h a ha

theorem aux_mem_lem_2009 {D : AuxStruct54} (C : D.AuxNs171) (k : E.AuxStruct297) (y : aux_sym_3583 D.n ℝ) (hk : C.AuxStruct101 k y) (N : ℕ) (hN : 0 < N) :
    ∃ k' : E.AuxStruct297, FiniteDimensional ℚ k' ∧ ∀ σ ∈ aux_sym_2949 k', ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_2711 N (u N) 1 := by
  have hM : 0 < 3 * N := by omega
  have h3 : 3 ∣ 3 * N := dvd_mul_right 3 N
  have hy := hk.1
  have hb := C.base (3 * N) hM h3
  have hx : C.θ (3 * N) y ≠ 0 := hb.1.model.ne y hy
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  replace hc₀ : C.θ (3 * N) y c₀ ≠ 0 := hc₀
  haveI : FiniteDimensional ℚ k := hk.2.1
  have h_step_39142 : IsIntegral ℚ (C.ζ (3 * N)) := hb.2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact h_step_39142)
  set E' : E.AuxStruct297 := k ⊔ IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) with h_step_42058
  haveI h_step_29436 : FiniteDimensional ℚ E' := IntermediateField.finiteDimensional_sup _ _
  have h_step_1651 : ∀ a ∈ k, a ∈ E' := fun a ha => (le_sup_left : k ≤ E') ha
  have h_step_32120 : C.ζ (3 * N) ∈ E' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) ≤ E') (IntermediateField.subset_adjoin _ _ rfl)
  haveI h_step_34580 : Countable E' := (Module.finBasis ℚ E').equivFun.injective.countable
  have h_step_40890 : Countable E'.toSubfield := h_step_34580
  haveI := aux_lem_4018 (D := D)
  have h_step_257 := aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728
  set ρ : Fin (C.r (3 * N)) → ℂ := fun c => C.θ (3 * N) y c / C.θ (3 * N) y c₀ with hρ
  have h_step_9405 : ∀ c, {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E'.toSubfield, σ e = e) ∧ z = σ (ρ c)}.Countable := by
    intro c
    apply (Set.countable_range (fun γ : aux_sym_5527 D.n => C.θ (3 * N) (aux_sym_47 γ y) c / C.θ (3 * N) (aux_sym_47 γ y) c₀)).mono
    rintro z ⟨σ, hσ, rfl⟩
    have h_step_30879 : (σ : aux_sym_5908) ∈ aux_sym_2949 k := aux_mem_lem_1896 k σ fun a ha => hσ a (h_step_1651 a ha)
    obtain ⟨u₀, h_step_22970, -⟩ := aux_exists_lem_325 C k y hk ⟨σ, h_step_30879⟩
    have hζ : σ (C.ζ (3 * N)) = C.ζ (3 * N) := hσ _ h_step_32120
    obtain ⟨hex, hconj⟩ := C.ex (3 * N) σ hM h3 hζ
    obtain ⟨y', u, hu, hcg⟩ := hex y hy
    have hc := hconj y y' u hu hcg
    obtain ⟨v, aux_sym_6589, -⟩ := C.inv σ y y u₀ h_step_22970
    have hm := C.mul σ.symm σ y y y' v u aux_sym_6589 hu
    rw [RingEquiv.symm_trans_self] at hm
    obtain ⟨γ, -, h_step_10538, -⟩ := (C.one y hy y' _).mp hm
    refine ⟨γ, ?_⟩
    obtain ⟨s, hs, hθ⟩ := hc.2.2
    show C.θ (3 * N) (aux_sym_47 γ y) c / C.θ (3 * N) (aux_sym_47 γ y) c₀ = σ (ρ c)
    rw [← h_step_10538, hθ]
    simp only [Pi.smul_apply, smul_eq_mul, hρ, map_div₀]
    exact mul_div_mul_left _ _ hs
  have hint : ∀ c, IsIntegral ℚ (ρ c) := by
    intro c
    have h1 : IsAlgebraic E'.toSubfield (ρ c) := (h_step_257 E'.toSubfield h_step_40890).2.1 _ (h_step_9405 c)
    have h2 : IsAlgebraic E' (ρ c) := h1
    haveI : Algebra.IsIntegral ℚ E' := Algebra.IsIntegral.of_finite ℚ E'
    exact isIntegral_trans (R := ℚ) (A := E') _ h2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ρ)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro z ⟨c, rfl⟩; exact hint c)
  refine ⟨E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), IntermediateField.finiteDimensional_sup _ _, fun σ hσ => ?_⟩
  have hfix : ∀ a ∈ E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), σ a = a := fun a ha =>
    (mem_fixingSubgroup_iff aux_sym_5908).mp hσ a ha
  have hfE : ∀ a ∈ E', σ a = a := fun a ha => hfix a ((le_sup_left : E' ≤ _) ha)
  have h_step_26771 : ∀ c, σ (ρ c) = ρ c := fun c =>
    hfix _ ((le_sup_right : IntermediateField.adjoin ℚ (Set.range ρ) ≤ _) (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
  have hr : ∀ i j, σ (C.θ (3 * N) y i / C.θ (3 * N) y j) = C.θ (3 * N) y i / C.θ (3 * N) y j := by
    intro i j
    have e : C.θ (3 * N) y i / C.θ (3 * N) y j = ρ i / ρ j := by
      simp only [hρ]; rw [div_div_div_cancel_right₀ hc₀]
    rw [e, map_div₀, h_step_26771, h_step_26771]
  obtain ⟨u, hu, hcg⟩ := exists_of_ring_hom_complex_lem_6 C σ y hy (3 * N) hM h3 (hfE _ h_step_32120) hr
  refine ⟨u, hu, ?_⟩
  have hw := (C.wf _ _ _ _ hu).2.2.2.1 N (3 * N) hM (dvd_mul_left N 3)
  exact aux_lem_25571 N _ _ _ hw (aux_sym_9050 N (3 * N) (dvd_mul_left N 3) _ _ hcg)

end aux_sym_10587

def auxDef_8870 {D : AuxStruct54} (C : D.AuxNs171) (k : E.AuxStruct297) (y : aux_sym_3583 D.n ℝ) (hk : C.AuxStruct101 k y) : AuxNs6127 C k y where
  ϱ l _ := padicPrimeDef C k y hk l
  ex σ := ⟨_, aux_lem_6311 C k y hk σ⟩
  lim σ u hu l _ := ⟨of_prime_lem_126 C k y hk l σ, fun N hN => norm_of_prime_lem C k y hk l σ u hu N hN⟩
  aux_sym_10587 N hN := aux_mem_lem_2009 C k y hk N hN

theorem aux_lem_22687 : auxDef_1862 := fun _ C k y hk => ⟨auxDef_8870 C k y hk⟩

end aux_sym_6671.aux_sym_3065
