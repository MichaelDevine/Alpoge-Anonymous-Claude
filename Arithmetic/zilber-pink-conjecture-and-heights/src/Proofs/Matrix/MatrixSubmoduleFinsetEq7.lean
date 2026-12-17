import Proofs.Matrix.MatrixLinearMapFinset3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ}

theorem aux_eq_lem_4548 (ν) (u : Rˣ) (i) : H.aux_sym_9569 ν u * ad H.L R (Pi.single i 1) = ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) : R) • (ad H.L R (Pi.single i 1) * H.aux_sym_9569 ν u) := by
  rw [aux_sym_7816]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [AuxNs4060.aux_sym_9569, e]
  · simp [AuxNs4060.aux_sym_9569, H.aux_sym_8744 _ _ _ e, _root_.zpow_add, mul_comm, mul_left_comm]
theorem aux_lem_29195 (ν) (u : Rˣ) : aux_sym_10576 H.L (H.aux_sym_9569 ν u) := aux_lem_1673 fun i => by
  rw [aux_eq_lem_4548, AuxNs4060.aux_sym_9569, diagonal_mulVec_single, ← smul_eq_mul _ (1 : R), Pi.single_smul, aux_sym_8511, smul_mul_assoc]
theorem aux_sym_611 (ν) (u v : Rˣ) : H.aux_sym_9569 ν u * H.aux_sym_9569 ν v = H.aux_sym_9569 ν (u * v) := by simp [AuxNs4060.aux_sym_9569, _root_.mul_zpow]
theorem aux_lem_19528 (ν μ) (u : Rˣ) : H.aux_sym_9569 ν u * H.aux_sym_9569 μ u = H.aux_sym_9569 (ν + μ) u := by simp [AuxNs4060.aux_sym_9569, _root_.zpow_add]
theorem aux_lem_29525 (ν) : H.aux_sym_9569 ν (1 : Rˣ) = 1 := by simp [AuxNs4060.aux_sym_9569]
theorem aux_eq_lem_5041 {g : aux_sym_5046 n R} {c : R} (h : g * ad H.L R (Pi.single i 1) = c • (ad H.L R (Pi.single j 1) * g)) (a : R) : g * x H i a = x H j (c * a) * g := by
  simp only [x, pow_two, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc g, h, mul_assoc _ g,
    smul_smul, mul_assoc (ad H.L R (Pi.single j 1))]
  congr 2 <;> ring_nf
theorem aux_eq_lem_6558 (ν) (u : Rˣ) (i) (a : R) : H.aux_sym_9569 ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.aux_sym_9569 ν u :=
  aux_eq_lem_5041 (aux_eq_lem_4548 ν u i) a

theorem aux_decl_94 {X Y : aux_sym_5046 n R} {h μ a b u w : R} (hh : 2 * h = 1) (hu : u = 1 + μ * a * b)
    (hw : u * w = 1) {v : aux_sym_3583 n R} (k : ℕ) (hk : k ≤ 2) (x0 : X *ᵥ v = 0) (x1 : X *ᵥ Y *ᵥ v = (k * μ) • v)
    (aux_sym_9368 : X *ᵥ Y *ᵥ Y *ᵥ v = ((2 * k - 2) * μ) • Y *ᵥ v) (aux_sym_2778 : k = 0 → Y *ᵥ v = 0) (y2 : k ≤ 1 → Y *ᵥ Y *ᵥ v = 0) :
    (1 + a • X + (h * a ^ 2) • X ^ 2) *ᵥ (1 + b • Y + (h * b ^ 2) • Y ^ 2) *ᵥ v =
      u ^ k • (1 + (b * w) • Y + (h * (b * w) ^ 2) • Y ^ 2) *ᵥ v := by
  simp only [pow_two X, pow_two Y, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, x0, x1, aux_sym_9368, mulVec_zero, smul_zero, add_zero]
  interval_cases k
  · simp [aux_sym_2778 rfl]
  · simp only [y2 le_rfl]
    match_scalars <;> first | linear_combination -hu | linear_combination (-b) * hw
  · match_scalars
    · linear_combination (-u - 1 - μ * a * b) * hu + (μ * a * b) ^ 2 * (2 * h + 1) * hh
    · linear_combination (-b) * hu - b * u * hw + a * b ^ 2 * μ * hh
    · linear_combination (-h * b ^ 2 * (u * w + 1)) * hw
variable (H R ν) in
def aux_sym_7418 (k : ℤ) : Submodule R (aux_sym_3583 n R) := .pi {a | H.wt a ⬝ᵥ ν ≠ k} ⊥
theorem aux_mem_lem_195 {k d : ℤ} {v : aux_sym_3583 n R} (h : v ∈ aux_sym_7418 H R ν k) (e : H.wt i ⬝ᵥ ν = d) : ad H.L R (Pi.single i 1) *ᵥ v ∈ aux_sym_7418 H R ν (k + d) :=
  fun a ha => show _ ⬝ᵥ _ = (0 : R) from Finset.sum_eq_zero fun b _ => by
    by_cases c : H.wt b ⬝ᵥ ν = k
    · exact mul_eq_zero_of_left (aux_mem_lem_2560 (S := {H.wt i}) rfl a b fun f => ha (by
        rw [sub_eq_iff_eq_add.1 f, add_dotProduct, e, c, add_comm])) _
    · exact mul_eq_zero_of_right _ (h b c)
theorem aux_eq_lem_3008 {k : ℤ} {v : aux_sym_3583 n R} (h : v ∈ aux_sym_7418 H R ν k) (f : ℤ → R) : (diagonal fun a => f (H.wt a ⬝ᵥ ν)) *ᵥ v = f k • v :=
  funext fun a => by
    by_cases c : H.wt a ⬝ᵥ ν = k
    · simp [mulVec_diagonal, c]
    · simp [mulVec_diagonal, show v a = 0 from h a c]
theorem aux_eq_zero_lem_763 (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [aux_sym_7816, show H.L.c i a i = 0 by omega]
theorem aux_mem_lem_183 (s) : Pi.single s (1 : R) ∈ aux_sym_7418 H R ν (H.wt s ⬝ᵥ ν) := fun _ f => Pi.single_eq_of_ne (fun g => f (by rw [g])) _
theorem AuxNs1361.aux_sym_191 (c : AuxNs1361 H i j m ν) : H.wt j = -H.wt i := eq_neg_of_add_eq_zero_right c.aux_sym_2786
theorem AuxNs1361.aux_sym_231 (c : AuxNs1361 H i j m ν) : H.wt i ≠ 0 := fun f => by simpa [f] using c.two
theorem AuxNs1361.aux_sym_4350 (c : AuxNs1361 H i j m ν) : H.wt j ⬝ᵥ ν = -2 := by rw [c.aux_sym_191, neg_dotProduct, c.two]
theorem AuxNs1361.aux_lem_193 (c : AuxNs1361 H i j m ν) : H.wt j ≠ 0 := fun f => by simpa [f] using c.aux_sym_4350
theorem AuxNs1361.z (c : AuxNs1361 H i j m ν) {k v} (h : v ∈ aux_sym_7418 H R ν k) (f : k < -2 ∨ 2 < k) : v = 0 := funext fun a => h a fun g => by
  have := c.aux_sym_2926 a; omega
theorem AuxNs1361.aux_sym_2134 (c : AuxNs1361 H i j m ν) (γ : AuxStruct77 H R) {μ : R} (aux_sym_1112 : 2 * μ = m) {k v} (h : v ∈ aux_sym_7418 H R ν k) :
    ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := by
  rw [← sub_eq_iff_eq_add', mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, ← aux_eq_lem_3008 h fun k => k * μ, aux_sym_7816, aux_sym_7816]
  congr 1
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun₂ c.aux_sym_1028 s t)
  refine γ.two.mul_left_cancel ?_
  by_cases f : s = t <;> simpa [f, Matrix.mul_apply, ← aux_sym_1112, mul_comm, mul_left_comm, mul_assoc, -zsmul_eq_mul] using this
theorem AuxStruct77.aux_sym_106 (γ : AuxStruct77 H R) {a : R} (h : IsUnit a) : ∃ μ : R, 2 * μ = a ∧ IsUnit μ :=
  ⟨Ring.inverse 2 * a, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul h⟩
theorem AuxNs1361.aux_sym_62 (c : AuxNs1361 H i j m ν) (γ : AuxStruct77 H R) (hm : IsUnit (m : R)) (a b : R) (u : Rˣ) (e : 2 * u.1 = 2 + m * a * b) :
    x H i a * x H j b = x H j (b * u⁻¹.1) * H.aux_sym_9569 ν u * x H i (a * u⁻¹.1) := by
  have hh := Ring.mul_inverse_cancel _ γ.two
  have hi := c.aux_sym_231
  have aux_sym_4350 := c.aux_sym_4350
  have hj := c.aux_lem_193
  obtain ⟨μ, aux_sym_1112, mu⟩ := γ.aux_sym_106 hm
  have z : ∀ {k v}, v ∈ aux_sym_7418 H R ν k → k < -2 ∨ 2 < k → v = 0 := c.z
  have aux_sym_1028 : ∀ {k v}, v ∈ aux_sym_7418 H R ν k → ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := c.aux_sym_2134 γ aux_sym_1112
  have top : ∀ (k : ℕ) {v}, k ≤ 2 → v ∈ aux_sym_7418 H R ν k → ad H.L R (Pi.single i 1) *ᵥ v = 0 →
      (x H i a * x H j b) *ᵥ v = (x H j (b * u⁻¹.1) * H.aux_sym_9569 ν u * x H i (a * u⁻¹.1)) *ᵥ v := fun k v hk h x0 => by
    have h1 := aux_mem_lem_195 h aux_sym_4350
    have x1 := aux_sym_1028 h
    have aux_sym_9368 := aux_sym_1028 h1
    rw [x0, mulVec_zero, zero_add] at x1
    rw [x1, mulVec_smul, ← add_smul] at aux_sym_9368
    have y2 : k ≤ 1 → ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = 0 := fun f => z (aux_mem_lem_195 h1 aux_sym_4350) (by omega)
    have := aux_decl_94 (X := ad H.L R (Pi.single i 1)) (Y := ad H.L R (Pi.single j 1)) (a := a) (b := b) hh
      (γ.two.mul_left_cancel (by rw [e, ← aux_sym_1112]; ring)) u.mul_inv k hk x0 (by simpa using x1)
      (aux_sym_9368.trans (by congr 1; push_cast; ring)) (fun f => (γ.two.mul mu).neg.smul_eq_zero.1 (by
        rw [y2 (by omega), mulVec_zero, f] at aux_sym_9368; rw [aux_sym_9368]; congr 1; push_cast; ring)) y2
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show x H i (a * u⁻¹.1) *ᵥ v = v by
      simp [x, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, x0], AuxNs4060.aux_sym_9569, aux_eq_lem_3008 h fun k => ((u ^ k : Rˣ) : R), mulVec_smul]
    simpa only [x, zpow_natCast, Units.val_pow_eq_pow_val] using this
  have p1 := (γ.aux_lem_11690 hi a).mul (γ.aux_lem_11690 hj b)
  have p2 := ((γ.aux_lem_11690 hj (b * u⁻¹.1)).mul (aux_lem_29195 ν u)).mul (γ.aux_lem_11690 hi (a * u⁻¹.1))
  have sg : ∀ s, Pi.single s (1 : R) ∈ aux_sym_7418 H R ν (H.wt s ⬝ᵥ ν) := aux_mem_lem_183
  have fj : (x H i a * x H j b) *ᵥ Pi.single j 1 = (x H j (b * u⁻¹.1) * H.aux_sym_9569 ν u * x H i (a * u⁻¹.1)) *ᵥ Pi.single j 1 := by
    have s0 := aux_sym_4350 ▸ sg j
    have s1 := aux_mem_lem_195 s0 c.two
    have s2 := aux_mem_lem_195 s1 c.two
    have aux_sym_3389 := aux_sym_1028 s0
    have aux_sym_8407 := aux_sym_1028 s1
    rw [aux_eq_zero_lem_763, mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at aux_sym_3389
    rw [aux_sym_3389, mulVec_neg, mulVec_smul, eq_comm, ← eq_sub_iff_add_eq] at aux_sym_8407
    have d := fun k v (h : v ∈ aux_sym_7418 H R ν k) => aux_eq_lem_3008 h fun k => ((u ^ k : Rˣ) : R)
    simp only [← mulVec_mulVec, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), one_mulVec, aux_eq_zero_lem_763, mulVec_zero, smul_zero,
      add_zero, mulVec_add, mulVec_smul, AuxNs4060.aux_sym_9569, d _ _ s0, d _ _ s1, d _ _ s2, aux_sym_3389, aux_sym_8407, mulVec_neg, mulVec_sub]
    have hw := u.mul_inv
    have hu : u.1 = 1 + μ * a * b := γ.two.mul_left_cancel (by rw [e, ← aux_sym_1112]; ring)
    norm_num only
    rw [zpow_zero, _root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    generalize u⁻¹.1 = w at *
    generalize Ring.inverse (2 : R) = h at *
    match_scalars <;> grind
  generalize x H i a * x H j b = P at *
  generalize x H j (b * u⁻¹.1) * H.aux_sym_9569 ν u * x H i (a * u⁻¹.1) = Q at *
  have aux_sym_9054 : ∀ {v}, P *ᵥ v = Q *ᵥ v → P *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single j 1) *ᵥ v := fun h => by rw [p1.aux_sym_1028, p2.aux_sym_1028, fj, h]
  have cn : ∀ {t : R} {v}, IsUnit t → P *ᵥ t • v = Q *ᵥ t • v → P *ᵥ v = Q *ᵥ v := fun f h =>
    f.smul_left_cancel.1 (by rwa [mulVec_smul, mulVec_smul] at h)
  have t2 := fun v (h : v ∈ aux_sym_7418 H R ν 2) => top 2 le_rfl h (z (aux_mem_lem_195 h c.two) (by omega))
  have t1 := fun v (h : v ∈ aux_sym_7418 H R ν 1) => top 1 one_le_two h (z (aux_mem_lem_195 h c.two) (by omega))
  have t0 : ∀ v ∈ aux_sym_7418 H R ν 0, P *ᵥ v = Q *ᵥ v := fun v h => by
    have h2 := aux_mem_lem_195 h c.two
    have := top 0 zero_le_two (sub_mem (Submodule.smul_mem _ (2 * μ) h) (aux_mem_lem_195 h2 aux_sym_4350)) (by
      rw [mulVec_sub, aux_sym_1028 h2, z (aux_mem_lem_195 h2 c.two) (by omega), mulVec_smul]; simp)
    rw [mulVec_sub, mulVec_sub, aux_sym_9054 (t2 _ h2), sub_left_inj] at this
    exact cn (γ.two.mul mu) this
  have aux_sym_5630 : ∀ {k v}, v ∈ aux_sym_7418 H R ν k → k < 0 → IsUnit ((k : R) * μ) → P *ᵥ ad H.L R (Pi.single i 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single i 1) *ᵥ v → P *ᵥ v = Q *ᵥ v :=
    fun h f g t => cn g (by
      have := aux_sym_1028 h
      rw [z (aux_mem_lem_195 h aux_sym_4350) (by omega), mulVec_zero, eq_comm, add_eq_zero_iff_neg_eq] at this
      rw [← this, mulVec_neg, mulVec_neg, aux_sym_9054 t])
  refine Matrix.ext_of_mulVec_single fun s => ?_
  have h := sg s
  obtain ⟨l1, aux_sym_1247⟩ := c.aux_sym_2926 s
  generalize H.wt s ⬝ᵥ ν = k at *
  interval_cases k
  exacts [aux_sym_5630 h (by omega) (by simpa using (γ.two.mul mu).neg) (t0 _ (aux_mem_lem_195 h c.two)),
    aux_sym_5630 h (by omega) (by simpa using mu) (t1 _ (aux_mem_lem_195 h c.two)), t0 _ h, t1 _ h, t2 _ h]

end aux_sym_6671.aux_sym_5566
