import Proofs.Matrix.MatrixComplexOptionEq

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open Matrix Complex aux_sym_9078

variable {g r M : ℕ}

def aux_sym_3459 {κ : Type} (l : κ → ℤ) : κ → ℝ := fun i => (l i : ℝ)
def aux_sym_165 (x y : aux_sym_6975 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
def aux_sym_5163 (x y : aux_sym_6975 g → ℤ) : ℤ := x ⬝ᵥ J (Fin g) ℤ *ᵥ y
def aux_sym_6061 (l : aux_sym_6975 g → ℤ) : ℤ := (l ∘ .inl) ⬝ᵥ (l ∘ .inr)
def aux_sym_9982 (c : aux_sym_6119 g M) : aux_sym_6975 g → ℤ := fun i => (c i : ℕ)
def aux_sym_6534 (o : aux_sym_6554 r) : Fin r → ℤ := fun j => o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem aux_eq_lem_14355 (o : aux_sym_6554 r) : aux_sym_9275 (aux_sym_317 o) = aux_sym_3459 (aux_sym_6534 o) := by
  funext j
  rcases o with _ | p
  · simp [aux_sym_9275, aux_sym_317, aux_sym_3459, aux_sym_6534]
  · simp only [aux_sym_9275, aux_sym_317, aux_sym_3459, aux_sym_6534, Option.elim]; split_ifs <;> simp

theorem eq_of_matrix_lem_447 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    aux_sym_3459 (A *ᵥ v) = aux_sym_4062 (A.map Int.cast) *ᵥ aux_sym_3459 v := by
  ext i; simp [mulVec, dotProduct, aux_sym_3459, aux_sym_4062]

theorem aux_eq_lem_1794 {κ : Type} (a b : κ → ℤ) : aux_sym_3459 (a + b) = aux_sym_3459 a + aux_sym_3459 b := funext fun i => by simp [aux_sym_3459]
theorem aux_eq_lem_11713 {κ : Type} (k : ℤ) (a : κ → ℤ) : aux_sym_3459 (k • a) = (k : ℝ) • aux_sym_3459 a := funext fun i => by simp [aux_sym_3459]

theorem aux_lem_22036 (a b : aux_sym_6975 g → ℤ) : aux_sym_165 (aux_sym_3459 a) (aux_sym_3459 b) = aux_sym_5163 a b := by
  simp [aux_sym_165, aux_sym_5163, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, aux_sym_3459]

theorem aux_eq_lem_15257 (x y z : aux_sym_6975 g → ℝ) : aux_sym_165 (x + y) z = aux_sym_165 x z + aux_sym_165 y z := add_dotProduct _ _ _
theorem aux_eq_lem_6009 (x y z : aux_sym_6975 g → ℝ) : aux_sym_165 x (y + z) = aux_sym_165 x y + aux_sym_165 x z := by rw [aux_sym_165, mulVec_add, dotProduct_add]; rfl
theorem aux_eq_lem_8480 (t : ℝ) (x y : aux_sym_6975 g → ℝ) : aux_sym_165 (t • x) y = t * aux_sym_165 x y := smul_dotProduct _ _ _
theorem aux_eq_lem_10079 (t : ℝ) (x y : aux_sym_6975 g → ℝ) : aux_sym_165 x (t • y) = t * aux_sym_165 x y := by rw [aux_sym_165, mulVec_smul, dotProduct_smul]; rfl
theorem aux_eq_lem_10465 (x y : aux_sym_6975 g → ℝ) : aux_sym_165 x y = -aux_sym_165 y x := aux_eq_lem_11662 x y

theorem aux_eq_lem_16085 (γ : aux_sym_5458 g) (x y : aux_sym_6975 g → ℝ) : aux_sym_165 (toR (aux_sym_345 γ.1) *ᵥ x) (toR (aux_sym_345 γ.1) *ᵥ y) = aux_sym_165 x y := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  have e1 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := AuxNs6879.aux_eq_lem_14722
  have e2 : toR (aux_sym_345 γ.1) = (Int.castRingHom ℝ).mapMatrix γ.1 := by ext i j; simp [toR, aux_sym_345]
  rw [map_mul, map_mul, e1, show (Int.castRingHom ℝ).mapMatrix γ.1ᵀ = ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ from rfl,
    ← e2] at h
  rw [aux_sym_165, aux_sym_165, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem complex_eq_lem_453 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) (l : aux_sym_6975 g → ℤ) :
    auxDef_4665 τ (y + aux_sym_3459 l) = ex ((aux_sym_6061 l + (aux_sym_165 (aux_sym_3459 l) y : ℂ)) / 2) * auxDef_4665 τ y := by
  have e : (fun i => (((y + aux_sym_3459 l) i : ℝ) : ℂ)) = (fun i => (y i : ℂ)) + AuxNs6879.aux_sym_7755 l := by
    funext i; simp [aux_sym_3459, AuxNs6879.aux_sym_7755]
  have e1 : aux_sym_173 (aux_sym_3459 l) = AuxNs6879.aux_sym_7755 l ∘ .inl := by funext i; simp [aux_sym_173, aux_sym_3459, AuxNs6879.aux_sym_7755]
  have e2 : aux_decl_363 (aux_sym_3459 l) = AuxNs6879.aux_sym_7755 l ∘ .inr := by funext i; simp [aux_decl_363, aux_sym_3459, AuxNs6879.aux_sym_7755]
  rw [complex_eq_lem_632, complex_eq_lem_632, e, AuxNs6879.eq_of_complex_lem_205, AuxNs6879.aux_sym_4076, AuxNs6879.aux_eq_lem_15892, AuxNs6879.aux_eq_lem_13844, ← aux_lem_32162, aux_sym_165, aux_eq_lem_14182, e1, e2, ← add_div]
  rfl

theorem complex_eq_lem_5 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : aux_sym_117 τ x y = ex (-(aux_sym_165 x y : ℂ) / 2) * auxDef_4665 τ (x + y) := rfl

theorem complex_eq_lem_424 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) (l : aux_sym_6975 g → ℤ) :
    aux_sym_117 τ (x + aux_sym_3459 l) y = ex ((aux_sym_6061 l + (aux_sym_165 (aux_sym_3459 l) x : ℂ)) / 2) * aux_sym_117 τ x y := by
  rw [complex_eq_lem_5, complex_eq_lem_5, add_right_comm, complex_eq_lem_453, ← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162, aux_eq_lem_15257, aux_eq_lem_6009]
  congr 2; push_cast; ring

theorem complex_eq_lem_676 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) (l : aux_sym_6975 g → ℤ) :
    aux_sym_117 τ x (y + aux_sym_3459 l) = ex ((aux_sym_6061 l + (aux_sym_165 (aux_sym_3459 l) y : ℂ)) / 2 + aux_sym_165 (aux_sym_3459 l) x) * aux_sym_117 τ x y := by
  rw [complex_eq_lem_5, complex_eq_lem_5, ← add_assoc, complex_eq_lem_453, ← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162, aux_eq_lem_6009, aux_eq_lem_6009,
    aux_eq_lem_10465 x (aux_sym_3459 l)]
  congr 2; push_cast; ring

theorem aux_eq_lem_12480 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) (c : aux_sym_6119 g M) : aux_sym_347 M τ y c = aux_sym_117 τ ((M : ℝ)⁻¹ • aux_sym_3459 (aux_sym_9982 c)) y := by
  rw [aux_sym_347]; congr 1; funext i; simp [aux_sym_3459, aux_sym_9982, div_eq_inv_mul]

theorem complex_lem_3 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) (l : aux_sym_6975 g → ℤ) (c : aux_sym_6119 g M) : aux_sym_347 M τ (y + aux_sym_3459 l) c =
    ex ((aux_sym_6061 l + (aux_sym_165 (aux_sym_3459 l) y : ℂ)) / 2 + (aux_sym_5163 l (aux_sym_9982 c) : ℂ) / M) * aux_sym_347 M τ y c := by
  rw [aux_eq_lem_12480, aux_eq_lem_12480, complex_eq_lem_676, aux_eq_lem_10079, aux_lem_22036]
  congr 2; push_cast; ring

theorem complex_eq_lem_670 {γ : aux_sym_5458 g} {τ τ' : aux_sym_3628 g} {s : ℂ} {h : aux_sym_6975 g → ℝ}
    (H : ∀ y, auxDef_4665 τ' (toR (aux_sym_345 γ.1) *ᵥ y) = s * aux_sym_117 τ h y) (x y : aux_sym_6975 g → ℝ) :
    aux_sym_117 τ' (toR (aux_sym_345 γ.1) *ᵥ x) (toR (aux_sym_345 γ.1) *ᵥ y) = s * ex (-(aux_sym_165 h x : ℂ) / 2) * aux_sym_117 τ (h + x) y := by
  rw [complex_eq_lem_5, aux_eq_lem_16085, ← mulVec_add, H, complex_eq_lem_5, complex_eq_lem_5, add_assoc, aux_eq_lem_6009, aux_eq_lem_15257, mul_left_comm, mul_assoc s,
    ← mul_assoc (ex _), ← mul_assoc (ex _), ← aux_lem_32162, ← aux_lem_32162]
  congr 3; push_cast; ring

theorem aux_eq_lem_7901 (hM : 0 < M) (a : aux_sym_6975 g → ℤ) : ∃ (c : aux_sym_6119 g M) (l : aux_sym_6975 g → ℤ), a = aux_sym_9982 c + (M : ℤ) • l := by
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨(a i % M).toNat, by
    have := Int.emod_lt_of_pos (a i) hz
    have := Int.emod_nonneg (a i) hz.ne'
    omega⟩, fun i => a i / M, funext fun i => ?_⟩
  show a i = ((a i % M).toNat : ℤ) + M * (a i / M)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne'), Int.emod_add_mul_ediv]

theorem aux_eq_lem_5716 (hM : 0 < M) (a l : aux_sym_6975 g → ℤ) : (M : ℝ)⁻¹ • aux_sym_3459 (a + (M : ℤ) • l) = (M : ℝ)⁻¹ • aux_sym_3459 a + aux_sym_3459 l := by
  rw [aux_eq_lem_1794, aux_eq_lem_11713, smul_add, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem aux_lem_27678 (hL : complexDef_571) (hM : 0 < M) (h2 : 2 ∣ M) (γ : aux_sym_5458 g) : ∃ (π : aux_sym_6119 g M ≃ aux_sym_6119 g M) (n : aux_sym_6119 g M → ℤ),
    ∀ τ ∈ aux_sym_5808 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y c,
      aux_sym_347 M (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ y) (π c) = s * ex (n c / (4 * M)) * aux_sym_347 M τ y c := by
  obtain ⟨e, -, he⟩ := hL g γ
  obtain ⟨k, hk⟩ := h2
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h_step_21684 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  choose π l hπ using fun c : aux_sym_6119 g M => aux_eq_lem_7901 hM (γ.1 *ᵥ (aux_sym_9982 c + (-k : ℤ) • e))
  have hinj : Function.Injective π := fun c c' h => by
    have e1 : γ.1 *ᵥ (aux_sym_9982 c - aux_sym_9982 c') = (M : ℤ) • (l c - l c') := by
      rw [show aux_sym_9982 c - aux_sym_9982 c' = aux_sym_9982 c + (-k : ℤ) • e - (aux_sym_9982 c' + (-k : ℤ) • e) by abel, mulVec_sub, hπ, hπ, h, smul_sub]; abel
    have e2 := congrArg (γ⁻¹.1 *ᵥ ·) e1
    simp only [mulVec_mulVec, mulVec_smul] at e2
    rw [show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec] at e2
    funext i
    have h1 := (c i).2
    have h2 := (c' i).2
    have h3 : ((c i : ℕ) : ℤ) - (c' i : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, congrFun e2 i⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun c =>
    -aux_sym_5163 e (aux_sym_9982 c + (-k : ℤ) • e) - 2 * M * aux_sym_6061 (l c) - 2 * aux_sym_5163 (l c) (aux_sym_9982 (π c)), fun τ hτ => ?_⟩
  obtain ⟨s, hs, H⟩ := he τ hτ
  refine ⟨s, hs, fun y c => ?_⟩
  have aux_sym_8600 : (fun i => (e i : ℝ) / 2) = (2 : ℝ)⁻¹ • aux_sym_3459 e := funext fun i => by simp [aux_sym_3459, div_eq_inv_mul]
  have h1 := complex_eq_lem_670 H ((M : ℝ)⁻¹ • aux_sym_3459 (aux_sym_9982 c + (-k : ℤ) • e)) y
  have aux_sym_7858 : (2 : ℝ)⁻¹ • aux_sym_3459 e + (M : ℝ)⁻¹ • aux_sym_3459 (aux_sym_9982 c + (-k : ℤ) • e) = (M : ℝ)⁻¹ • aux_sym_3459 (aux_sym_9982 c) := by
    have : (M : ℝ) = 2 * k := by exact_mod_cast hk
    funext i
    simp only [aux_sym_3459, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp; linear_combination (e i : ℝ) * this
  rw [mulVec_smul, show toR (aux_sym_345 γ.1) *ᵥ aux_sym_3459 _ = _ from (eq_of_matrix_lem_447 γ.1 _).symm, aux_sym_8600, aux_sym_7858, aux_eq_lem_8480, aux_eq_lem_10079, aux_lem_22036, hπ,
    aux_eq_lem_5716 hM, complex_eq_lem_424, aux_eq_lem_10079, aux_lem_22036, ← aux_eq_lem_12480, ← aux_eq_lem_12480] at h1
  have aux_sym_5336 : ∀ a b c f : ℂ, a + b = c → s * ex c * f = ex a * (s * ex b * f) := fun a b c f e => by
    rw [← e, aux_lem_32162]; ring
  refine mul_left_cancel₀ (aux_ne_zero_lem_866 _) (h1.trans (aux_sym_5336 _ _ _ _ ?_))
  push_cast; field_simp; ring

theorem eq_of_complex_lem_97 (hL : complexDef_571) (hF : auxDef_11671) (hM : 0 < M) (h4 : 4 ∣ M) {γ : aux_sym_5458 g} (hc : AuxNs1940 (2 * M) γ.1 1) {τ : aux_sym_3628 g}
    (hτ : τ ∈ aux_sym_5808 g) {κ : ℂ} (hκ : aux_sym_9136 M (aux_sym_47 γ.1 τ) = κ • aux_sym_9136 M τ) (y : aux_sym_6975 g → ℝ) :
    aux_sym_347 M (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ y) = κ • aux_sym_347 M τ y := by
  obtain ⟨e, he0, he⟩ := hL g γ
  obtain ⟨s, hs, H⟩ := he τ hτ
  obtain rfl : e = 0 := he0 fun i j => (dvd_mul_right 2 (M : ℤ)).trans (by exact_mod_cast hc i j)
  obtain ⟨k, hk⟩ := h4
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hz : (M : ℤ) = 4 * k := by exact_mod_cast hk
  choose A hA using hc
  have hγ : ∀ a, γ.1 *ᵥ a = a + (M : ℤ) • (2 : ℤ) • Matrix.of A *ᵥ a := fun a => by
    have : γ.1 = 1 + (M : ℤ) • (2 : ℤ) • Matrix.of A := by
      ext i j
      have := hA i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      push_cast at this; linarith
    rw [this, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  generalize Matrix.of A = B at hγ
  have key : ∀ a w, ex ((aux_sym_5163 (B *ᵥ a) a : ℂ) / M) * aux_sym_117 (aux_sym_47 γ.1 τ) ((M : ℝ)⁻¹ • aux_sym_3459 a) (toR (aux_sym_345 γ.1) *ᵥ w) =
      s * aux_sym_117 τ ((M : ℝ)⁻¹ • aux_sym_3459 a) w := fun a w => by
    have h1 := complex_eq_lem_670 H ((M : ℝ)⁻¹ • aux_sym_3459 a) w
    have e0 : (fun i => (((0 : aux_sym_6975 g → ℤ) i : ℤ) : ℝ) / 2) = 0 := funext fun i => by simp
    have e1 : aux_sym_6061 ((2 : ℤ) • B *ᵥ a) = 4 * aux_sym_6061 (B *ᵥ a) := by
      simp only [aux_sym_6061, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mulVec_smul, show toR (aux_sym_345 γ.1) *ᵥ aux_sym_3459 _ = _ from (eq_of_matrix_lem_447 γ.1 _).symm, hγ, aux_eq_lem_5716 hM, complex_eq_lem_424, e0,
      zero_add, show aux_sym_165 0 ((M : ℝ)⁻¹ • aux_sym_3459 a) = 0 from zero_dotProduct _, ofReal_zero, neg_zero, zero_div, aux_eq_lem_5043,
      mul_one, e1, aux_eq_lem_11713, aux_eq_lem_8480, aux_eq_lem_10079, aux_lem_22036] at h1
    rw [← h1, ← one_mul (ex (_ / (M : ℂ))), ← aux_lem_5761 (2 * aux_sym_6061 (B *ᵥ a)), ← aux_lem_32162]
    congr 2
    push_cast; field_simp; ring
  have aux_sym_3246 : ∀ a, aux_sym_117 (aux_sym_47 γ.1 τ) ((M : ℝ)⁻¹ • aux_sym_3459 a) 0 = κ * aux_sym_117 τ ((M : ℝ)⁻¹ • aux_sym_3459 a) 0 := fun a => by
    obtain ⟨c, l, rfl⟩ := aux_eq_lem_7901 hM a
    rw [aux_eq_lem_5716 hM, complex_eq_lem_424, complex_eq_lem_424, ← aux_eq_lem_12480, ← aux_eq_lem_12480, aux_lem_23205, aux_lem_23205, hκ, mul_left_comm]; rfl
  have hq : ∀ a, ex ((aux_sym_5163 (B *ᵥ a) a : ℂ) / M) * κ = s := fun a => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF g 2 two_pos dvd_rfl τ hτ).1 ((M : ℝ)⁻¹ • aux_sym_3459 a))
    have aux_sym_8036 : aux_sym_117 τ ((M : ℝ)⁻¹ • aux_sym_3459 (a + (2 * k : ℤ) • aux_sym_9982 c)) 0 ≠ 0 := by
      have e2 : (M : ℝ)⁻¹ • aux_sym_3459 (a + (2 * k : ℤ) • aux_sym_9982 c) + 0 = ((2 : ℕ) : ℝ)⁻¹ • aux_sym_3459 (aux_sym_9982 c) + (M : ℝ)⁻¹ • aux_sym_3459 a := by
        have h0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        have : (M : ℝ) = 4 * k := by exact_mod_cast hk
        funext i
        simp only [aux_sym_3459, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp; linear_combination -(aux_sym_9982 c i : ℝ) * this
      rw [aux_eq_lem_12480, complex_eq_lem_5] at hc
      rw [complex_eq_lem_5, e2]
      exact mul_ne_zero (aux_ne_zero_lem_866 _) (right_ne_zero_of_mul hc)
    have h1 := key (a + (2 * k : ℤ) • aux_sym_9982 c) 0
    rw [mulVec_zero, aux_sym_3246, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ aux_sym_8036 h1]
    have h2 := aux_eq_lem_16085 γ (aux_sym_3459 a) (aux_sym_3459 (aux_sym_9982 c))
    rw [show toR (aux_sym_345 γ.1) *ᵥ aux_sym_3459 a = _ from (eq_of_matrix_lem_447 γ.1 _).symm,
      show toR (aux_sym_345 γ.1) *ᵥ aux_sym_3459 (aux_sym_9982 c) = _ from (eq_of_matrix_lem_447 γ.1 _).symm, hγ, hγ] at h2
    have h3 := (aux_lem_22036 (B *ᵥ (a + (2 * k : ℤ) • aux_sym_9982 c)) (a + (2 * k : ℤ) • aux_sym_9982 c)).symm
    rw [mulVec_add B, mulVec_smul B] at h3
    simp only [aux_eq_lem_1794, aux_eq_lem_11713, aux_eq_lem_15257, aux_eq_lem_6009, aux_eq_lem_8480, aux_eq_lem_10079, aux_eq_lem_10465 (aux_sym_3459 a) (aux_sym_3459 (B *ᵥ aux_sym_9982 c))] at h2 h3
    simp only [aux_lem_22036] at h2 h3
    have h4 := congrArg ofReal h2
    have h5 := congrArg ofReal h3
    have aux_sym_10106 : (M : ℂ) = 4 * k := by exact_mod_cast hk
    push_cast at h4 h5
    rw [mulVec_add B, mulVec_smul B, h5, ← mul_one (ex (_ / (M : ℂ))),
      ← aux_lem_5761 (aux_sym_5163 (B *ᵥ aux_sym_9982 c) a - M * aux_sym_5163 (B *ᵥ a) (B *ᵥ aux_sym_9982 c) + k * aux_sym_5163 (B *ᵥ aux_sym_9982 c) (aux_sym_9982 c)), ← aux_lem_32162]
    congr 2
    push_cast; field_simp
    rw [aux_sym_10106] at h4 ⊢
    linear_combination (-1 / 4 : ℂ) * h4
  funext c
  have h1 := key (aux_sym_9982 c) y
  rw [← hq (aux_sym_9982 c), mul_assoc, ← aux_eq_lem_12480, ← aux_eq_lem_12480] at h1
  exact mul_left_cancel₀ (aux_ne_zero_lem_866 _) h1

end aux_sym_2832.B
