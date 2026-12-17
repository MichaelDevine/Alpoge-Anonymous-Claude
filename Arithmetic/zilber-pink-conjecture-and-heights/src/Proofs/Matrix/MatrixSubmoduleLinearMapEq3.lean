import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix22
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex Filter Topology

theorem aux_lem_32162 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem aux_eq_lem_5043 : ex 0 = 1 := by simp [ex]
theorem aux_ne_zero_lem_866 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem aux_lem_5761 (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem eq_of_complex_lem_160 {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem eq_of_complex_lem_13 {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, aux_lem_32162, aux_lem_5761, mul_one]
theorem aux_eq_lem_10596 {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := eq_of_complex_lem_160 (a := a - b) (mul_right_cancel₀ (aux_ne_zero_lem_866 b) (by rw [← aux_lem_32162, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem aux_lem_1349 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem eq_of_complex_lem_256 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem complex_deriv_lem_62 : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem continuous_lem_108 : Continuous ex := complex_deriv_lem_62.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def aux_sym_9701 : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def aux_sym_267 : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def aux_sym_1372 : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem eq_of_matrix_lem_860 (X : Matrix ι ι ℤ) (i j : ι) : aux_sym_9701 X i j = X i j := rfl
theorem eq_of_matrix_lem_385 (X : Matrix ι ι ℝ) (i j : ι) : aux_sym_267 X i j = X i j := rfl
theorem eq_of_matrix_lem_579 (X : Matrix ι ι ℤ) (i j : ι) : aux_sym_1372 X i j = X i j := rfl
theorem eq_of_matrix_lem_410 (X : Matrix ι ι ℤ) : aux_sym_9701 Xᵀ = (aux_sym_9701 X)ᵀ := rfl
theorem eq_of_matrix_lem_840 (X : Matrix ι ι ℝ) : aux_sym_267 Xᵀ = (aux_sym_267 X)ᵀ := rfl
theorem eq_of_matrix_lem_570 (X : Matrix ι ι ℤ) : aux_sym_1372 Xᵀ = (aux_sym_1372 X)ᵀ := rfl
theorem aux_eq_lem_13068 (X : Matrix ι ι ℤ) : aux_sym_267 (aux_sym_1372 X) = aux_sym_9701 X := by ext i j; simp [eq_of_matrix_lem_385, eq_of_matrix_lem_579, eq_of_matrix_lem_860]
theorem complex_eq_of_matrix_lem_94 (n : ℤ) (X : Matrix ι ι ℤ) : aux_sym_9701 (n • X) = (n : ℂ) • aux_sym_9701 X := by
  ext i j; rw [eq_of_matrix_lem_860, Matrix.smul_apply, Matrix.smul_apply, eq_of_matrix_lem_860]; simp

def aux_sym_7755 {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def aux_decl_24 {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem aux_eq_lem_4516 {ι : Type} (m : ι → ℤ) (i : ι) : aux_sym_7755 m i = m i := rfl
theorem complex_eq_lem_731 {ι : Type} (n : ℤ) (m : ι → ℤ) : aux_sym_7755 (n • m) = (n : ℂ) • aux_sym_7755 m := by ext; simp [aux_eq_lem_4516]
theorem eq_of_matrix_lem_315 (X : Matrix ι ι ℤ) (m : ι → ℤ) : aux_sym_9701 X *ᵥ aux_sym_7755 m = aux_sym_7755 (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, eq_of_matrix_lem_860, aux_eq_lem_4516]
theorem eq_of_matrix_lem_619 (X : Matrix ι ι ℝ) (m : ι → ℝ) : aux_sym_267 X *ᵥ aux_decl_24 m = aux_decl_24 (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, eq_of_matrix_lem_385, aux_decl_24]
def aux_sym_1357 (ι : Type) : AddSubgroup (ι → ℂ) := aux_sym_7755.range
def aux_sym_3382 {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ aux_sym_1357 ι
def aux_sym_5734 {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem aux_mem_lem_2402 {ι : Type} (m : ι → ℤ) : aux_sym_7755 m ∈ aux_sym_1357 ι := ⟨m, rfl⟩
theorem mem_of_matrix_complex_lem_13 (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ aux_sym_1357 ι) : aux_sym_9701 X *ᵥ v ∈ aux_sym_1357 ι := by
  obtain ⟨m, rfl⟩ := h; rw [eq_of_matrix_lem_315]; exact aux_mem_lem_2402 _
theorem complex_mem_lem_2 {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ aux_sym_1357 ι) : (n : ℂ) • v ∈ aux_sym_1357 ι := by
  obtain ⟨m, rfl⟩ := h; rw [← complex_eq_lem_731]; exact aux_mem_lem_2402 _
theorem complex_mem_lem_73 {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ aux_sym_1357 ι) : (n : ℂ) • v ∈ aux_sym_1357 ι := by
  simpa using complex_mem_lem_2 (n : ℤ) h
theorem aux_sym_5266 {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ aux_sym_1357 ι) : (N' : ℂ) • v ∈ aux_sym_1357 ι := by
  obtain ⟨e, rfl⟩ := hd
  have := complex_mem_lem_73 e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem mem_of_matrix_complex_lem_14 (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ aux_sym_1357 ι) : c • aux_sym_9701 X *ᵥ v ∈ aux_sym_1357 ι := by
  rw [← mulVec_smul]; exact mem_of_matrix_complex_lem_13 X h
theorem aux_sym_3382.aux_sym_74 {ι : Type} {y : ι → ℂ} (h : aux_sym_3382 y) : aux_sym_5734 y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [aux_eq_lem_4516] at this
  rcases this with h | h
  · omega
  · exact h
theorem aux_sym_3382.add {ι : Type} {x y : ι → ℂ} (hx : aux_sym_3382 x) (hy : aux_sym_3382 y) : aux_sym_3382 (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (aux_sym_5266 (Dvd.intro _ rfl) h) (aux_sym_5266 (Dvd.intro_left _ rfl) h')⟩
theorem of_complex_lem_716 {ι : Type} {y : ι → ℂ} (h : y ∈ aux_sym_1357 ι) : aux_sym_3382 y := ⟨1, one_pos, by simpa using h⟩
theorem aux_sym_3382.aux_decl_448 {ι : Type} {y : ι → ℂ} (h : aux_sym_3382 y) {D : ℕ} (hD : 0 < D) : aux_sym_3382 ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem aux_sym_3382.mul {y : ι → ℂ} (h : aux_sym_3382 y) (X : Matrix ι ι ℤ) : aux_sym_3382 (aux_sym_9701 X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, mem_of_matrix_complex_lem_14 X h⟩
theorem aux_lem_20546 {ι : Type} (r : ι → ℝ) : aux_sym_5734 (aux_decl_24 r) := fun i => by simp [aux_decl_24]
theorem aux_sym_5734.eq {ι : Type} {y : ι → ℂ} (h : aux_sym_5734 y) : y = aux_decl_24 fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [aux_decl_24, h i]
omit [DecidableEq ι] in
theorem complex_lem_117 (q : ι → ℚ) : aux_sym_3382 (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [aux_eq_lem_4516] using hn i⟩
omit [DecidableEq ι] in
theorem of_complex_lem_91 {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, aux_sym_3382 y → P y) {y : ι → ℂ} (hy : aux_sym_5734 y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (aux_decl_24 r)) _ (hP.preimage (f := aux_decl_24) (by unfold aux_decl_24; fun_prop)) fun q => ?_
  convert h _ (complex_lem_117 q) using 1
  ext i; simp [aux_decl_24]

def aux_sym_165 (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ aux_sym_9701 Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem aux_eq_lem_9143 : aux_sym_165 Ω (x + y) z = aux_sym_165 Ω x z + aux_sym_165 Ω y z := by simp [aux_sym_165]
theorem aux_eq_lem_13934 : aux_sym_165 Ω x (y + z) = aux_sym_165 Ω x y + aux_sym_165 Ω x z := by simp [aux_sym_165, mulVec_add]
theorem aux_eq_lem_3684 : aux_sym_165 Ω (c • x) y = c * aux_sym_165 Ω x y := by simp [aux_sym_165]
theorem aux_eq_lem_3091 : aux_sym_165 Ω x (c • y) = c * aux_sym_165 Ω x y := by simp [aux_sym_165, mulVec_smul]
theorem aux_eq_zero_lem_1988 : aux_sym_165 Ω 0 y = 0 := by simp [aux_sym_165]
theorem aux_lem_22036 : aux_sym_165 Ω x 0 = 0 := by simp [aux_sym_165]
theorem eq_of_matrix_complex_lem_173 (a : Matrix ι ι ℂ) : aux_sym_165 Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * aux_sym_9701 Ω * a) *ᵥ y := by
  unfold aux_sym_165; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem eq_of_matrix_complex_lem_115 (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ aux_sym_1357 ι) (hy : y ∈ aux_sym_1357 ι) : ∃ n : ℤ, aux_sym_165 Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := mem_of_matrix_complex_lem_13 Ω hy
  exact ⟨m ⬝ᵥ m', by unfold aux_sym_165; rw [← h]; simp [dotProduct, aux_eq_lem_4516]⟩
theorem eq_zero_of_matrix_complex_lem_14 (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : aux_sym_5734 x) (hy : aux_sym_5734 y) : (aux_sym_165 Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, aux_sym_165, ← aux_eq_lem_13068, eq_of_matrix_lem_619]; simp [dotProduct, aux_decl_24]
structure AuxNs781 (Ω : Matrix ι ι ℤ) : Prop where
  aux_sym_3752 : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem AuxNs781.aux_lem_290 {Ω : Matrix ι ι ℤ} (h : AuxNs781 Ω) (x y : ι → ℂ) : aux_sym_165 Ω x y + aux_sym_165 Ω y x = 0 := by
  unfold aux_sym_165
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← eq_of_matrix_lem_410, h.aux_sym_3752, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem AuxNs781.aux_decl_343 {Ω : Matrix ι ι ℤ} (h : AuxNs781 Ω) (x y : ι → ℂ) : aux_sym_165 Ω x (aux_sym_9701 (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold aux_sym_165; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def aux_sym_10343 {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem aux_sym_10343.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : aux_sym_10343 f) (h' : aux_sym_10343 f') : aux_sym_10343 (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem aux_sym_10343.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : aux_sym_10343 f) (h' : aux_sym_10343 f') : aux_sym_10343 (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem complex_lem_36 {ι : Type} (c : ℂ) : aux_sym_10343 (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem aux_sym_10343.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : aux_sym_10343 f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    aux_sym_10343 fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem of_complex_lem_133 {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : aux_sym_10343 fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem of_matrix_complex_lem_70 (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : aux_sym_10343 fun y => ex (-aux_sym_165 Ω x y / 2) := by
  convert of_complex_lem_133 (x ᵥ* aux_sym_9701 Ω) (-1 / 2) using 3
  rw [aux_sym_165, dotProduct_mulVec]; ring
theorem aux_lem_1866 {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem aux_sym_10343.aux_eq_zero_lem_1588 {ι : Type} {f : (ι → ℂ) → ℂ} (h : aux_sym_10343 f) (h0 : ∀ y, aux_sym_5734 y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := aux_lem_1866 (h.2 (aux_decl_24 fun i => (y i).re) (aux_decl_24 fun i => (y i).im)) (fun x => h0 _ fun i => by simp [aux_decl_24]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [aux_decl_24]
omit [DecidableEq ι] in
theorem aux_sym_10343.aux_lem_537 {f f' : (ι → ℂ) → ℂ} (h : aux_sym_10343 f) (h' : aux_sym_10343 f') (h0 : ∀ y, aux_sym_3382 y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((complex_lem_36 (-1)).mul h')).aux_eq_zero_lem_1588 (fun y hy => by
    have : f y = f' y := of_complex_lem_91 (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-aux_sym_165 Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem eq_of_matrix_complex_lem (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-aux_sym_165 Ω x y / 2) * f (y + x) := rfl
theorem eq_of_matrix_complex_lem_135 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [eq_of_matrix_complex_lem, aux_eq_zero_lem_1988, aux_eq_lem_5043]
theorem eq_of_matrix_complex_lem_171 {Ω : Matrix ι ι ℤ} (h : AuxNs781 Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (aux_sym_165 Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [eq_of_matrix_complex_lem, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← aux_lem_32162, add_assoc, aux_eq_lem_9143, aux_eq_lem_13934]
  congr 2; linear_combination (-1 / 2) * h.aux_lem_290 x x'
theorem ne_zero_of_matrix_complex_lem_9 {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [eq_of_matrix_complex_lem, aux_ne_zero_lem_866] using this
def aux_sym_34 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-aux_sym_165 Ω v y / 2) * f y
def aux_decl_241 (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | aux_sym_10343 f ∧ ∀ v, aux_sym_267 J *ᵥ v = I • v → aux_sym_34 Ω f v}
  zero_mem' := ⟨complex_lem_36 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v aux_sym_6589 y => by simp [h.2 v aux_sym_6589 y, h'.2 v aux_sym_6589 y, mul_add]⟩
  smul_mem' c f h := ⟨(complex_lem_36 c).mul h.1, fun v aux_sym_6589 y => by simp [h.2 v aux_sym_6589 y, mul_left_comm]⟩
theorem mem_of_matrix_complex_lem_19 {Ω : Matrix ι ι ℤ} (h : AuxNs781 Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ aux_decl_241 Ω J) (x : ι → ℂ) :
    L Ω x f ∈ aux_decl_241 Ω J := by
  refine ⟨(of_matrix_complex_lem_70 Ω x).mul (hf.1.comp LinearMap.id x), fun v aux_sym_6589 y => ?_⟩
  rw [eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, add_right_comm, hf.2 v aux_sym_6589]
  simp only [← mul_assoc, ← aux_lem_32162, aux_eq_lem_13934]
  congr 2; linear_combination (-1 / 2) * h.aux_lem_290 x v
theorem mem_of_matrix_complex_lem_15 {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * aux_sym_9701 Ω * a = aux_sym_9701 Ω)
    (aux_sym_5952 : a * aux_sym_267 J = aux_sym_267 J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ aux_decl_241 Ω J') : (fun y => f (a *ᵥ y)) ∈ aux_decl_241 Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v aux_sym_6589 y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← aux_sym_5952, ← mulVec_mulVec, aux_sym_6589, mulVec_smul]) (a *ᵥ y)
  rw [eq_of_matrix_complex_lem_173, ha] at this
  simpa [mulVec_add, aux_sym_165] using this
theorem eq_of_matrix_complex_lem_94 {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * aux_sym_9701 Ω * a = aux_sym_9701 Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, eq_of_matrix_complex_lem_173, ha, mulVec_add]; rfl
theorem aux_sym_105 {Ω : Matrix ι ι ℤ} (h : AuxNs781 Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (aux_sym_6589 : ∀ c : ℂ, aux_sym_34 Ω f (c • v)) (hw : aux_sym_34 Ω f w) : aux_sym_165 Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * aux_sym_165 Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, aux_sym_6589 c, aux_sym_6589 c, hw, ← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162] at h1
  obtain ⟨n, hn⟩ := aux_eq_lem_10596 (mul_right_cancel₀ hy h1)
  simp only [aux_eq_lem_13934, aux_eq_lem_3684, aux_eq_lem_3091] at hn
  have h2 : c * aux_sym_165 Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.aux_lem_290 v w
  have := Int.cast_injective h3
  omega

end aux_sym_9078.AuxNs6879
