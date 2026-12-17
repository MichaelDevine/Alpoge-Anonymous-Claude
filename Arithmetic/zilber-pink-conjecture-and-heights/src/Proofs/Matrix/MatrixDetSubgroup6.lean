import Proofs.Matrix.MatrixDetSubmodule42

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open AuxStruct23 (aux_sym_304)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {B₀ : aux_sym_2504 D.L D.y₀}

theorem aux_lem_769 (h : aux_sym_8690 D l r τ B q) {B' : ℕ} (k : B ≤ B') : aux_sym_8690 D l r τ B' q := by
  obtain ⟨⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩, b, ⟨ζ, Z, c1, c2, aux_sym_10146⟩, d⟩ := h
  exact ⟨⟨a1, a2, a3.imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, fun i => (aux_sym_6438 i).imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, aux_sym_6135⟩, b,
    ⟨ζ, Z, c1, fun A a => ⟨(c2 A a).1.trans (Nat.cast_le.2 k), (c2 A a).2⟩, aux_sym_10146⟩, fun y hy v f => ⟨(d y hy v f).1, fun e =>
      ((d y hy v f).2 e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (aux_le_lem_5219 hy.1 v))⟩⟩
theorem complex_eq_lem_232 : aux_sym_10798 (J (Fin g) ℤ) = J (Fin g) ℂ := Matrix.map_J _ (Int.castRingHom ℂ)
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem eq_of_matrix_lem_224 (A : Matrix ι ι ℤ) : (aux_sym_10798 A)ᴴ = (aux_sym_10798 A)ᵀ := Matrix.ext fun i j => map_intCast (starRingEnd ℂ) (A j i)
theorem aux_sym_8819 {K M : Matrix ι ι ℂ} (e : Mᴴ * K * M = K) {F F' G G' : Matrix ι d ℂ} {u u' : Matrix d d ℂ} (a : M * F = F' * u)
    (b : M * G = G' * u') : (G'ᴴ * K * F').det * u.det * star u'.det = (Gᴴ * K * F).det := by
  rw [← det_conjTranspose, ← det_mul, mul_comm, ← det_mul, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← Matrix.mul_assoc u'ᴴ,
    ← conjTranspose_mul, ← b, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc Gᴴ, e]
theorem of_matrix_complex_lem_47 {H : Matrix ι ι ℂ} (h : aux_sym_10343 aux_decl_411.toSubring H) : aux_sym_10343 aux_decl_411.toSubring (complexDef_523 H) :=
  fun i j => mul_mem (aux_decl_411.inv_mem (ofNat_mem aux_decl_411 2)) (sub_mem (h.mul h i j) (h i j))
theorem det_mem_of_matrix_complex_lem {H : Matrix ι ι ℂ} (h : aux_sym_10343 aux_decl_411.toSubring H) (M : Matrix ι ι ℤ) : (complexDef_523 H * aux_sym_10798 M * complexDef_523 H + (1 - complexDef_523 H)).det ∈ aux_decl_411 :=
  aux_sym_10343.det (S := aux_decl_411.toSubring) fun i j => add_mem (((of_matrix_complex_lem_47 h).mul (of_matrix_subring_lem _ M)).mul (of_matrix_complex_lem_47 h) i j)
    (sub_mem (map_one (aux_sym_10798 (ι := ι)) ▸ of_matrix_subring_lem _ 1 i j) (of_matrix_complex_lem_47 h i j))
end

section
variable (h : aux_sym_8690 D l r τ B q) (hB : AuxNs564 D.L D.y₀ D.y₀ B₀) {𝒥 : aux_sym_3583 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : aux_sym_7951 l τ B₀ p b 𝒥 C)
  (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l))
include hB
theorem aux_sym_3577 {γ : aux_sym_5527 D.n} (a : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) : ∃ u : Matrix (Fin (W.aux_decl_190 D)) (Fin (W.aux_decl_190 D)) ℂ,
    aux_sym_10798 γ.1 * aux_sym_304 D B₀ x = aux_sym_304 D B₀ (aux_sym_47 γ x) * u ∧ u.det = D.aux_sym_9256 (aux_sym_364 D γ) x :=
  matrix_det_eq_lem_80 hB hx (aux_sym_10665.P.aux_eq_lem_10405 (aux_decl_416 a)).1 ((aux_sym_10665.P.aux_eq_lem_10405 (aux_decl_416 a)).2.2 x hx)
theorem det_complex_eq_lem_6 {γ : aux_sym_5527 D.n} (a : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : ((aux_sym_304 D B₀ (aux_sym_47 γ y))ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ (aux_sym_47 γ x)).det *
    D.aux_sym_9256 (aux_sym_364 D γ) x * star (D.aux_sym_9256 (aux_sym_364 D γ) y) = ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ x).det := by
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_sym_3577 hB a hx
  obtain ⟨u', h_step_10051, h_step_19389⟩ := aux_sym_3577 hB a hy
  rw [← aux_sym_8753, ← h_step_19389]
  exact aux_sym_8819 (by rw [eq_of_matrix_lem_224]; exact aux_eq_lem_15457 (aux_decl_416 a)) u1 h_step_10051
theorem aux_sym_8001 {γ : aux_sym_5527 D.n} (a : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) : D.aux_sym_9256 (aux_sym_364 D γ) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((det_complex_eq_lem_6 hB a hx hx).trans_ne (det_complex_ne_zero_lem_4 hB hx).1))
omit hB in
theorem aux_lem_27881 (a : aux_sym_7730 h 3) (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_sym_10798 a.1.2.1 * aux_sym_1179 (τ x) = aux_sym_1179 (τ (aux_sym_47 a.1.1 x)) * aux_sym_9078.den a.1.2.1 (τ x) := by
  rw [a.2.2.2.2 x hx, aux_eq_lem_16057 _ (aux_sym_178 h hx)]
include P hy
theorem aux_sym_4076 : ∃ φ : aux_sym_7730 h 3 →* ℂ, ∀ a, φ a * star (φ a) = 1 ∧ ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l),
    𝒥 (aux_sym_47 a.1.1 x) * (aux_sym_9078.den a.1.2.1 (τ x)).det ^ b = φ a * (D.aux_sym_9256 (aux_sym_364 D a.1.1) x ^ p * 𝒥 x) := by
  have fx : ∀ a : aux_sym_7730 h 3, ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_47 a.1.1 x ∈ aux_sym_4831 D (aux_sym_1372 l) := fun a x => aux_mem_lem_172 a.2.1 a.2.2.2.1
  have aux_sym_3336 : ∀ a : aux_sym_7730 h 3, ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), D.aux_sym_9256 (aux_sym_364 D a.1.1) x ^ p * 𝒥 x ≠ 0 := fun a x hx =>
    mul_ne_zero (pow_ne_zero _ (aux_sym_8001 hB a.2.1 hx.1)) (P.2 x hx).1
  obtain ⟨χ, c0⟩ : ∃ χ : aux_sym_7730 h 3 → aux_sym_3583 D.n ℝ → ℂ, ∀ a, ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l),
      𝒥 (aux_sym_47 a.1.1 x) * (aux_sym_9078.den a.1.2.1 (τ x)).det ^ b = χ a x * (D.aux_sym_9256 (aux_sym_364 D a.1.1) x ^ p * 𝒥 x) :=
    ⟨fun a x => 𝒥 (aux_sym_47 a.1.1 x) * (aux_sym_9078.den a.1.2.1 (τ x)).det ^ b / (D.aux_sym_9256 (aux_sym_364 D a.1.1) x ^ p * 𝒥 x),
      fun a x hx => (div_mul_cancel₀ _ (aux_sym_3336 a x hx)).symm⟩
  have c1 : ∀ a, ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), χ a x * star (χ a y) = 1 := fun a x hx => by
    have aux_sym_5555 := aux_sym_8819 (K := J (Fin g) ℂ) (by
      rw [eq_of_matrix_lem_224, ← aux_sym_9078.AuxNs6879.eq_of_matrix_lem_410, ← complex_eq_lem_232, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 a.1.2.2]) (aux_lem_27881 h a hx) (aux_lem_27881 h a hy)
    have e1 := (P.2 _ (fx a x hx)).2 _ (fx a y hy)
    have e2 := (P.2 x hx).2 y hy
    have aux_sym_7858 := congrArg star (c0 a y hy)
    have aux_sym_755 := det_ne_zero_lem_38 h hx hy
    rw [(aux_sym_2376 (aux_sym_178 h hy).1).1, (aux_sym_2376 (aux_sym_178 h (fx a y hy)).1).1] at aux_sym_5555
    rw [← aux_lem_28021] at aux_sym_755
    simp only [star_mul', star_pow] at aux_sym_7858
    refine mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b aux_sym_755)) ?_
    nth_rw 1 [← e2]
    rw [← aux_sym_5555, ← det_complex_eq_lem_6 hB a.2.1 hx.1 hy.1]
    linear_combination (aux_sym_9078.den a.1.2.1 (τ x)).det ^ b * star (aux_sym_9078.den a.1.2.1 (τ y)).det ^ b * e1 -
      ((aux_sym_304 D B₀ (aux_sym_47 a.1.1 y))ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ (aux_sym_47 a.1.1 x)).det ^ p * (star (𝒥 (aux_sym_47 a.1.1 y)) *
        star (aux_sym_9078.den a.1.2.1 (τ y)).det ^ b * c0 a x hx + χ a x * (D.aux_sym_9256 (aux_sym_364 D a.1.1) x ^ p * 𝒥 x) * aux_sym_7858)
  have c2 : ∀ a, ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), χ a x = χ a y := fun a x hx =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (c1 a y hy)) ((c1 a x hx).trans (c1 a y hy).symm)
  have aux_sym_10146 : ∀ a a', χ (a * a') y = χ a y * χ a' y := fun a a' => mul_right_cancel₀ (aux_sym_3336 (a * a') y hy) (by
    rw [← c0 _ y hy, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, aux_sym_6825, (((aux_lem_15994 g).2.1 a'.1.2).2 _ (aux_sym_178 h hy)).2,
      ← a'.2.2.2.2 y hy, show aux_sym_364 D (a.1.1 * a'.1.1) = aux_sym_364 D a.1.1 * aux_sym_364 D a'.1.1 from aux_eq_lem_4990 _ _, aux_sym_10665.P.aux_eq_lem_16433 aux_lem_6194 aux_lem_11768 hy.1
        (aux_sym_10665.P.aux_eq_lem_10405 (aux_decl_416 a'.2.1)).1 ((aux_sym_10665.P.aux_eq_lem_10405 (aux_decl_416 a'.2.1)).2.2 y hy.1), det_mul, ← c2 a _ (fx a' y hy)]
    linear_combination (aux_sym_9078.den a'.1.2.1 (τ y)).det ^ b * c0 a _ (fx a' y hy) +
      χ a (aux_sym_47 a'.1.1 y) * D.aux_sym_9256 (aux_sym_364 D a.1.1) (aux_sym_47 a'.1.1 y) ^ p * c0 a' y hy)
  exact ⟨⟨⟨fun a => χ a y, mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (c1 1 y hy)) (by rw [← aux_sym_10146, one_mul, one_mul])⟩, aux_sym_10146⟩,
    fun a => ⟨c1 a y hy, fun x hx => (c0 a x hx).trans (congrArg (· * _) (c2 a x hx))⟩⟩
theorem aux_decl_23 (s1 : aux_sym_10343 aux_decl_411.toSubring (aux_decl_427 D.L (aux_sym_135 y))) (s2 : aux_sym_10343 aux_decl_411.toSubring (I • aux_sym_267 (aux_sym_822 (τ y)))) (a : aux_sym_7730 h 3)
    (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) : 𝒥 (aux_sym_47 a.1.1 x) * (aux_sym_9078.den a.1.2.1 (τ x)).det ^ b = D.aux_sym_9256 (aux_sym_364 D a.1.1) x ^ p * 𝒥 x := by
  obtain ⟨φ, c⟩ := aux_sym_4076 h hB P hy
  have g2 := det_ne_zero_lem_6 (aux_sym_178 h hy)
  rw [← aux_lem_28021] at g2
  have p1 := (aux_eq_lem_15987 D y).symm.trans (det_complex_ne_zero_lem_4 hB hy.1).2
  have p2 := aux_eq_lem_10098 (aux_sym_178 h hy)
  generalize aux_decl_427 D.L (aux_sym_135 y) = H, I • aux_sym_267 (aux_sym_822 (τ y)) = H' at s1 s2 p1 p2
  have aux_sym_10046 : ∀ a : aux_sym_7730 h 3, φ a * (complexDef_523 H * aux_sym_10798 a.1.1.1 * complexDef_523 H + (1 - complexDef_523 H)).det ^ p = (complexDef_523 H' * aux_sym_10798 a.1.2.1 * complexDef_523 H' + (1 - complexDef_523 H')).det ^ b ∧
      (complexDef_523 H' * aux_sym_10798 a.1.2.1 * complexDef_523 H' + (1 - complexDef_523 H')).det ^ b ≠ 0 := fun a => by
    obtain ⟨u, u1, aux_sym_8753⟩ := aux_sym_3577 hB a.2.1 hy.1
    have f := aux_mem_lem_172 a.2.1 a.2.2.2.1 hy
    have e1 := det_eq_of_matrix_complex_lem_25 (det_complex_ne_zero_lem_4 hB hy.1).1 p1 (aux_sym_10798 a.1.1.1)
    have e2 := det_eq_of_matrix_complex_lem_25 g2 p2 (aux_sym_10798 a.1.2.1)
    have aux_sym_7858 := det_ne_zero_lem_38 h f hy
    rw [← aux_lem_28021] at aux_sym_7858
    rw [u1, ← Matrix.mul_assoc _ _ u, det_mul _ u, aux_sym_8753] at e1
    rw [aux_lem_27881 h a hy, ← Matrix.mul_assoc (aux_sym_9036 _), det_mul] at e2
    refine ⟨mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b g2)) ?_, pow_ne_zero _ (left_ne_zero_of_mul (e2.trans_ne
      (mul_ne_zero aux_sym_7858 (((aux_lem_15994 g).2.1 _).2 _ (aux_sym_178 h hy)).1)))⟩
    nth_rw 1 [← (P.2 y hy).2 y hy]
    rw [mul_left_comm _ C, ← mul_pow, e2, mul_mul_mul_comm, ← mul_pow, e1]
    linear_combination (aux_sym_9078.den a.1.2.1 (τ y)).det ^ b * (P.2 _ f).2 y hy -
      star (𝒥 y) * ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ (aux_sym_47 a.1.1 y)).det ^ p * (c a).2 y hy
  have u0 := fun a => right_ne_zero_of_mul ((aux_sym_10046 a).1.trans_ne (aux_sym_10046 a).2)
  have g1 := pow_mem (det_mem_of_matrix_complex_lem_2 (A := fun m : ℤ => aux_sym_10798 (a ^ m).1.1.1) (complex_mem_of_matrix_lem_2 ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp
    (aux_sym_7730 h 3).subtype)) (γ := a) (((aux_lem_8125 D 3).1 _).1 a.2.1).2) (complexDef_523 H) (complexDef_523 H) (1 - complexDef_523 H)) p
  have aux_sym_8244 := pow_mem (det_mem_of_matrix_complex_lem_2 (A := fun m : ℤ => aux_sym_10798 (a ^ m).1.2.1) (complex_mem_of_matrix_lem_2 ((Submonoid.subtype _).comp ((MonoidHom.snd _ _).comp
    (aux_sym_7730 h 3).subtype)) (γ := a) a.2.2.1) (complexDef_523 H') (complexDef_523 H') (1 - complexDef_523 H')) b
  have i := aux_sym_2757 (left_ne_zero_of_mul_eq_one (c a).1) (Function.ne_iff.2 ⟨0, u0 (a ^ (0 : ℤ))⟩) g1 (Set.mem_of_eq_of_mem
    (funext fun m => (congrArg (· * _) (map_zpow φ a m).symm).trans (aux_sym_10046 (a ^ m)).1) aux_sym_8244)
  have z : φ a ∈ aux_decl_411 := Set.mem_of_eq_of_mem (eq_div_of_mul_eq (u0 a) (aux_sym_10046 a).1)
    (aux_decl_411.div_mem (pow_mem (det_mem_of_matrix_complex_lem s2 _) b) (pow_mem (det_mem_of_matrix_complex_lem s1 _) p))
  have := small i fun σ => by
    have := norm_eq_of_ring_hom_complex_lem_3 z σ
    rw [(c a).1, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div, Complex.norm_ofNat, div_lt_one three_pos]
    linarith [norm_sub_le (σ (φ a)) 1, norm_one (α := ℂ)]
  rw [(c a).2 x hx, sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right three_ne_zero), one_mul]
end

theorem aux_sym_8848 (k : aux_sym_8323) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (nu : AuxNs1720) (aux_sym_4711 : auxDef_4082) (aux_sym_7392 : auxDef_961) (sp : submoduleRingHomComplexDef_3) (aux_sym_5344 : auxDef_5048) (aux_sym_3546 : auxDef_11465) : aux_sym_6529.detNormDef_4 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, aux_sym_5811 h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 aux_sym_10146 x hx => ?_⟩
    replace h := aux_lem_769 h (Nat.le_add_right B (aux_sym_9261 D.L ℤ).det.natAbs)
    have aux_sym_5336 : |(aux_sym_9261 D.L ℤ).det| ≤ (B + (aux_sym_9261 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := aux_sym_10665.P.aux_sym_288 (D := D)
    obtain ⟨C', P⟩ := exists_of_det_norm_lem h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (aux_sym_5615 aux_sym_5344 aux_sym_3546 n g q).choose_spec D l r τ _ n1 s1 aux_sym_5336 h x hx
    obtain ⟨_, _, _, -, t⟩ := (aux_sym_6591 aux_sym_3555 nu aux_sym_4711 aux_sym_7392 sp n g q).choose_spec D l r τ _ n1 s1 aux_sym_5336 h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact aux_decl_23 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, aux_sym_10146⟩ hx⟩

end aux_sym_6671.aux_sym_10278.R
