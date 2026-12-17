import Proofs.Topology.ComplexTendstoEventually5
import Proofs.Matrix.MatrixDetFinrankLt
import Proofs.Matrix.MatrixSubgroupSubmonoidEq
import Proofs.Matrix.MatrixDetComplex13
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs383.aux_sym_4958
open Matrix Complex aux_sym_9078 AuxNs383.aux_sym_2533 Filter Topology Metric
variable {g : ℕ}

instance mvpolyMatrixSumDef_6 (g : ℕ) : MulAction (aux_sym_5458 g) (aux_sym_5808 g) where
  smul γ τ := ⟨aux_sym_47 γ.1 τ.1, aux_sym_9938 γ τ.2⟩
  one_smul _ := Subtype.ext aux_sym_324
  mul_smul a b τ := Subtype.ext (aux_sym_10662 a b τ.2)
def aux_decl_212 (τ σ : aux_sym_3628 g) : ℂ := (-I • (τ - aux_sym_2528 σ)).det
def aux_sym_6 (τ : aux_sym_3628 g) : ℝ := √(2 ^ g * (τ.map im).det)
def aux_sym_53 (τ : aux_sym_3628 g) : AuxNs196 g ℂ := fromCols (aux_sym_1179 τ) (aux_sym_1179 (aux_sym_2528 τ))
theorem aux_lt_lem_31 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : 0 < aux_sym_6 τ ∧ aux_sym_6 τ * aux_sym_6 τ = 2 ^ g * (τ.map im).det :=
  have p : 0 < 2 ^ g * (τ.map im).det := mul_pos (by positivity) h.2.det_pos
  ⟨Real.sqrt_pos.2 p, Real.mul_self_sqrt p.le⟩
theorem aux_eq_lem_10127 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_decl_212 τ τ = (aux_sym_6 τ * aux_sym_6 τ : ℝ) := by
  have e : -I • (τ - aux_sym_2528 τ) = ofRealHom.mapMatrix ((2 : ℝ) • τ.map im) := by
    ext i j
    apply Complex.ext <;> simp [aux_sym_2528, two_mul]
  rw [aux_decl_212, e, ← RingHom.map_det, det_smul, Fintype.card_fin, (aux_lt_lem_31 h).2]
  rfl
theorem aux_sym_352 {a b : aux_sym_3628 g} {s t : ℂ} {A B : AuxNs196 g ℂ} (ha : A * aux_sym_1179 a = s • aux_sym_1179 a) (hb : B * aux_sym_1179 b = t • aux_sym_1179 b)
    (hA : (J (Fin g) ℂ * A)ᵀ = J (Fin g) ℂ * A) (h : aᵀ = a) :
    (aux_sym_1179 a)ᵀ * ((2 : ℂ)⁻¹ • (-(J (Fin g) ℂ * B) + -(J (Fin g) ℂ * A))) * aux_sym_1179 b = (2⁻¹ * (s - t)) • (b - a) := by
  have e : (aux_sym_1179 a)ᵀ * (J (Fin g) ℂ * aux_sym_1179 b) = b - a := by
    simp [aux_sym_1179, J, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, h, sub_eq_neg_add]
  have e1 : (aux_sym_1179 a)ᵀ * (J (Fin g) ℂ * A) = -(s • ((aux_sym_1179 a)ᵀ * J (Fin g) ℂ)) := by
    rw [← hA, ← transpose_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, e1]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, e]
  module
theorem complex_eq_lem_387 (τ : aux_sym_3628 g) : (aux_sym_1179 τ).map (starRingEnd ℂ) = aux_sym_1179 (aux_sym_2528 τ) := by
  ext (i | i) j <;> simp [aux_sym_1179, aux_sym_2528, one_apply, apply_ite (starRingEnd ℂ)]
theorem aux_eq_lem_9094 (τ : aux_sym_3628 g) : aux_sym_2528 (aux_sym_2528 τ) = τ := Matrix.ext fun _ _ => Complex.conj_conj _
theorem aux_eq_lem_1074 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : toC (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ ∧
    toC (aux_sym_822 τ) * aux_sym_1179 (aux_sym_2528 τ) = -I • aux_sym_1179 (aux_sym_2528 τ) ∧ toC (aux_sym_9137 τ) = -(J (Fin g) ℂ * toC (aux_sym_822 τ)) ∧
    (J (Fin g) ℂ * toC (aux_sym_822 τ))ᵀ = J (Fin g) ℂ * toC (aux_sym_822 τ) := by
  obtain ⟨-, -, h1, -, h2⟩ := (aux_lem_18853 g).1 τ h
  have e : toC (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ := (h2 _).2 rfl
  have aux_sym_5952 : (J (Fin g) ℝ).map ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  have aux_sym_7858 : toC (aux_sym_9137 τ) = -(J (Fin g) ℂ * toC (aux_sym_822 τ)) := by
    rw [← aux_sym_5952]
    exact (Matrix.map_neg _ (map_neg ofRealHom) _).trans (congrArg Neg.neg (Matrix.map_mul (f := ofRealHom)))
  refine ⟨e, ?_, aux_sym_7858, neg_injective ?_⟩
  · have := congrArg (·.map (starRingEnd ℂ)) e
    simp only [Matrix.map_mul] at this
    rw [show (toC (aux_sym_822 τ)).map (starRingEnd ℂ) = toC (aux_sym_822 τ) from Matrix.ext fun _ _ => conj_ofReal _, complex_eq_lem_387] at this
    rw [this, ← complex_eq_lem_387]
    ext i j
    simp
  · rw [← transpose_neg, ← aux_sym_7858]
    exact congrArg toC (show (aux_sym_9137 τ)ᵀ = aux_sym_9137 τ from h1.1.eq)
theorem det_norm_eq_lem_5 {τ σ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : σ ∈ aux_sym_5808 g) :
    ‖(aux_sym_53 σ).det‖ * |aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 σ)| * ‖(aux_sym_53 τ).det‖ = ‖aux_decl_212 τ σ‖ * ‖aux_decl_212 τ σ‖ := by
  obtain ⟨a1, a2, a3, -⟩ := aux_eq_lem_1074 h
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_eq_lem_1074 h'
  have s1 : σᵀ = σ := h'.1
  have s2 : (aux_sym_2528 σ)ᵀ = aux_sym_2528 σ := h'.1.map _
  have e0 : ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (aux_sym_9137 τ + aux_sym_9137 σ)) = (2 : ℂ)⁻¹ • (toC (aux_sym_9137 τ) + toC (aux_sym_9137 σ)) := by
    ext i j
    simp [toC, mul_add]
  have e1 : (starRingEnd ℂ).mapMatrix (aux_sym_53 σ) = fromCols (aux_sym_1179 (aux_sym_2528 σ)) (aux_sym_1179 σ) := by
    rw [RingHom.mapMatrix_apply, aux_sym_53, fromCols_map, complex_eq_lem_387, complex_eq_lem_387, aux_eq_lem_9094]
  have e2 : ((starRingEnd ℂ).mapMatrix (aux_sym_53 σ))ᵀ * ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (aux_sym_9137 τ + aux_sym_9137 σ)) * aux_sym_53 τ =
      fromBlocks (-I • (τ - aux_sym_2528 σ)) 0 0 ((starRingEnd ℂ).mapMatrix (-I • (τ - aux_sym_2528 σ))) := by
    rw [e0, e1, a3, aux_sym_5404, aux_sym_53, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, aux_sym_352 aux_sym_6691 a1 aux_sym_9087 s2, aux_sym_352 aux_sym_6691 a2 aux_sym_9087 s2,
      aux_sym_352 aux_sym_8407 a1 aux_sym_9087 s1, aux_sym_352 aux_sym_8407 a2 aux_sym_9087 s1, sub_self, sub_self, mul_zero, zero_smul, zero_smul,
      show 2⁻¹ * (-I - I) = -I by ring, show 2⁻¹ * (I - -I) = I by ring]
    congr 1
    ext i j
    simp [aux_sym_2528]
  have aux_sym_7858 := congrArg (fun A => ‖A.det‖) e2
  simp only [det_mul, det_transpose, ← RingHom.map_det, det_fromBlocks_zero₂₁, norm_mul, Complex.norm_conj] at aux_sym_7858
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact aux_sym_7858
theorem card_le_lem_362 {τ σ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : σ ∈ aux_sym_5808 g) : 1 ≤ aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 σ) ∧
    (aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 σ) ≤ 1 → aux_sym_9137 τ = aux_sym_9137 σ) ∧ (∀ v, v ⬝ᵥ aux_sym_9137 σ *ᵥ v ≤ 4 * aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 σ) ^ 2 * (v ⬝ᵥ aux_sym_9137 τ *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ aux_sym_9137 σ *ᵥ v ≤ κ * (v ⬝ᵥ aux_sym_9137 τ *ᵥ v)) → aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 σ) ≤ κ ^ Fintype.card (aux_sym_6975 g) :=
  aux_sym_4684 ((aux_lem_18853 g).1 τ h).2.2.1 ((aux_lem_18853 g).1 σ h').2.2.1 ((aux_lem_18853 g).1 τ h).2.2.2.1 ((aux_lem_18853 g).1 σ h').2.2.2.1
abbrev aux_sym_2058 (x y : aux_sym_5808 g) : ℝ := aux_sym_7793 (fun x y : aux_sym_5808 g => aux_decl_212 x.1 y.1) (fun x => aux_sym_6 x.1) x y
theorem aux_le_lem_3528 (x y : aux_sym_5808 g) : aux_sym_2058 x y ^ 2 = aux_sym_687 (aux_sym_9137 x.1) (aux_sym_9137 y.1) ∧ 1 ≤ aux_sym_2058 x y := by
  have f : ∀ τ ∈ aux_sym_5808 g, ‖(aux_sym_53 τ).det‖ = aux_sym_6 τ * aux_sym_6 τ := fun τ h => by
    have e := det_norm_eq_lem_5 h h
    rw [aux_sym_687, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, ((aux_lem_18853 g).1 τ h).2.2.2.1, abs_one, mul_one, aux_eq_lem_10127 h,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)] at e
    exact (mul_self_inj (norm_nonneg _) (mul_self_nonneg _)).1 e
  have e := det_norm_eq_lem_5 x.2 y.2
  have p := (aux_lt_lem_31 x.2).1
  have q := (aux_lt_lem_31 y.2).1
  have d := (card_le_lem_362 x.2 y.2).1
  rw [f _ x.2, f _ y.2, abs_of_nonneg (zero_le_one.trans d)] at e
  have e2 : aux_sym_2058 x y ^ 2 = aux_sym_687 (aux_sym_9137 x.1) (aux_sym_9137 y.1) := by
    rw [aux_sym_2058, aux_sym_7793, div_pow, div_eq_iff (by positivity), sq, ← e]
    ring
  exact ⟨e2, (one_le_sq_iff₀ (div_nonneg (norm_nonneg _) (mul_pos p q).le)).1 (d.trans_eq e2.symm)⟩
theorem aux_eq_lem_13167 (γ : aux_sym_5458 g) : Function.Surjective (toR (aux_sym_345 γ.1)).mulVec ∧ ∀ τ ∈ aux_sym_5808 g, ∀ v,
    (toR (aux_sym_345 γ.1) *ᵥ v) ⬝ᵥ aux_sym_9137 (aux_sym_47 γ.1 τ) *ᵥ (toR (aux_sym_345 γ.1) *ᵥ v) = v ⬝ᵥ aux_sym_9137 τ *ᵥ v := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  have aux_sym_5952 : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have e := congrArg (·.map (Rat.castHom ℝ)) (SymplecticGroup.mem_iff'.1 (h2 γ).1)
  simp only [Matrix.map_mul, aux_sym_5952] at e
  replace e : (toR (aux_sym_345 γ.1))ᵀ * J (Fin g) ℝ * toR (aux_sym_345 γ.1) = J (Fin g) ℝ := e
  have u := SymplecticGroup.symplectic_det (SymplecticGroup.mem_iff'.2 e)
  refine ⟨fun v => ⟨(toR (aux_sym_345 γ.1))⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩, fun τ h v => ?_⟩
  rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, aux_sym_9137, aux_sym_9137, h1,
    ((h4 _ (h2 γ).1).2 τ h).2.1]
  conv_rhs => rw [← e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one]

def detNormDef_3 (g : ℕ) : Prop := ∀ γ : aux_sym_5458 g, ∀ τ ∈ aux_sym_5808 g,
  ‖(den γ.1 τ).det‖ ^ 2 * ((aux_sym_47 γ.1 τ).map im).det = (τ.map im).det
theorem aux_decl_255 (hP : detNormDef_3 g) (Δ : Subgroup (aux_sym_5458 g)) :
    AuxNs106 (fun x y : aux_sym_5808 g => aux_decl_212 x.1 y.1) (fun (δ : Δ) x => (den δ.1.1 x.1).det) fun x => aux_sym_6 x.1 := by
  have pos : ∀ (x : aux_sym_5808 g) v, 0 ≤ v ⬝ᵥ aux_sym_9137 x.1 *ᵥ v := fun x v =>
    ((aux_lem_18853 g).1 _ x.2).2.2.1.posSemidef.dotProduct_mulVec_nonneg v
  have cmp : ∀ (x y : aux_sym_5808 g) v, v ⬝ᵥ aux_sym_9137 y.1 *ᵥ v ≤ 4 * aux_sym_2058 x y ^ 4 * (v ⬝ᵥ aux_sym_9137 x.1 *ᵥ v) ∧
      v ⬝ᵥ aux_sym_9137 x.1 *ᵥ v ≤ 4 * aux_sym_2058 x y ^ 4 * (v ⬝ᵥ aux_sym_9137 y.1 *ᵥ v) := fun x y v => by
    rw [show aux_sym_2058 x y ^ 4 = (aux_sym_2058 x y ^ 2) ^ 2 by ring, (aux_le_lem_3528 x y).1]
    exact ⟨(card_le_lem_362 x.2 y.2).2.2.1 v, eq_of_matrix_lem_51 (aux_sym_9137 y.1) (aux_sym_9137 x.1) ▸ (card_le_lem_362 y.2 x.2).2.2.1 v⟩
  refine ⟨fun x => (aux_lt_lem_31 x.2).1, fun γ δ x => ?_, fun γ x => ?_, fun x => aux_eq_lem_10127 x.2, fun x y h => ?_,
    ⟨16 ^ Fintype.card (aux_sym_6975 g), 4 * Fintype.card (aux_sym_6975 g), fun γ x y => ?_⟩, fun y => ?_⟩
  · exact (congrArg det ((((aux_lem_15994 g).2.1 δ.1).2 x.1 x.2).2 γ.1)).trans (det_mul _ _)
  · refine (mul_self_inj (mul_nonneg (aux_lt_lem_31 (γ • x).2).1.le (norm_nonneg _)) (aux_lt_lem_31 x.2).1.le).1 ?_
    rw [mul_mul_mul_comm, (aux_lt_lem_31 (γ • x).2).2, (aux_lt_lem_31 x.2).2, ← hP γ.1 x.1 x.2]
    show 2 ^ g * ((aux_sym_47 γ.1.1 x.1).map im).det * _ = _
    ring
  · refine (aux_le_lem_3528 x y).2.lt_of_ne fun e => h (Subtype.ext ((aux_lem_18853 g).2.1 x.2 y.2 ?_))
    have := congrArg (J (Fin g) ℝ * ·) ((card_le_lem_362 x.2 y.2).2.1 (by rw [← (aux_le_lem_3528 x y).1, ← e, one_pow]))
    simpa only [aux_sym_9137, mul_neg, ← Matrix.mul_assoc, J_squared, neg_mul, one_mul, neg_neg] using this
  · have a1 := (aux_le_lem_3528 x y).2
    have a2 := (aux_le_lem_3528 (γ • x) y).2
    have a3 := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le a1 a2)
    have aux_sym_6438 := (card_le_lem_362 (γ • y).2 y.2).2.2.2 (16 * (aux_sym_2058 x y * aux_sym_2058 (γ • x) y) ^ 4) (by linarith) fun v => by
      obtain ⟨w, rfl⟩ := (aux_eq_lem_13167 γ.1).1 v
      have aux_sym_8407 := (cmp (γ • x) y (toR (aux_sym_345 γ.1.1) *ᵥ w)).1
      rw [show _ ⬝ᵥ aux_sym_9137 (γ • x).1 *ᵥ _ = _ from (aux_eq_lem_13167 γ.1).2 x.1 x.2 w] at aux_sym_8407
      rw [show _ ⬝ᵥ aux_sym_9137 (γ • y).1 *ᵥ _ = _ from (aux_eq_lem_13167 γ.1).2 y.1 y.2 w]
      exact aux_sym_8407.trans ((mul_le_mul_of_nonneg_left (cmp x y w).2 (by positivity)).trans_eq (by ring))
    rw [← (aux_le_lem_3528 _ _).1, mul_pow 16, ← pow_mul] at aux_sym_6438
    exact (le_self_pow₀ (aux_le_lem_3528 _ _).2 two_ne_zero).trans aux_sym_6438
  · have hp := ((aux_lem_18853 g).1 _ y.2).2.2.1
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : aux_sym_6975 g × aux_sym_6975 g => (aux_sym_9137 y.1)⁻¹ p.1 p.1 + 4 * aux_sym_9137 y.1 p.2 p.2).bddAbove
    refine aux_exists_lem_451 (fun (δ : Δ) (p : aux_sym_6975 g × aux_sym_6975 g) => δ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ C 4 (fun γ => (aux_le_lem_3528 _ _).2)
      fun γ p => ?_
    have aux_sym_8407 := (cmp (γ • y) y (toR (aux_sym_345 γ.1.1) *ᵥ Pi.single p.2 1)).1
    rw [show _ ⬝ᵥ aux_sym_9137 (γ • y).1 *ᵥ _ = _ from (aux_eq_lem_13167 γ.1).2 y.1 y.2 _, single_dotProduct, one_mul,
      mulVec_single_one (aux_sym_9137 y.1), col_apply] at aux_sym_8407
    have aux_sym_6691 := aux_sym_9849 hp (toR (aux_sym_345 γ.1.1) *ᵥ Pi.single p.2 1) p.1
    have aux_sym_5404 : (toR (aux_sym_345 γ.1.1) *ᵥ Pi.single p.2 1) p.1 = γ.1.1 p.1 p.2 := by simp [toR, aux_sym_345]
    have aux_sym_9087 := one_le_pow₀ (n := 4) (aux_le_lem_3528 (γ • y) y).2
    have aux_sym_7089 := mul_le_mul_of_nonneg_right (hC ⟨p, rfl⟩) (zero_le_one.trans aux_sym_9087)
    have aux_sym_4226 := le_mul_of_one_le_right (hp.inv.diag_pos (i := p.1)).le aux_sym_9087
    rw [aux_sym_5404] at aux_sym_6691
    show _ ≤ C * aux_sym_2058 (γ • y) y ^ 4
    linarith

theorem complex_deriv_lem_133 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) {u : ι → ℝ} (hu : Summable u) {c : E}
    (h : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) : DifferentiableAt ℂ (fun x => ∑' i, f i x) c := by
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.eventually_nhds_iff_ball.1 h
  have r1 := half_pos aux_sym_6612
  have b := fun x hx => hr x (ball_subset_ball (half_le_self aux_sym_6612.le) hx)
  refine (hasFDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r / 2)) isOpen_ball
    (convex_ball c (r / 2)).isPreconnected (fun i x hx => (b x hx i).1.hasFDerivAt) (fun i x hx => ?_)
    (mem_ball_self r1) (hu.of_norm_bounded fun i => (b c (mem_ball_self r1) i).2) (mem_ball_self r1)).differentiableAt
  have s := ball_half_subset x hx
  exact norm_fderiv_le_div_of_mapsTo_ball (fun y hy => (hr y (s hy) i).1.differentiableWithinAt)
    (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (hr y (s hy) i).2 (b x hx i).2)) r1
def aux_sym_4960 (x : Fin g → Fin g → ℂ) : aux_sym_3628 g := of fun i j => 2⁻¹ * (x i j + x j i)
theorem aux_eq_lem_9959 {x : Fin g → Fin g → ℂ} (h : of x ∈ aux_sym_5808 g) : aux_sym_4960 x = of x := Matrix.ext fun i j => by
  have : x j i = x i j := h.1.apply i j
  simp only [aux_sym_4960, of_apply, this]
  ring
theorem continuous_lem_81 : Continuous (aux_sym_4960 (g := g)) := continuous_matrix fun i j => by
  simp only [aux_sym_4960, of_apply]
  fun_prop
theorem aux_lem_1473 {c : Fin g → Fin g → ℂ} (h : aux_sym_4960 c ∈ aux_sym_5808 g) : ∀ᶠ x in 𝓝 c, aux_sym_4960 x ∈ aux_sym_5808 g := by
  have hc : Continuous fun z : (Fin g → Fin g → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (aux_sym_4960 z.1).map im *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_lem_81.comp continuous_fst).matrix_map continuous_im).matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (aux_sym_4960 x).map im *ᵥ v) fun v aux_sym_6589 => (hc.tendsto (c, v)).eventually_const_lt
      (h.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, aux_sym_6589⟩))] with x hx
  have s : (aux_sym_4960 x).IsSymm := Matrix.ext fun i j => by simp only [aux_sym_4960, transpose_apply, of_apply, add_comm]
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (s.map im) fun v aux_sym_6589 => ?_⟩
  have n := norm_pos_iff.2 aux_sym_6589
  have := hx (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
def pm (γ : AuxNs196 g ℤ) (σ τ : aux_sym_3628 g) : ℂ := (-I • ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ +
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - aux_sym_2528 σ * den γ τ)).det
theorem det_eq_lem_58 (γ : aux_sym_5458 g) (σ : aux_sym_3628 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : pm γ.1 σ τ = aux_decl_212 (aux_sym_47 γ.1 τ) σ * (den γ.1 τ).det := by
  rw [aux_decl_212, ← det_mul, Matrix.smul_mul, Matrix.sub_mul, aux_sym_47,
    nonsing_inv_mul_cancel_right _ _ (((aux_lem_15994 g).2.1 γ).2 τ h).1.isUnit, pm]
theorem complex_deriv_lem_200 (γ : AuxNs196 g ℤ) (σ : aux_sym_3628 g) : Differentiable ℂ fun x => pm γ σ (aux_sym_4960 x) := by
  simp only [pm, den, det_apply', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, aux_sym_4960, of_apply,
    smul_eq_mul]
  fun_prop

structure AuxNs3361 (Δ : Subgroup (aux_sym_5458 g)) (k : ℕ) (f : aux_sym_3628 g → ℂ) : Prop where
  aux_sym_5811 : matrixComplexDerivDef_4 f
  inv : ∀ γ ∈ Δ, ∀ τ ∈ aux_sym_5808 g, f (aux_sym_47 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g, ‖f τ‖ * aux_sym_6 τ ^ k ≤ C
variable {Δ : Subgroup (aux_sym_5458 g)} {k l : ℕ} {f f' : aux_sym_3628 g → ℂ}
theorem AuxNs3361.const (c : ℂ) : AuxNs3361 Δ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖, fun _ _ => by simp⟩
theorem AuxNs3361.mul (h : AuxNs3361 Δ k f) (h' : AuxNs3361 Δ l f') : AuxNs3361 Δ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.aux_sym_5811.mul h'.aux_sym_5811, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', fun τ t => ?_⟩
  have := (aux_lt_lem_31 t).1
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC τ t) (hC' τ t) (by positivity) (le_trans (by positivity) (hC τ t))
theorem AuxNs3361.aux_sym_60 (h : AuxNs3361 Δ k f) (h' : AuxNs3361 Δ k f') : AuxNs3361 Δ k fun τ => f τ - f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.aux_sym_5811.sub h'.aux_sym_5811, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C + C', fun τ t => ?_⟩
  have := mul_le_mul_of_nonneg_right (norm_sub_le (f τ) (f' τ)) (pow_pos (aux_lt_lem_31 t).1 k).le
  linarith [hC τ t, hC' τ t]
theorem AuxNs3361.pow (h : AuxNs3361 Δ k f) (n : ℕ) : AuxNs3361 Δ (k * n) fun τ => f τ ^ n := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using AuxNs3361.const 1
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

def aux_sym_9392 (Δ : Subgroup (aux_sym_5458 g)) (k : ℕ) (σ τ : aux_sym_3628 g) : ℂ := ∑' δ : Δ, (aux_decl_212 (aux_sym_47 δ.1.1 τ) σ * (den δ.1.1 τ).det)⁻¹ ^ k
theorem continuous_lem_179 : Continuous (aux_sym_6 (g := g)) :=
  Real.continuous_sqrt.comp (continuous_const.fun_mul (continuous_id.matrix_map continuous_im).matrix_det)
theorem continuous_lem_160 (σ : aux_sym_3628 g) : Continuous fun τ => aux_decl_212 τ σ :=
  Continuous.matrix_det (A := fun τ : aux_sym_3628 g => -I • (τ - aux_sym_2528 σ)) (by fun_prop)
theorem of_norm_lem_35 {σ : aux_sym_3628 g} (hσ : σ ∈ aux_sym_5808 g) (h0 : ∀ δ : Δ, ∀ τ ∈ aux_sym_5808 g, pm δ.1.1 σ τ ≠ 0)
    (h : ∀ R : ℝ, ∃ u : Δ → ℝ, Summable u ∧ ∀ τ ∈ aux_sym_5808 g, ‖aux_decl_212 τ σ‖ / (aux_sym_6 τ * aux_sym_6 σ) ≤ R → ∀ δ : Δ,
      ‖(pm δ.1.1 σ τ)⁻¹ ^ k‖ * (aux_sym_6 τ * aux_sym_6 σ) ^ k ≤ u δ) : matrixComplexDerivDef_4 (aux_sym_9392 Δ k σ) := fun c hc => by
  have c1 : aux_sym_4960 c ∈ aux_sym_5808 g := by
    rw [aux_eq_lem_9959 hc]
    exact hc
  have n1 : Continuous fun x : Fin g → Fin g → ℂ => aux_sym_6 (aux_sym_4960 x) * aux_sym_6 σ := (continuous_lem_179.comp' continuous_lem_81).fun_mul continuous_const
  have aux_sym_6544 := mul_pos (aux_lt_lem_31 c1).1 (aux_lt_lem_31 hσ).1
  have aux_sym_1186 : Tendsto (fun x => ‖aux_decl_212 (aux_sym_4960 x) σ‖ / (aux_sym_6 (aux_sym_4960 x) * aux_sym_6 σ)) (𝓝 c) (𝓝 (‖aux_decl_212 (aux_sym_4960 c) σ‖ / (aux_sym_6 (aux_sym_4960 c) * aux_sym_6 σ))) :=
    (((continuous_lem_160 σ).comp' continuous_lem_81).norm.tendsto c).div (n1.tendsto c) aux_sym_6544.ne'
  obtain ⟨u, hu, h1⟩ := h (‖aux_decl_212 (aux_sym_4960 c) σ‖ / (aux_sym_6 (aux_sym_4960 c) * aux_sym_6 σ) + 1)
  have d := complex_deriv_lem_133 (fun (δ : Δ) x => (pm δ.1.1 σ (aux_sym_4960 x))⁻¹ ^ k) (hu.div_const ((aux_sym_6 (aux_sym_4960 c) * aux_sym_6 σ / 2) ^ k)) (c := c) (by
    filter_upwards [aux_lem_1473 c1, aux_sym_1186.eventually_le_const (lt_add_one _),
      (n1.tendsto c).eventually_const_le (half_lt_self aux_sym_6544)] with x x1 aux_sym_9368 aux_sym_9616 δ
    refine ⟨((complex_deriv_lem_200 δ.1.1 σ x).fun_inv (h0 δ _ x1)).fun_pow k, (le_div_iff₀ (pow_pos (half_pos aux_sym_6544) k)).2 ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos aux_sym_6544).le aux_sym_9616 k) (norm_nonneg _)).trans (h1 _ x1 aux_sym_9368 δ))
  have e : ∀ x, of x ∈ aux_sym_5808 g → aux_sym_9392 Δ k σ (of x) = ∑' δ : Δ, (pm δ.1.1 σ (aux_sym_4960 x))⁻¹ ^ k := fun x hx =>
    tsum_congr fun δ => by rw [aux_eq_lem_9959 hx, det_eq_lem_58 δ.1 σ hx]
  exact d.differentiableWithinAt.congr e (e c hc)
theorem eventually_filter_of_subgroup_lem (hP : detNormDef_3 g) (Δ : Subgroup (aux_sym_5458 g)) (y : aux_sym_5808 g) : ∀ᶠ k in atTop, AuxNs3361 Δ k (aux_sym_9392 Δ k y.1) := by
  have K := aux_decl_255 hP Δ
  obtain ⟨m, hm⟩ := K.aux_sym_6532 y
  obtain ⟨m', hm'⟩ := K.aux_decl_379 y
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m'] with k aux_sym_5336 aux_sym_5555
  refine ⟨of_norm_lem_35 y.2 (fun δ τ t => ?_) fun R => (hm R).imp fun u h => ⟨h.1, fun τ t b δ => ?_⟩,
    fun γ u τ t => K.aux_decl_3 k y ⟨τ, t⟩ ⟨γ, u⟩, (hm' k aux_sym_5555).imp fun C h τ t => h ⟨τ, t⟩⟩
  · rw [det_eq_lem_58 δ.1 y.1 t]
    exact mul_ne_zero (K.aux_sym_8036 ⟨_, aux_sym_9938 δ.1 t⟩ y) (K.aux_sym_9316 δ ⟨τ, t⟩)
  · rw [det_eq_lem_58 δ.1 y.1 t]
    exact h.2 k aux_sym_5336 ⟨τ, t⟩ b δ

theorem aux_decl_321 (hP : detNormDef_3 g) (Δ : Subgroup (aux_sym_5458 g)) {y : aux_sym_3628 g} (hy : y ∈ aux_sym_5808 g) {T : Set (aux_sym_3628 g)} (hT : T.Finite) :
    (∀ t ∈ T, t ∈ aux_sym_5808 g ∧ ∀ δ ∈ Δ, aux_sym_47 δ.1 y ≠ t) → ∃ k f, AuxNs3361 Δ k f ∧ f y ≠ 0 ∧ ∀ t ∈ T, f t = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, _, .const 1, one_ne_zero, nofun⟩
  | @insert t T _ _ ih =>
    intro h
    obtain ⟨⟨t1, t2⟩, h⟩ := Set.forall_mem_insert.1 h
    obtain ⟨k, f, f1, f2, aux_sym_2616⟩ := ih h
    obtain ⟨e, e0, he⟩ := (aux_decl_255 hP Δ).aux_decl_321 ⟨y, hy⟩ ⟨t, t1⟩ fun δ x => t2 δ.1 δ.2 (congrArg Subtype.val x)
    obtain ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ := (he.and ((tendsto_id.const_mul_atTop' e0).eventually
      ((eventually_filter_of_subgroup_lem hP Δ ⟨y, hy⟩).and (eventually_filter_of_subgroup_lem hP Δ ⟨t, t1⟩)))).exists
    exact ⟨_, _, (((AuxNs3361.const (aux_sym_9392 Δ (e * m) t t)).mul aux_sym_1112).aux_sym_60 ((AuxNs3361.const (aux_sym_9392 Δ (e * m) y t)).mul aux_sym_9946)).mul f1,
      mul_ne_zero m1 f2, Set.forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_eq_zero.2 (mul_comm _ _)) _,
        fun x hx => mul_eq_zero_of_right _ (aux_sym_2616 x hx)⟩⟩

end AuxNs383.aux_sym_4958
