import Proofs.Matrix.MatrixDetSubmoduleEq43
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.Std
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10278
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_11009 aux_sym_10481 auxDef_10267 auxDef_194 aux_sym_8415 aux_sym_2678 aux_sym_5458)
open aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_4497)
open L (aux_sym_7426)
open L (aux_eq_lem_15563 aux_eq_lem_4667 aux_eq_lem_6556 aux_lem_8125 aux_eq_lem_10532)
open W (auxDef_2239)
open aux_sym_10665.P (aux_lem_10244 aux_sym_9938 aux_sym_8370 aux_eq_lem_1843)
variable {D₀ D D' : AuxStruct54} {γ : aux_sym_5527 D.n} {x y : aux_sym_3583 D.n ℝ} {l t α : aux_sym_5046 D.n ℚ} {B Z : ℕ}

theorem eq_of_matrix_submodule_lem_7 {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ} {N X : ℕ} (b : aux_sym_8415 D₀ D' ι' N X) {t₀ : aux_sym_5046 D₀.n ℚ}
    {t' : aux_sym_5046 D'.n ℚ} {g : Matrix (Fin D.n) (Fin D'.n) ℝ} (a : t * ι = ι * t₀ ∧ ∀ ω ∈ auxDef_2239 D, ω * t = t * ω)
    (a' : t' * ι' = ι' * t₀ ∧ ∀ ω ∈ auxDef_2239 D', ω * t' = t' * ω) (e : g * aux_sym_4062 ι' = aux_sym_4062 ι)
    (h : ∀ ω ∈ auxDef_2239 D', ∃ ω' ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), g * aux_sym_1372 ω = ω' * g) : aux_sym_4062 t * g = g * aux_sym_4062 t' := by
  have k := b.2.2.2.2.2.trans ((Submodule.span_le (p := LinearMap.ker ((aux_sym_4062 t * g - g * aux_sym_4062 t').mulVecLin.restrictScalars ℚ ∘ₗ
      (Algebra.linearMap ℚ ℝ).compLeft _))).2 (by
    rintro _ ⟨ω, x, w, rfl⟩
    obtain ⟨ω', w', e'⟩ := h ω w
    have c : ω' * aux_sym_4062 t = aux_sym_4062 t * ω' := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (aux_sym_4062 t))
      (LinearMap.mulLeft ℝ (aux_sym_4062 t)))).2 (Set.forall_mem_image.2 fun z m => (aux_eq_lem_15563 z t).symm.trans
        ((congrArg aux_sym_4062 (a.2 z m)).trans (aux_eq_lem_15563 t z))) w'
    change (aux_sym_4062 t * g - g * aux_sym_4062 t') *ᵥ aux_sym_8218 (ω *ᵥ ι' *ᵥ x) = 0
    rw [mulVec_mulVec, show aux_sym_8218 ((ω * ι') *ᵥ x) = aux_sym_4062 (ω * ι') *ᵥ aux_sym_8218 x from funext fun i => by simp [aux_sym_8218, aux_sym_4062, mulVec, dotProduct],
      mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc g, ← aux_eq_lem_15563, ← Matrix.mul_assoc t', ← a'.2 ω w, Matrix.mul_assoc ω, a'.1,
      aux_eq_lem_15563, aux_eq_lem_15563, aux_eq_lem_15563, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, show g * aux_sym_4062 ω = _ from e',
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, e, ← aux_eq_lem_15563, ← a.1, aux_eq_lem_15563, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c, sub_self, zero_mulVec]))
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have : (aux_sym_4062 t * g - g * aux_sym_4062 t') *ᵥ aux_sym_8218 (Pi.single j 1) = 0 := k (Submodule.mem_top (x := Pi.single j 1))
  rw [show aux_sym_8218 (Pi.single j 1) = Pi.single j 1 from funext fun i => by by_cases e : i = j <;> simp [aux_sym_8218, e], mulVec_single_one] at this
  exact congrFun this i
theorem aux_eq_lem_12178 (a : D.AuxNs199 D l) (e : l * l = 1) : aux_sym_4497 D (aux_sym_1372 l) ∧ aux_sym_1372 l * aux_sym_1372 l = 1 :=
  have k := (aux_eq_lem_15563 l l).symm.trans ((congrArg aux_sym_4062 e).trans aux_eq_lem_4667)
  ⟨⟨⟨isUnit_det_of_right_inverse k, aux_eq_lem_6556 a.2.2⟩, a.2.2.2⟩, k⟩
theorem aux_sym_8571 (cn : auxDef_10560) (tr : aux_sym_10769) (gp : auxDef_144) (st : auxDef_10267) (aux_sym_4243 : auxDef_8510) (aux_sym_10091 : submoduleDef_12) {η : ℝ} (aux_sym_5940 : 0 < η) :
    auxDef_3007 fun c D _ y t => ∃ c₁ ≤ c, aux_sym_6959 c₁ η D y fun i => aux_sym_1372 (t i) := fun D₀ y₀ t₀ C n => by
  have : ∀ m, ∃ c, ∀ D ι X t, auxDef_194 D → D.n = m → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → aux_sym_6959 c η D (aux_sym_816 ι y₀) fun i => aux_sym_1372 (t i) := fun m => by
    by_cases h : ∃ D ι X t, auxDef_194 D ∧ D.n = m ∧ aux_sym_8415 D₀ D ι X X ∧ aux_sym_2678 D ι t₀ t
    swap
    · exact ⟨0, fun D ι X t a b c d => absurd ⟨D, ι, X, t, a, b, c, d⟩ h⟩
    obtain ⟨D', ι', X', t', a, rfl, b, d⟩ := h
    obtain ⟨_, _, -, aux_sym_10091⟩ := aux_sym_10091 D₀ y₀ t₀ C D'.n
    obtain ⟨-, ⟨hy, -⟩, aux_sym_8407, aux_sym_6691⟩ := aux_sym_10091 D' ι' X' t' a le_rfl b d
    obtain ⟨c, hc⟩ := aux_eq_lem_1996 cn tr gp st (aux_sym_8370 hy) (fun i => aux_sym_1372 (t' i)) aux_sym_5940 (fun i => let r := aux_eq_lem_12178 (aux_sym_6691 i).1 (aux_sym_6691 i).2.1
      ⟨⟨r.1.1, fun y m => (aux_eq_lem_1843 hy).ge (r.1.2 y ((aux_eq_lem_1843 hy).le m))⟩, r.2, (aux_sym_6691 i).2.2.1⟩) aux_sym_8407
    refine ⟨c, fun D ι X t a' e b' d' => ?_⟩
    obtain ⟨g, g1, g2, aux_sym_8244⟩ := aux_sym_4243 D₀ D' ι' D ι _ _ _ _ C.aux_sym_10990.1 a a' b b' e.symm
    have k : g *ᵥ aux_sym_816 ι' y₀ = aux_sym_816 ι y₀ := (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y₀) g2)
    exact k ▸ hc D g _ ⟨g1.1, g1.2.1, g1.2.2.1, k.symm ▸ b'.2.2.2.1 _ C.aux_sym_10990.2.2.2⟩ fun i => eq_of_matrix_submodule_lem_7 b (d' i) (d i) g2 aux_sym_8244
  choose c hc using this
  exact ⟨(Finset.range (n + 1)).sup c, (), trivial, fun D ι X t a l b d => ⟨_, Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    hc _ D ι X t a rfl b d⟩⟩

theorem aux_decl_416 (h : γ ∈ D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ := (((aux_lem_8125 D 3).1 γ).1 h).1
theorem aux_eq_lem_4940 (γ : aux_sym_5527 D.n) : aux_sym_4062 (aux_sym_3395 γ) = aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_mem_lem_674 (aux_sym_9570 : auxDef_4023) (s : auxDef_194 D) (h : γ ∈ D.aux_sym_5807 3) : aux_sym_7426 ℝ γ ∈ aux_sym_11009 D := by
  choose A hA using (((aux_lem_8125 D 3).1 γ).1 h).2
  exact aux_eq_lem_4940 γ ▸ aux_sym_9570 D _ 1 s ((aux_lem_8125 D 3).2 γ (aux_decl_416 h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [aux_sym_3395, Matrix.one_apply, this])
theorem aux_lem_31219 (gp : auxDef_144) (h : γ ∈ D.aux_sym_5807 3) (g : aux_sym_7426 ℝ γ ∈ aux_sym_11009 D) (m : aux_sym_10258 D B t l) : aux_sym_10258 D B t (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, q, q0, aux_sym_1323, a3⟩, e⟩ := m
  have k := ((gp D).2.2.1 _ g).2.2 _ a2
  rw [← aux_eq_lem_4940, show aux_sym_1372 α = aux_sym_4062 α from rfl, ← aux_eq_lem_15563] at k
  refine ⟨aux_sym_3395 γ * α, ⟨⟨(rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1)).trans a1.1, rfl,
    L.aux_sym_10576.mul (L.aux_eq_lem_13218 (aux_decl_416 h)) a1.2.2.1, ((gp D).2.2.1 _ k).1.2⟩, k, q, q0, aux_sym_1323, fun i j => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (aux_sym_3395 γ⁻¹), show aux_sym_3395 γ⁻¹ * aux_sym_3395 γ = 1 from (aux_eq_lem_10532 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
  rw [mul_apply]
  exact Finset.sum_induction _ (fun r : ℚ => r.den ∣ q) (fun a b p p' => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd p p'))
    (one_dvd q) fun p _ => (Rat.mul_den_dvd _ _).trans (by simpa [aux_sym_3395] using a3 p j)
theorem aux_le_lem_9115 (h : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D y v := (aux_sym_10665.P.aux_sym_283 h).2.posSemidef.dotProduct_mulVec_nonneg v
theorem aux_lem_29221 {Z' : ℕ} (h : AuxNs5263 D Z y) (l : Z ≤ Z') : AuxNs5263 D Z' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (aux_le_lem_9115 h.1 _))⟩
theorem aux_lem_24416 (h : γ ∈ D.aux_sym_5807 3) (m : AuxNs5263 D Z y) : AuxNs5263 D Z (aux_sym_47 γ y) := ⟨aux_sym_9938 (aux_decl_416 h) m.1, fun a n => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  have := m.2 (γ⁻¹.1 *ᵥ a) fun z => n (by rw [← e, z, mulVec_zero])
  rwa [← aux_sym_8639, ← aux_eq_lem_15528 (aux_lem_10244 (aux_decl_416 h)), show aux_sym_7426 ℝ γ *ᵥ aux_sym_8218 (aux_sym_7755 (γ⁻¹.1 *ᵥ a)) = aux_sym_8218 (aux_sym_7755 (γ.1 *ᵥ γ⁻¹.1 *ᵥ a)) from funext fun i => by
    generalize γ⁻¹.1 *ᵥ a = b; simp [aux_sym_8218, aux_sym_7755, mulVec, dotProduct], e] at this⟩
theorem aux_lem_32466 (aux_sym_6806 : aux_sym_8323) (nm : AuxNs1720) : auxDef_10688 fun c D => ∀ Z x y, AuxNs5263 D Z y → aux_sym_995 D 1 x y → AuxNs5263 D (2 ^ c * Z) x := fun n =>
  (nm n).imp fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (aux_le_lem_9115 k.1 _)))
      Z.cast_nonneg
    rw [← ((aux_sym_6806 D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show aux_decl_452 D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem fin (h : y ∈ D.X) (r : ℝ) : {γ ∈ D.aux_sym_5807 3 | aux_sym_995 D r (aux_sym_47 γ y) y}.Finite := by
  obtain ⟨C, C0, b⟩ := aux_sym_10665.P.norm_le_lem_318 (D := D) L.aux_lem_25823
  obtain ⟨μ, _, aux_sym_3731, -, a⟩ := aux_sym_105 h
  obtain ⟨R, hR⟩ := exists_nat_ge (C * ((1 + ‖y‖) * (1 + (‖y‖ + √(r ^ 2 / μ)))))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).preimage (f := fun γ : aux_sym_5527 D.n => γ.1)
    Units.val_injective.injOn).subset fun γ m i j => abs_le.1 ?_
  have k := Real.le_sqrt_of_sq_le ((le_div_iff₀' aux_sym_3731).2 ((a _).1.trans m.2.2))
  exact_mod_cast (b γ (aux_decl_416 m.1) y h i j).trans (le_trans (by gcongr; linarith [norm_sub_norm_le (aux_sym_47 γ y) y]) hR)
theorem aux_sym_4329 {S B X k Z c₁ c a w b e : ℕ} (h : X + k + Z + 2 ≤ S) (l : c₁ ≤ c) (p : S ^ (c + (2 * a + 1) + (a + c + 4) * w + e) ≤ B) :
    (X + (2 ^ a * Z + c₁ * k ^ 2) + 2) ^ w ≤ B ∧ 2 ^ a * (2 ^ a * Z) ≤ B ∧ S ≤ B ∧ X + ((X + B + 2) ^ b + B) + 2 ≤ B ^ (2 * b + 3) := by
  have s : ∀ {i j}, i ≤ j → S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega)
  have aux_sym_5270 : 2 ^ a ≤ S ^ a := Nat.pow_le_pow_left (by omega) a
  have aux_sym_5336 : 2 ^ a * Z ≤ S ^ (a + 1) := Nat.mul_le_mul aux_sym_5270 (by omega)
  have aux_sym_5555 : c₁ * k ^ 2 ≤ S ^ (c + 2) := pow_add S c 2 ▸ Nat.mul_le_mul (l.trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_left (by omega) 2)
  have aux_sym_3657 : S ≤ B := (Nat.le_self_pow (by omega) S).trans p
  have aux_sym_9236 : S ^ (a + c + 2) * 2 ^ 2 ≤ S ^ (a + c + 4) := pow_add S (a + c + 2) 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have aux_sym_4183 : B * 2 ≤ B ^ 2 := sq B ▸ Nat.mul_le_mul_left _ (by omega)
  have aux_sym_7150 : B ^ (2 * b + 2) * 2 ≤ B ^ (2 * b + 3) := Nat.mul_le_mul_left _ (by omega)
  have aux_sym_9378 := (Nat.pow_le_pow_left (show X + B + 2 ≤ B ^ 2 by omega) b).trans ((pow_mul B 2 b).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)))
  have aux_sym_7587 : B ^ 2 ≤ B ^ (2 * b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(Nat.pow_le_pow_left (m := S ^ (a + c + 4)) ?_ w).trans ((pow_mul _ _ _).ge.trans ((s (by omega)).trans p)),
    (Nat.mul_le_mul aux_sym_5270 aux_sym_5336).trans ((pow_add _ _ _).ge.trans ((s (by omega)).trans p)), aux_sym_3657, by omega⟩
  have := Nat.le_self_pow (n := a + c + 2) (by omega) S
  have := s (show a + 1 ≤ a + c + 2 by omega)
  have := s (show c + 2 ≤ a + c + 2 by omega)
  omega
theorem aux_lem_16783 (cn : auxDef_10560) {Γ : Subgroup (aux_sym_5527 D.n)} {k : ℕ} {u : aux_sym_3583 D.n ℝ → ℂ} {c : ℝ} (h : D.aux_sym_8435 u)
    (b : ∀ y ∈ D.X, aux_sym_2804 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * u y) : aux_sym_4509 D Γ 1 k u := by
  obtain ⟨C, e, a, -⟩ := (cn D).2.2.2.2
  refine ⟨⟨h, c * |C| ^ k, e * k, fun y m => ?_⟩, fun γ i _ y m => (b y m.1).2 γ i⟩
  obtain ⟨a1, a2, -, a3, -⟩ := a y m.1
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (a3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) a1.le)))).trans ?_
  rw [mul_pow, mul_comm _ (aux_sym_10665.aux_decl_156 D y ^ k), ← mul_assoc, mul_assoc c, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ a1.le a2) two_ne_zero)) (norm_nonneg _)).trans (b y m.1).1) (by positivity)

theorem aux_sym_8325 (cn : auxDef_10560) (tr : aux_sym_10769) (aux_sym_6806 : aux_sym_8323) (gp : auxDef_144) (nm : AuxNs1720) (aux_sym_4243 : auxDef_8510) (aux_sym_9570 : auxDef_4023) (aux_sym_9191 : auxDef_2554) (aux_sym_3546 : auxDef_11465) (st : auxDef_10267)
    (aux_sym_10091 : submoduleDef_12) : auxDef_1474 := fun η aux_sym_5940 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, aux_sym_5355⟩ := aux_sym_8571 cn tr gp st aux_sym_4243 aux_sym_10091 aux_sym_5940 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, aux_sym_10091⟩ := aux_sym_10091 D₀ y₀ t₀ C n
  obtain ⟨w, _, -, aux_sym_9191⟩ := aux_sym_9191 D₀ y₀ t₀ C n
  obtain ⟨e, aux_sym_3546⟩ := aux_sym_3546 n
  obtain ⟨a, -, aux_sym_5344⟩ := aux_lem_32466 aux_sym_6806 nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l aux_sym_8407 aux_sym_6691 Γ Y B v k Z f aux_sym_5653 p T q => ?_⟩
  obtain ⟨c₁, c1, aux_sym_5355⟩ := aux_sym_5355 D ι X t s l aux_sym_8407 aux_sym_6691
  obtain ⟨-, ⟨hy, -⟩, -, aux_sym_10091⟩ := aux_sym_10091 D ι X t s l aux_sym_8407 aux_sym_6691
  replace aux_sym_9191 := aux_sym_9191 D ι X t s l aux_sym_8407 aux_sym_6691
  replace aux_sym_3546 := aux_sym_3546 D X l s aux_sym_8407.2.2.2.2.1
  replace aux_sym_5344 := aux_sym_5344 D l
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_4329 (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have aux_sym_7726 := (Nat.pow_le_pow_left aux_sym_2364 e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have aux_sym_5270 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize aux_sym_816 ι y₀ = y at *
  have aux_sym_6360 := fun γ (m : γ ∈ Γ) => aux_mem_lem_674 aux_sym_9570 s (v.1 m)
  obtain ⟨-, g1, g2, -, aux_sym_8244⟩ := gp D
  have aux_sym_4565 : ∀ i l, aux_sym_10258 D B (t i) l → ∃ α ∈ aux_sym_11009 D, aux_sym_1372 l * α = α * aux_sym_1372 (t i) ∧ α *ᵥ y ∈ aux_sym_4831 D (aux_sym_1372 l) := fun i l ⟨α, m, e⟩ =>
    have e' : aux_sym_1372 l * aux_sym_1372 α = aux_sym_1372 α * aux_sym_1372 (t i) := (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 e).trans (aux_eq_lem_15563 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show aux_sym_1372 (t i) *ᵥ y = y from (aux_sym_10091 i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × aux_sym_5046 D.n ℚ // aux_sym_10258 D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, aux_sym_3395 γ.1 * q.1.2 * aux_sym_3395 γ.1⁻¹), aux_lem_31219 gp (v.1 γ.2) (aux_sym_6360 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show aux_sym_3395 1 * _ * aux_sym_3395 1⁻¹ = _ by
        rw [inv_one, show aux_sym_3395 1 = 1 from L.aux_eq_lem_9070, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show aux_sym_7426 ℚ (γ.1 * δ.1) * _ * aux_sym_7426 ℚ (γ.1 * δ.1)⁻¹ =
        aux_sym_7426 ℚ γ.1 * (aux_sym_7426 ℚ δ.1 * _ * aux_sym_7426 ℚ δ.1⁻¹) * aux_sym_7426 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.aux_eq_lem_4990, mul_assoc])) }
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_5355 k aux_sym_5270.2.1 Γ {x | AuxNs5263 D (2 ^ a * Z) x} {q : Fin 2 × aux_sym_5046 D.n ℚ // aux_sym_10258 D B (t q.1) q.2} (·.1.1)
    (fun q => aux_sym_1372 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := aux_sym_4565 _ _ q.2
      obtain ⟨z, -, aux_sym_7014, aux_sym_619⟩ := (aux_sym_8244 _ a3.1).2.2.1 x m.1
      have r := (aux_sym_10091 _).2.2.2.2 B _ q.2
      have r := (aux_eq_lem_12178 r.1 r.2.1).1
      have cm : Commute (aux_sym_1372 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [aux_sym_619 _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← aux_sym_7014], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, aux_sym_1323, a3⟩, aux_sym_6438⟩ := aux_sym_9191 _ h h1 (aux_lem_29221 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, aux_sym_1323.trans p1, a3⟩, e⟩, rfl, _, a2, (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 e).trans
        (aux_eq_lem_15563 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (aux_le_lem_9115 h2.1 _)).trans (aux_sym_6438 v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q aux_sym_1323 x m d => by
      have r := fun i => (aux_sym_10091 _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_3546 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (aux_lem_29221 (aux_sym_5344 _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨aux_sym_9368.1, aux_sym_9616 i⟩, ?_, aux_sym_9368.1, aux_sym_9368.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 aux_sym_5270.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(aux_sym_1323 0).1, (aux_sym_1323 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (aux_sym_1323 i).1.subst (motive := fun z => aux_sym_10258 D B (t z) _) (q i).2) ⟨⟨aux_lem_29221 x1.1 aux_sym_7726, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans aux_sym_7726, z.2⟩⟩, aux_sym_9616, h, h1, fun i => (aux_sym_1323 i).2⟩,
    fun γ m => ⟨aux_sym_6360 γ m, fun _ => aux_lem_24416 (v.1 m), fun x n e => congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 aux_lem_8125 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change aux_sym_4062 (aux_sym_3395 γ.1 * q.1.2 * aux_sym_3395 γ.1⁻¹) * _ = _
      rw [aux_eq_lem_15563, aux_eq_lem_15563, aux_eq_lem_4940, aux_eq_lem_4940, mul_assoc, (aux_eq_lem_10532 γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := aux_sym_4565 _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, aux_lem_16783 cn u1 aux_sym_8753, fun x m => (aux_sym_8753 x m).1.trans (Nat.cast_le.2 aux_sym_5270.2.2), fun i l m x n z => aux_sym_10939 ⟨(i, l), m⟩ x n fun _ => aux_sym_5344 _ _ _ z⟩

end aux_sym_6671.aux_sym_6529.Std
