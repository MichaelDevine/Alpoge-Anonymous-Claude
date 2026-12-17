import Proofs.MvPolynomial.MvpolyMatrixFinrank21
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixSubmoduleLinearMapLe12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.Std
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10278
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_11009 aux_sym_10481 auxDef_10267 auxDef_194 aux_sym_8415 aux_sym_2678 aux_sym_5458)
open aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_4497)
open L (aux_sym_7426)

theorem aux_eq_lem_15528 {D : AuxStruct54} {h : aux_sym_5046 D.n ℝ} (a : N.AuxNs120 D h) (y v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D (h *ᵥ y) (h *ᵥ v) = aux_sym_8639 D y v := by
  rw [aux_sym_8639, aux_sym_10665.P.aux_eq_lem_12043 a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ a.1, one_mulVec, aux_sym_8639]
theorem aux_sym_105 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : ∃ μ S : ℝ, 0 < μ ∧ 0 < S ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ aux_sym_8639 D y v ∧ aux_sym_8639 D y v ≤ S * ‖v‖ ^ 2 := by
  obtain ⟨μ, aux_sym_3731, a⟩ := aux_sym_298.aux_sym_3719.norm_le_lem_68 (Q := D.aux_sym_6532 y) (aux_sym_10665.P.aux_sym_283 h).2
  obtain ⟨S, S0, b⟩ := aux_sym_298.aux_sym_3719.aux_sym_8406 (toBilin' (D.aux_sym_6532 y))
  exact ⟨μ, S, aux_sym_3731, S0, fun v => ⟨a v, (toBilin'_apply' _ v v).ge.trans ((le_abs_self _).trans ((b v v).trans_eq (by ring)))⟩⟩
theorem aux_sym_6188 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : ∃ c : ℕ, ∀ (A : aux_sym_5046 D.n ℝ) (k : ℝ), 0 < k →
    (∀ v, c * k ^ 2 * aux_sym_8639 D y (A *ᵥ v) ≤ aux_sym_8639 D y v) → ∀ i j, |A i j| ≤ 1 / k := by
  obtain ⟨μ, S, aux_sym_3731, S0, a⟩ := aux_sym_105 h
  refine ⟨⌈S / μ⌉₊, fun A k aux_sym_5270 b i j => (le_div_iff₀ aux_sym_5270).2 (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ S0) zero_le_one).2⟩
  have aux_sym_5336 := (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil (S / μ)) (sq_nonneg k)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) aux_sym_3731.le).trans (a _).1) (by positivity) (by positivity)).trans
      ((b (Pi.single j 1)).trans (a _).2)
  rw [Pi.norm_single, norm_one, mulVec_single_one] at aux_sym_5336
  refine le_of_eq_of_le ?_ aux_sym_5336
  rw [col_apply, Real.norm_eq_abs]
  field_simp
theorem aux_le_lem_7784 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) (t : Fin 2 → aux_sym_5046 D.n ℝ) {η : ℝ} (aux_sym_5940 : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : aux_sym_5046 D.n ℝ, (∀ i j, |(u - 1) i j| ≤ δ) → ∀ i v, aux_sym_8639 D y ((u * t i * u⁻¹ - t i) *ᵥ v) ≤ η * aux_sym_8639 D y v := by
  obtain ⟨μ, S, aux_sym_3731, S0, a⟩ := aux_sym_105 h
  have c : ContinuousAt (fun u : aux_sym_6047 D.n => (of u)⁻¹) (1 : aux_sym_5046 D.n ℝ) := continuousAt_matrix_inv (1 : aux_sym_5046 D.n ℝ) (by
    rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
  have : ∀ᶠ u : aux_sym_6047 D.n in 𝓝 (1 : aux_sym_5046 D.n ℝ), ∀ i p, S * (∑ q, |(of u * t i * (of u)⁻¹ - t i) p q|) ^ 2 < η * μ :=
    eventually_all.2 fun i => eventually_all.2 fun p => ContinuousAt.eventually_lt (continuousAt_const.mul ((tendsto_finset_sum _
      fun q _ => ((continuous_id.matrix_elem p q).continuousAt.comp ((((continuous_id.matrix_mul continuous_const).continuousAt).mul
        c).sub continuousAt_const)).abs).pow 2)) continuousAt_const (by
          rw [show of (1 : aux_sym_5046 D.n ℝ) = 1 from rfl, inv_one, one_mul, mul_one, sub_self]; simpa using mul_pos aux_sym_5940 aux_sym_3731)
  obtain ⟨δ, δ0, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun u m i v => ?_⟩
  replace b : ∀ p, S * (∑ q, |(u * t i * u⁻¹ - t i) p q|) ^ 2 < η * μ := b (y := u) ((dist_pi_lt_iff δ0).2 fun p =>
    (dist_pi_lt_iff δ0).2 fun q => ((m p q).trans (min_le_left _ _)).trans_lt (half_lt_self δ0)) i
  generalize u * t i * u⁻¹ - t i = A at b
  have k : ‖A *ᵥ v‖ ≤ √(η * μ / S) * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (norm_sum_le_of_le _ fun q _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _))).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ((le_div_iff₀' S0).2 (b p).le)) (norm_nonneg v)))
  refine (a _).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) S0.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left (a v).1 aux_sym_5940.le)))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

section
variable (c : ℕ) (η : ℝ) (D : AuxStruct54) (y₀ : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℝ)
structure AuxNs2214 (k : ℕ) (Γ : Subgroup (aux_sym_5527 D.n)) (Ω : Set (aux_sym_3583 D.n ℝ)) {ι : Type} [MulAction Γ ι] (s : ι → Fin 2) (l : ι → aux_sym_5046 D.n ℝ)
    (f : ι → aux_sym_3583 D.n ℝ → ℂ) : Prop where
  cls : ∀ a, ∀ y ∈ aux_sym_4831 D (l a), ∃ h ∈ aux_sym_11009 D, h *ᵥ y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ aux_sym_11009 D, h *ᵥ y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ α ∈ aux_sym_11009 D, l a * α = α * t i ∧
    ∀ v, c * k ^ 2 * aux_sym_8639 D (h *ᵥ y₀) ((α - h) *ᵥ v) ≤ aux_sym_8639 D y₀ v
  aux_sym_5198 : ∀ h ∈ aux_sym_11009 D, h *ᵥ y₀ ∈ Ω → ∀ a : Fin 2 → ι, (∀ i, s (a i) = i ∧
    ∀ v, aux_sym_8639 D (h *ᵥ y₀) ((l (a i) * h - h * t i) *ᵥ v) ≤ η * aux_sym_8639 D y₀ v) → ∀ x, (∀ i, x ∈ aux_sym_4831 D (l (a i))) → aux_sym_995 D 1 x (h *ᵥ y₀) →
      ∃ x', (∀ i, x' ∈ aux_sym_4831 D (l (a i))) ∧ f (a 0) x' = f (a 1) x' ∧ aux_sym_995 D (1 / k) x' x
  grp : ∀ γ ∈ Γ, aux_sym_7426 ℝ γ ∈ aux_sym_11009 D ∧ (∀ y ∈ Ω, aux_sym_47 γ y ∈ Ω) ∧ ∀ y ∈ D.X, aux_sym_47 γ y = y → γ = 1
  fin : ∀ r, {γ ∈ Γ | aux_sym_995 D r (aux_sym_47 γ y₀) y₀}.Finite
  eqv : ∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * aux_sym_7426 ℝ γ.1 = aux_sym_7426 ℝ γ.1 * l a ∧
    ∀ y ∈ aux_sym_4831 D (l a), f (γ • a) (aux_sym_47 γ.1 y) = D.aux_sym_9256 (aux_sym_364 D γ.1) y ^ k * f a y
  aux_sym_2926 : ∀ a, D.aux_sym_8435 (f a) ∧ ∀ y ∈ aux_sym_4831 D (l a), aux_sym_2804 D k (f a) y ≤ 1
def aux_sym_6959 : Prop := ∀ k, c ≤ k → ∀ (Γ : Subgroup (aux_sym_5527 D.n)) Ω (ι : Type) [MulAction Γ ι] s l (f : ι → _), AuxNs2214 c η D y₀ t k Γ Ω s l f →
  ∃ u, D.aux_sym_8435 u ∧ (∀ y ∈ D.X, aux_sym_2804 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * u y) ∧
    ∀ a, ∀ y ∈ aux_sym_4831 D (l a), (∀ x, aux_sym_995 D 1 x y → x ∈ Ω) → aux_sym_2804 D k (u - f a) y ≤ 1 / 2
end

theorem matrix_ring_hom_eq_lem_2 {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ} (r : g.rank = n) (e : n = m) : ∃ (Φ : aux_sym_5046 n ℝ ≃+* aux_sym_5046 m ℝ)
    (g' : Matrix (Fin n) (Fin m) ℝ), (∀ h, Φ h * g = g * h) ∧ (∀ v, g' *ᵥ g *ᵥ v = v) ∧ ∀ v, g *ᵥ g' *ᵥ v = v := by
  subst e
  have u : IsUnit g.det := (isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun ℝ).symm))))
  have z := u.ne_zero
  exact ⟨⟨⟨fun h => g * h * g⁻¹, fun h => g⁻¹ * h * g, fun h => by simp [mul_assoc, z], fun h => by simp [mul_assoc, z]⟩,
    fun a b => by simp [mul_assoc, z], fun a b => by simp [mul_add, add_mul]⟩, g⁻¹, fun h => nonsing_inv_mul_cancel_right _ _ u,
    fun v => by simp [z], fun v => by simp [z]⟩
theorem of_complex_lem_897 {D : AuxStruct54} {f j : aux_sym_3583 D.n ℝ → ℂ} (a : D.aux_sym_8435 f) (b : D.aux_sym_8435 j) (k : ℕ) : D.aux_sym_8435 fun x => f x * j x ^ k :=
  let ⟨φ, a1, a2⟩ := a; let ⟨ψ, aux_sym_8407, aux_sym_6691⟩ := b; ⟨fun v => φ v * ψ v ^ k, a1.mul (aux_sym_8407.pow k), fun y m => by simp only [a2 y m, aux_sym_6691 y m]⟩

theorem aux_eq_lem_1996 (cn : auxDef_10560) (tr : aux_sym_10769) (gp : auxDef_144) (st : auxDef_10267) (D₁ : AuxStruct54) (t₁ : Fin 2 → aux_sym_5046 D₁.n ℝ) {η : ℝ} (aux_sym_5940 : 0 < η)
    (a1 : ∀ i, aux_sym_4497 D₁ (t₁ i) ∧ t₁ i * t₁ i = 1 ∧ t₁ i *ᵥ D₁.y₀ = D₁.y₀) (a2 : ∀ v ∈ D₁.pp D₁.y₀, (∀ i, t₁ i *ᵥ v = -v) → v = 0) :
    ∃ c, ∀ D g t, aux_sym_10481 D₁ D g → (∀ i, t i * g = g * t₁ i) → aux_sym_6959 c η D (g *ᵥ D₁.y₀) t := by
  obtain ⟨c₂, e2⟩ := aux_sym_6188 (D := D₁) aux_sym_10665.P.aux_sym_4150
  obtain ⟨δ, δ0, h_step_52365, aux_sym_7858⟩ := aux_le_lem_7784 aux_sym_10665.P.aux_sym_4150 t₁ aux_sym_5940
  obtain ⟨c₁, st⟩ := st D₁ t₁ δ a1 a2 δ0
  refine ⟨c₁ + c₂ + 1, fun D g t r ht k aux_sym_5653 Γ Ω ι _ s l f w => ?_⟩
  obtain ⟨Φ, g', p1, p2, aux_sym_838⟩ := matrix_ring_hom_eq_lem_2 r.1 r.2.1
  obtain ⟨T1, aux_sym_1183, -, aux_sym_6445, j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_3388⟩ := tr D₁ D g r
  obtain ⟨-, -, g1, -⟩ := gp D₁
  clear tr gp a1 a2
  have mv : ∀ h v, Φ h *ᵥ g *ᵥ v = g *ᵥ h *ᵥ v := fun h v => by rw [mulVec_mulVec, p1, mulVec_mulVec]
  have inj : ∀ x y, g *ᵥ x = g *ᵥ y ↔ x = y := fun x y => ⟨fun e => by rw [← p2 x, e, p2], congrArg _⟩
  have al : ∀ P : aux_sym_3583 D.n ℝ → Prop, (∀ x, P (g *ᵥ x)) → ∀ y, P y := fun P h y => aux_sym_838 y ▸ h _
  obtain rfl : t = fun i => Φ (t₁ i) := funext fun i => ext_iff_mulVec.2 (al _ fun v => by rw [mv, mulVec_mulVec, ht, mulVec_mulVec])
  obtain ⟨l, rfl⟩ : ∃ l₁ : ι → aux_sym_5046 D₁.n ℝ, l = fun a => Φ (l₁ a) := ⟨fun a => Φ.symm (l a), by simp⟩
  have aux_sym_4537 : ∀ x, g *ᵥ x ∈ D.X ↔ x ∈ D₁.X := fun x => ⟨fun m => let ⟨_, a, b⟩ := T1.surjOn m; (inj _ _).1 b ▸ a, fun m => T1.mapsTo m⟩
  have fx : ∀ h x, g *ᵥ x ∈ aux_sym_4831 D (Φ h) ↔ x ∈ aux_sym_4831 D₁ h := fun h x => and_congr (aux_sym_4537 x) (by rw [mv, inj])
  have cl : ∀ ρ x y, aux_sym_995 D ρ (g *ᵥ x) (g *ᵥ y) ↔ aux_sym_995 D₁ ρ x y := fun ρ x y => and_congr (aux_sym_4537 x) (by
    rw [← mulVec_sub, ← aux_sym_8639, aux_sym_1183, aux_sym_8639])
  have aux_sym_5088 : ∀ h, Φ h ∈ aux_sym_11009 D ↔ h ∈ aux_sym_11009 D₁ := fun h => (aux_sym_3388 h _ (p1 h)).2.1
  have aux_sym_3336 : ∀ x ∈ D₁.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn D₁).2.2.2.2
    exact (b x m).1.ne (by rw [← (aux_sym_725 x m).1, z]; simp)
  have aux_sym_10648 : ∀ (F : aux_sym_3583 D.n ℝ → ℂ) F₁, ∀ x ∈ D₁.X, F (g *ᵥ x) = F₁ x * j x ^ k → aux_sym_2804 D k F (g *ᵥ x) = aux_sym_2804 D₁ k F₁ x := fun F F₁ x m e => by
    rw [aux_sym_2804, aux_sym_2804, e, ← (aux_sym_725 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have aux_sym_5926 : ∀ a, ∀ x ∈ D₁.X, f a (g *ᵥ x) = f a (g *ᵥ x) * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (aux_sym_3336 x m), one_pow, mul_one]
  obtain ⟨φ, aux_sym_1323, aux_sym_1492⟩ : ∃ φ : aux_sym_5527 D.n →* GL (Fin D₁.n) ℝ, Function.Injective φ ∧ ∀ γ, Φ (φ γ).1 = aux_sym_7426 ℝ γ :=
    ⟨Units.map (Φ.symm.toRingHom.comp (Int.castRingHom ℝ).mapMatrix).toMonoidHom, Units.map_injective
      (Φ.symm.injective.comp (Matrix.map_injective Int.cast_injective)), fun γ => Φ.apply_symm_apply _⟩
  have ac : ∀ γ x, g *ᵥ (φ γ).1 *ᵥ x = aux_sym_47 γ (g *ᵥ x) := fun γ x => by rw [← mv, aux_sym_1492]; rfl
  have h_step_54540 : ∀ γ ∈ Γ, (φ γ).1 ∈ aux_sym_11009 D₁ := fun γ m => (aux_sym_5088 _).1 (aux_sym_1492 γ ▸ (w.grp γ m).1)
  have aux_sym_4775 : ∀ γ ∈ Γ, ∀ x ∈ D₁.X, D.aux_sym_9256 (aux_sym_364 D γ) (g *ᵥ x) * j x = j ((φ γ).1 *ᵥ x) * D₁.aux_sym_9256 ((φ γ).1.map ofReal) x := fun γ m x n => by
    have := aux_sym_3388 _ _ (p1 (φ γ).1)
    have := this.2.2 (this.1.2 (g1 _ (h_step_54540 γ m)).1) x n
    rwa [aux_sym_1492] at this
  have aux_sym_5270 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  letI : MulAction (Γ.map φ) ι := MulAction.compHom ι (Γ.equivMapOfInjective φ aux_sym_1323).symm.toMonoidHom
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := st k (by omega) (Γ.map φ) {x | g *ᵥ x ∈ Ω} ι s l
    (fun a b => {x ∈ aux_sym_4831 D₁ (l a) ∩ aux_sym_4831 D₁ (l b) | f a (g *ᵥ x) = f b (g *ᵥ x)}) (fun a x => f a (g *ᵥ x) * (j x)⁻¹ ^ k)
    ⟨fun a y m => by
      obtain ⟨h, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := w.cls a _ ((fx _ y).2 m)
      obtain ⟨h, rfl⟩ := Φ.surjective h
      exact ⟨h, (aux_sym_5088 h).1 aux_sym_8407, (inj _ _).1 ((mv _ _).symm.trans aux_sym_6691), Φ.injective (by rwa [map_mul, map_mul])⟩,
    fun h aux_sym_8407 aux_sym_6691 i => by
      obtain ⟨a, c1, α, c2, aux_sym_10146, aux_sym_10046⟩ := w.den _ ((aux_sym_5088 h).2 aux_sym_8407) (by rwa [mv]) i
      obtain ⟨α, rfl⟩ := Φ.surjective α
      have b := g1 h aux_sym_8407
      have e : h * (h⁻¹ * α) = α := mul_nonsing_inv_cancel_left _ _ b.1.1.1
      refine ⟨a, c1, h⁻¹ * α, (g1 _ b.2.1).2.2 α ((aux_sym_5088 α).1 c2), e2 _ k aux_sym_5270 fun v => ?_, by
        rw [e]; exact Φ.injective (by rwa [map_mul, map_mul])⟩
      have := aux_sym_10046 (g *ᵥ v)
      rw [← map_sub, mv, mv, aux_sym_1183, aux_sym_1183] at this
      rw [← aux_eq_lem_15528 b.1.1, mulVec_mulVec, mul_sub, e, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sq_nonneg _))
        ((aux_sym_10665.P.aux_sym_283 (b.1.2 _ aux_sym_10665.P.aux_sym_4150)).2.posSemidef.dotProduct_mulVec_nonneg _)).trans this,
    fun h aux_sym_8407 aux_sym_6691 a b s0 s1 n0 n1 x m c => by
      have aux_sym_5404 := (g1 h aux_sym_8407).1.1
      have n : ∀ i a, W.aux_sym_7106 D₁ δ h (t₁ i) (l a) → ∀ v, aux_sym_8639 D (Φ h *ᵥ g *ᵥ D₁.y₀) ((Φ (l a) * Φ h - Φ h * Φ (t₁ i)) *ᵥ v) ≤
          η * aux_sym_8639 D (g *ᵥ D₁.y₀) v := fun i a ⟨u, d1, d2, d3⟩ => al _ fun v => by
        rw [← map_mul, ← map_mul, ← map_sub, mv, mv, aux_sym_1183, aux_sym_1183, show l a * h - h * t₁ i = h * (u * t₁ i * u⁻¹ - t₁ i) by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← d3, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (g1 u d1).1.1.1],
          ← mulVec_mulVec, aux_eq_lem_15528 aux_sym_5404]
        exact aux_sym_7858 u d2 i v
      obtain ⟨x', d1, d2, d3⟩ := w.aux_sym_5198 _ ((aux_sym_5088 h).2 aux_sym_8407) (by rwa [mv]) ![a, b] (Fin.forall_fin_two.2 ⟨⟨s0, n 0 a n0⟩, s1, n 1 b n1⟩)
        (g *ᵥ x) (Fin.forall_fin_two.2 ⟨(fx _ _).2 m.1, (fx _ _).2 m.2⟩) (by
          rw [mv, cl]; exact ⟨c.1, c.2.trans (pow_le_pow_left₀ δ0.le h_step_52365 2)⟩)
      rw [← aux_sym_838 x'] at d1 d2 d3
      exact ⟨_, ⟨⟨(fx _ _).1 (d1 0), (fx _ _).1 (d1 1)⟩, d2⟩, (cl _ _ _).1 d3⟩,
    fun _ _ _ m => m.1⟩
    (by
      rintro _ ⟨γ, m, rfl⟩
      exact ⟨h_step_54540 γ m, fun y n => by rw [Set.mem_setOf_eq, ac]; exact (w.grp γ m).2.1 _ n, fun y n e => by
        rw [(w.grp γ m).2.2 _ ((aux_sym_4537 y).2 n) (by rw [← ac, e]), map_one]⟩)
    (fun ρ => ((w.fin ρ).image φ).subset (by
      rintro _ ⟨⟨γ, m, rfl⟩, n⟩
      exact ⟨γ, ⟨m, by rwa [← ac, cl]⟩, rfl⟩))
    (fun γ a => by
      obtain ⟨γ, rfl⟩ := (Γ.equivMapOfInjective φ aux_sym_1323).surjective γ
      rw [show Γ.equivMapOfInjective φ aux_sym_1323 γ • a = γ • a from congrArg (· • a) (MulEquiv.symm_apply_apply _ γ),
        show (Γ.equivMapOfInjective φ aux_sym_1323 γ).1 = φ γ.1 from rfl]
      obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := w.eqv γ a
      refine ⟨aux_sym_8407, Φ.injective (by rwa [map_mul, map_mul, aux_sym_1492]), fun y m => ?_⟩
      have z := aux_sym_3336 y m.1
      have z' := aux_sym_3336 _ ((g1 _ (h_step_54540 _ γ.2)).1.2 y m.1)
      rw [ac, aux_sym_5404 _ ((fx _ _).2 m), eq_div_of_mul_eq z (aux_sym_4775 _ γ.2 y m.1), div_pow, mul_pow, inv_pow, inv_pow]
      field_simp)
    (fun a => ⟨of_complex_lem_897 ((aux_sym_6445 _).1 (w.aux_sym_2926 a).1) aux_sym_4350.1 k, fun y m => (aux_sym_10648 _ _ y m.1 (aux_sym_5926 a y m.1)).ge.trans ((w.aux_sym_2926 a).2 _ ((fx _ _).2 m))⟩)
    fun a b y m => congrArg (· * _) m.2
  refine ⟨fun y => u (g' *ᵥ y) * j (g' *ᵥ y) ^ k, (aux_sym_6445 _).2 (by simpa only [p2] using of_complex_lem_897 u1 aux_sym_7167.1 k), al _ fun x m => ?_,
    fun a => al _ fun x m o => ?_⟩
  · rw [aux_sym_4537] at m
    refine ⟨(aux_sym_10648 _ u x m (by simp only [p2])).trans_le ((aux_sym_8753 x m).1.trans (Nat.cast_le.2 (by omega))), fun γ n => ?_⟩
    beta_reduce
    rw [← ac, p2, p2, (aux_sym_8753 x m).2 _ ⟨γ, n, rfl⟩, mul_right_comm, ← mul_pow, mul_comm _ (j _), ← aux_sym_4775 γ n x m]
    ring
  · rw [fx] at m
    exact (aux_sym_10648 _ _ x m.1 (by rw [Pi.sub_apply, Pi.sub_apply, p2, sub_mul, ← aux_sym_5926 a x m.1])).trans_le
      (aux_sym_10939 a x m fun z n => o _ ((cl _ _ _).2 n))

end aux_sym_6671.aux_sym_6529.Std
