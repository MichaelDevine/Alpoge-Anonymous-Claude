import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1874CoreArithmeticNs1036
import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1452CoreArithmeticNs3006
import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l}

theorem core_arithmetic_prop_lem_178 {F : Type} [Field F] [Finite F] (convexMeasureDef_662 : IsMatrixDetExistsPred12 F) {u : Fˣ} (hu : 16 < orderOf u) (γ : MatrixLinearNs2206 H F) (δ : CoreArithmeticNs654 H F) {k : Type} [Field k] (χ : F →+* k)
    {S : Submonoid (CoreArithmeticNs1920 n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (hi : H.wt i ≠ 0) {π : CoreArithmeticNs1920 n k} (pc : ∀ y, Commute π (ad H.L k y))
    (pi : π *ᵥ Pi.single i 1 = Pi.single i 1) {MatrixLinearNs2764 : Set (Fin n)} (matrix_linear_le_lem_2040 : ∀ b ∈ MatrixLinearNs2764, π *ᵥ Pi.single b 1 = 0)
    (polynomial_rings_le_lem_1078 : ∀ b, H.wt b ≠ 0 → b ∉ MatrixLinearNs2764 → π *ᵥ Pi.single b 1 = Pi.single b 1) {g} (hg : g ∈ S)
    (cm : ∀ ν u, H.wt i ⬝ᵥ ν = 0 → (∀ b ∈ MatrixLinearNs2764, H.wt b ⬝ᵥ ν = 0) → g * H.tensorPower ν u = H.tensorPower ν u * g)
    {v : IsPolynomialRingsEqPred490 n k} {z : k} (v0 : v ≠ 0) (coreArithmeticDef_584 : π *ᵥ v = v) (core_arithmetic_eq_lem_15176 : χ.mapMatrix g *ᵥ v = z • v) (hz : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  classical
  have γ' := γ.map χ
  have pa : ∀ y, ad H.L k (π *ᵥ y) = π * ad H.L k y := fun y => Matrix.ext_of_mulVec_single fun b => by
    rw [matrix_eq_lem_1910, mulVec_mulVec, ← (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 y, mulVec_neg]
  have z0 : ∀ {a a' m ν}, MatrixLinearNs510 H a a' m ν → π *ᵥ Pi.single a 1 = Pi.single a 1 → ∀ b ∈ MatrixLinearNs2764, H.wt b ⬝ᵥ ν = 0 := fun {a a' m ν} c e b f => by
    obtain ⟨q, hq, cont_eq_zero_lem⟩ := γ'.coreArithmeticDef_20 (γ'.artin_galois_exists_lem_268 c)
    have e1 := pa (Pi.single a 1)
    have e2 := c.matrix_linear_exists_lem_284 γ'.toArtinGaloisNs636 hq (matrix_linear_mem_lem_176 b)
    rw [e] at e1
    rw [e1, mulVec_mulVec, mul_assoc, ((pc _).mul_right (pc _)).eq, (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec _ _ π, matrix_linear_le_lem_2040 b f, mulVec_zero, mulVec_zero,
      mulVec_zero, zero_add] at e2
    exact by_contra fun t => ((MatrixLinearNs2.small γ'.toArtinGaloisNs636 t (by have := c.IsMvpolyPolyCardExistsPred10 b; omega) (by have := c.IsMvpolyPolyCardExistsPred10 b; omega)).mul cont_eq_zero_lem).ne_zero (by simpa using congrFun e2 b)
  obtain ⟨j, m, ν, c⟩ := γ.submodule_eq_lem_354.matrix_linear_exists_lem_1036 hi
  have pj := polynomial_rings_le_lem_1078 j c.matrix_linear_ne_zero_lem_6 fun f => by have := z0 c pi j f; have := c.core_arithmetic_eq_lem_9840; omega
  let A := AddSubgroup.zmultiples (H.wt i)
  have hA : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ A ↔ a = i ∨ a = j) := fun a f => ⟨fun ⟨s, e⟩ => by
    have := c.IsMvpolyPolyCardExistsPred10 a
    rw [← e, smul_dotProduct, c.two, smul_eq_mul] at this
    obtain rfl | rfl | rfl : s = 1 ∨ s = -1 ∨ s = 0 := by omega
    exacts [.inl (H.one _ _ (by simp [← e]) f), .inr (H.one _ _ (by simp [← e, c.mvpoly_poly_eq_lem_14]) f), (f (by simp [← e])).elim],
    by rintro (rfl | rfl); exacts [AddSubgroup.mem_zmultiples _, c.mvpoly_poly_eq_lem_14 ▸ neg_mem (AddSubgroup.mem_zmultiples _)]⟩
  let B := U H (⊤ : Subring F) (H.wt '' MatrixLinearNs2764)
  have bi : ∀ {P : CoreArithmeticNs1920 n F → Prop}, P 1 → (∀ b ∈ MatrixLinearNs2764, ∀ s, P (x H b s)) → (∀ a b, P a → P b → P (a * b)) → ∀ y ∈ B, P y :=
    fun a b d y => MatrixLinearNs2.matrix_linear_prop_lem_938 a (fun e f ⟨q, r, s⟩ t _ => b e (H.one _ _ s.symm f ▸ r) t) d
  have norm_sum_eq_lem_28 : ∀ a ∈ G H A ⊤, ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y' := fun a => MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := fun a => ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y')
    (fun u _ y f => (MatrixLinearNs2.matrix_linear_exists_lem_1222 (MatrixLinearNs2.matrix_linear_mem_lem_2716 u⁻¹) f).imp fun y' e => ⟨e.1, by
      rw [← one_mul y, ← MatrixLinearNs2.matrix_linear_eq_lem_11394 (H := H) u, mul_assoc _ _ y, e.2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (MatrixLinearNs2.matrix_linear_eq_lem_11394 u), mul_one]⟩)
    (fun a f e s _ y t => ⟨y, t, bi (P := fun y => Commute y (x H a s)) (Commute.one_left _) (fun b q r => by
      have e1 := pa (Pi.single a 1)
      have e2 := pa (Pi.single b 1)
      rw [show π *ᵥ Pi.single a 1 = Pi.single a 1 from ((hA a f).1 e).elim (fun t => t ▸ pi) fun t => t ▸ pj] at e1
      rw [matrix_linear_le_lem_2040 b q, sum_eq_zero_lem_176] at e2
      have : Commute (ad H.L k (Pi.single b 1)) (ad H.L k (Pi.single a 1)) := by
        rw [Commute, SemiconjBy, e1, ← mul_assoc, ← (pc _).eq, ← e2, (pc _).eq, mul_assoc, ← e2, mul_zero, zero_mul]
      have := ((Commute.one_right _).add_right (this.smul_right (χ s))).add_right ((this.pow_right 2).smul_right (Ring.inverse 2 * χ s ^ 2))
      refine map_injective χ.injective (show χ.mapMatrix _ = χ.mapMatrix _ from ?_)
      rw [map_mul, map_mul, matrix_eq_lem_446 _ γ.two, matrix_eq_lem_446 _ γ.two]
      exact ((Commute.one_left _).add_left (this.smul_left _)).add_left ((this.pow_left 2).smul_left _)) (fun _ _ => Commute.mul_left) y t⟩)
    fun a b p q y f => let ⟨s, s1, s2⟩ := p y f; let ⟨t, t1, t2⟩ := q s s1; ⟨t, t1, by rw [← mul_assoc, s2, mul_assoc, t2, mul_assoc]⟩
  have artin_galois_le_lem_818 : ∀ {a b s t}, b ∈ G H A ⊤ → s ∈ B → t ∈ B → ∃ r ∈ B, a * s * (b * t) = a * b * r := fun {a b s t} mvpoly_poly_eq_lem_1986 s1 t1 =>
    let ⟨r, r1, r2⟩ := norm_sum_eq_lem_28 _ mvpoly_poly_eq_lem_1986 s s1; ⟨_, mul_mem r1 t1, by rw [mul_assoc, ← mul_assoc s, r2]; simp only [mul_assoc]⟩
  have submoduleDef_184 := (Subring.topEquiv (R := F)).symm
  have := submoduleDef_184.isLocalRing
  obtain ⟨Λ', l1, sqrtNormIntegralDef⟩ : ∃ Λ', g ∈ G H Λ' ⊤ ∧ ∀ b ∈ Finset.univ, H.wt b ≠ 0 → H.wt b ∈ Λ' → b ∈ MatrixLinearNs2764 ∨ b = i ∨ b = j := by
    generalize (Finset.univ : Finset (Fin n)) = s
    refine Finset.induction_on s ⟨Λ, h1 hg, by simp⟩ fun b s _ ⟨Λ', l1, sqrtNormIntegralDef⟩ => ?_
    by_cases f : H.wt b ≠ 0 → b ∈ MatrixLinearNs2764
    · exact ⟨Λ', l1, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun a _ => .inl (f a), sqrtNormIntegralDef⟩⟩
    obtain ⟨f1, f2⟩ := Classical.not_imp.1 f
    obtain ⟨_, _, η, d⟩ := γ.submodule_eq_lem_354.matrix_linear_exists_lem_1036 f1
    have dt : ∀ a, H.wt a ⬝ᵥ ((2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) = 2 * H.wt a ⬝ᵥ η - H.wt i ⬝ᵥ η * H.wt a ⬝ᵥ ν := fun a => by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨d1, d2⟩ := d.IsMvpolyPolyCardExistsPred10 i
    refine ⟨_, CoreArithmeticNs1874.derivDef_60 (ν := (2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) (γ.map submoduleDef_184.toRingHom) (δ.map submoduleDef_184.toRingHom) l1 fun q r t => by_contra fun o => t ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ t => .inr ?_, fun a q r t => sqrtNormIntegralDef a q r t.1⟩⟩
    · have := congrFun₂ (cm _ u (by rw [dt, c.two]; ring) fun a t => by rw [dt, z0 c pi a t, z0 d (polynomial_rings_le_lem_1078 b f1 f2) a t]; simp) q r
      rw [ArtinGaloisNs1828.tensorPower, mul_diagonal, diagonal_mul, mul_comm] at this
      refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (orderOf_dvd_sub_iff_zpow_eq_zpow.2 (Units.ext (mul_right_cancel₀ o this)).symm) ?_)
      have := c.IsMvpolyPolyCardExistsPred10 q; have := c.IsMvpolyPolyCardExistsPred10 r; have := d.IsMvpolyPolyCardExistsPred10 q; have := d.IsMvpolyPolyCardExistsPred10 r
      rw [dt, dt]
      generalize H.wt i ⬝ᵥ η = e at *
      interval_cases e <;> omega
    · have t1 := (dt b).symm.trans (MatrixLinearNs2.core_arithmetic_iff_lem_902.1 t).2
      have := c.IsMvpolyPolyCardExistsPred10 b
      rw [d.two] at t1
      obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ : H.wt b ⬝ᵥ ν = 2 ∧ H.wt i ⬝ᵥ η = 2 ∨ H.wt b ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ η = -2 := by
        generalize H.wt i ⬝ᵥ η = e at *
        interval_cases e <;> omega
      exacts [.inl (γ.submodule_eq_lem_354.matrix_linear_eq_of_matrix_lem_4 c d e1 e2), .inr (γ.submodule_eq_lem_354.matrix_linear_eq_of_matrix_lem_4 c.symm d (by simp [e1]) (by simp [c.mvpoly_poly_eq_lem_14, e2]))]
  obtain ⟨g, a1, y, core_arithmetic_le_lem_1694, rfl⟩ := MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := fun g => ∃ a ∈ G H A ⊤, ∃ y ∈ B, g = a * y)
    (fun t _ => ⟨_, matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.matrix_linear_mem_lem_2716 t), 1, one_mem _, (mul_one _).symm⟩)
    (fun b q r s _ => (sqrtNormIntegralDef b (Finset.mem_univ b) q r).elim (fun f => ⟨1, one_mem _, _, matrix_linear_ne_zero_lem_592 q (Set.mem_image_of_mem _ f) trivial, (one_mul _).symm⟩)
      fun f => ⟨_, matrix_linear_le_lem_2054 q ((hA b q).2 f) trivial, 1, one_mem _, (mul_one _).symm⟩)
    (by rintro _ _ ⟨a, a1, s, s1, rfl⟩ ⟨b, mvpoly_poly_eq_lem_1986, t, t1, rfl⟩; exact ⟨_, mul_mem a1 mvpoly_poly_eq_lem_1986, artin_galois_le_lem_818 mvpoly_poly_eq_lem_1986 s1 t1⟩) l1
  obtain ⟨w, hw⟩ := γ.two
  rw [map_mul, ← mulVec_mulVec, bi (P := fun y => χ.mapMatrix y *ᵥ v = v) (by rw [map_one, one_mulVec]) (fun b q s => by
    have : ad H.L k (Pi.single b 1) *ᵥ v = 0 := by rw [← coreArithmeticDef_584, mulVec_mulVec, ← (pc _).eq, ← pa, matrix_linear_le_lem_2040 b q, sum_eq_zero_lem_176, zero_mulVec]
    rw [matrix_eq_lem_446 _ γ.two]
    simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero, one_mulVec])
    (fun a b p q => by rw [map_mul, ← mulVec_mulVec, q, p]) y core_arithmetic_le_lem_1694] at core_arithmetic_eq_lem_15176
  obtain ⟨-, r, r1, s1⟩ := finrankSubmoduleDef_8 γ δ c hA convexMeasureDef_662 (S := ⟨⟨{a | a ∈ G H A ⊤ ∧ ∃ y ∈ B, a * y ∈ S}, fun {a b} ⟨a1, s, s1, s2⟩ ⟨mvpoly_poly_eq_lem_1986, t, t1, t2⟩ =>
      let ⟨r, r1, r2⟩ := artin_galois_le_lem_818 (a := a) mvpoly_poly_eq_lem_1986 s1 t1; ⟨mul_mem a1 mvpoly_poly_eq_lem_1986, r, r1, r2 ▸ mul_mem s2 t2⟩⟩, one_mem _, 1, one_mem _, mul_mem (one_mem S) (one_mem S)⟩)
    (fun _ a => a.1) (fun t a => ⟨matrix_linear_ne_zero_lem_222 a, 1, one_mem _, mul_mem (h2 a) (one_mem S)⟩) χ ⟨a1, y, core_arithmetic_le_lem_1694, hg⟩ v0 core_arithmetic_eq_lem_15176 hz (a / 3)
  obtain ⟨r', -, matrix_linear_le_lem_238, -⟩ := γ.combinatorics_graph_eq_lem_2150 r1
  have e := MatrixLinearNs2.matrix_linear_exists_lem_1462 (MatrixLinearNs2.matrix_linear_eq_lem_7682 γ.toArtinGaloisNs636 hi (a / 3)) matrix_linear_le_lem_238
  have := mul_mem (mul_mem (mul_mem (h2 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 ν w)) s1) (h2 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 (-ν) w))) (core_arithmetic_mem_lem_56 s1 e (mul_eq_one_comm.1 e))
  rwa [← mul_assoc (H.tensorPower ν w), matrix_linear_eq_zero_lem_672, mul_assoc _ _ r,
    (bi (P := Commute (H.tensorPower ν w)) (Commute.one_right _) (fun b q s => by
      rw [Commute, SemiconjBy, matrix_linear_eq_zero_lem_672, z0 c pi b q, _root_.zpow_zero, Units.val_one, one_mul]) (fun _ _ => Commute.mul_right) r r1).eq,
    mul_assoc (x H i _), mul_assoc r, MatrixLinearNs2.combinatorics_graph_eq_lem_540, mul_one, mul_assoc, ← mul_assoc r, matrix_linear_le_lem_238, one_mul, γ.coeff_abs_exists_lem_6 hi, c.two, zpow_ofNat, Units.val_pow_eq_pow_val, hw,
    show (2 : F) ^ 2 * (a / 3) + -(a / 3) = a by have := γ.three.ne_zero; field_simp; ring] at this

structure CoreArithmeticNs3224 (p : ℕ) {W : Type} [CommRing W] [IsLocalRing W] (σ : W →+* W) : Prop where
  hp : p.Prime
  reg : IsRegular (p : W)
  max : maximalIdeal W = .span {(p : W)}
  fr : CoreArithmeticNs1734.Lift p σ
theorem core_arithmetic_eq_lem_11510 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) {p} (e : CoreArithmeticNs1734.Loc p) : CoreArithmeticNs3224 p e.artinGaloisDef_1360 :=
  let ⟨⟨_, _, a⟩, b, _, c, _⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  ⟨e.v.hp.1, b.1, a.trans (congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (by simp)))), c⟩
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
instance h_step_hyp_436 : IsLocalHom (σ.eqLocus (.id W)).subtype := ⟨fun a h => let ⟨b, e⟩ := h.exists_right_inv
  IsUnit.of_mul_eq_one ⟨b, h.mul_left_cancel ((congrArg (· * σ b) a.2.symm).trans (by rw [← map_mul]; exact (congrArg σ e).trans ((map_one σ).trans e.symm)))⟩
    (Subtype.ext e)⟩
instance : IsLocalRing (σ.eqLocus (.id W)) := (σ.eqLocus (.id W)).subtype.domain_isLocalRing
theorem CoreArithmeticNs3224.tensor_liouville_le_lem_2 (w : CoreArithmeticNs3224 p σ) {a : W} : residue W a = 0 ↔ (p : W) ∣ a := by rw [residue_eq_zero_iff, w.max, Ideal.mem_span_singleton]
theorem CoreArithmeticNs3224.computable_abs_exists_lem (w : CoreArithmeticNs3224 p σ) {c : ℕ} (h : c < p) : IsUnit (c.factorial : σ.eqLocus (.id W)) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField W) (w.hp.coprime_factorial_of_lt h)
  refine isUnit_of_map_unit ((residue W).comp (Subring.subtype _)) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue W) p, w.tensor_liouville_le_lem_2.2 dvd_rfl, mul_zero, zero_add, ← map_natCast ((residue W).comp (σ.eqLocus (.id W)).subtype)] at e
theorem CoreArithmeticNs3224.discr_finrank_dvd_lem (w : CoreArithmeticNs3224 p σ) (j : ℕ) {a : σ.eqLocus (.id W)} (h : (p : W) ^ j ∣ a.1) : (p : σ.eqLocus (.id W)) ^ j ∣ a :=
  let ⟨b, e⟩ := h; ⟨⟨b, (w.reg.pow j).left (by simpa [e] using (a.2 : σ a = a))⟩, Subtype.ext (by simpa using e)⟩
theorem CoreArithmeticNs3224.deriv_coeff_abs_mem_lem [Fact p.Prime] (w : CoreArithmeticNs3224 p σ) : ∃ (ψ : σ.eqLocus (.id W) →+* ZMod p) (χ : ZMod p →+* ResidueField W),
    χ.comp ψ = (residue W).comp (Subring.subtype _) := by
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue W) p).symm.trans (w.tensor_liouville_le_lem_2.2 dvd_rfl))
  let χ := ZMod.castHom (dvd_refl p) (ResidueField W)
  let e := RingEquiv.ofBijective χ.rangeRestrict ⟨fun _ _ h => χ.injective (congrArg Subtype.val h), χ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (((residue W).comp (Subring.subtype _)).codRestrict _ fun a => (bot_le : ⊥ ≤ χ.fieldRange)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (by
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub]
      have := w.fr a
      rw [show σ a = a from a.2] at this
      exact w.tensor_liouville_le_lem_2.2 (Ideal.mem_span_singleton.1 this)))), χ,
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem matrix_exists_lem_134 (γ : MatrixLinearNs2206 H (σ.eqLocus (.id W))) (δ : CoreArithmeticNs654 H (σ.eqLocus (.id W))) {g : CoreArithmeticNs1920 n W} (hg : g ∈ G H Λ ⊤) (e : g.map σ = g) :
    ∃ g₀ ∈ G H Λ ⊤, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := by
  have γ' := γ.map (Subring.subtype _)
  obtain ⟨g, rfl⟩ : ∃ g₀, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := ⟨of fun a b => ⟨g a b, congrFun₂ e a b⟩, rfl⟩
  obtain ⟨g', e'⟩ := ((isUnit_iff_isUnit_det g).2 (isUnit_of_map_unit (Subring.subtype _) _ (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (γ'.matrix_linear_prop_lem_1686 hg).1))).exists_right_inv
  have s := core_arithmetic_mem_of_matrix_inj_lem _ (Subring.subtype_injective _) (γ'.matrix_linear_le_lem_1216 hg).2
  exact ⟨g, γ.lift δ (residue _) residue_surjective (MatrixLinearNs2.matrix_eq_lem_2098 (γ'.matrix_linear_le_lem_1216 hg).1) e' s (matrix_linear_mem_lem_1974 e' s)
    (CoreArithmeticNs1874.sum_eq_zero_lem_152 ⟨γ.map (residue _), δ.map (residue _)⟩ (ResidueField.map (Subring.subtype _)) (matrix_surj_le_lem (residue W) γ'.two hg)), rfl⟩
theorem matrix_exists_lem_244 (γ : MatrixLinearNs2206 H (σ.eqLocus (.id W))) {μ g} (hg : g ∈ G H (polynomial_rings_eq_lem_776 ⊤ μ) ⊤) : (σ.eqLocus (.id W)).subtype.mapMatrix g ∈ ArtinGaloisNs1838.PolynomialRingsNs1530 H μ σ :=
  ⟨matrix_surj_le_lem _ γ.two hg, Matrix.ext fun a b => (g a b).2⟩
theorem core_arithmetic_prop_lem_534 [IsDomain W] (w : CoreArithmeticNs3224 p σ) (hp : 17 < p) (γ : MatrixLinearNs2206 H (σ.eqLocus (.id W))) (δ : CoreArithmeticNs654 H (σ.eqLocus (.id W))) {μ k} {S : Submonoid (CoreArithmeticNs1920 n W)}
    (h1 : ↑S ⊆ ArtinGaloisNs1838.PolynomialRingsNs1530 H μ σ) (h2 : ∀ g ∈ ArtinGaloisNs1838.PolynomialRingsNs1530 H μ σ, ArtinGaloisNs1838.LinearRecurrenceNatNs8 p k g 1 ∨ g ∈ T H ⊤ → g ∈ S) (h3 : ∀ i, H.wt i ≠ 0 → H.wt i ⬝ᵥ μ = 0 → ∃ h ∈ S, ∃ π,
      ArtinGaloisNs1838.MatrixLinearNs1762 H π i ∧ (∀ ν (u : Wˣ), ArtinGaloisNs1838.IsMvpolyPolyTotDegEqZeroPred2 H π i ν → σ u = u → ArtinGaloisNs1838.LinearRecurrenceNatNs8 p 1 (h * H.tensorPower ν u) (H.tensorPower ν u * h)) ∧ ∃ (x : W) (v : _),
        IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : W) ∣ (h *ᵥ v - x • v) j) : ↑S = ArtinGaloisNs1838.PolynomialRingsNs1530 H μ σ := by
  have := Fact.mk w.hp
  obtain ⟨ψ, χ, q⟩ := w.deriv_coeff_abs_mem_lem
  let ι := (σ.eqLocus (.id W)).subtype
  have mvpolyPolyAbsDef_78 : Function.Injective (ι.mapMatrix (m := Fin n)) := map_injective (Subring.subtype_injective _)
  have linear_recurrence_eq_lem_476 : ∀ a, ψ a = 0 ↔ (p : W) ∣ ι a := fun a => by rw [← w.tensor_liouville_le_lem_2, ← map_eq_zero χ]; exact Eq.congr_left (RingHom.congr_fun q a)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have sj := ZMod.ringHom_surjective ψ
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ sj
  have s1 : S.comap ι.mapMatrix ≤ G H (polynomial_rings_eq_lem_776 ⊤ μ) ⊤ := fun g a => let ⟨_, b, d⟩ := matrix_exists_lem_134 γ δ (h1 a).1 (h1 a).2; mvpolyPolyAbsDef_78 d ▸ b
  have s2 : T H ⊤ ≤ S.comap ι.mapMatrix := fun g a => h2 _ (matrix_exists_lem_244 γ (matrix_linear_ne_zero_lem_222 a)) (.inr (matrix_mem_lem_146 ι a))
  have witt_subspace_eq_lem_2272 := (matrix_le_lem_58 ψ sj).trans (Submonoid.monotone_map s2)
  have witt_subspace_eq_lem_3180 : G H (polynomial_rings_eq_lem_776 ⊤ μ) ⊤ ≤ (S.comap ι.mapMatrix).map ψ.mapMatrix := sup_le witt_subspace_eq_lem_2272 (core_arithmetic_le_lem_1444 fun i hi b a _ => by
    obtain ⟨h, a1, π, ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩, a2, z, v, matrix_linear_mem_lem_1776, ⟨t, matrix_linear_ne_zero_lem_38⟩, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := h3 i hi b.2
    obtain ⟨h, -, rfl⟩ := matrix_exists_lem_134 γ δ (h1 a1).1 (h1 a1).2
    have sg : ∀ b, (residue W).mapMatrix π *ᵥ Pi.single b 1 = residue W ∘ (π *ᵥ Pi.single b 1) := fun b => by ext; simp
    have h_eq_hyp_4306 : ∀ b : Fin n, residue W ∘ Pi.single b 1 = Pi.single b 1 := fun b => by ext; simp [Pi.single_apply, apply_ite (residue W)]
    refine core_arithmetic_prop_lem_178 (CoreArithmeticNs1450.zmod_ne_zero_lem_6 p (by omega)) (by rw [hu, Nat.card_eq_fintype_card, ZMod.card_units]; omega) (γ.map ψ) (δ.map ψ) χ (by rintro _ ⟨g, a, rfl⟩; exact matrix_surj_le_lem ψ γ.two (s1 a)) witt_subspace_eq_lem_2272 hi (π := (residue W).mapMatrix π)
      (fun y => ?_) (by rw [sg, core_arithmetic_ne_zero_lem_70, h_eq_hyp_4306]) (MatrixLinearNs2764 := {b | π *ᵥ Pi.single b 1 = 0}) (fun b f => by rw [sg, f]; ext; simp) (fun b f t => ?_) ⟨h, a1, rfl⟩
      (fun ν u f t => ?_) (v := residue W ∘ v) (z := residue W z) (fun f => (matrix_linear_ne_zero_lem_38.map (residue W)).ne_zero (congrFun f t)) (by rw [matrix_ne_zero_lem_2, matrix_linear_mem_lem_616])
      (funext fun b => ?_) (fun ⟨y, f⟩ => (matrix_linear_mem_lem_1776.map (residue W)).ne_zero (by
        rw [map_sub, map_pow, pow_mul, ← f, ← map_pow, ZMod.pow_card_sub_one_eq_one y.ne_zero, map_one, map_one, sub_self])) a
    · obtain ⟨y, rfl⟩ := (residue_surjective (R := W)).comp_left y
      exact matrix_sum_eq_lem_132 (H := H) (residue W) y ▸ (p2 y).map (residue W).mapMatrix
    · obtain ⟨y, d, hd, -, -, d2⟩ := (γ.map ι).matrixDef_8
      have c1 := MatrixLinearNs2.suppSumDef (g := π) (i := b) (j := b) fun r o => (d2 r b fun u => o (H.one _ _ u.symm f).symm).mul_right_eq_zero.1 (by
        have := congrFun₂ (p2 y).eq r b
        rw [hd, mul_diagonal, diagonal_mul] at this
        linear_combination -this)
      have c2 := congrFun (congrArg (π *ᵥ ·) c1) b
      simp only [mulVec_mulVec, p1, mulVec_smul] at c2
      rw [sg, c1, mul_left_cancel₀ (a := π b b) (fun o => t (show _ = _ by rw [c1, o, zero_smul])) (show π b b * π b b = π b b * 1 by simpa using c2.symm),
        one_smul, h_eq_hyp_4306]
    · obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom ψ sj this u
      have := a2 ν (Units.map (ι : σ.eqLocus (.id W) →* W) u) ⟨f, t⟩ u.1.2
      rw [← convex_measure_eq_of_matrix_lem_154, ← map_mul, ← map_mul] at this
      refine (convex_measure_eq_of_matrix_lem_154 ψ ν u ▸ sub_eq_zero.1 ?_ : ψ.mapMatrix h * H.tensorPower ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) = H.tensorPower ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) * ψ.mapMatrix h)
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Matrix.ext fun r o => (linear_recurrence_eq_lem_476 _).2 (pow_one (p : W) ▸ Ideal.mem_span_singleton.1 (this r o))
    · rw [complexAnalyticDef_6, q, ← complexAnalyticDef_6 ι, matrix_ne_zero_lem_2]
      exact (sub_eq_zero.1 ((map_sub (residue W) _ _).symm.trans (w.tensor_liouville_le_lem_2.2 (polynomialRingsDef_754 b)))).trans (map_mul (residue W) z (v b)))
  have witt_subspace_le_lem_560 : ∀ j, ∀ g ∈ G H (polynomial_rings_eq_lem_776 ⊤ μ) ⊤, ∃ s ∈ S.comap ι.mapMatrix, IsIdealMemPred4 (.span {(p : σ.eqLocus (.id W)) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => exact fun g a => let ⟨s, b, d⟩ := witt_subspace_eq_lem_3180 (matrix_surj_le_lem ψ γ.two a); ⟨s, b, fun r o => Ideal.mem_span_singleton.2 (w.discr_finrank_dvd_lem 1 ((pow_one (p : W)).symm ▸
        (linear_recurrence_eq_lem_476 _).1 ((map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun₂ d r o).symm))))⟩
    | succ j ih => exact fun g => δ.matrix_linear_prop_lem_1014 (fun ν g => γ.core_arithmetic_exists_lem_710 δ) w.hp (by omega) (fun u => (u.map ψ).ne_zero (by simp)) s1 s2 j ih
  refine h1.antisymm fun g a0 => ?_
  obtain ⟨g, a, rfl⟩ := matrix_exists_lem_134 γ δ a0.1 a0.2
  obtain ⟨s, b, d⟩ := witt_subspace_le_lem_560 k g a
  obtain ⟨s', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := γ.matrix_linear_exists_lem_162 (s1 b)
  rw [← mul_one g, ← polynomial_rings_eq_lem_3516, ← mul_assoc, map_mul]
  refine mul_mem (h2 _ (matrix_exists_lem_244 γ (mul_mem a mvpoly_poly_eq_lem_1986)) (.inl fun r o => Ideal.mem_span_singleton.2 ?_)) b
  rw [← map_one ι.mapMatrix, ← map_sub]
  have := map_dvd ι ((pow_dvd_pow _ k.le_succ).trans (Ideal.mem_span_singleton.1
    (ideal_matrix_prime_iff_lem_2.2 (by rw [map_mul, ideal_matrix_prime_iff_lem_2.1 d, ← map_mul, polynomial_rings_eq_lem_4406]) r o : (g * s' - 1) r o ∈ _)))
  rwa [map_pow, map_natCast] at this
theorem core_arithmetic_eq_lem_5112 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) : ArtinGaloisNs1838.IsSchemesCurvesExistsPred24 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.submoduleZmodDef_2
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e).computable_abs_exists_lem (by omega))
  exact core_arithmetic_prop_lem_534 (core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e) (by omega) γ δ

end PureShimura.MatrixLinearNs1452
