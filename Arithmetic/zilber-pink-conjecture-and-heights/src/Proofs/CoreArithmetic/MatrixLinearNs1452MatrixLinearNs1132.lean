import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmetic178
import Proofs.MatrixLinear.CoreArithmeticNs3034MatrixEq2760
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing
variable {Λ : ArtinGaloisFramesNs l} {ν μ : Fin l → ℤ}

variable (H R) in
def MatrixLinearNs1132 : Prop := ∀ (k : Type) [Field k] (_ : R →+* k) w (s s' : CoreArithmeticNs1920 n k), CoreArithmeticOneNs H w s s' → ∃ a a' : CoreArithmeticNs1920 n R, CoreArithmeticOneNs H w a a'
theorem Std.suppCoeffSumDef_2 (σ : Std H) : ∃ c, 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → MatrixLinearNs2206 H R ∧ CoreArithmeticNs654 H R ∧ MatrixLinearNs556 H R ∧ MatrixLinearNs1132 H R := by
  obtain ⟨c1, c0, h1⟩ := σ.submoduleZmodDef_2
  obtain ⟨c2, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_614 (H := H)
  have := (Set.Finite.of_injOn (s := {w : coreArithmeticDef_664 l | ∀ b, ∃ a, H.wt a = w (H.wt b)}) (f := fun w b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun _ h => h) (fun _ _ _ _ e => σ.matrix_linear_eq_lem_13740 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)).to_subtype
  choose matrix_linear_eq_lem_12938 h3 using fun w : {w : coreArithmeticDef_664 l | ∀ b, ∃ a, H.wt a = w (H.wt b)} => σ.core_arithmetic_eq_lem_13896 w.2
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := Finite.exists_le matrix_linear_eq_lem_12938
  refine ⟨c1 + c2 + combinatoricsGraphDef_634, by omega, fun R _ u => ⟨(h1 _ (by omega) R u).1, (h1 _ (by omega) R u).2, h2 _ (by omega) R u, fun k i φ w s s' h => ?_⟩⟩
  obtain ⟨d, d', e⟩ := h3 ⟨w, core_arithmetic_exists_lem_678 h.mon h.inv⟩ _ ((h4 _).trans (le_add_self : combinatoricsGraphDef_634 ≤ c1 + c2 + combinatoricsGraphDef_634))
  exact ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, s, s', h⟩ R _ u.exists_right_inv.choose_spec⟩
theorem MatrixLinearNs2206.core_arithmetic_eq_of_matrix_lem_476 (γ : MatrixLinearNs2206 H R) (δ : CoreArithmeticNs654 H R) (μ : MatrixLinearNs556 H R) {k : Type} [Field k] (φ : R →+* k)
    (suppCoeffSumDef_2 : ∀ w (s s' : CoreArithmeticNs1920 n k), CoreArithmeticOneNs H w s s' → ∃ a a' : CoreArithmeticNs1920 n R, CoreArithmeticOneNs H w a a') {g g' : CoreArithmeticNs1920 n k} (hm : MatrixLinearNs2814 H.L g)
    (e : g * g' = 1) (p : g' ∈ CoreArithmeticNs2718 H k Λ) (p' : g' ∈ CoreArithmeticNs2718 H k (Λ : Set _)ᶜ) : ∃ w a a', CoreArithmeticOneNs H w a a' ∧ φ.mapMatrix a' * g ∈ G H Λ ⊤ := by
  have γ' := γ.map φ
  obtain ⟨u, u1, v, v1, w, h1⟩ := γ'.matrix_linear_exists_lem_1282 (fun f a b k z => map_intCast φ _ ▸ (μ f a b k z).map φ) (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) hm e p p'
  obtain ⟨u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -⟩ := γ'.matrix_linear_exists_lem_162 (matrix_linear_le_lem_2096 u1)
  obtain ⟨r, -, r2, -⟩ := γ'.matrix_linear_exists_lem_162 (matrix_linear_le_lem_2096 v1)
  choose b hb using γ.submodule_eq_lem_354.base.1
  choose a ha using fun j => MatrixLinearNs2.matrix_exists_lem_158 (MatrixLinearNs2.matrix_linear_exists_lem_1462 (MatrixLinearNs2.matrix_linear_exists_lem_1462 wittMvpolyPolyDef_84 e) r2) (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v) (a j) (b j) * z j = 1 := ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (matrix_linear_le_lem_2096 v1) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.matrix_linear_mem_lem_2716 z))
  obtain ⟨t, t2, matrix_linear_le_lem_2088, -⟩ := γ'.matrix_linear_exists_lem_162 t1
  have h2 : CombinatoricsGraphNs4 H w _ := h1.mul (MatrixLinearNs2.core_arithmetic_eq_lem_3398 (MatrixLinearNs2.matrix_linear_mem_lem_2716 z))
  have e2 := MatrixLinearNs2.matrix_linear_exists_lem_1462 (MatrixLinearNs2.matrix_linear_exists_lem_1462 wittMvpolyPolyDef_84 e) matrix_linear_le_lem_2088
  have log_sum_prod_exists_lem := ((γ'.matrix_linear_le_lem_1216 (matrix_linear_le_lem_2096 u1)).1.mul hm).mul (γ'.matrix_linear_le_lem_1216 t1).1
  rw [← mul_assoc (u * g)] at e2 log_sum_prod_exists_lem
  have matrix_linear_eq_lem_9940 := mul_eq_one_comm.1 e2
  have s : CoreArithmeticOneNs H w _ _ := ⟨e2, log_sum_prod_exists_lem, h2, fun i j c p q => by
    have ideal_zmod_eventually_lem : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c) (p.trans (hb c).symm) ideal_zmod_eventually_lem
    obtain rfl : a c = i := by_contra fun f => ha c (h1.suppSumDef ideal_zmod_eventually_lem q _ f)
    rw [MatrixLinearNs2.artin_galois_eq_lem_1714, mul_diagonal, p, MatrixLinearNs2.matrix_linear_mem_lem_1168, hz]⟩
  obtain ⟨d, d', s'⟩ := suppCoeffSumDef_2 w _ _ s
  refine ⟨w, d, d', s', (CoreArithmeticOneNs.matrix_linear_eq_of_mvpoly_poly_lem_8 (δ.map φ) (core_arithmetic_exists_lem_678 h2 e2) s (s'.map φ)).2 ▸ ?_⟩
  have abs_ne_zero_lem_140 : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ CoreArithmeticNs2718 H k Λ := fun a _ b => matrix_linear_exists_lem_472 (γ'.matrix_linear_le_lem_1216 a).2 b (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ)
  have := mul_mem (matrix_linear_mem_lem_2414 (δ.map φ) (log_sum_prod_exists_lem.core_arithmetic_eq_lem_90 e2) matrix_linear_eq_lem_9940 (h2.core_arithmetic_eq_lem_90 e2) (core_arithmetic_exists_lem_678 (h2.core_arithmetic_eq_lem_90 e2) matrix_linear_eq_lem_9940) (fun b f => by
    obtain ⟨a, ha⟩ := MatrixLinearNs2.matrix_exists_lem_158 matrix_linear_eq_lem_9940 b
    exact not_not.1 (mt (h2.core_arithmetic_eq_lem_90 e2 a b) ha) ▸ by_contra fun z => ha (polynomial_rings_iff_lem_564.1 (mul_mem (abs_ne_zero_lem_140 t2) (mul_mem p (abs_ne_zero_lem_140 core_arithmetic_eq_lem_20322))) a b z f)) core_arithmetic_eq_lem_20322) t2
  rwa [mul_assoc (u * g), mul_assoc, mul_assoc (u * g), matrix_linear_le_lem_2088, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 wittMvpolyPolyDef_84, one_mul] at this
theorem abelian_heights_eq_lem_8 {X : Type} (r : Setoid X) {L F : Set X} (f : F.Finite) (h : ∀ x ∈ L, ∃ y ∈ F, r x y) :
    ∃ s : Finset X, ↑s ⊆ L ∧ ∀ x ∈ L, ∃! y, y ∈ s ∧ r x y := by
  obtain ⟨s, s1, s2⟩ := (Set.surjOn_image (Quotient.mk r) L).exists_bijOn_subset
  have := (s2.finite_iff_finite.2 ((f.image (Quotient.mk r)).subset (by
    rintro _ ⟨x, a, rfl⟩; exact (h x a).imp fun y b => ⟨b.1, (Quotient.sound b.2).symm⟩)))
  lift s to Finset X using this
  exact ⟨s, s1, fun x a => let ⟨y, b, c⟩ := s2.surjOn ⟨x, a, rfl⟩
    ⟨y, ⟨b, Quotient.exact c.symm⟩, fun z d => s2.injOn d.1 b ((Quotient.sound d.2).symm.trans c.symm)⟩⟩
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : CoreArithmeticNs3224 p φ)
include w
theorem CoreArithmeticNs3224.tensor_liouville_prop_lem_2 {m : ℕ} (h : p.Coprime m) : IsUnit (m : R) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField R) h
  refine isUnit_of_map_unit (residue R) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue R) p, w.tensor_liouville_le_lem_2.2 dvd_rfl, mul_zero, zero_add, ← map_natCast (residue R)] at e
theorem CoreArithmeticNs3224.zmodZmodDef_58 (j : ℕ) (a : R) (h : (p : R) ^ j ∣ φ a - a) : ∃ z < p ^ j, (p : R) ^ j ∣ a - z := by
  have := Fact.mk w.hp
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue R) p).symm.trans (w.tensor_liouville_le_lem_2.2 dvd_rfl))
  induction j generalizing a with
  | zero => exact ⟨0, Nat.one_pos, by rw [pow_zero]; exact one_dvd _⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) (ResidueField R)).fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p (x := residue R a)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← sub_sub_sub_cancel_left _ _ (φ a)]
      exact w.tensor_liouville_le_lem_2.2 (dvd_sub ((dvd_pow_self _ j.succ_ne_zero).trans h) (Ideal.mem_span_singleton.1 (w.fr a)))))
    obtain ⟨b, hb⟩ := w.tensor_liouville_le_lem_2.1 (show residue R (a - t.val) = 0 by
      rw [map_sub, map_natCast, ← ht, ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField R)), ZMod.natCast_zmod_val]; exact sub_self _)
    obtain rfl := sub_eq_iff_eq_add.1 hb
    obtain ⟨d, hd⟩ := h
    obtain ⟨z, matrix_linear_mem_lem_1776, y, matrix_linear_ne_zero_lem_38⟩ := ih b ⟨d, w.reg.left (by
      simp only [map_add, map_mul, map_natCast] at hd ⊢; linear_combination hd)⟩
    exact ⟨t.val + p * z, by have := t.val_lt; rw [pow_succ]; nlinarith, y, by push_cast; linear_combination p * matrix_linear_ne_zero_lem_38⟩
end
theorem core_arithmetic_eq_lem_8278 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) : ArtinGaloisNs1838.ContClosedLogStruct := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.suppCoeffSumDef_2
  refine (CoreArithmeticNs3034.prime_val_lt_lem_2 coeff_nat_deg_sum_iff_lem s c).imp fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e
  have γ := (hc e.W (w.tensor_liouville_prop_lem_2 (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 core_arithmetic_eq_lem_20322 => ?_, abelian_heights_eq_lem_8 ⟨fun x x' => ∃ g : CoreArithmeticNs1920 e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      ArtinGaloisNs1838.cont_eq_lem_108 p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z matrix_linear_mem_lem_1776 y matrix_linear_ne_zero_lem_38 using fun a b => w.zmodZmodDef_58 (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.artinGaloisDef_1360 a b - g a b)
    obtain ⟨g', -, -, coreArithmeticDef_2204⟩ := γ.matrix_linear_exists_lem_162 g1
    have IsMvpolyPolyCardExistsPred10 : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.submodule_eq_lem_354.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * ArtinGaloisNs1838.cont_eq_lem_108 p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [ArtinGaloisNs1838.cont_eq_lem_108, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (ArtinGaloisNs1838.cont_eq_lem_108 p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.tensor_liouville_le_lem_2.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (IsMvpolyPolyCardExistsPred10 k)).1, fun k => (abs_le.1 (IsMvpolyPolyCardExistsPred10 k)).2⟩, fun a b => ⟨z a b, matrix_linear_mem_lem_1776 a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [core_arithmetic_eq_lem_15176, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', coreArithmeticDef_2204, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (matrix_linear_ne_zero_lem_38 a b)))
  exact co e.W (.id _) e.artinGaloisDef_1360 N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (core_arithmetic_eq_lem_20322 a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)

end PureShimura.MatrixLinearNs1452
