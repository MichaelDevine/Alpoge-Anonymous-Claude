module
public import Proofs.CoreArithmetic.ACoreArithmeticMem

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ} [Fact (1 < N)]

theorem coreArithmeticDef_1432 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans Fact.out).ne'
theorem combinatorics_graph_mem_lem_222 {z : ℂ} (h : z ∈ CoreArithmeticNs172.matrixZmodPrimeDef N) : z ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ h
  rintro _ rfl
  refine val_ne_zero_lem_8 (n := N) (zero_lt_one.trans Fact.out).ne' ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp
theorem combinatorics_graph_mem_lem_18 (h : (6 * N : ℂ)⁻¹ ∈ O) : (2 : ℂ)⁻¹ ∈ O ∧ (3 : ℂ)⁻¹ ∈ O ∧ (N : ℂ)⁻¹ ∈ O := by
  have := coreArithmeticDef_1432 (N := N)
  refine ⟨?_, ?_, ?_⟩
  · convert mul_mem (natCast_mem O (3 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O (2 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O 6) h using 1; push_cast; field_simp
theorem combinatorics_graph_eq_of_zmod_lem_64 (h : (6 * N : ℂ)⁻¹ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : Hom O N 1 (·.x N a) := by
  have := coreArithmeticDef_1432 (N := N)
  have : (π : ℂ) ≠ 0 := by simp
  refine ⟨_, core_arithmetic_mem_of_coeff_lem_8 ((CoreArithmeticNs172.abelian_heights_prop_of_prime_zmod_lem_16 N a ha).sum_mem_lem_8 ((2 * π) ^ 2)⁻¹) fun n => ?_, funext fun P => ?_⟩
  · convert neg_mem (mul_mem (mul_mem (combinatorics_graph_mem_lem_18 h).1 h) (combinatorics_graph_mem_lem_222 (CoreArithmeticNs172.coeff_mem_of_prime_zmod_lem_2 N a ha n))) using 1
    simp only [PowerSeries.coeff_C_mul]; field_simp; ring
  · simp only [MatrixLinearNs718.x, Pi.mul_apply, pow_one, convexMeasureDef_8]; field_simp

theorem zmodZmodDef_10 {β : Type} (Φ : SL(2, ℤ) → β) (h : ∀ g g', zmodZmodDef_94 (N := N) g = zmodZmodDef_94 g' → Φ g = Φ g')
    (T : SL(2, ℤ) → β → β) (e : ∀ g k, T k (Φ g) = Φ (g * k)) :
    ∃ s : Finset β, (∀ x, x ∈ s ↔ ∃ g, Φ g = x) ∧ ∀ k, Set.BijOn (T k) s s := by
  have f : (Set.range Φ).Finite := (Set.finite_range (Φ ∘ Function.invFun (zmodZmodDef_94 (N := N)))).subset (by
    rintro _ ⟨g, rfl⟩; exact ⟨zmodZmodDef_94 g, h _ _ (Function.invFun_eq ⟨g, rfl⟩)⟩)
  refine ⟨f.toFinset, fun x => f.mem_toFinset, fun k => ?_⟩
  rw [f.coe_toFinset]
  refine (f.surjOn_iff_bijOn_of_mapsTo (by rintro _ ⟨g, rfl⟩; exact ⟨_, (e g k).symm⟩)).1 ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g * k⁻¹, rfl⟩, by rw [e, inv_mul_cancel_right]⟩
theorem prod_eq_lem_182 {ι : Type} (s : Finset ι) (F : ι → MatrixLinearNs718 → ℂ) (P : MatrixLinearNs718) (n : ℕ) :
    (∏ i ∈ s, (X + C (F i))).coeff n P = (∏ i ∈ s, (X + C (F i P))).coeff n := by
  have := coeff_map (p := ∏ i ∈ s, (X + C (F i))) (Pi.evalRingHom (fun _ => ℂ) P) n
  simpa [Polynomial.map_prod] using this.symm
theorem combinatorics_graph_mem_lem_180 (Φ : SL(2, ℤ) → MatrixLinearNs718 → ℂ) (h : ∀ g g', zmodZmodDef_94 (N := N) g = zmodZmodDef_94 g' → Φ g = Φ g')
    (e : ∀ g k P, Φ g (arithmeticAction k P) = Φ (g * k) P) (m : ∀ g, Φ g ∈ CoreArithmeticHomNs2 O N) {P : MatrixLinearNs718} (c : P.c₄ ∈ O) : Φ 1 P ∈ O := by
  obtain ⟨s, s1, s2⟩ := zmodZmodDef_10 Φ h (fun k F => F ∘ arithmeticAction k) fun g k => funext (e g k)
  refine neg_mem_iff.1 (core_arithmetic_mem_of_coeff_lem_6 (q := ∏ F ∈ s, (X + C (F P))) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    (fun n => ?_) (by rw [eval_prod]; exact Finset.prod_eq_zero ((s1 _).2 ⟨1, rfl⟩) (by simp)))
  obtain ⟨H, hH⟩ := core_arithmetic_eq_lem_24500 (Hom.sumDef_340 (O := O) (N := N) (k := 0) (by
    simpa using Hom.coeff (k := 0) (s := s) (F := fun F => F) (fun F hF => ⟨F, by
      obtain ⟨g, rfl⟩ := (s1 F).1 hF; exact m g, by simp⟩) n)) fun k P => by
    rw [prod_eq_lem_182, prod_eq_lem_182]
    exact congrArg (coeff · n) (Finset.prod_nbij _ (s2 k).1 (s2 k).2.1 (s2 k).2.2 fun _ _ => rfl)
  rw [← prod_eq_lem_182 s fun F => F, hH, core_arithmetic_eq_lem_8390, show P.c₄ ^ 3 = algebraMap O ℂ (⟨_, c⟩ ^ 3) from rfl, aeval_algebraMap_apply]
  exact Subtype.prop _
theorem mvpolyPolyDef_596 (h : (6 * N : ℂ)⁻¹ ∈ O) {P : MatrixLinearNs718} (c : P.c₄ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : P.x N a ∈ O := by
  have := combinatorics_graph_mem_lem_180 (N := N) (fun g P => P.x N (zmodZmodDef_94 g a) ^ 6) (fun g g' e => by rw [e])
    (fun g k P => by rw [core_arithmetic_eq_of_zmod_lem_172, inj_eq_of_zmod_lem]) (fun g => Hom.sumDef_340 (k := 1) ((combinatorics_graph_eq_of_zmod_lem_64 h (zmod_ne_zero_lem_14 g ha)).pow 6)) c
  rw [zmod_eq_lem_222] at this
  exact val_ne_zero_lem_8 (by norm_num) this
theorem combinatorics_graph_prop_of_zmod_lem_38 (h : (6 * N : ℂ)⁻¹ ∈ O) {P : MatrixLinearNs718} (c : P.c₄ ∈ O) {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ -b) : P.x N a - P.x N b ∉ O.nonunits := by
  have W := CoreArithmeticNs172.core_arithmetic_eq_lem_23338 core_arithmetic_eq_lem_4080 core_arithmetic_eq_lem_20694.1 N
  have := combinatorics_graph_mem_lem_180 (N := N) (fun g P => (P.x N (zmodZmodDef_94 g a) - P.x N (zmodZmodDef_94 g b))⁻¹ ^ 12) (fun g g' e => by rw [e])
    (fun g k P => by rw [core_arithmetic_eq_of_zmod_lem_172, core_arithmetic_eq_of_zmod_lem_172, inj_eq_of_zmod_lem, inj_eq_of_zmod_lem]) (fun g => by
      obtain ⟨-, m, A, β, β', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := W _ _ (zmod_ne_zero_lem_14 g ha) (zmod_ne_zero_lem_14 g hb) ((inj_zmod_ne_zero_lem g).ne h1)
        fun e => h2 (inj_zmod_ne_zero_lem g (e.trans (mulVec_neg _ _).symm))
      convert mul_mem (core_arithmetic_mem_lem_174 (pow_mem (combinatorics_graph_mem_lem_18 h).2.2 m)) (core_arithmetic_mem_lem_982 polynomial_rings_eq_lem_4406 fun n => combinatorics_graph_mem_lem_222 (mvpoly_poly_eq_lem_1986 n).2) using 1
      funext P
      have := coreArithmeticDef_1432 (N := N)
      simp only [Pi.mul_apply, zmodDef_236, MatrixLinearNs718.x, ← P.matrix_linear_eq_lem_10600, ← sub_div, inv_div, div_pow, inv_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this), ← pow_mul]) c
  simp only [zmod_eq_lem_222] at this
  rw [O.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨by rw [MatrixLinearNs718.x, MatrixLinearNs718.x, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 ((W a b ha hb h1 h2).1 _)) (core_arithmetic_ne_zero_lem_572 P),
    val_ne_zero_lem_8 (by norm_num) this⟩

theorem sum_exists_lem_6 : CoreArithmeticNs82 := fun O N P hN h c a ha => by
  have : Fact (1 < N) := ⟨hN⟩
  exact ⟨mvpolyPolyDef_596 h c ha, fun b hb k => not_not.1 fun n => combinatorics_graph_prop_of_zmod_lem_38 h c ha hb (not_or.1 n).1 (not_or.1 n).2 k⟩

def ArtinGaloisNs636 (P : MatrixLinearNs718) : Prop := P.c₄ ≠ 0 ∧ P.c₆ ≠ 0
variable (O) in
def PolynomialRingsNs1660 (θ : MatrixLinearNs718 → ℂ) : Subring (MatrixLinearNs718 → ℂ) := Subring.closure {F | (∃ c ∈ O, F = fun _ => c) ∨ F = MatrixLinearNs718.c₄ ∨ F = MatrixLinearNs718.c₆ ∨ F = θ}
variable {θ : MatrixLinearNs718 → ℂ}
theorem combinatorics_graph_mem_lem_314 {c : ℂ} (h : c ∈ O) : (fun _ => c) ∈ PolynomialRingsNs1660 O θ := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem combinatorics_graph_mem_lem_122 : MatrixLinearNs718.c₄ ∈ PolynomialRingsNs1660 O θ := Subring.subset_closure (.inr (.inl rfl))
theorem combinatorics_graph_mem_lem_318 : MatrixLinearNs718.c₆ ∈ PolynomialRingsNs1660 O θ := Subring.subset_closure (.inr (.inr (.inl rfl)))
theorem combinatorics_graph_le_lem_444 : θ ∈ PolynomialRingsNs1660 O θ := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem val_le_lem_220 : PolynomialRingsNs1660 O 0 ≤ PolynomialRingsNs1660 O θ := Subring.closure_le.2 (by
  rintro _ (⟨c, h, rfl⟩ | rfl | rfl | rfl); exacts [combinatorics_graph_mem_lem_314 h, combinatorics_graph_mem_lem_122, combinatorics_graph_mem_lem_318, zero_mem _])
theorem combinatorics_graph_exists_lem_176 {k : ℕ} {F : MatrixLinearNs718 → ℂ} (h : Hom O N k F) (inv : ∀ g P, F (arithmeticAction g P) = F P) :
    ∃ R ∈ PolynomialRingsNs1660 O 0, ∀ P, ArtinGaloisNs636 P → F P = R P := by
  obtain ⟨a, a', b, b', n, e1, e2, e⟩ : ∃ a a' b b' n, a + a' = 2 ∧ b + b' = 1 ∧ k + 2 * (a + 1) + 3 * (b + 1) = 6 * n :=
    ⟨(k + 2) % 3, 2 - (k + 2) % 3, (k + 1) % 2, 1 - (k + 1) % 2,
      (k + 2 * ((k + 2) % 3 + 1) + 3 * ((k + 1) % 2 + 1)) / 6, by omega, by omega, by omega⟩
  obtain ⟨H, hH⟩ := core_arithmetic_eq_lem_24500 (Hom.sumDef_340 (e ▸ (h.mul (core_arithmetic_eq_lem_22564.pow (a + 1))).mul (core_arithmetic_eq_lem_7992.pow (b + 1))))
    fun g P => by simp only [Pi.mul_apply, Pi.pow_apply, inv, core_arithmetic_eq_lem_5728, core_arithmetic_eq_lem_12522]
  simp only [Pi.mul_apply, Pi.pow_apply] at hH
  have IsMvpolyPolyCoeffNeZeroPred : ∀ (H : O[X]) (r : O), aeval (r : ℂ) H = 0 → X - C r ∣ H := fun H r e => dvd_iff_isRoot.2
    (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r H).symm.trans e))
  have pt : ∀ z, ∃ P : MatrixLinearNs718, discrMatrixDef P.τ = z := fun z =>
    let ⟨τ, h⟩ := core_arithmetic_eq_lem_20694.1.1 z; let ⟨P, e⟩ := core_arithmetic_eq_lem_3526 τ; ⟨P, e ▸ h⟩
  obtain ⟨H, rfl⟩ := IsMvpolyPolyCoeffNeZeroPred H 0 (by
    obtain ⟨P, e⟩ := pt 0
    have := hH P
    rw [e, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((core_arithmetic_eq_lem_8390 P).symm.trans e)] at this
    simpa using this.symm)
  obtain ⟨H, rfl⟩ := IsMvpolyPolyCoeffNeZeroPred H 1728 (by
    obtain ⟨P, e⟩ := pt 1728
    have := hH P
    rw [e, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((core_arithmetic_eq_lem_692 P).symm.trans (sub_eq_zero.2 e))] at this
    change aeval (1728 : ℂ) H = 0
    simpa using this.symm)
  refine ⟨MatrixLinearNs718.c₄ ^ a' * MatrixLinearNs718.c₆ ^ b' * ∑ i ∈ Finset.range (H.natDegree + 1), (fun _ => (H.coeff i : ℂ)) * (MatrixLinearNs718.c₄ ^ 3) ^ i,
    mul_mem (mul_mem (pow_mem combinatorics_graph_mem_lem_122 _) (pow_mem combinatorics_graph_mem_lem_318 _))
      (sum_mem fun i _ => mul_mem (combinatorics_graph_mem_lem_314 (H.coeff i).2) (pow_mem (pow_mem combinatorics_graph_mem_lem_122 _) _)), fun P g => ?_⟩
  have := hH P
  simp only [map_mul, map_sub, aeval_X, map_zero, sub_zero, map_ofNat] at this
  rw [core_arithmetic_eq_lem_692, core_arithmetic_eq_lem_8390, aeval_eq_sum_range] at this
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a + 1) g.1) (pow_ne_zero (b + 1) g.2)) ?_
  rw [← mul_assoc, this]
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [show P.c₆ ^ 2 = P.c₆ ^ b' * P.c₆ ^ (b + 1) by rw [← pow_add]; congr 1; omega]
  nth_rw 1 [show P.c₄ ^ 3 = P.c₄ ^ a' * P.c₄ ^ (a + 1) by rw [← pow_add]; congr 1; omega]
  simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply]
  ring

theorem IsCoreArithmeticIffPred {β : Type} [DecidableEq β] {s : Finset β} {T : SL(2, ℤ) → β → β} (hT : ∀ k, Set.BijOn (T k) s s) (t : β → MatrixLinearNs718 → ℂ)
    (t1 : ∀ x ∈ s, Hom O N 1 (t x)) (t2 : ∀ k x P, t x (arithmeticAction k P) = t (T k x) P) {x₀ : β} (h0 : x₀ ∈ s) :
    (∃ (n : ℕ) (R : ℕ → MatrixLinearNs718 → ℂ), (∀ i, R i ∈ PolynomialRingsNs1660 O 0) ∧ ∀ P, ArtinGaloisNs636 P → ∀ z,
      ∏ x ∈ s, (z + t x P) = ∑ i ∈ Finset.range n, R i P * z ^ i) ∧
    ∀ r : β → MatrixLinearNs718 → ℂ, (∀ x ∈ s, r x ∈ CoreArithmeticHomNs2 O N) → (∀ k x P, r x (arithmeticAction k P) = r (T k x) P) →
      ∃ S ∈ PolynomialRingsNs1660 O (t x₀), ∀ P, ArtinGaloisNs636 P → S P = r x₀ P * ∏ x ∈ s.erase x₀, (-t x₀ P + t x P) := by
  have key : ∀ q : (MatrixLinearNs718 → ℂ)[X], (∀ i, ∃ R ∈ PolynomialRingsNs1660 O 0, ∀ P, ArtinGaloisNs636 P → q.coeff i P = R P) →
      ∃ (n : ℕ) (R : ℕ → MatrixLinearNs718 → ℂ), (∀ i, R i ∈ PolynomialRingsNs1660 O 0) ∧ ∀ P, ArtinGaloisNs636 P → ∀ z,
        (q.map (Pi.evalRingHom (fun _ => ℂ) P)).eval z = ∑ i ∈ Finset.range n, R i P * z ^ i := fun q h => by
    choose R a b using h
    exact ⟨_, R, a, fun P g z => by
      rw [eval_map, eval₂_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [← b i P g]; rfl⟩
  constructor
  · simpa [Polynomial.map_prod, eval_prod] using key _ fun i => combinatorics_graph_exists_lem_176 (Hom.coeff t1 i) fun k P => by
      rw [prod_eq_lem_182, prod_eq_lem_182]
      exact congrArg (coeff · i) (Finset.prod_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun _ _ => by rw [t2])
  intro r r1 r2
  obtain ⟨n, R, a, b⟩ := key (∑ x ∈ s, C (r x) * ∏ y ∈ s.erase x, (X + C (t y))) fun i => by
    simp only [finsetSum_coeff, coeff_C_mul]
    refine combinatorics_graph_exists_lem_176 (k := 0 + 1 * (s.card - 1 - i)) (Hom.core_arithmetic_prop_lem_8 fun x hx => Hom.mul ⟨_, r1 x hx, by simp⟩
      (Finset.card_erase_of_mem hx ▸ Hom.coeff (fun y hy => t1 y (Finset.mem_of_mem_erase hy)) i)) fun k P => ?_
    simp only [Finset.sum_apply, Pi.mul_apply, prod_eq_lem_182, r2, t2]
    refine Finset.sum_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun x hx => ?_
    rw [← Finset.prod_image (f := fun y => X + C (t y P)) ((hT k).2.1.mono (Finset.erase_subset x s))]
    congr 4
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_erase, Finset.coe_erase,
      (hT k).2.1.image_sdiff_subset (Set.singleton_subset_iff.2 hx), (hT k).image_eq, Set.image_singleton]
  refine ⟨∑ i ∈ Finset.range n, R i * (-t x₀) ^ i, sum_mem fun i _ => mul_mem (val_le_lem_220 (a i))
    (pow_mem (neg_mem combinatorics_graph_le_lem_444) _), fun P g => ?_⟩
  have := b P g (-t x₀ P)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, map_X, map_C,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C, Pi.evalRingHom_apply] at this
  rw [Finset.sum_eq_single_of_mem x₀ h0 fun x _ ne => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h0⟩) (neg_add_cancel _))] at this
  simpa using this.symm
end
end AbelianHeightsNs304.A
