import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230
import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 IsLocalRing
open Ideal (span mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
variable {p m : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {U V : SchemesCurvesNs794 p W m}

section
variable (U) (𝒪 : Set (U.S →+* W))
def PolynomialRingsNs2168 (f : U.S) : Prop := ∀ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 → (p : W) ∣ z f
def ConvexMeasureGenNs (z : U.S →+* W) : Prop := ∀ f, PolynomialRingsNs2168 U 𝒪 f → (p : W) ∣ z f
def ArtinGaloisNs1516 (z : U.S →+* W) : Prop := ∃ h, ¬ (p : W) ∣ z h ∧ ∀ f, PolynomialRingsNs2168 U 𝒪 f → (p : U.S) ∣ h * f
variable {U 𝒪} {𝒪' : Set (U.S →+* W)} {z : U.S →+* W}
theorem card_abs_prod_le_lem (q : (polynomial_rings_eq_lem_4420 p A).IsPrime) {a b : A} (h : (p : A) ∣ a * b) (k : ¬ (p : A) ∣ a) : (p : A) ∣ b :=
  mem_span_singleton.1 ((q.mem_or_mem (mem_span_singleton.2 h)).resolve_left (mt mem_span_singleton.1 k))
theorem ConvexMeasureGenNs.ex (c : ConvexMeasureGenNs U 𝒪 z) {h} (k : ¬ (p : W) ∣ z h) : ∃ y ∈ U.CoreArithmeticStepNs2, y ∈ 𝒪 ∧ ¬ (p : W) ∣ y h :=
  by_contra fun n => k (c h fun y s o => by_contra fun u => n ⟨y, s, o, u⟩)
theorem ConvexMeasureGenNs.exp_le_of_measurable_lem (c : ConvexMeasureGenNs U 𝒪 z) : ArtinGaloisNs1516 U 𝒪' z → ∃ y ∈ U.CoreArithmeticStepNs2, y ∈ 𝒪 ∧ ArtinGaloisNs1516 U 𝒪' y := fun ⟨h, a, b⟩ =>
  let ⟨y, s, o, u⟩ := c.ex a; ⟨y, s, o, h, u, b⟩
variable (w : SchemesCurvesNs410 p W)
include w
theorem ArtinGaloisNs1516.core_arithmetic_eq_lem_154 : ArtinGaloisNs1516 U 𝒪 z → ConvexMeasureGenNs U 𝒪 z := fun ⟨_, a, b⟩ f v => card_abs_prod_le_lem w.2.2.1.isPrime (map_mul z _ f ▸ schemes_curves_dvd_lem_12 z (b f v)) a
variable (sum_eq_lem_1098 : IsAbsSumLePred38)
include sum_eq_lem_1098
theorem co (z : U.S →+* W) : ∃ ε, ∃ P : Ideal U.S, ¬ (p : W) ∣ z ε ∧ P.IsPrime ∧ ∀ f, f ∈ P ↔ (p : U.S) ∣ ε * f := by
  obtain ⟨-, -, -, -, -, n, ε, o, q⟩ := sum_eq_lem_1098 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ polynomial_rings_eq_lem_4420 p W := not_forall.1 fun h => w.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  exact ⟨ε i, _, mt mem_span_singleton.2 hi, q i, fun f => Ideal.mem_span_pair.trans ⟨fun ⟨a, b, e⟩ =>
    ⟨ε i * a, by linear_combination (-ε i) * e - b * (o.idem i).eq⟩, fun ⟨c, e⟩ => ⟨c, f, by linear_combination -e⟩⟩⟩
theorem ConvexMeasureGenNs.IsSumLtPred (c : ConvexMeasureGenNs U 𝒪' z) (k : ∀ y ∈ U.CoreArithmeticStepNs2, y ∈ 𝒪' → ArtinGaloisNs1516 U 𝒪 y) : ArtinGaloisNs1516 U 𝒪 z := by
  obtain ⟨ε, P, a, q, e⟩ := co w sum_eq_lem_1098 z
  obtain ⟨y, s, o, u⟩ := c.ex a
  obtain ⟨h, b, d⟩ := k y s o
  exact ⟨ε, a, fun f v => (e f).1 ((q.mem_or_mem ((e _).2 ((d f v).mul_left ε))).resolve_left fun t =>
    b (card_abs_prod_le_lem w.2.2.1.isPrime (map_mul y ε h ▸ schemes_curves_dvd_lem_12 y ((e h).1 t)) u))⟩
theorem fin {ι : Type} [Fintype ι] {𝒪 : ι → Set (U.S →+* W)} (d : U.CoreArithmeticNs3878 {y | ∃ i, y ∈ 𝒪 i}) (z : U.S →+* W) : ∃ i, ArtinGaloisNs1516 U (𝒪 i) z := by
  obtain ⟨ε, P, a, q, e⟩ := co w sum_eq_lem_1098 z
  by_contra n
  choose f v u using fun i => show ∃ f, PolynomialRingsNs2168 U (𝒪 i) f ∧ f ∉ P from by_contra fun t =>
    n ⟨i, ε, a, fun f v => (e f).1 (by_contra fun s => t ⟨f, v, s⟩)⟩
  obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 ((e (∏ i, f i)).2 ((d _ fun y s ⟨i, o⟩ =>
    (v i y s o).trans (map_dvd y (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))).mul_left ε))
  exact u i h
variable (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) {π : U.S →+* V.S} (a : MatrixLinearNs2814 U V π) {y : V.S →+* W}
include sumZmodDef_10 a
theorem pull : ArtinGaloisNs1516 U 𝒪 (y.comp π) → ArtinGaloisNs1516 V {z | z.comp π ∈ 𝒪} y := fun ⟨h, b, c⟩ => ⟨π h, b, fun f v =>
  ((sumZmodDef_10 p W m U w).2 V π a).1 {z | z ∈ 𝒪 ∨ (p : W) ∣ z h} (fun g k => (sum_eq_lem_1098 p W m U w).2.2.2.1 g fun z s _ => by_contra fun n =>
    n (k z s (.inr (card_abs_prod_le_lem w.2.2.1.isPrime (by
      rw [← map_mul, mul_comm]; exact schemes_curves_dvd_lem_12 z (c g fun z s o => k z s (.inl o))) n)))) _ fun z s o => by
    rw [map_mul]
    exact o.elim (fun o => (v z s o).mul_left _) fun o => o.mul_right _⟩
theorem push (d : V.AbelianHeightsNs490) {𝒬} (k : ∀ z ∈ V.CoreArithmeticStepNs2, z ∈ 𝒬 → z.comp π ∈ 𝒪) : ArtinGaloisNs1516 V 𝒬 y → ArtinGaloisNs1516 U 𝒪 (y.comp π) := fun ⟨h, b, c⟩ => by
  obtain ⟨ε, P, u, q, e⟩ := co w sum_eq_lem_1098 (y.comp π)
  have i := (e p).2 (dvd_mul_left _ _)
  obtain ⟨Q, -, -, rfl⟩ := ((sumZmodDef_10 p W m U w).2 V π a).2.2.2 P _ q d i fun f t =>
    mem_span_singleton.2 (card_abs_prod_le_lem d (map_mul π ε f ▸ schemes_curves_dvd_lem_12 π ((e f).1 t)) (mt (schemes_curves_dvd_lem_12 y) u))
  exact ⟨ε, u, fun f v => (e f).1 (Q.mem_of_dvd (card_abs_prod_le_lem d (c (π f) fun z s o => v _ ((a.combinatoricsGraphDef_306 z).trans s) (k z s o)) (mt (schemes_curves_dvd_lem_12 y) b))
    (map_natCast π p ▸ i))⟩
end

section
variable (el : IsIdealExistsPred70) (eps : SumStruct6) [IsLocalRing A] (P : MatrixLinearNs1720 p A)
include P
theorem pm : polynomial_rings_eq_lem_4420 p A ≤ maximalIdeal A := haveI := P.2
  (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
include el eps
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (hp : p.Prime) {η : R →+* S} (c : MatrixLinearNs1720 p S) (t : SchemesCurvesNs418 p η) {x y : S →+* A} (e : x.comp η = y.comp η)
    (r : (residue A).comp x = (residue A).comp y) : x = y := by
  refine (el p R S A η hp c t _ P.2 (mem_span_singleton_self _) (y.comp η) ((mk _).comp y) rfl).unique ⟨RingHom.ext fun s => ?_, e⟩ ⟨rfl, rfl⟩
  obtain ⟨f, f1, f2⟩ := t
  obtain ⟨n, a, b, matrixLinearDef_184, h⟩ := eps _ _ f f1
  let q := fun x : S →+* A => Ideal.quotientMap (polynomial_rings_eq_lem_4420 p A) x (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem x)
  let ρ : A ⧸ polynomial_rings_eq_lem_4420 p A →+* ResidueField A := Ideal.Quotient.factor (pm P)
  have r' : ρ.comp (q y) = ρ.comp (q x) := Ideal.Quotient.ringHom_ext r.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (∑ l, q x (a l) * q y (b l))
  have : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by
    have : ρ (mk _ u) = ρ.comp (q x) (∑ l, a l * b l) := by
      rw [hu, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, ← DFunLike.congr_fun r' (b l)]; rfl
    rw [matrixLinearDef_184, map_one] at this
    exact ne_of_eq_of_ne this one_ne_zero)
  exact sub_eq_zero.1 ((hu ▸ this.map (mk _)).mul_right_eq_zero.1 (h _ (q x) (q y) (Ideal.Quotient.ringHom_ext (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, f2]; exact congrArg (mk _).comp e)) (mk _ s)))
theorem polynomial_rings_exists_of_ideal_lem_2 (w : SchemesCurvesNs410 p W) (sum_eq_lem_1098 : IsAbsSumLePred38) {ι : W →+* A} (s : ∀ x, ∃ a, x - ι a ∈ maximalIdeal A) {y : U.S →+* A} (j : y.comp U.j = ι)
    {τ : Fin m → W} (t : ∀ i, y (U.t i) = ι (τ i)) : ∃ z ∈ U.CoreArithmeticStepNs2, y = ι.comp z := by
  have j' : ∀ a, y (U.j a) = ι a := DFunLike.congr_fun j
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := (sum_eq_lem_1098 p W m U w).2.2.1 _ (RingHom.ker_isMaximal_of_surjective ((residue A).comp y) fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, h⟩ := s c
    exact ⟨U.j a, (congrArg (residue A) (j' a)).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have core_arithmetic_le_lem_5916 : ∀ a, x (U.j a) = a := DFunLike.congr_fun x1
  have k : ∀ f a, residue A (y f) = residue A (ι a) ↔ mk (polynomial_rings_eq_lem_4420 p W) (x f) = mk _ a := fun f a => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub, ← j', ← map_sub]
    simpa only [Ideal.mem_comap, map_sub x, core_arithmetic_le_lem_5916, RingHom.mem_ker, RingHom.comp_apply] using SetLike.ext_iff.1 core_arithmetic_le_lem_5742 (f - U.j a)
  obtain ⟨z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, -⟩ := el p _ _ W _ w.1 U.pad U.measurableDef_2 _ w.2.1.2 (mem_span_singleton_self _) (MvPolynomial.eval τ) ((mk _).comp x)
    (MvPolynomial.ringHom_ext (fun a => by simp [core_arithmetic_le_lem_5916]) fun i => by simpa using (k _ _).1 (congrArg _ (t i)))
  refine ⟨z, RingHom.ext fun a => by simpa using DFunLike.congr_fun matrix_linear_ne_zero_lem_38 (.C a), matrix_linear_eq_of_mvpoly_poly_lem_8 el eps P w.1 U.pad U.measurableDef_2 ?_
    (RingHom.ext fun f => (k f _).2 (DFunLike.congr_fun matrix_linear_mem_lem_1776 f).symm)⟩
  rw [RingHom.comp_assoc, matrix_linear_ne_zero_lem_38]
  exact MvPolynomial.ringHom_ext (fun a => by simp [j']) fun i => by simp [t]
end

theorem int (hp : p.Prime) (r : IsRegular (p : A)) (q : (polynomial_rings_eq_lem_4420 p A).IsPrime) {φ : A →+* A} (l : Lift p φ) (s k : ℕ) :
    ∀ y, (p : A) ^ k ∣ y - p ^ s * φ y → ∃ a : ℤ, (p : A) ^ k ∣ y - a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro y ⟨c, h⟩
    obtain ⟨a, ⟨x, u⟩, v⟩ : ∃ a : ℤ, (p : A) ∣ y - a ∧ (a : A) = p ^ s * a := by
      rcases s with _ | s
      · have := Fact.mk hp
        have : CharP (polynomial_rings_eq_lem_4420 p A).ResidueField p := (CharP.charP_iff_prime_eq_zero hp).2 (by
          rw [← map_natCast (algebraMap A _), Ideal.algebraMap_residueField_eq_zero]; exact mem_span_singleton_self _)
        obtain ⟨a, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap A (polynomial_rings_eq_lem_4420 p A).ResidueField y)).2 (by
          obtain ⟨d, t⟩ := mem_span_singleton.1 (l y)
          rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
          exact mem_span_singleton.2 ⟨-d - p ^ k * c, by linear_combination -t - h⟩))
        exact ⟨a, mem_span_singleton.1 (Ideal.algebraMap_residueField_eq_zero.1 (by rw [map_sub, map_intCast, e, sub_self])), by simp⟩
      exact ⟨0, ⟨p ^ s * φ y + p ^ k * c, by push_cast; linear_combination h⟩, by simp⟩
    have u' := congrArg φ u
    rw [map_sub, map_intCast, map_mul, map_natCast] at u'
    obtain ⟨b, d, e⟩ := ih x ⟨c, r.1 (show (p : A) * _ = p * _ by linear_combination h - u + p ^ s * u' - v)⟩
    exact ⟨a + p * b, d, by push_cast; linear_combination u + p * e⟩

variable {n l k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {g g' g'' f f' G G' ε : CoreArithmeticNs1920 n A} {φ : A →+* A}
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_152 : LinearRecurrenceNatNs8 p k g g' ↔ (mk (span {(p : A) ^ k})).mapMatrix g = (mk (span {(p : A) ^ k})).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j), fun h i j => Ideal.Quotient.eq.1 (congrFun₂ h i j)⟩
theorem polynomial_rings_eq_lem_4762 (h : g = g') : LinearRecurrenceNatNs8 p k g g' := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 (congrArg _ h)
theorem polynomial_rings_eq_lem_6320 (h : LinearRecurrenceNatNs8 p k g g') : LinearRecurrenceNatNs8 p k g' g := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h).symm
theorem polynomial_rings_eq_lem_6474 (h : LinearRecurrenceNatNs8 p k g g') (h' : LinearRecurrenceNatNs8 p k g' g'') : LinearRecurrenceNatNs8 p k g g'' := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 ((polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h).trans (polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h'))
theorem polynomial_rings_eq_lem_6806 (f) (h : LinearRecurrenceNatNs8 p k g g') : LinearRecurrenceNatNs8 p k (f * g) (f * g') := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 (by rw [map_mul, map_mul, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h])
theorem polynomial_rings_eq_lem_4968 (f) (h : LinearRecurrenceNatNs8 p k g g') : LinearRecurrenceNatNs8 p k (g * f) (g' * f) := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 (by rw [map_mul, map_mul, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h])
theorem sum_eq_of_matrix_lem_222 (z : A →+* B) (h : LinearRecurrenceNatNs8 p k g g') : LinearRecurrenceNatNs8 p k (g.map z) (g'.map z) := fun i j =>
  mem_span_singleton.2 ((computable_dvd_lem_2 z (mem_span_singleton.1 (h i j))).trans (map_sub z (g i j) (g' i j)).dvd)
theorem coreArithmeticDef_610 (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) {i j} (z : g i j ≠ 0) : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ :=
  sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (a.2 i j z).2)
theorem polynomial_rings_eq_lem_2178 (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) : CoreArithmeticNs3732 H μ g := fun _ _ h => by_contra fun z => h.ne (coreArithmeticDef_610 a z)
theorem matrix_eq_zero_lem_250 (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) : coeffDef_30 p H μ A * g = g * coeffDef_30 p H μ A := Matrix.ext fun i j => by
  rw [coeffDef_30, mul_diagonal, diagonal_mul]
  by_cases z : g i j = 0
  · simp [z]
  rw [coreArithmeticDef_610 a z, mul_comm]
theorem polynomial_rings_eq_lem_2450 : ConvexMeasureNs1308 p H μ k G → CoreArithmeticNs3732 H μ G := fun ⟨_, a, _, e⟩ => e ▸ matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (polynomial_rings_eq_lem_2178 a)
theorem polynomial_rings_eq_lem_4678 : ConvexMeasureNs1308 p H μ k (coeffDef_30 p H μ A) := ⟨1, linear_recurrence_eq_lem_854, polynomial_rings_eq_lem_4762 rfl, (mul_one _).symm⟩
theorem matrix_eq_lem_1314 (z : A →+* B) : ConvexMeasureNs1308 p H μ k G → ConvexMeasureNs1308 p H μ k (G.map z) := fun ⟨_, a, c, e⟩ =>
  ⟨_, polynomial_rings_prop_lem_392 a z, polynomial_rings_eq_lem_6474 (sum_eq_of_matrix_lem_222 z c) (polynomial_rings_eq_lem_4762 (map_one z.mapMatrix)), by rw [e, Matrix.map_mul, linear_recurrence_eq_lem_474]⟩
theorem abs_le_lem_998 (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) : ConvexMeasureNs1308 p H μ k G → ConvexMeasureNs1308 p H μ k (g * G * g⁻¹) := fun ⟨_, b, c, e⟩ =>
  ⟨_, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 a b) (linear_recurrence_eq_lem_872 a), polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4968 _ (polynomial_rings_eq_lem_6806 _ c)) (polynomial_rings_eq_lem_4762 (by rw [mul_one, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a)])), by
    simp only [e, ← mul_assoc, matrix_eq_zero_lem_250 a]⟩
theorem witt_subspace_eq_lem_622 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : CoreArithmeticNs3732 H μ f) : f * coeffDef_30 p H μ A = coeffDef_30 p H μ A * mvpolyPolyDef_12 p H μ f := Matrix.ext fun i j => by
  rw [coeffDef_30, mul_diagonal, diagonal_mul, mvpolyPolyDef_12, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (w i); have := abs_le.1 (w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
def matrixMatrixDef_208 (A : Type) [CommRing A] (x : CoreArithmeticNs1920 n (ZMod (p ^ k))) : CoreArithmeticNs1920 n A := x.map fun c => ((c.cast : ℤ) : A)
theorem matrix_prime_exists_of_zmod_lem (z : A →+* B) (x : CoreArithmeticNs1920 n (ZMod (p ^ k))) : (matrixMatrixDef_208 A x).map z = matrixMatrixDef_208 B x := Matrix.ext fun _ _ => map_intCast z _
variable (hp : p.Prime) (P : MatrixLinearNs1720 p A) (mvpoly_poly_le_of_submodule_lem : Lift p φ)
include hp P mvpoly_poly_le_of_submodule_lem
theorem convex_measure_eq_lem_4656 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (q : (polynomial_rings_eq_lem_4420 p A).IsPrime) (s : ConvexMeasureNs1308 p H μ k G) (s' : ConvexMeasureNs1308 p H μ k G') (a : CoreArithmeticNs3732 H μ f)
    (c : ConvexMeasureCellNs6 φ G G' f) : ∃ x : CoreArithmeticNs1920 n (ZMod (p ^ k)), LinearRecurrenceNatNs8 p k f (matrixMatrixDef_208 A x) := by
  obtain ⟨u, -, u1, rfl⟩ := s
  obtain ⟨v, -, v1, rfl⟩ := s'
  rw [ConvexMeasureCellNs6, ← mul_assoc, witt_subspace_eq_lem_622 w (IsCoreArithmeticEqPred1214 a φ), mul_assoc, mul_assoc] at c
  have := polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6320 (polynomial_rings_eq_lem_4968 f v1)) (polynomial_rings_eq_lem_4762 (matrix_eq_lem_2368 P.1 c))) (polynomial_rings_eq_lem_6806 _ u1)
  rw [one_mul, mul_one] at this
  choose x h using fun i j => int hp P.1 q mvpoly_poly_le_of_submodule_lem _ k _ (mem_span_singleton.1 (this i j))
  refine ⟨of fun i j => x i j, fun i j => mem_span_singleton.2 ?_⟩
  have := map_dvd (Int.castRingHom A) ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i j - ZMod.cast (x i j : ZMod (p ^ k))) (p ^ k)).1 (by simp))
  simp only [Nat.cast_pow, map_pow, map_natCast, map_sub, eq_intCast] at this
  exact (dvd_add (h i j) this).trans (sub_add_sub_cancel _ _ _).dvd
variable (o : p ≠ 2) {a : CoreArithmeticNs812 n m R} (ok : a.ConvexMeasureSitesNs2 p H μ ⊤) {σ : W →+* W}
include o ok
omit mvpoly_poly_le_of_submodule_lem
theorem polynomial_rings_eq_lem_6574 {x} : CoreArithmeticNs2796 p H a φ x G → CoreArithmeticNs2796 p H a φ x G' → G = G' := fun ⟨_, t, e⟩ ⟨_, t', e'⟩ => by
  rw [e, e', ((PureShimura.SchemesCurvesNs588.matrix_linear_eq_lem_3778 ok).core_arithmetic_exists_lem_932 hp (PureShimura.SchemesCurvesNs588.core_arithmetic_eq_of_prime_lem_26 hp o P) t.1).unique t t']
theorem polynomial_rings_eq_lem_2004 {x} (h : CoreArithmeticNs2796 p H a φ x G) (u : IsUnit (artin_galois_exists_of_poly_lem H μ G)) : IsUnit (artin_galois_exists_of_poly_lem H μ (a.G.map x)) := by
  obtain ⟨Y, t, rfl⟩ := h
  have c : LinearRecurrenceNatNs8 p 1 Y 1 := fun i j => mem_span_singleton.2
    ((pow_one (p : A)).symm ▸ ((PureShimura.SchemesCurvesNs588.matrix_linear_eq_lem_3778 ok).core_arithmetic_dvd_lem_104 hp (PureShimura.SchemesCurvesNs588.core_arithmetic_eq_of_prime_lem_26 hp o P) t.1 t).2 i j)
  refine schemes_curves_eq_lem_1380 P.2 u (pow_one (p : A) ▸ mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← det_abs_le_lem_6, ← det_abs_le_lem_6]
  exact congrArg _ (polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4762 (one_mul _).symm) (polynomial_rings_eq_lem_4968 _ (polynomial_rings_eq_lem_6320 c))))
theorem polynomial_rings_prop_lem_2042 (I : PolynomialRingsNs1006 p H μ σ k a U) {z : U.S →+* A} (h : CoreArithmeticNs2796 p H a φ (z.comp I.x) G) (e : z.comp I.c.φ = φ.comp z) :
    ConvexMeasureCellNs6 φ G (I.c.G.map z) (I.e.map z) :=
  let ⟨_, b, c⟩ := I.fr.2.2.2
  polynomial_rings_eq_lem_6574 hp P o ok (matrix_linear_eq_lem_7702 b e) h ▸ matrix_eq_lem_2914 c e

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984
