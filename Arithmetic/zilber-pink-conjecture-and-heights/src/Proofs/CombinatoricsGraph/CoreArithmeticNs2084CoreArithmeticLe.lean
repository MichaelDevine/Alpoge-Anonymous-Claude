import Proofs.CoreArithmetic.SchemesCurvesNs592CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs1874MatrixLinearNs44
import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 SchemesCurvesNs592
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G T)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)

variable {n l m m' p c : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {g g' k P P' P'' : CoreArithmeticNs1920 n A} {φ : A →+* A}
theorem core_arithmetic_le_lem_1128 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem combinatorics_graph_eq_lem_5190 (a : MatrixLinearNs34 H.L g) (b : MatrixLinearNs34 H.L g') : MatrixLinearNs34 H.L (g * g') := (linear_recurrence_eq_lem_954 (core_arithmetic_iff_lem_800.2 a) (core_arithmetic_iff_lem_800.2 b)).1
theorem combinatorics_graph_ne_zero_lem_258 (a : MatrixLinearNs34 H.L g) : MatrixLinearNs34 H.L g⁻¹ := (linear_recurrence_eq_lem_872 (core_arithmetic_iff_lem_800.2 a)).1
theorem tor (γ : MatrixLinearNs1452.MatrixLinearNs2.CoreArithmeticNs654 H A) (a : MatrixLinearNs34 H.L g) (h : ∀ i j, g i j ≠ 0 → H.wt i = H.wt j) : g ∈ T H ⊤ :=
  γ.tor a.2 (mul_nonsing_inv _ (core_arithmetic_le_lem_1128 a.1)) (fun i j e => by_contra fun z => e (sub_eq_zero.2 (h i j z))) fun _ => trivial
theorem card_eq_lem_558 {d : Fin n → A} (i j) (h : diagonal d i j ≠ 0) : H.wt i = H.wt j := by_contra fun e => h (diagonal_apply_ne _ fun z => e (z ▸ rfl))
theorem core_arithmetic_eq_of_inj_lem_58 {f : A →+* B} (i : Function.Injective f) (h : L.MatrixLinearNs2814 H.L (g.map f)) : L.MatrixLinearNs2814 H.L g := fun x => Matrix.map_injective i (by
  simpa only [Matrix.map_mul, ← matrix_sum_eq_lem_132, linear_recurrence_eq_lem_50] using h (f ∘ x))
theorem matrix_zmod_iff_lem_18 {I : Ideal A} : MatrixLinearNs1452.IsIdealMemPred4 I g g' ↔ g.map (Ideal.Quotient.mk I) = g'.map (Ideal.Quotient.mk I) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem matrix_prime_eq_lem_4 (f : A →+* B) : (1 : CoreArithmeticNs1920 n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem abelian_heights_eq_of_inj_lem_8 (f : A →+* B) [IsLocalHom f] (s : Function.Surjective f) (h2 : IsUnit (2 : A)) :
    G H Λ (⊤ : Subring B) ≤ (G H Λ (⊤ : Subring A)).map f.mapMatrix :=
  sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν u _ _ => by
    obtain ⟨a, e⟩ := s u
    exact ⟨_, MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν (u := (isUnit_of_map_unit f a (e ▸ u.isUnit)).unit) trivial trivial),
      (MatrixLinearNs1452.convex_measure_eq_of_matrix_lem_154 f ν _).trans (congrArg _ (Units.ext e))⟩) (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i a b r _ => by
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, MatrixLinearNs1452.matrix_linear_le_lem_2054 a b trivial, MatrixLinearNs1452.matrix_eq_lem_446 f h2 i r⟩)
theorem combinatorics_graph_eq_lem_4468 {S S' : Subring A} (a : g ∈ T H S) (b : g' ∈ T H S') : g * g' = g' * g := by
  obtain ⟨_, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 a
  obtain ⟨_, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 b
  exact commute_diagonal _ _
theorem schemes_curves_eq_lem_3642 (d : Fin n → A) : CoreArithmeticNs3732 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem matrix_eq_lem_252 (h : ConvexMeasureCellNs6 φ P P' g) (k : ConvexMeasureCellNs6 φ P' P'' g') : ConvexMeasureCellNs6 φ P P'' (g' * g) := by
  rw [ConvexMeasureCellNs6, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem matrix_eq_lem_2564 (u : g * g' = 1) (h : ConvexMeasureCellNs6 φ P P' g) : ConvexMeasureCellNs6 φ P' P g' := by
  rw [ConvexMeasureCellNs6, ← mul_one (_ * P'), ← u, mul_assoc, ← mul_assoc P', h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 u,
    matrix_prime_eq_lem_4, one_mul]
theorem combinatorics_graph_exists_lem_186 (σ : MatrixLinearNs1452.Std H) {i} (h : H.wt i ≠ 0) : ∃ j, H.wt j = 0 := by
  obtain ⟨a, -⟩ := Function.ne_iff.1 h
  obtain ⟨j, e⟩ := Finset.card_pos.1 (σ.rank.symm ▸ a.pos)
  exact ⟨j, (Finset.mem_filter.1 e).2⟩

section
variable {F : Type} [Field F] {O : ValuationSubring F} {s : CoreArithmeticNs1920 n F}
theorem matrix_linear_eq_zero_lem_376 (κ : CoreArithmeticNs1482 H c) (u : IsUnit (c.factorial : O)) (lb : ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → ∃ b ∈ O, b * (η i i - 1) = 1) →
      ∀ g ∈ G H ⊤ (⊤ : Subring F), ∀ k ∈ G H ⊤ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, (t * g) i j ∈ O ∧ (t * g)⁻¹ i j ∈ O)
    (hs : s ∈ G H ⊤ ⊤) {x : CoreArithmeticNs1920 n O} (a : MatrixLinearNs34 H.L x) {d : Fin n → O} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1))
    (e : (diagonal d).map O.subtype * s = s * x.map O.subtype) :
    ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H ⊤ (⊤ : Subring O), k.map O.subtype = t * s ∧ diagonal d * k = k * x := by
  obtain ⟨γ, δ⟩ := κ.submoduleZmodDef_2 F (core_arithmetic_eq_lem_15074 u O.subtype)
  have as := γ.matrix_linear_prop_lem_1686 hs
  have deriv_coeff_nat_deg_le_lem_2 : (diagonal d).map O.subtype ∈ T H ⊤ := tor δ (by
    rw [← mul_nonsing_inv_cancel_right s (Matrix.map _ _) (core_arithmetic_le_lem_1128 as.1), e]; exact combinatorics_graph_eq_lem_5190 (combinatorics_graph_eq_lem_5190 as (matrix_exists_lem_160 a _)) (combinatorics_graph_ne_zero_lem_258 as)) (by
    rw [diagonal_map (map_zero _)]; exact card_eq_lem_558)
  have h_step_hyp_58310 := κ.loc O u x a F O.subtype (by
    rw [← nonsing_inv_mul_cancel_left s (Matrix.map _ _) (core_arithmetic_le_lem_1128 as.1), ← e]; exact mul_mem (polynomial_rings_mem_lem_516 γ.toArtinGaloisNs636 hs) (mul_mem (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 deriv_coeff_nat_deg_le_lem_2) hs))
  obtain ⟨t, ht, h⟩ := lb _ deriv_coeff_nat_deg_le_lem_2 (fun i z => let ⟨b, w⟩ := (v i z).exists_left_inv
    ⟨b, b.2, by simpa using congrArg O.subtype w⟩) s hs _ (combinatorics_graph_mem_lem_60 O.subtype (κ.submoduleZmodDef_2 O u).1.two (fun a _ => a.2) h_step_hyp_58310) e
  have tendstoDef_4 := mul_mem (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 ht) hs
  have core_arithmetic_eq_lem_4396 := γ.matrix_linear_prop_lem_1686 tendstoDef_4
  have i := O.subtype_injective
  refine ⟨t, ht, of fun i j => ⟨_, (h i j).1⟩, κ.loc O u _ ⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse
    (B := of fun i j => ⟨_, (h i j).2⟩) (Matrix.map_injective i ?_)), core_arithmetic_eq_of_inj_lem_58 i core_arithmetic_eq_lem_4396.2⟩ F O.subtype tendstoDef_4, rfl, Matrix.map_injective i ?_⟩
  · exact Matrix.map_mul.trans ((mul_nonsing_inv _ (core_arithmetic_le_lem_1128 core_arithmetic_eq_lem_4396.1)).trans (matrix_prime_eq_lem_4 _).symm)
  · refine Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)
    change _ * (t * s) = t * s * _
    rw [← mul_assoc, combinatorics_graph_eq_lem_4468 deriv_coeff_nat_deg_le_lem_2 ht, mul_assoc, e, mul_assoc]
end
theorem combinatorics_graph_prop_of_ideal_inj_lem [IsLocalRing A] [IsDomain B] (κ : CoreArithmeticNs1482 H c) (u : IsUnit (c.factorial : A)) {I : Ideal A} (m : I.IsMaximal) {ι : A →+* B}
    (i : Function.Injective ι) {ρ : B →+* A ⧸ I} (r : ρ.comp ι = Ideal.Quotient.mk I)
    (reg : ∀ t₀ ∈ T H (⊤ : Subring A), (∀ i, H.wt i ≠ 0 → IsUnit (t₀ i i - 1)) → ∀ g ∈ G H ⊤ (⊤ : Subring A), MatrixLinearNs1452.IsIdealMemPred4 I g t₀ →
      ∃ k ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring A), MatrixLinearNs1452.IsIdealMemPred4 I k 1 ∧ k * g = t * k)
    (a : MatrixLinearNs34 H.L g) {d : Fin n → A} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1)) (v' : ∀ i j, H.wt i ≠ H.wt j → IsUnit (d i - d j))
    {k : CoreArithmeticNs1920 n B} (hk : k ∈ G H ⊤ ⊤) (e : (diagonal d).map ι * k = k * g.map ι) :
    diagonal d ∈ T H ⊤ ∧ ∃ ε ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring B), ε.map ι = t * k := by
  obtain ⟨γ, δ⟩ := κ.submoduleZmodDef_2 A u
  obtain ⟨γ', δ'⟩ := κ.submoduleZmodDef_2 B (core_arithmetic_eq_lem_15074 u ι)
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalRing.eq_maximalIdeal m ▸ inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have abelian_heights_le_lem_112 := γ'.matrix_linear_prop_lem_1686 hk
  have h_exists_hyp_138 := core_arithmetic_le_lem_1128 abelian_heights_le_lem_112.1
  have deriv_coeff_nat_deg_le_lem_2 : diagonal d ∈ T H ⊤ := tor δ ⟨(isUnit_iff_isUnit_det _).2 (by
    have := congrArg det e
    rw [det_mul, det_mul, mul_comm, h_exists_hyp_138.mul_right_inj] at this
    exact i ((ι.map_det _).trans (this.trans (ι.map_det _).symm)) ▸ core_arithmetic_le_lem_1128 a.1), core_arithmetic_eq_of_inj_lem_58 i (by
    rw [← mul_nonsing_inv_cancel_right k (Matrix.map _ _) h_exists_hyp_138, e]; exact (combinatorics_graph_eq_lem_5190 (combinatorics_graph_eq_lem_5190 abelian_heights_le_lem_112 (matrix_exists_lem_160 a _)) (combinatorics_graph_ne_zero_lem_258 abelian_heights_le_lem_112)).2)⟩ card_eq_lem_558
  obtain ⟨y, hy, (w : y.map _ = _)⟩ := abelian_heights_eq_of_inj_lem_8 _ Ideal.Quotient.mk_surjective γ.two (combinatorics_graph_mem_lem_60 ρ γ'.two (fun _ _ => trivial) hk)
  have ay := γ.matrix_linear_prop_lem_1686 hy
  have mm : ∀ z : CoreArithmeticNs1920 n A, (z.map ι).map ρ = z.map (Ideal.Quotient.mk I) := fun z => r ▸ rfl
  have e1 : (y * g * y⁻¹).map (Ideal.Quotient.mk I) = (diagonal d).map (Ideal.Quotient.mk I) := by
    rw [Matrix.map_mul, Matrix.map_mul, w, ← mm g, ← Matrix.map_mul, ← e, Matrix.map_mul, mm, ← w, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ (core_arithmetic_le_lem_1128 ay.1), matrix_prime_eq_lem_4, mul_one]
  obtain ⟨z, hz, t, ht, matrix_linear_mem_lem_1776, e2⟩ := reg _ deriv_coeff_nat_deg_le_lem_2 (fun i h => diagonal_apply_eq d i ▸ v i h) _ (by
    letI := Ideal.Quotient.field I
    refine κ.loc A u _ (combinatorics_graph_eq_lem_5190 (combinatorics_graph_eq_lem_5190 ay a) (combinatorics_graph_ne_zero_lem_258 ay)) _ (Ideal.Quotient.mk I) ?_
    rw [e1]; exact combinatorics_graph_mem_lem_60 _ γ.two (fun _ _ => trivial) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 deriv_coeff_nat_deg_le_lem_2)) (matrix_zmod_iff_lem_18.2 e1)
  obtain ⟨t, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 ht
  have matrix_linear_eq_lem_9940 : (z * y).map ι * k⁻¹ * (diagonal d).map ι = (diagonal t).map ι * ((z * y).map ι * k⁻¹) := by
    rw [← mul_assoc, ← Matrix.map_mul, ← mul_assoc, ← e2, mul_assoc z, nonsing_inv_mul_cancel_right _ _ (core_arithmetic_le_lem_1128 ay.1), ← mul_assoc,
      Matrix.map_mul (M := g), mul_assoc, mul_assoc, ← nonsing_inv_mul_cancel_left k (g.map ι) h_exists_hyp_138, ← e, mul_assoc,
      mul_nonsing_inv_cancel_right _ _ h_exists_hyp_138]
  have matrix_linear_eq_lem_662 : ((z * y).map ι * k⁻¹).map ρ = 1 := by
    rw [Matrix.map_mul, mm, Matrix.map_mul, matrix_zmod_iff_lem_18.1 matrix_linear_mem_lem_1776, matrix_prime_eq_lem_4, one_mul, w, ← Matrix.map_mul, mul_nonsing_inv _ h_exists_hyp_138, matrix_prime_eq_lem_4]
  refine ⟨deriv_coeff_nat_deg_le_lem_2, _, mul_mem hz hy, _, tor δ' (combinatorics_graph_eq_lem_5190 (matrix_exists_lem_160 (γ.matrix_linear_prop_lem_1686 (mul_mem hz hy)) ι) (combinatorics_graph_ne_zero_lem_258 abelian_heights_le_lem_112)) fun a b h => ?_,
    (nonsing_inv_mul_cancel_right _ _ h_exists_hyp_138).symm⟩
  generalize (z * y).map ι * k⁻¹ = M at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 h
  have matrix_linear_eq_lem_8308 : ∀ a b, M a b ≠ 0 → d b = t a := fun a b h => i (mul_left_cancel₀ h (by
    simpa [diagonal_map (map_zero ι), mul_comm] using congrFun₂ matrix_linear_eq_lem_9940 a b))
  by_contra f
  have := v' a b f
  rw [matrix_linear_eq_lem_8308 a b h, matrix_linear_eq_lem_8308 a a fun z => by simpa [z] using congrFun₂ matrix_linear_eq_lem_662 a a, sub_self] at this
  exact not_isUnit_zero this

section
variable {q : Fin m → Fin n} (i : Function.Injective q) (w : ∀ a, -1 ≤ H.wt a ⬝ᵥ μ) (r : ∀ a, a ∈ Set.range q ↔ H.wt a ⬝ᵥ μ = -1)
include i w r
theorem witt_subspace_ne_lem_30 (f : CoreArithmeticNs3732 H μ g) (v : IsPolynomialRingsEqPred490 n A) (j) : ∑ a, g (q j) a * v a = ∑ a, g (q j) (q a) * v (q a) :=
  (Fintype.sum_of_injective q i _ _ (fun a h => by
    rw [f _ _ (((r _).1 ⟨j, rfl⟩).trans_lt ((w a).lt_of_ne' (mt (r a).2 h))), zero_mul]) fun _ => rfl).symm
theorem sum_mem_lem_1478 (f : CoreArithmeticNs3732 H μ g) : (g * g').submatrix q q = g.submatrix q q * g'.submatrix q q :=
  Matrix.ext fun a b => witt_subspace_ne_lem_30 i w r f (fun c => g' c (q b)) a
theorem det_prop_lem_6 {d : Fin n → A} (f : CoreArithmeticNs3732 H μ k) (f' : CoreArithmeticNs3732 H μ g) (u : IsUnit (k * g)) (v : ∀ a, H.wt a ≠ 0 → IsUnit (d a - 1))
    (e : k * g' = diagonal d * (k * g)) : IsUnit (g'.submatrix q q - g.submatrix q q).det := by
  refine isUnit_of_mul_isUnit_right (x := (k.submatrix q q).det) ?_
  rw [← det_mul, mul_sub, ← sum_mem_lem_1478 i w r f, ← sum_mem_lem_1478 i w r f, e, sum_mem_lem_1478 i w r (schemes_curves_eq_lem_3642 d), ← sub_one_mul, det_mul,
    submatrix_diagonal _ _ i, ← diagonal_one, diagonal_sub, det_diagonal]
  refine (IsUnit.prod_univ_iff.2 fun a => v _ fun z => ?_).mul (isUnit_det_of_right_inverse (B := (k * g)⁻¹.submatrix q q) ?_)
  · simpa [z] using (r _).1 ⟨a, rfl⟩
  · rw [← sum_mem_lem_1478 i w r (matrix_linear_le_lem_816 f f'), mul_nonsing_inv _ (core_arithmetic_le_lem_1128 u), submatrix_one _ i]
end
theorem sumDef_80 (γ : CoreArithmeticNs2402.ArtinGaloisNs636 H μ A) {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {d x y} (h : IsSumEqPred30 H a b d x y g) (u : MatrixLinearNs34 H.L g) (f : CoreArithmeticNs3732 H μ g) {i}
    (z : H.wt i ⬝ᵥ μ = -1) : (∑ j, d (y (b.t j)) • fun c => y (b.A j c)) i = (g *ᵥ ∑ j, d (x (a.t j)) • fun c => x (a.A j c)) i := by
  rw [IsSumEqPred30, u.2, ← eq_sub_iff_add_eq, ← sub_mul, ← L.matrix_linear_eq_lem_7996] at h
  by_contra e
  have : 0 ≤ H.wt i ⬝ᵥ μ := γ.schemesCurvesDef_666 (matrix_linear_iff_of_matrix_lem_60.1 (linear_recurrence_eq_of_det_lem_2 f (core_arithmetic_le_lem_1128 u.1).isRegular
    fun a b t => (congrFun₂ h a b).symm.trans ((congrArg d (f a b t)).trans (map_zero d)))) i (sub_ne_zero.2 e)
  omega

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
