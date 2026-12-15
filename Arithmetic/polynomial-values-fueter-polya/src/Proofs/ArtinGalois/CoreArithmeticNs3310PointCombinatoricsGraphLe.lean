module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

namespace AbelianHeightsPointNs4

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem polynomial_rings_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem abelian_heights_le_lem_890 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem abelian_heights_le_lem_162 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem artin_galois_le_lem_3310 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (abelian_heights_le_lem_890 hG (G^[i] b))

theorem mvpoly_poly_le_lem_240 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (combinatorics_graph_le_lem_1586 hL.1 hi le_rfl).trans (hL.2 b)

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : Exceptional e t) :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx


theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem deriv_prop_of_mvpoly_poly_lem_30 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := by
  refine ⟨(Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.deriv_tot_deg_le_of_mvpoly_poly_lem_30 P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.deriv_tot_deg_le_of_mvpoly_poly_lem_8 P i
  change Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 P ≤ 2 ^ g := hP.2
  calc Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (pderiv i P) ≤ P.totalDegree * Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold Arithmetic2.V.CoreArithmeticNs62.val
  simp [h]

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem z.A)]
  exact map_one z.φ

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem z.A)]
  exact map_zero z.φ

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z hm]
  simp_rw [polynomial_rings_eq_lem_4206 z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem mvpoly_poly_mem_lem_304 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let h_step_hyp_23128 : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval h_step_hyp_23128 P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval h_step_hyp_23128 P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, polynomial_rings_eq_lem_4206 z (hw i)]

theorem det_mem_of_matrix_lem_30 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let IsMatrixLinearSubsetPred4 : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((IsMatrixLinearSubsetPred4.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z hm]
  have : (⟨M.det, hm⟩ : z.A) = IsMatrixLinearSubsetPred4.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [IsMatrixLinearSubsetPred4, polynomial_rings_eq_lem_4206 z (hM i j)]

theorem abs_ne_zero_lem {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z hy hy', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem deriv_eq_of_mvpoly_poly_lem_214 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem log_height_le_lem_82 {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem log_height_finrank_eq_lem_40 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem discr_log_abs_le_lem_52 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def mvpolyPolyDerivDef_2 {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem mvpoly_poly_inj_le_lem_10 {n : ℕ} {ν : Type} (p : ν) : Function.Injective (mvpolyPolyDerivDef_2 (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [mvpolyPolyDerivDef_2]

theorem deriv_eq_zero_of_mvpoly_poly_lem_40 {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (mvpolyPolyDerivDef_2 p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [mvpolyPolyDerivDef_2]

theorem abelian_heights_prop_of_mvpoly_poly_lem_20 {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (h_sum_hyp_218 : ∀ s t, deriv_sum_eq_of_coeff_lem s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : Arithmetic2.V.CoreArithmeticNs62 K F) (hξ : ∀ l, ξ l ∈ z.A) (diff_deriv_eq_lem_12 : ∀ s l, deriv_sum_eq_of_coeff_lem s (ξ l) ∈ z.A)
    (h_step_hyp_5298 : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    Tangent2 ρ (fun l => z.val (ξ l)) fun s l => z.val (deriv_sum_eq_of_coeff_lem s (ξ l)) := by
  refine ⟨fun i => ?_, h_step_hyp_5298, fun s t => ?_, fun s i => ?_⟩
  · rw [← (mvpoly_poly_mem_lem_304 z ξ hξ (ρ i)).2, hρ i, artin_galois_eq_zero_lem_6]
  · show z.val (deriv_sum_eq_of_coeff_lem s (ξ (Sum.inl t))) = _
    rw [h_sum_hyp_218 s t]
    by_cases h : s = t
    · subst h; simp [tensor_liouville_eq_zero_lem_2]
    · simp [Ne.symm h, h, artin_galois_eq_zero_lem_6]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (mvpoly_poly_mem_lem_304 z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * deriv_sum_eq_of_coeff_lem s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (diff_deriv_eq_lem_12 s l)
    have key := sum_mem_lem_4 z Finset.univ _ hm
    rw [← deriv_eq_of_mvpoly_poly_lem_214, hρ i, map_zero, artin_galois_eq_zero_lem_6] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [artin_galois_mem_lem_24 z (hp l) (diff_deriv_eq_lem_12 s l), (mvpoly_poly_mem_lem_304 z ξ hξ _).2, mul_comm]

theorem matrix_det_ne_zero_of_mvpoly_poly_lem {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : Arithmetic2.V.CoreArithmeticNs62 K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (mvpolyPolyDerivDef_2 i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (mvpolyPolyDerivDef_2 i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = mvpolyPolyDerivDef_2 i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (mvpoly_poly_inj_le_lem_10 i), aeval_rename,
        (mvpoly_poly_mem_lem_304 z (ξ ∘ mvpolyPolyDerivDef_2 i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, deriv_eq_zero_of_mvpoly_poly_lem_40 (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem abs_le_lem_204 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem matrix_det_mem_lem_16 {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : Arithmetic2.V.CoreArithmeticNs62 K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (diff_deriv_eq_lem_12 : ∀ s t, deriv_sum_eq_of_coeff_lem s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      matrixDetDef_4 (fun l => z.val (ξ l)) (fun s l => z.val (deriv_sum_eq_of_coeff_lem s (ξ l))) I =
        z.val (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (diff_deriv_eq_lem_12 j i) (hinv i)
  refine ⟨(det_mem_of_matrix_lem_30 z _ hM).1, ?_⟩
  rw [(det_mem_of_matrix_lem_30 z _ hM).2, matrixDetDef_4, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [artin_galois_mem_lem_24 z (diff_deriv_eq_lem_12 t s) (hinv s), (abs_ne_zero_lem z (hA s) (hinv s) (h0 s)).2]

theorem log_height_finrank_sum_le_lem_2 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (h_step_hyp_61424 : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (log_height_le_lem_82 X h_step_hyp_61424 m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [log_height_finrank_eq_lem_40]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end AbelianHeightsPointNs4

open AbelianHeightsPointNs4 in
theorem artin_galois_eq_lem_2486 : ArtinGaloisNs2356 := by
  intro G G' h_step_hyp_40434 hL hR hF g P T B _ u h_le_hyp_15198 h_step_hyp_15350 hB hu matrix_eq_zero_lem_168
  classical
  obtain ⟨h_step_hyp_25158, h_eq_hyp_4808, -, -, -, -, h_step_hyp_55670, h_step_hyp_4118, -⟩ := hL
  have hG : CoreArithmeticNs3170 G := h_step_hyp_40434.1
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  have hx : ∀ b, AlgOfSize g E.y (P.x b) := h_le_hyp_15198.2.2.1
  have hT : Function.Injective T := h_le_hyp_15198.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := h_le_hyp_15198.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := h_le_hyp_15198.1; omega
  have hg2 : g + 2 ≤ G g := polynomial_rings_le_lem_1586 hG g
  have h_le_hyp_7930 : G g + 2 ≤ G (G g) := polynomial_rings_le_lem_1586 hG (G g)
  have h_le_hyp_6990 : G (G g) + 2 ≤ G (G (G g)) := polynomial_rings_le_lem_1586 hG (G (G g))
  have h_le_hyp_5636 : G (G (G g)) + 2 ≤ G (G (G (G g))) := polynomial_rings_le_lem_1586 hG (G (G (G g)))
  have h_step_hyp_39884 : ∀ β i, AlgOfSize (G g) E.y (u β i) := fun β i =>
    (h_eq_hyp_4808 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    matrix_eq_zero_lem_168 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_ne_zero_hyp_604 h_step_hyp_9322 using fun p : B × Fin P.n => h_step_hyp_55670 E (G g) (u p.1 p.2) (h_step_hyp_39884 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have h_step_hyp_57360 : ∀ p, ξ ∘ mvpolyPolyDerivDef_2 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (mvpolyPolyDerivDef_2 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, h_step_hyp_57360]
    exact h_ne_zero_hyp_604 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := abs_le_lem_204 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_step_hyp_8448 : ∀ l, AlgOfSize (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG g) (hx (T t))
    · exact h_step_hyp_39884 p.1 p.2
  obtain ⟨h_step_hyp_52834, h_step_hyp_40970, h_eq_hyp_7622⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_step_hyp_8448 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.adjoin_x]
      exact IntermediateField.mem_top)

  have val_fld_4420 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → AlgOfSize (G^[k] g) E.y f → AlgOfSize (G' g) E.y f :=
    fun hk hf => artin_galois_prop_lem_3028 (mvpoly_poly_le_lem_240 h_step_hyp_40434 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, AlgOfSize k E.y f → AlgOfSize (G k) E.y f⁻¹ :=
    fun hf => (h_step_hyp_25158 E _ _ _ hf hf).2.2.2.1
  have h_step_hyp_12012 : ∀ s (p : B × Fin P.n), AlgOfSize (G (G (G g))) E.y (P.deriv_sum_eq_of_coeff_lem s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize (G (G g)) E.y (m : P.K) := fun m hm =>
      (h_step_hyp_25158 E _ _ _ (h_step_hyp_39884 p.1 p.2) (h_step_hyp_39884 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine h_step_hyp_4118 E (G (G g)) (P.deriv_sum_eq_of_coeff_lem s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG _) (h_step_hyp_39884 p.1 p.2))
    show AlgOfSize (G (G g)) E.y (P.deriv_sum_eq_of_coeff_lem s (P.x (T l)))
    rw [h_step_hyp_15350 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_exists_hyp_344 : ∀ β, AlgOfSize (G^[6] g) E.y (P.matrixDetDef_90 (u β))⁻¹ := by
    intro β
    have h_step_hyp_1538 : ∀ i j, AlgOfSize (G (G (G (G g)))) E.y (P.deriv_sum_eq_of_coeff_lem j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (h_step_hyp_25158 E _ _ _ (h_step_hyp_12012 j (β, i))
        (artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG _) (hInv (h_step_hyp_39884 β i)))).2.1
    have diff_det_eq_of_matrix_lem_6 := (h_eq_hyp_4808 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_step_hyp_1538
    exact hInv diff_det_eq_of_matrix_lem_6
  have h_lt_hyp_898 : ∀ p : B × Fin P.n, AlgOfSize (G^[5] g) E.y (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((h_eq_hyp_4808 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ mvpolyPolyDerivDef_2 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, witt_subspace_prop_of_mvpoly_poly_lem_190 (abelian_heights_le_lem_890 hG _) (deriv_prop_of_mvpoly_poly_lem_30 (hQb p) none),
        mvpoly_poly_eq_lem_34 _, by simp, by simp⟩)
    rw [h_step_hyp_57360]
    cases o with
    | none => exact artin_galois_prop_lem_3028 ((combinatorics_graph_le_lem_1332 hG _).trans (combinatorics_graph_le_lem_1332 hG _)) (h_step_hyp_39884 p.1 p.2)
    | some t => exact artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let PolynomialRingsNs606 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let CoreArithmeticNs2568 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.deriv_sum_eq_of_coeff_lem q.1 (u q.2.1 q.2.2)
  let ArtinGaloisNs896 := Finset.univ.image fun β => (P.matrixDetDef_90 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p)))⁻¹
  refine ⟨h_step_hyp_52834 ∪ Finset.univ.image ξ ∪ PolynomialRingsNs606 ∪ CoreArithmeticNs2568 ∪ ArtinGaloisNs896 ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_step_hyp_40970.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have matrix_linear_eq_lem_12938 : PolynomialRingsNs606.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have combinatoricsGraphDef_634 : CoreArithmeticNs2568.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact abs_le_lem_204 hG (by omega) (by omega))
    have combinatoricsGraphDef_290 : ArtinGaloisNs896.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have polynomial_rings_prop_lem_1164 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_step_hyp_52834 ∪ Finset.univ.image ξ ∪ PolynomialRingsNs606 ∪ CoreArithmeticNs2568 ∪ ArtinGaloisNs896 ∪ E6).card ≤
        h_step_hyp_52834.card + (Finset.univ.image ξ).card + PolynomialRingsNs606.card + CoreArithmeticNs2568.card + ArtinGaloisNs896.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have core_arithmetic_eq_lem_23628 : 6 * G (G g) ≤ G (G (G g)) := abs_le_lem_204 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := mvpoly_poly_le_lem_240 h_step_hyp_40434 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, PolynomialRingsNs606, CoreArithmeticNs2568, ArtinGaloisNs896, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact val_fld_4420 (k := 2) (by norm_num) (h_step_hyp_40970.2 f hf)
    · exact val_fld_4420 (k := 1) (by norm_num) (h_step_hyp_8448 l)
    · exact val_fld_4420 (k := 2) (by norm_num) (hInv (h_step_hyp_39884 p.1 p.2))
    · exact val_fld_4420 (k := 3) (by norm_num) (h_step_hyp_12012 q.1 q.2)
    · exact val_fld_4420 (by norm_num) (h_exists_hyp_344 β)
    · exact val_fld_4420 (by norm_num) (h_lt_hyp_898 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_step_hyp_52834 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ PolynomialRingsNs606 ∨ f ∈ CoreArithmeticNs2568 ∨ f ∈ ArtinGaloisNs896 ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_mem_hyp_3902 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_step_hyp_62490 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_step_hyp_61984 : ∀ s l, P.deriv_sum_eq_of_coeff_lem s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.deriv_sum_eq_of_coeff_lem s (P.x (T t)) ∈ z.A
      rw [h_step_hyp_15350 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_inj_hyp_84 : ∀ β, (P.matrixDetDef_90 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_le_hyp_8790 : ∀ p, (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_eq_hyp_7032 : ∀ p, z.val (aeval (ξ ∘ mvpolyPolyDerivDef_2 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (abs_ne_zero_lem z (mvpoly_poly_mem_lem_304 z (ξ ∘ mvpolyPolyDerivDef_2 p) (fun o => h_mem_hyp_3902 _) _).1 (h_le_hyp_8790 p) (by rw [h_step_hyp_57360]; exact h_step_hyp_9322 p)).1
  have htan := abelian_heights_prop_of_mvpoly_poly_lem_20 (fun s => P.deriv_sum_eq_of_coeff_lem s) ξ ρ hρ (fun s t => h_step_hyp_15350 t s) z h_mem_hyp_3902 h_step_hyp_61984
    (matrix_det_ne_zero_of_mvpoly_poly_lem ξ Q z h_mem_hyp_3902 h_eq_hyp_7032)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ p, Bounded2 (G (G (G g))) (ρ p) := fun p =>
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 (mvpoly_poly_inj_le_lem_10 p) (witt_subspace_prop_of_mvpoly_poly_lem_190 (combinatorics_graph_le_lem_1332 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) supp_coeff_le_of_mvpoly_poly_lem_80 F _ _ htan with hex | hineq
  · exact Or.inl (abelian_heights_prop_lem_178 (mvpoly_poly_le_lem_240 h_step_hyp_40434 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.matrixDetDef_90 (u β)) ∈ z.A ∧ matrixDetDef_4 (fun l => z.val (ξ l))
      (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))) (I β) = z.val (P.matrixDetDef_90 (u β)) := fun β =>
    matrix_det_mem_lem_16 (fun s => P.deriv_sum_eq_of_coeff_lem s) ξ z (I β) (fun t => hu0 β t) (fun t => h_mem_hyp_3902 _) (fun t => h_step_hyp_62490 (β, t))
      (fun s t => h_step_hyp_61984 s _)
  have coeff_ne_zero_of_val_lem : ∀ β, matrixDetDef_4 (fun l => z.val (ξ l)) (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (abs_ne_zero_lem z (hfr β).1 (h_inj_hyp_84 β) (matrix_eq_zero_lem_168 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => coeff_ne_zero_of_val_lem (a w)) (fun w => coeff_ne_zero_of_val_lem (b w))
  have heq : infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b =
      infPlaceFinPlaceDef_4 (matrixDetDef_4 (fun l => z.val (ξ l)) (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.matrixDetDef_90 (u β))) =
        fun β => matrixDetDef_4 (fun l => z.val (ξ l)) (fun s l => z.val (P.deriv_sum_eq_of_coeff_lem s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (abelian_heights_le_lem_162 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := log_height_finrank_sum_le_lem_2 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, tensor_liouville_eq_zero_lem_2]) (G (G g)) g (G (G (G g)))
    (fun l => h_eq_hyp_7622 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have h_step_hyp_11966 : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := combinatorics_graph_le_lem_1586 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := combinatorics_graph_le_lem_1586 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (artin_galois_le_lem_3310 hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := combinatorics_graph_le_lem_1586 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (artin_galois_le_lem_3310 hG h4 h3).trans (mvpoly_poly_le_lem_240 h_step_hyp_40434 (by norm_num) _)
  have h_finrank_le_hyp_118 : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast h_step_hyp_11966
  have val_fld_5668 := discr_log_abs_le_lem_52 F
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [wittSubspaceDef_390]
  nlinarith

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
