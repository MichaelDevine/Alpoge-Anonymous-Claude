import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.WittSubspace.PolynomialRingsNs410CoeffEq6
import Proofs.SchemesCurves.PolynomialRingsNs410CoreArithmeticNs466
import Proofs.ArtinGalois.CoreArithmeticNs2384ArtinGalois258
import Proofs.ArtinGalois.CoreArithmeticNs3146ArtinGaloisMem

set_option linter.unusedSectionVars false
namespace PolynomialRingsNs410

open MvPolynomial ArtinGaloisNs790
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
namespace ArtinGaloisNs542

variable {A B Ω σ M : Type}

end ArtinGaloisNs542

open ArtinGaloisNs542

theorem CoreArithmeticNs134.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j, ι j → Ω}
    {y : α → κ → Ω} (h : CoreArithmeticNs134 e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    CoreArithmeticNs134 e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((tensorLiouvilleDef_6 _ (p1 i) (hc b₀)).symm.trans (congrFun e i))).resolve_left
      (matrix_linear_ne_zero_lem_610 d (c0 b₀))
  · obtain ⟨u, hu⟩ := core_arithmetic_ne_zero_lem_70 (a b)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [tensorLiouvilleDef_6 _ (p1 i) (hc b), congrFun hu i, core_arithmetic_eq_lem_15176]
    simp [mul_assoc]

theorem CoreArithmeticNs134.core_arithmetic_prop_lem_28 (k : AlgClosureLoc10) {x : α → ∀ j, ι j → AlgebraicNumbers} {y : α → κ → AlgebraicNumbers}
    (h : CoreArithmeticNs134 (RingHom.id AlgebraicNumbers) x y) (hg : ∀ (g : CoreArithmeticNs92 k) a, ∃ b,
      (∀ j, ∃ c : AlgebraicNumbers, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : AlgebraicNumbers, (fun i => g.1 (y b i)) = c • y a) : CoreArithmeticNs134 (algebraMap k AlgebraicNumbers) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := CoreArithmeticNs2384.abs_le_lem_580 (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (CoreArithmeticNs92 k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : AlgebraicNumbers) ∈ k := fun z => CoreArithmeticNs3146.artin_galois_mem_lem_1382 k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → AlgebraicNumbers := fun q a i =>
    eval₂ ((s q).1 : AlgebraicNumbers →+* AlgebraicNumbers) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k AlgebraicNumbers) (fun t => x a t.1 t.2)
      (coeff_eq_lem_6 (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [artin_galois_eq_of_mvpoly_poly_lem_24]
    simp only [V, eval₂_eq, dif_pos (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* AlgebraicNumbers := fun q => (L.val : L →* AlgebraicNumbers).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L AlgebraicNumbers).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : AlgebraicNumbers, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, core_arithmetic_eq_lem_15176⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := core_arithmetic_ne_zero_lem_70 b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : AlgebraicNumbers →+* AlgebraicNumbers) (RingHom.id AlgebraicNumbers) (fun t => x b t.1 t.2) (p i)
    have matrix_linear_eq_lem_9940 := tensorLiouvilleDef_6 ((s q).1 : AlgebraicNumbers →+* AlgebraicNumbers) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (matrix_linear_ne_zero_lem_610 d c0), mul_assoc]
    exact (e2.trans matrix_linear_eq_lem_9940).symm.trans (congrArg _ (congrFun core_arithmetic_eq_lem_15176 i))
  refine ⟨fun i => coeff_eq_lem_6 _ (p i), d, fun i => artin_galois_mem_lem_624 _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end PolynomialRingsNs410
