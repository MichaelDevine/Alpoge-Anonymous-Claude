import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50
namespace ArtinGaloisNs1084
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : Comp2 L W) (D : Derivation K L L)

theorem tensor_liouville_prop_lem_2 (core_arithmetic_eq_lem_15176 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {v : L} (v0 : v ≠ 0) :
    ∃ (a : K) (u : L), a ≠ 0 ∧ V.V.valuation u = 1 ∧ v = algebraMap K L a * u := by
  obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_15176 v
  have a0 : algebraMap K L a ≠ 0 := fun e => v0 (by simpa [e] using ha)
  exact ⟨a, v / algebraMap K L a, by simpa using a0, by rw [map_div₀, ha, div_self (by simpa using a0)],
    (mul_div_cancel₀ _ a0).symm⟩

theorem polynomial_rings_eq_zero_lem_336 (a : K) (u : L) : D (algebraMap K L a * u) = algebraMap K L a * D u := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]

theorem core_arithmetic_prop_lem_28 (core_arithmetic_eq_lem_15176 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) (hD : ∀ y ∈ V.V, D y ∈ V.V) :
    ∃ δ : Derivation (ResidueField W) V.PolynomialRingsStruct14 V.PolynomialRingsStruct14, ∀ y ∈ V.V, V.zmodZmodDef (D y) = δ (V.zmodZmodDef y) := by
  have z : ∀ y ∈ V.V, V.zmodZmodDef y = 0 → V.zmodZmodDef (D y) = 0 := fun y hy e => by
    rcases eq_or_ne y 0 with rfl | sumDef_200
    · rw [map_zero, V.core_arithmetic_eq_zero_lem_196]
    obtain ⟨a, u, -, hu, rfl⟩ := tensor_liouville_prop_lem_2 V core_arithmetic_eq_lem_15176 sumDef_200
    rw [V.coeff_iff_lem_18 hy, map_mul, hu, mul_one] at e
    rw [V.coeff_iff_lem_18 (hD _ hy), polynomial_rings_eq_zero_lem_336, map_mul]
    exact mul_lt_one_of_lt_of_le e ((V.V.valuation_le_one_iff _).2 (hD _ ((V.V.valuation_le_one_iff _).1 hu.le)))
  choose l artin_galois_le_lem_818 hl using V.combinatorics_graph_exists_of_prime_zmod_lem
  have key : ∀ y ∈ V.V, V.zmodZmodDef (D (l (V.zmodZmodDef y))) = V.zmodZmodDef (D y) := fun y hy => by
    rw [← sub_eq_zero, ← V.core_arithmetic_eq_lem_7778 (hD _ (artin_galois_le_lem_818 _)) (hD _ hy), ← map_sub]
    exact z _ (sub_mem (artin_galois_le_lem_818 _) hy) (by rw [V.core_arithmetic_eq_lem_7778 (artin_galois_le_lem_818 _) hy, hl, sub_self])
  refine ⟨.mk' { toFun z := V.zmodZmodDef (D (l z)), map_add' a b := ?_, map_smul' c a := ?_ } fun a b => ?_,
    fun y hy => (key y hy).symm⟩
  · rw [← V.zmod_le_lem_42 (hD _ (artin_galois_le_lem_818 _)) (hD _ (artin_galois_le_lem_818 _)), ← map_add, ← key _ (add_mem (artin_galois_le_lem_818 a) (artin_galois_le_lem_818 b)), V.zmod_le_lem_42 (artin_galois_le_lem_818 a) (artin_galois_le_lem_818 b),
      hl, hl]
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m := (V.above c).2 c.2
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← V.val_iff_lem_208, ← V.zmod_le_lem_74 m (hD _ (artin_galois_le_lem_818 _)), ← polynomial_rings_eq_zero_lem_336,
      ← key _ (mul_mem m (artin_galois_le_lem_818 a)), V.zmod_le_lem_74 m (artin_galois_le_lem_818 a), hl]
  · have := key _ (mul_mem (artin_galois_le_lem_818 a) (artin_galois_le_lem_818 b))
    rw [V.zmod_le_lem_74 (artin_galois_le_lem_818 a) (artin_galois_le_lem_818 b), hl, hl, D.leibniz, smul_eq_mul, smul_eq_mul,
      V.zmod_le_lem_42 (mul_mem (artin_galois_le_lem_818 a) (hD _ (artin_galois_le_lem_818 b))) (mul_mem (artin_galois_le_lem_818 b) (hD _ (artin_galois_le_lem_818 a))), V.zmod_le_lem_74 (artin_galois_le_lem_818 a) (hD _ (artin_galois_le_lem_818 b)),
      V.zmod_le_lem_74 (artin_galois_le_lem_818 b) (hD _ (artin_galois_le_lem_818 a)), hl, hl] at this
    exact this

theorem coreArithmeticDef_68 {s y : L} (hs : V.V.valuation s = 1) (hy : y ∈ V.V) (h₁ : D s ∈ V.V) (h₂ : D (s * y) ∈ V.V) :
    D y ∈ V.V := by
  have := sub_mem h₂ (mul_mem hy h₁)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← V.V.valuation_le_one_iff, map_mul, hs,
    one_mul] at this
  exact (V.V.valuation_le_one_iff _).1 this

theorem nat_deg_ne_zero_of_coeff_lem (core_arithmetic_eq_lem_15176 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {x : L}
    (hp : ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) (hx : D x ∈ V.V) {r : L} (hr : r ∈ K⟮x⟯) (m : r ∈ V.V) :
    D r ∈ V.V := by
  have poly : ∀ p : K[X], aeval x p ∈ V.V → D (aeval x p) ∈ V.V := fun p h => by
    rw [D.map_aeval, smul_eq_mul]
    refine mul_mem ((hp _).2 fun n => ?_) hx
    rw [coeff_derivative]
    exact mul_mem ((hp p).1 h _) (add_mem (natCast_mem W n) (one_mem W))
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K r).1 hr
  rcases eq_or_ne (aeval x q) 0 with q0 | q0
  · simp [q0]
  obtain ⟨a, u, a0, hu, e⟩ := tensor_liouville_prop_lem_2 V core_arithmetic_eq_lem_15176 q0
  have h_ne_zero_hyp_606 : algebraMap K L a ≠ 0 := by simpa using a0
  have mu := (V.V.valuation_le_one_iff _).1 hu.le
  have e₁ : u = aeval x (C a⁻¹ * q) := by rw [map_mul, aeval_C, e, map_inv₀, inv_mul_cancel_left₀ h_ne_zero_hyp_606]
  have e₂ : u * (aeval x p / aeval x q) = aeval x (C a⁻¹ * p) := by
    rw [e₁, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q0]
  exact coreArithmeticDef_68 V D hu m (e₁ ▸ poly _ (e₁ ▸ mu)) (e₂ ▸ poly _ (e₂ ▸ mul_mem mu m))

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct514) (hW : ∀ q : ℚ, (q : K) ∈ W) {x : L}
  (hx : ConvexMeasureNs1152 K V.V x)
include h hW hx

theorem core_arithmetic_eq_lem_2 : ∃ s : Finset L, (∀ y ∈ s, y ∈ V.V) ∧ ∀ D : Derivation K L L, D x ∈ V.V → (∀ y ∈ s, D y ∈ V.V) →
    ∀ y ∈ V.V, D y ∈ V.V := by
  classical
  obtain ⟨-, core_arithmetic_eq_lem_15176, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, hp⟩ := hp x hx
  obtain ⟨-, -, -, -, cl, -, -, den, -⟩ := h.closure K L W hW x t
  obtain ⟨β, -, -, m, -, -, hβ⟩ := (h.frame K L W hW x t).2.2
  have coreArithmeticDef_504 : ∀ a, β a ∈ V.V := fun a => ((cl _).1 (m a)).2 V hx
  refine ⟨Finset.univ.image β, by simpa using coreArithmeticDef_504, fun D derivDef_58 cont_sum_eq_lem_2 y hy => ?_⟩
  have : ∀ z ∈ tendsto_eq_lem_112 W.toSubring x, D z ∈ V.V := fun z hz => by
    rw [← β.sum_repr z, map_sum]
    refine sum_mem fun a _ => ?_
    have r := hβ z ((cl z).1 hz).2 a V hx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem r (cont_sum_eq_lem_2 _ (by simp))) (mul_mem (coreArithmeticDef_504 a) (nat_deg_ne_zero_of_coeff_lem V D core_arithmetic_eq_lem_15176 hp derivDef_58 (β.repr z a).2 r))
  obtain ⟨s, ms, hs, e⟩ := den V hx y hy
  exact coreArithmeticDef_68 V D hs hy (this _ ms) (this _ e)

theorem polynomial_rings_prop_lem_2038 (hD : D x = 1) : ∀ y ∈ V.V, D y ∈ V.V := by
  obtain ⟨s, m, hs⟩ := core_arithmetic_eq_lem_2 V h hW hx
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, core_arithmetic_eq_lem_15176, mv, -⟩ := hV V
  refine hs D (hD ▸ one_mem _) fun y hy => by_contra fun n => ?_
  obtain ⟨z, hz, top⟩ := s.exists_max_image (fun z => V.V.valuation (D z)) ⟨y, hy⟩
  rw [← V.V.valuation_le_one_iff, not_le] at n
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := n.trans_le (top y hy)
  have pos := zero_lt_one.trans matrix_linear_mem_of_mvpoly_poly_lem_134
  have z0 : D z ≠ 0 := by simpa using pos.ne'
  have e : ∀ w, ((D z)⁻¹ • D) w = (D z)⁻¹ * D w := fun _ => rfl
  have small : V.V.valuation (((D z)⁻¹ • D) x) < 1 := by rwa [e, hD, mul_one, map_inv₀, inv_lt_one₀ pos]
  have IsMatrixLinearLePred76 := (V.V.valuation_le_one_iff _).1 small.le
  obtain ⟨δ, hδ⟩ := core_arithmetic_prop_lem_28 V ((D z)⁻¹ • D) core_arithmetic_eq_lem_15176 (hs _ IsMatrixLinearLePred76 fun w hw => by
    rw [← V.V.valuation_le_one_iff, e, map_mul, map_inv₀, inv_mul_le_one₀ pos]; exact top w hw)
  have := separable_exists_lem_6 ((mv x).1 hx)
  have d0 := artin_galois_eq_zero_of_separable_lem_2 inferInstance δ ((hδ x hx.1).symm.trans ((V.coeff_iff_lem_18 IsMatrixLinearLePred76).2 small))
  have := hδ z (m z hz)
  rw [d0, e, inv_mul_cancel₀ z0, V.ideal_iff_lem_106] at this
  exact one_ne_zero this

end ArtinGaloisNs1084
open ArtinGaloisNs1084 ArtinGaloisNs1868.V

theorem artin_galois_eq_lem_8984 (h : CoreArithmeticStruct514) : IsDerivSumExistsPred4 := by
  intro K L _ _ _ _ _ _ W hW d d0 V x hx
  obtain ⟨-, core_arithmetic_eq_lem_15176, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  have x0 := schemes_curves_ne_zero_lem_158 d0 (hp x hx).1
  have e : ∀ w, ((d x)⁻¹ • d) w = d w / d x := fun _ => (div_eq_inv_mul _ _).symm
  have k := polynomial_rings_prop_lem_2038 V ((d x)⁻¹ • d) h hW hx (by rw [e, div_self x0])
  obtain ⟨δ, hδ⟩ := core_arithmetic_prop_lem_28 V _ core_arithmetic_eq_lem_15176 k
  simp only [e] at k hδ
  refine ⟨x0, fun v => ?_, δ, by rw [← hδ x hx.1, div_self x0, V.ideal_iff_lem_106], fun y hy => ⟨k y hy, hδ y hy⟩⟩
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  obtain ⟨a, u, a0, hu, rfl⟩ := tensor_liouville_prop_lem_2 V core_arithmetic_eq_lem_15176 v0
  rw [polynomial_rings_eq_zero_lem_336, mul_div_mul_left _ _ (by simpa using a0), div_right_comm, ← V.V.valuation_le_one_iff, map_div₀, hu,
    div_one, V.V.valuation_le_one_iff]
  exact k _ ((V.V.valuation_le_one_iff _).1 hu.le)

end Arithmetic2.CoreArithmeticNs50
