module
public import Proofs.Valuation.ValuationPolySubmoduleDefs
public import Proofs.Polynomial.PolyPrimeExpEqZero
public import Proofs.Derivation.DerivationPolyPrime
public import Proofs.Valuation.ValuationPolyPrime
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq8

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295 IntermediateField
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K]

variable {M : AuxNs5611 p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
structure AuxNs580.AuxNs545 (D : AuxNs580 p k) (c c' : AuxNs759 M E) : Prop where
  aux_sym_6103 : D.G = c.G
  aux_sym_3472 : AuxNs2547 (M.red c.x) (M.red c.y) (aux_decl_642 c.G)
  mul_den : c'.x * aevalAeval c.x c.y D.den = aevalAeval c.x c.y D.num
  monic : D.m.Monic
  ne_zero : D.n ≠ 0
  aux_sym_1393 : D.m ∣ 1 - D.a * D.n
  good : ∀ P : aux_sym_360 k K, P.1 (M.red c.x) ≤ 1 → P.1 (aeval (M.red c.x) D.n) = 1 → c.aux_sym_8606 P
  aux_sym_6883 : ∀ P : aux_sym_360 k K, ¬(P.1 (M.red c.x) ≤ 1 ∧ P.1 (aeval (M.red c.x) D.n) = 1) → c'.aux_sym_8606 P
  wronskian : aevalAeval (M.red c.x) (M.red c.y)
    (aux_decl_533 (aux_decl_642 D.G) (aux_decl_642 D.den) (aux_decl_642 D.num) * D.U) = aeval (M.red c.x) (D.n * D.m)

theorem AuxNs6282.eq_of_poly_aeval_lem_8 (F : AuxNs6282 M E) (hx : auxDef_12956 k M.aux_sym_363) {D : AuxNs580 p k}
    {c c' : AuxNs759 M E} (hD : D.AuxNs545 c c') {h : K} (hh : h ∈ submoduleDef_147 k M.aux_sym_363 (p + 1)) {B : k[X][Y]} {r : ℕ}
    (hr : r ≤ 2 * p) (hB : h / aux_sym_1376 k M.aux_sym_363 (M.red c.x) ^ (p + 1) * aeval (M.red c.x) D.n ^ r =
      aevalAeval (M.red c.x) (M.red c.y) B) : F.auxDef_5138 h = D.aux_sym_42 B r := by
  classical
  set x := M.red c.x
  set y := M.red c.y
  have hxt : Transcendental k x := hD.aux_sym_3472.transcendental
  have aux_sym_8036 : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h0 => hq (transcendental_iff.mp hxt q h0)
  have hnx : aeval x D.n ≠ 0 := aux_sym_8036 _ hD.ne_zero
  have h_step_54988 : aeval x D.m ≠ 0 := aux_sym_8036 _ hD.monic.ne_zero
  have hx0 : x ≠ 0 := fun h0 => hxt (h0 ▸ isAlgebraic_zero)
  obtain ⟨φ, hφ⟩ := c.aux_eq_zero_lem_240
  obtain ⟨φ', hφ'⟩ := c'.aux_eq_zero_lem_240
  let ψ : aux_sym_360 k K → M.Lift := fun P => if P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1 then φ else φ'
  have hψ : ∀ P, M.AuxNs19 E P (ψ P) := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · simp only [ψ, hP, and_self, ite_true]
      exact (hD.good P hP.1 hP.2).aux_lem_561 (by rw [hφ, map_zero]; exact zero_le)
    · simp only [ψ, hP, ite_false]
      exact (hD.aux_sym_6883 P hP).aux_lem_561 (by rw [hφ', map_zero]; exact zero_le)
  have hc : ∀ P, M.expDef_55 E P := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact (hD.good P hP.1 hP.2).aux_lem_23916 hx
    · exact (hD.aux_sym_6883 P hP).aux_lem_23916 hx
  have hfin : {P | (ψ P).aux_decl_293 c.x ≠ 0}.Finite := by
    refine ((aux_lem_573 (k := k) hx0).union (aux_lem_573 (k := k) hnx)).subset fun P hP => ?_
    by_cases h1 : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact absurd (by simp only [ψ, h1, and_self, ite_true, hφ]) hP
    · by_cases h2 : P.1 x = 1
      · exact Or.inr fun h3 => h1 ⟨h2.le, h3⟩
      · exact Or.inl h2
  rw [F.aux_lem_24189 hx hc hh c.aux_sym_4098 hψ hfin]
  set g := h / aux_sym_1376 k M.aux_sym_363 x ^ (p + 1) * φ'.aux_decl_293 c.x
  have hoff : ((h / aux_sym_1376 k M.aux_sym_363 x ^ (p + 1)) • fun P => (ψ P).aux_decl_293 c.x) = auxDef_6254 x (aeval x D.n) g := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, auxDef_6254, ψ]
    split_ifs <;> first | rfl | simp [hφ]
  rw [hoff]
  obtain ⟨q, hq⟩ := hD.aux_sym_1393
  have hab : D.a * D.n + q * D.m = 1 := by linear_combination (-1 : k[X]) * hq
  have aux_sym_10764 := of_derivation_lem_97 (M := M) (aux_eq_lem_14274 hx) ((aux_iff_lem_1412 hx).1 c.aux_sym_4098)
    c.aeval_eq_zero hD.mul_den hφ'
  rw [← hD.aux_sym_6103] at aux_sym_10764
  have hw := hD.wronskian
  simp only [map_mul] at hw
  have hW : (aevalAeval x y (aux_decl_533 (aux_decl_642 D.G) (aux_decl_642 D.den) (aux_decl_642 D.num)) *
      aevalAeval x y D.U) ^ p = (aeval x D.n * aeval x D.m) ^ p := by rw [hw]
  have h_step_2030 : g * aeval x D.n ^ (r + p) * aeval x D.m ^ p =
      -aevalAeval x y (B * aux_sym_3685 D.G D.num D.den * D.U ^ p) := by
    simp only [map_mul, map_pow]
    linear_combination (φ'.aux_decl_293 c.x * (aeval x D.n * aeval x D.m) ^ p) * hB -
      (aevalAeval x y B * φ'.aux_decl_293 c.x) * hW + (aevalAeval x y B * aevalAeval x y D.U ^ p) * aux_sym_10764
  have hg : ∀ P : aux_sym_360 k K, P.1 x ≤ 1 → P.1 (g * aeval x D.n ^ (r + p) * aeval x D.m ^ p) ≤ 1 := fun P hP => by
    rw [h_step_2030, Valuation.map_neg]
    exact le_of_poly_lem_13 P hP (le_of_poly_lem_2 P (poly_lem_53 c.monic) c.aux_lem_5454 hP) _
  rw [aeval_eq_of_poly_lem_13 c.aux_sym_4098 hab (by omega) hg]
  have aux_sym_7858 : aeval x D.n ^ (3 * p) = aeval x D.n ^ (2 * p - r) * aeval x D.n ^ (r + p) := by
    rw [← pow_add]; congr 1; omega
  have hfm : aeval x (D.a * D.n) ^ (3 * p) * g * aeval x D.m ^ p = -aevalAeval x y (D.aux_sym_4433 B r) := by
    simp only [AuxNs580.aux_sym_4433, map_mul, map_pow, aevalAeval_C] at h_step_2030 ⊢
    linear_combination (aeval x D.a ^ (3 * p) * aeval x D.n ^ (2 * p - r)) * h_step_2030 +
      (aeval x D.a ^ (3 * p) * g * aeval x D.m ^ p) * aux_sym_7858
  have h_step_46747 : AuxNs2547 x y (aux_decl_642 D.G) := hD.aux_sym_6103 ▸ hD.aux_sym_3472
  set ξ := IntermediateField.AdjoinSimple.gen k x
  have hξ : ∀ q : k[X], algebraMap k⟮x⟯ K (aeval ξ q) = aeval x q := fun q => by
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have h_step_46535 : aeval ξ D.m ≠ 0 := fun h0 => h_step_54988 (by rw [← hξ, h0, map_zero])
  have hf : aeval x (D.a * D.n) ^ (3 * p) * g = algebraMap k⟮x⟯ K ((aeval ξ D.m ^ p)⁻¹) *
      aevalAeval x y (-D.aux_sym_4433 B r) := by
    rw [map_inv₀, map_pow, hξ, map_neg, ← hfm]
    field_simp
  have aux_sym_6778 : Algebra.trace k⟮x⟯ K (aeval x (D.a * D.n) ^ (3 * p) * g) =
      aeval ξ (-((D.aux_sym_4433 B r * derivative (aux_decl_642 D.G)) %ₘ aux_decl_642 D.G).coeff
        ((aux_decl_642 D.G).natDegree - 1)) / aeval ξ (D.m ^ p) := by
    rw [hf, ← Algebra.smul_def, LinearMap.map_smul, h_step_46747.poly_trace_lem_5 c.aux_sym_4098, smul_eq_mul, neg_mul,
      neg_modByMonic, coeff_neg, map_pow, div_eq_inv_mul]
  rw [poly_coeff_eq_of_trace_lem c.aux_sym_4098 (hD.monic.pow p) aux_sym_6778, neg_modByMonic, coeff_neg, neg_neg]
  rfl

end aux_sym_5167.aux_sym_3096
