import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing WithZero
open scoped Classical
namespace CombinatoricsGraphNs344
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L}

theorem combinatorics_graph_le_lem_2276 (ν : ArtinGaloisNs3152 W f Q) (V : Comp2 L W) : ν.convexMeasureDef_14 V ≤ ν.mvpolyPolyDef_276 V := by
  unfold ArtinGaloisNs3152.mvpolyPolyDef_276; omega

theorem card_lt_lem_48 (ν : ArtinGaloisNs3152 W f Q) (i : Fin m) : ν.convexMeasureDef_14 (ν.core_arithmetic_eq_lem_14220 i).1 < ν.mvpolyPolyDef_276 (ν.core_arithmetic_eq_lem_14220 i).1 := by
  have : 0 < (Finset.univ.filter fun j => (ν.core_arithmetic_eq_lem_14220 j).1 = (ν.core_arithmetic_eq_lem_14220 i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
  unfold ArtinGaloisNs3152.mvpolyPolyDef_276; omega

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L]

theorem poly_eq_lem_2 (h : WittSubspaceStruct186) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) (matrix_linear_mem_of_mvpoly_poly_lem_134 : 3 < 2 * genus K L + m)
    {V₀ : Comp2 L W} (h₀ : V₀ ∈ tot_deg_sum_prod_exists_lem W f) (wt : 2 * V₀.g - 2 + ν.mvpolyPolyDef_276 V₀ ≤ 1) (lt : ν.convexMeasureDef_14 V₀ < ν.mvpolyPolyDef_276 V₀) :
    V₀.g = 0 ∧ ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.core_arithmetic_eq_lem_236 f = a'.core_arithmetic_eq_lem_236 f → a = a' := by
  have two := (h.exact K L W hW f m Q ν).2.1
  have card_le_of_mvpoly_poly_lem_20 := ν.count
  obtain ⟨b, b', hb, mb', l, tac_step⟩ : ∃ b b' : MatrixLinearNs118 L W, b.1 = V₀ ∧ b'.1 ∈ tot_deg_sum_prod_exists_lem W f ∧ b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    rw [ArtinGaloisNs3152.mvpolyPolyDef_276, ArtinGaloisNs3152.convexMeasureDef_14, Finset.filter_true_of_mem fun b a => show b.1 = V₀ from e.ge (ν.on b a),
      Finset.filter_true_of_mem fun j _ => show (ν.core_arithmetic_eq_lem_14220 j).1 = V₀ from e.ge (ν.prop_fld_576 j), Finset.card_univ,
      Fintype.card_fin] at wt
    rw [← e, finsum_mem_singleton] at card_le_of_mvpoly_poly_lem_20
    omega
  have ne : b ≠ b' := fun e => tac_step (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  unfold ArtinGaloisNs3152.convexMeasureDef_14 at lt
  set A := ν.N.filter fun b => b.1 = V₀
  have polynomial_rings_le_lem_1280 : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mvpoly_poly_card_le_lem_30 := (polynomial_rings_le_lem_1280 b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, mvpoly_poly_card_le_lem_30⟩
  have : 0 ≤ V₀.g := Int.natCast_nonneg _
  refine ⟨by omega, fun c a c' a' p p' q => by_contra fun n => ?_⟩
  have key : ∀ d ∈ ν.N, d.1 = V₀ → b.core_arithmetic_eq_lem_236 f = d.core_arithmetic_eq_lem_236 f → d = b := fun d x y z =>
    (only d (ν.on d x) z).resolve_right fun e => tac_step (e ▸ y)
  have : 2 < A.card := Finset.two_lt_card.2 ⟨b, mvpoly_poly_card_le_lem_30, c, (polynomial_rings_le_lem_1280 _).2 ⟨a, p⟩, c', (polynomial_rings_le_lem_1280 _).2 ⟨a', p'⟩,
    fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
    fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
  omega

theorem tensor_liouville_prop_lem_2 (h : WittSubspaceStruct186) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) (T : ν.ConvexMeasureAlgebraNs) (i : Fin m)
    (c : MatrixLinearNs1722 W f) (e : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → c.D P = 0) {z : L} (hz : z ∈ matrixDef_200 c.D) (hV : z ∈ (ν.core_arithmetic_eq_lem_14220 i).1.V)
    (v : (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) = exp (c.E (ν.core_arithmetic_eq_lem_14220 i).1 (ν.core_arithmetic_eq_lem_14220 i).2)) : IsMatrixLinearNeZeroPred60 (wittSubspaceDef_1042 ν i) z := by
  obtain ⟨-, -, core_arithmetic_ne_zero_lem_70, -, core_arithmetic_iff_lem_736⟩ := h.val_fld_1552 K L W hW f m Q ν T i
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, le, inv, -⟩ := h.val_fld_5898 K L W hW f ν.tr _ (hb (ν.core_arithmetic_eq_lem_14220 i)).1
  have u := c.unit _ (ν.prop_fld_576 i)
  have t0 : c.t (wittSubspaceDef_1042 ν i) ≠ 0 := fun q => by simp [q] at u
  have a : (c.t (wittSubspaceDef_1042 ν i))⁻¹ ∈ wittSubspaceDef_1042 ν i := (core_arithmetic_ne_zero_lem_70 _).2 ⟨(ValuationSubring.valuation_le_one_iff _ _).1 (by simp [u]),
    fun P q => by rw [map_inv₀, P.sum_eq_zero_lem_206 t0, ← q, ← c.generic, e P q]; simp⟩
  have a' := (core_arithmetic_iff_lem_736 _ a).2.2.1
  rw [(ν.core_arithmetic_eq_lem_14220 i).1.core_arithmetic_ne_zero_lem_542 u, map_inv₀, (ν.core_arithmetic_eq_lem_14220 i).2.sum_eq_zero_lem_206 ((ν.core_arithmetic_eq_lem_14220 i).1.val_iff_lem_198.2 u), ← c.closed _ (ν.prop_fld_576 i),
    ← v] at a'
  have m : z ∈ wittSubspaceDef_1042 ν i := (core_arithmetic_ne_zero_lem_70 _).2 ⟨hV, fun P q => by simpa [e P q] using artin_galois_iff_lem_392.1 hz P⟩
  refine ⟨fun q => by simpa [q, Comp2.core_arithmetic_eq_zero_lem_196] using v.symm, m, inv _ m
    (((ValuationSubring.valuation_le_one_iff _ _).2 (le m)).antisymm (not_lt.1 fun s => ?_))⟩
  exact (((hb _).2 _).2.2.1 s).2.not_ge ((inv_le_one₀ (by simp [v, pos_iff_ne_zero])).1 a')

end CombinatoricsGraphNs344
open CombinatoricsGraphNs344

theorem combinatorics_graph_eq_lem_2876 (h : WittSubspaceStruct186) : MatrixLinearNs2012.PolynomialRingsNs232 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T i st matrix_linear_mem_of_mvpoly_poly_lem_134 d C hd hC
  obtain ⟨-, p2, -, matrix_linear_le_lem_512, -⟩ := h.val_fld_1552 K L W hW f m Q ν T i
  obtain ⟨-, ⟨c₁, D₁, E₁⟩, -⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 K L W hW f m Q ν T d C hd hC
  obtain ⟨⟨c₂, D₂, E₂, E₂'⟩, -⟩ := (h.combinatorics_graph_eq_lem_462 K L W hW f m Q ν).2 _ (ν.prop_fld_576 i) (ν.off i) (Q i) (ν.centre i).symm
  have add := (h.sections K L W hW f ν.tr).2.2
  obtain ⟨c₃, -, D₃, E₃⟩ := add c₁ c₂ (-1)
  obtain ⟨c, -, D, E⟩ := add c₃ c₃ 15
  have deg : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (c.E V).degree = 16 * (2 * V.g - 2 + ν.mvpolyPolyDef_276 V - (c₂.E V).degree) := fun V a => by
    simp only [E, E₃, map_add, map_zsmul, E₁ V a, smul_eq_mul]; ring
  have val : ∀ P, c.D P = (16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j) - IsConvexMeasureExistsPred2 (Q i)) : CoreArithmeticNs1746 K L) P + 16 * P.nat_deg_exists_lem (d f) := fun P => by
    simp only [D, D₃, D₁, D₂, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, supp_eq_lem_4, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  obtain ⟨z, hz, r, v⟩ := h.val_fld_1896 K L W hW f m Q ν c _ (ν.prop_fld_576 i) (ν.off i) (fun V a q => by
    have := st V a
    have := combinatorics_graph_le_lem_2276 ν V
    rw [deg V a, E₂' V q, map_zero]; omega) (by
    have := st _ (ν.prop_fld_576 i)
    have lt := card_lt_lem_48 ν i
    rw [deg _ (ν.prop_fld_576 i), E₂, Finsupp.degree_single]
    by_cases q : 2 * (ν.core_arithmetic_eq_lem_14220 i).1.g - 2 + ν.mvpolyPolyDef_276 (ν.core_arithmetic_eq_lem_14220 i).1 ≤ 1
    · obtain ⟨g, s⟩ := poly_eq_lem_2 h hW ν matrix_linear_mem_of_mvpoly_poly_lem_134 (ν.prop_fld_576 i) q lt
      exact .inr ⟨g, by omega, s⟩
    · exact .inl (by omega))
  have d0 := schemes_curves_ne_zero_lem_158 hd ν.tr
  refine ⟨z * d f ^ 16, artin_galois_iff_lem_392.2 fun P => ?_, ?_⟩
  · rw [map_mul, map_pow, P.sum_eq_zero_lem_206 d0, ← exp_nsmul, eq_sub_of_add_eq (val P).symm, sub_eq_add_neg, exp_add]
    exact mul_le_mul' (artin_galois_iff_lem_392.1 hz P) (by simp)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d0)]
  refine ⟨r, tensor_liouville_prop_lem_2 h hW ν T i c (fun P q => ?_) hz (r _ (ν.prop_fld_576 i)) v⟩
  have o : P.nat_deg_exists_lem (d f) = -C P := by
    have := (schemes_curves_ne_zero_lem_194 hd P (matrix_linear_le_lem_512 P q).1).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [hC P, neg_neg, CoreArithmeticNs226.nat_deg_exists_lem, this, CoreArithmeticNs226.nat_deg_exists_lem]
  have s : (∑ j, IsConvexMeasureExistsPred2 (Q j) : CoreArithmeticNs1746 K L) P = IsConvexMeasureExistsPred2 (Q i) P := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single i (fun j _ n => Finsupp.single_eq_of_ne' fun e => n (ν.inj ?_)) (by simp)
    exact p2 _ (ν.prop_fld_576 j) ((ν.centre j).trans (e ▸ q))
  rw [val, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, s, o]
  simp

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
