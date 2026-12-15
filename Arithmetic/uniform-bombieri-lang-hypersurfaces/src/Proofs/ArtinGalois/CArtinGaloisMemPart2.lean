import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.ArtinGaloisNs2656MatrixLinearMem
import Proofs.PolynomialRings.ArtinGaloisNs2656FinrankSubmoduleLe
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.MatrixLinear.PMatrixLinearMem
import Proofs.PolynomialRings.CCoreArithmeticEq
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs568.C
open IntermediateField Set Module UniformBounds MatrixLinearNs2014.P
theorem artin_galois_mem_lem_1232 {k N ι : Type} [Field k] [Field N] [Algebra k N] [Fintype ι] {n w : ℕ} {D : Fin n → Derivation k N N} {ν : ι → N} {θ : N} (hθ : ArtinGaloisNs636 D w (fun O => (ht ν O)⁻¹) θ) (l : ι) :
    θ * ν l ∈ CombinatoricsGraphNs470 D w := submodule_iff_lem_30.2 fun O o => (hθ O o).imp fun u h => ⟨h.1, by
  rw [map_mul, ← inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left _ _ : 1 ≤ ht ν O)).ne', mul_right_comm]
  exact mul_le_mul' h.2 (val_le_lem_190 _ _ l)⟩
theorem core_arithmetic_eq_lem_246 (mul : UniformPoints2.P.IsArtinGaloisIffPred26) (artin_galois_eq_lem_7476 : UniformPoints2.P.IsAbsIffPred8) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.C.combinatoricsGraphDef_604 := by
  intro mp pr n k N _ _ _ _ z D _ _ tb du ac gt v ev
  classical
  have := mp k N N gt.1 gt
  have fin : Finite (N ≃ₐ[k] N) := .of_injective _ AlgEquiv.coe_algHom_injective
  refine ⟨fin, ?_⟩
  have := Fintype.ofFinite (N ≃ₐ[k] N)
  obtain ⟨K, ga, fd, dg⟩ : ∃ K : IntermediateField k N, IsGalois K N ∧ FiniteDimensional K N ∧ finrank K N = Nat.card (N ≃ₐ[k] N) :=
    ⟨FixedPoints.intermediateField (N ≃ₐ[k] N), IsGalois.of_fixed_field N _, inferInstanceAs (FiniteDimensional (FixedPoints.subfield (N ≃ₐ[k] N) N) N),
      (FixedPoints.finrank_eq_card _ N).trans Nat.card_eq_fintype_card.symm⟩
  have al : ∀ a : N, IsAlgebraic K a := fun a => .of_finite _ a
  obtain ⟨z', h_step_hyp_63204, m'⟩ := matrix_linear_mem_lem_676 tb K (by rwa [adjoin_self])
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 k N gt.1 _ z' h_step_hyp_63204).1
  have f : ArtinGaloisNs1316 (k := k) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨D₀, μ, f₀, -, hμ⟩ := mul k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f'
  have key : ∀ m (g : K), MatrixLinearNs556 D₀ μ m (fun _ => 1) g ↔ K.val g ∈ CombinatoricsGraphNs470 D' m := fun m g => by
    have := hμ Unit 0 0 m g
    simp only [zpow_zero] at this
    exact this.trans submodule_iff_lem_30.symm
  obtain ⟨l, -, g₀, matrixLinearDef_936, hg⟩ := (artin_galois_eq_lem_7476 k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f').2 gt _ fun o : Option (Fin n) => K.val (o.elim 1 fun i => ⟨z' i, m' i⟩)
  generalize (fun i => (⟨z' i, m' i⟩ : K)) = x at f₀ hg
  have d₀ : (Matrix.of fun i j => D₀ i (x j)) = 1 := Matrix.ext fun a b => (f₀.dual a b).trans Matrix.one_apply.symm
  obtain ⟨μ', p1, p2⟩ : ∃ μ' : ValuationSubring K → ℕ, (∀ O, (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = 1) ∧
      ∀ O, ¬ (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = μ O := ⟨fun O => if ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O then 1 else μ O, fun _ h => if_pos h, fun _ h => if_neg h⟩
  have s1 : ∀ o : Option (Fin n), PolynomialRingsNs2042.MatrixLinearNs24 D₀ μ' l (g₀ * o.elim 1 x) := fun o O a b π i => by
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · have m : ∀ j, x j ∈ O := fun j => q _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ j)))
      refine ⟨fun j => ⟨x j, m j⟩, ?_⟩
      show _ ≤ O.valuation (Matrix.of fun i j => D₀ i (x j)).det ^ l
      rw [d₀, Matrix.det_one, map_one, one_pow, O.valuation_le_one_iff]
      exact mul_mem (mul_mem (q _ (Finset.mem_insert_self _ _)) (by cases o; exacts [O.one_mem, m _])) (pow_mem π.2 _)
    · obtain ⟨u, m, t⟩ := (key l _).2 (by rw [map_mul]; exact artin_galois_mem_lem_1232 hg o) O ⟨a, b⟩ π ((deriv_norm_eventually_lem O a π).1 i)
      rw [one_mul, ← p2 O q] at t
      exact ⟨fun j => ⟨u j, m j⟩, t⟩
  have s2 : ∀ m g, PolynomialRingsNs2042.MatrixLinearNs24 D₀ μ' m g → K.val g ∈ CombinatoricsGraphNs470 D' m := fun m g h => (key m g).1 fun O o π p => by
    obtain ⟨u, t⟩ := h O o.1 o.2 ⟨π, (O.valuation_le_one_iff π).1 p.2.1.le⟩ ((deriv_norm_eventually_lem O o.1 _).2 p)
    refine ⟨fun j => u j, fun j => (u j).2, le_trans ?_ (t.trans (one_mul _).ge)⟩
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · rw [p1 O q, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' p.2.1.le _)
    · exact le_of_eq (by rw [p2 O q])
  have submoduleDef_184 := pr n k K x D₀ f₀.fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) f₀.tb d₀ μ' _ p1
    ⟨l, mvpoly_poly_exists_of_ideal_prime_lem f₀.tb fun i => subset_adjoin k _ ⟨_, _, s1 (some i), s1 none, ((mul_div_mul_left _ _ matrixLinearDef_936).trans (div_one _)).symm⟩⟩ _ le_rfl
  rw [← dg]
  refine polynomial_rings_le_lem_48 finrank_pos ?_
  generalize 2 ^ 2 ^ (n + 12) = m at submoduleDef_184
  obtain ⟨y, ty, my⟩ := matrix_linear_mem_lem_676 f₀.tb {a | ∃ g g', PolynomialRingsNs2042.MatrixLinearNs24 D₀ μ' m g ∧ PolynomialRingsNs2042.MatrixLinearNs24 D₀ μ' m g' ∧ a = g / g'} (mvpoly_poly_exists_of_ideal_prime_lem f₀.tb fun _ => submoduleDef_184.ge mem_top).1
  choose g g' r r' e using my
  obtain rfl := funext e
  have L := matrix_linear_eq_lem_10882 k N gt.1 _ z' D' f'
  have mu := fun a => (L a).2.1
  obtain ⟨c, c0, hc⟩ := (L 0).2.2.1 _ z D f
  let ν := Module.finBasis K N
  obtain ⟨w, polynomial_rings_lt_lem_158, θ, core_arithmetic_exists_lem_50, hθ⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 k N gt.1 _ z' D' f' _ ν).1 gt
  have t := artin_galois_mem_lem_1232 hθ
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Filter.eventually_atTop.1 ev
  have l₀ : Fin (finrank K N) := ⟨0, finrank_pos⟩
  have sp : ∀ j, Submodule.span k {g | GT.Regular2 D j g} = CombinatoricsGraphNs470 D j := fun j => le_antisymm (Submodule.span_le.2 fun _ => ArtinGaloisNs2656.matrix_linear_mem_lem_1912) fun _ h => Submodule.subset_span (ArtinGaloisNs2656.matrixDef_8 (submodule_iff_lem_30.1 h))
  have := card_le_of_mvpoly_poly_lem_20 mu K ν (g := fun a => K.val (g a)) (g' := fun a => K.val (g' a)) (by simpa only [Function.comp_def, map_div₀] using ty.1.map' (f := K.val) Subtype.val_injective)
    (fun a => div_mem (g a).2 (g' a).2) (fun a => ⟨s2 _ _ (r a), s2 _ _ (r' a)⟩) (mul_ne_zero core_arithmetic_exists_lem_50 (pow_ne_zero J (mul_ne_zero core_arithmetic_exists_lem_50 (ν.ne_zero l₀)))) (pow_ne_zero _ c0)
    (fun l => by rw [mul_right_comm]; exact submodule_abs_ne_zero_lem mu (t l) (t l₀) J) (w + w * J) (matrix_linear_eq_lem_10882 k N gt.1 _ z D f _).1 fun x => (hc _ x).1
  exact abelian_heights_le_lem_14 finrank_pos ((Nat.cast_le.2 this).trans (sp _ ▸ matrix_eq_zero_lem_168 _ (((Nat.le_mul_of_pos_left J polynomial_rings_lt_lem_158).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _))))
end UniformPoints2.ArtinGaloisNs568.C
