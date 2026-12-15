import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.ArtinGalois.ConvexMeasureNs32SumLeCard
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.ConvexMeasureNs32
open Module Matrix Set
variable {ι T D Y : Type} {u v w : ι → Q}

theorem combinatorics_graph_eq_lem_4214 (h : ConvexMeasureNs1122 u v) : ConvexMeasureNs1122 v u := h.elim fun c p => ⟨c⁻¹, inv_ne_zero p.1, by rw [p.2, inv_smul_smul₀ p.1]⟩
theorem combinatorics_graph_eq_lem_34 (h : ConvexMeasureNs1122 u v) (h' : ConvexMeasureNs1122 v w) : ConvexMeasureNs1122 u w := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨c', q, rfl⟩ := h'
  exact ⟨c * c', mul_ne_zero p q, smul_smul _ _ _⟩
theorem combinatorics_graph_eq_lem_4302 (s : Q ≃+* Q) (h : ConvexMeasureNs1122 u v) : ConvexMeasureNs1122 (s ∘ u) (s ∘ v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨s c, (map_ne_zero s).2 p, funext fun i => map_mul s c (v i)⟩
theorem combinatorics_graph_eq_lem_4874 (h : ConvexMeasureNs1122 u v) : ConvexMeasureNs1122 (sum_iff_lem_44 w u) (sum_iff_lem_44 w v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨c, p, funext fun i => mul_left_comm (w i.1) c (v i.2)⟩
theorem combinatorics_graph_eq_lem_874 {s s' : Q ≃+* Q} (h : ConvexMeasureNs1122 (s ∘ u) (s' ∘ u)) (i o : ι) : s (u i / u o) = s' (u i / u o) := by
  obtain ⟨c, p, e⟩ := h
  have e' : ∀ j, s (u j) = c * s' (u j) := congrFun e
  rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ p]
variable [Fintype ι]
theorem combinatorics_graph_iff_lem_124 (h : ConvexMeasureNs1122 u v) (n : ℕ) (p : ArtinGaloisNs1316 n ι) : p ⬝ᵥ prod_eq_lem_2 n u = 0 ↔ p ⬝ᵥ prod_eq_lem_2 n v = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  have e : prod_eq_lem_2 n (c • v) = c ^ n • prod_eq_lem_2 n v := funext fun j => by
    simp only [prod_eq_lem_2, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero n c0)]
theorem combinatorics_graph_eq_lem_2818 {y y' : Y → ι → Q} (φ : Y → Y) (h : ∀ z, ConvexMeasureNs1122 (y' z) (y (φ z))) (n : ℕ) (A : Set Y) : IsAbsEqZeroPred2 n y' A = φ ⁻¹' IsAbsEqZeroPred2 n y (φ '' A) :=
  Set.ext fun z => forall_congr' fun p => imp_congr ((forall₂_congr fun a _ => combinatorics_graph_iff_lem_124 (h a) n p).trans
    (forall_mem_image (p := fun a => p ⬝ᵥ prod_eq_lem_2 n (y a) = 0)).symm) (combinatorics_graph_iff_lem_124 (h z) n p)
theorem coeffSumDef_2 (s : Q ≃+* Q) (w : ι → Q) (n : ℕ) (p : ArtinGaloisNs1316 n (ι × ι)) : ∃ p' : ArtinGaloisNs1316 n ι, ∀ u, p ⬝ᵥ prod_eq_lem_2 n (sum_iff_lem_44 w (s ∘ u)) = s (p' ⬝ᵥ prod_eq_lem_2 n u) := by
  classical
  refine ⟨∑ j, Pi.single (Prod.snd ∘ j) (s.symm (p j * prod_eq_lem_2 n w (Prod.fst ∘ j))), fun u => ?_⟩
  rw [sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_dotProduct, map_mul, s.apply_symm_apply]
  simp only [prod_eq_lem_2, sum_iff_lem_44, map_prod, Finset.prod_mul_distrib, Function.comp_apply, mul_assoc]

variable [AddCommGroup T] [AddCommGroup D] {k : ArtinGaloisNs220} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T}

theorem mvpoly_poly_eq_lem (artin_galois_prop_lem_674 : IsFinrankPrimeEqZeroPred) (galois_mem_lem_4 : CoreArithmeticNs4000) (M : MatrixLinearNs2322 k R β x ξ τ) (x0 : ∀ a, x a ≠ 0) {s : Q ≃+* Q} {Z l : ℕ} {S : Set T} {t U : ℝ} (artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred x R)
    (IsConvexMeasureExistsPred82 : finrank ℚ k + 1 ≤ Z) (matrix_linear_le_lem_2338 : CoreArithmeticNs3798 k x S t U) (matrix_linear_eventually_lem_124 : ∀ a ∈ AddSubgroup.closure S, ArtinGaloisNs2824 k (x a)) (mvpolyPolyDef_720 : CoreArithmeticNs1748 k s (U / Z)) (pl : l.Prime) {b : T} (hb : l • b = 0)
    (hU : ((Z * l ^ (R + 1) : ℕ) : ℝ) ^ absDef_436 4 R * (t + 1) ≤ U) (h : ∀ n ≤ (Z * l ^ (R + 1)) ^ absDef_436 3 R,
      IsAbsEqZeroPred2 n (matrixDef_400 x s) (matrix_linear_le_lem_12 (AddSubgroup.closure S) b) = IsAbsEqZeroPred2 n (matrixDef_400 x s) (matrix_linear_le_lem_12 (AddSubgroup.closure S) 0)) : b = 0 := by
  classical
  have := M.fd
  have : NeZero l := ⟨pl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q l
  obtain ⟨P, hP, H⟩ := mvpolyPolyDef_720
  choose! a σ h1 h2 h3 using H
  choose ρ hρ using galois_mem_lem_4 ι T D k R β x ξ τ M
  obtain ⟨C, c1, c2⟩ : ∃ C : Finset (T × Q), C.card ≤ l ^ (R + 1) ∧ ∀ (c : T) (γ : Q ≃+* Q), l • c = 0 → (c, γ ζ) ∈ C := by
    have e := artin_galois_mem_lem_526.2 l pl.pos
    have f := finite_of_encard_le_coe e
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at e
    refine ⟨f.toFinset ×ˢ (Polynomial.nthRoots l (1 : Q)).toFinset, ?_, fun c γ z => Finset.mem_product.2 ⟨f.mem_toFinset.2 z,
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots pl.pos).2 (by rw [← map_pow, hζ.pow_eq_one, map_one]))⟩⟩
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul e ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l 1))
  have ex : ∀ p, ∃ r : T ≃+ T, p ∈ P → ∀ c, ConvexMeasureNs1122 (σ p ∘ x c) (s ∘ x (r c)) := fun p => by
    by_cases m : p ∈ P
    · refine ⟨ρ ((σ p).trans s.symm) fun z e => by rw [RingEquiv.trans_apply, h3 p m z e, s.symm_apply_apply], fun _ c => combinatorics_graph_eq_lem_4214 (combinatorics_graph_eq_lem_34 (combinatorics_graph_eq_lem_4302 s (hρ _ _ c)) ?_)⟩
      exact ⟨1, one_ne_zero, funext fun i => (s.apply_symm_apply _).trans (one_mul _).symm⟩
    · exact ⟨.refl T, fun m' => (m m').elim⟩
  choose r hr using ex
  have CoreArithmeticNs3124 : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨q, hq, P', abelianHeightsDef_260, complexAnalyticDef_38⟩ := sum_le_of_card_lem_18 P C (fun p => ((r p).symm b, σ p ζ)) (fun p => Real.log p) (fun p _ => c2 _ _ (by rw [← map_nsmul, hb, map_zero]))
    (div_pos (one_pos.trans_le matrix_linear_le_lem_2338.2.1) CoreArithmeticNs3124) c1 hP
  obtain ⟨c, rfl⟩ := (r q).surjective b
  have hc : l • c = 0 := (r q).injective (by rw [map_nsmul, hb, map_zero])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (x0 c)
  obtain ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := polynomialRingsDef_528 (k := k) ((finite_range fun i => x c i / x c o).insert ζ) C (fun γ e => (ρ γ e c, γ ζ))
    (fun γ e => c2 _ _ (by rw [← map_nsmul, hc, map_zero])) fun γ e γ' e' z => forall_mem_insert.2 ⟨congrArg Prod.snd z, forall_mem_range.2 fun i =>
      combinatorics_graph_eq_lem_874 (combinatorics_graph_eq_lem_34 (combinatorics_graph_eq_lem_4214 (hρ γ e c)) (by rw [show ρ γ e c = ρ γ' e' c from congrArg Prod.fst z]; exact hρ γ' e' c)) i o⟩
  have fx : ∀ g ∈ AddSubgroup.closure S, r q g = g := fun g m => by
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_eventually_lem_124 g m
    have e : σ q ∘ y = s ∘ y := funext fun i => h3 q hq _ (core_arithmetic_le_lem_1694 i)
    have e1 := combinatorics_graph_eq_lem_4302 s.symm (combinatorics_graph_eq_lem_34 (combinatorics_graph_eq_lem_4214 (hr q hq g)) (combinatorics_graph_eq_lem_34 (e ▸ combinatorics_graph_eq_lem_4302 (σ q) y2) (combinatorics_graph_eq_lem_4214 (combinatorics_graph_eq_lem_4302 s y2))))
    have e2 : ∀ z : ι → Q, s.symm ∘ s ∘ z = z := fun z => funext fun i => s.symm_apply_apply _
    rw [e2, e2] at e1
    exact M.inj _ _ e1
  have im : ∀ g, (fun z : T × T => (z.1, r q z.2)) '' matrix_linear_le_lem_12 (AddSubgroup.closure S) g = matrix_linear_le_lem_12 (AddSubgroup.closure S) (r q g) := fun g =>
    (image_image _ _ _).trans (image_congr fun z m => by rw [map_add, fx z m])
  have l1 : l ≤ l ^ (R + 1) := Nat.le_self_pow (Nat.succ_ne_zero R) l
  rw [artin_galois_prop_lem_674 ι T D k R β x ξ τ M k' (σ q) l (Z * l ^ (R + 1)) c ζ S t U linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320
    ((add_le_add (linear_recurrence_eq_lem_844.trans (Nat.mul_le_mul_left _ c1)) l1).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ IsConvexMeasureExistsPred82)))
    ⟨matrix_linear_le_lem_2338.1, matrix_linear_le_lem_2338.2.1, fun g m => ⟨(matrix_linear_le_lem_2338.2.2.1 g m).1.imp fun y e => ⟨fun i => linear_recurrence_eq_lem_486 (e.1 i), e.2⟩, (matrix_linear_le_lem_2338.2.2.1 g m).2⟩, matrix_linear_le_lem_2338.2.2.2⟩ hU
    ⟨P', by rw [Nat.cast_mul, ← div_div]; exact abelianHeightsDef_260, fun p m => ⟨a p (complexAnalyticDef_38 p m).1, σ p, h1 p (complexAnalyticDef_38 p m).1, h2 p (complexAnalyticDef_38 p m).1, linear_recurrence_eq_lem_372 _ _
      (fun z e => (h3 p (complexAnalyticDef_38 p m).1 z e).trans (h3 q hq z e).symm) (forall_mem_insert.2 ⟨congrArg Prod.snd (complexAnalyticDef_38 p m).2, forall_mem_range.2 fun i =>
        combinatorics_graph_eq_lem_874 (combinatorics_graph_eq_lem_34 (hr p (complexAnalyticDef_38 p m).1 c) ?_) i o⟩)⟩⟩ pl hc hζ (linear_recurrence_eq_lem_500 (mem_insert _ _))
    ⟨fun i => x c i / x c o, fun i => linear_recurrence_eq_lem_500 (mem_insert_of_mem _ ⟨i, rfl⟩), x c o, ho, funext fun i => (mul_div_cancel₀ _ ho).symm⟩ fun n e => ?_, map_zero]
  · have e : (r p).symm (r q c) = (r q).symm (r q c) := congrArg Prod.fst (complexAnalyticDef_38 p m).2
    rw [(r q).symm_apply_apply, (r p).symm_apply_eq] at e
    rw [← e]
    exact combinatorics_graph_eq_lem_4214 (hr q hq c)
  · have f := combinatorics_graph_eq_lem_2818 (y := matrixDef_400 x s) (y' := matrixDef_400 x (σ q)) (fun z => (z.1, r q z.2)) (fun z => combinatorics_graph_eq_lem_4874 (hr q hq z.2)) n
    rw [f, f, im, im, map_zero, h n e]

end CanonicalHeights.P.ConvexMeasureNs32

open CanonicalHeights CanonicalHeights.P.ConvexMeasureNs32 Set in
theorem CanonicalHeights.P.card_eq_lem_12 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (mod : CanonicalHeights.ArtinGaloisStruct8) (tac_step_34 : CanonicalHeights.IsAbsEventuallyPred4) (artin_galois_prop_lem_674 : CanonicalHeights.IsFinrankPrimeEqZeroPred) (mkPlacedTensor : CanonicalHeights.MatrixLinearStruct144) (artin_galois_eq_lem_4852 : CanonicalHeights.MatrixLinearStruct122) (ncard_eq_lem_16 : CanonicalHeights.NcardStruct4) (galois_mem_lem_4 : CanonicalHeights.CoreArithmeticNs4000) : CanonicalHeights.IsFinrankLePred12 := by
  intro ι T D _ _ _ k R β x ξ τ M s Z S t U artin_galois_mem_lem_526 IsConvexMeasureExistsPred82 matrix_linear_le_lem_2338 hU mvpolyPolyDef_720 b hb _
  have := M.fd
  obtain ⟨L, G, E, artin_galois_eq_lem_252, -⟩ := mod ι T D k R β x ξ τ M
  have log_height_finrank_exists_lem_10 := (tac_step_34 ι T x L E.convexMeasureDef_696).2 k E.prop_fld_1972
  have matrix_linear_eventually_lem_124 : ∀ a ∈ AddSubgroup.closure S, ArtinGaloisNs2824 k (x a) := fun a m => by
    induction m using AddSubgroup.closure_induction with
    | mem a m => exact (matrix_linear_le_lem_2338.2.2.1 a m).1
    | zero => exact artin_galois_eq_lem_252
    | add a c _ _ p q => exact (log_height_finrank_exists_lem_10 a c p q).1
    | neg a _ p => rw [← zero_sub]; exact (log_height_finrank_exists_lem_10 0 a artin_galois_eq_lem_252 p).2
  obtain ⟨L', matrix_linear_eq_lem_2250⟩ := (mkPlacedTensor ι T x L s E.convexMeasureDef_696).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (T × T), (Δ : Set (T × T)) = matrix_linear_le_lem_12 (AddSubgroup.closure S) 0 :=
    ⟨(AddSubgroup.closure S).map ((AddMonoidHom.id T).prod (.id T)), image_congr fun a _ => Prod.ext rfl (add_zero a).symm⟩
  choose H h1 h2 h3 using fun e => artin_galois_eq_lem_4852 (ι × ι) (T × T) (matrixDef_400 x s) L' Δ e matrix_linear_eq_lem_2250
  have m0 : ∀ e, (0, b) ∈ H e := fun e => h2 e fun p z => hb _ p fun a m => z a (h1 e (hΔ.ge m))
  have ArtinGaloisNs2428 : 2 ≤ Z := (Nat.succ_le_succ Module.finrank_pos).trans IsConvexMeasureExistsPred82
  have key : ∀ l c, l.Prime → l ≤ (4 * (Z * 2 ^ (R + 1)) ^ absDef_436 3 R + β + 2) ^ 2 ^ Fintype.card ι → l • c = 0 → (0, c) ∈ H ((Z * l ^ (R + 1)) ^ absDef_436 3 R) → c = 0 :=
    fun l c pl le z m => by
      have a1 := core_arithmetic_eq_lem_17394.2.1 4 R
      have a2 := core_arithmetic_eq_lem_17394.1 4 5 R R (Nat.le_succ 4) le_rfl
      have a3 := core_arithmetic_eq_lem_17394.1 3 4 R R (Nat.le_succ 3) le_rfl
      have polynomial_rings_le_lem_1128 : 2 ≤ absDef_436 4 R := ((by decide : 2 ≤ 65536).trans (Nat.le_add_left _ R)).trans a1
      have polynomial_rings_le_lem_1056 : 2 ^ R ≤ absDef_436 5 R := ((Nat.pow_le_pow_left polynomial_rings_le_lem_1128 R).trans (Nat.pow_le_pow_right (two_pos.trans_le polynomial_rings_le_lem_1128) ((Nat.le_add_right R _).trans a1))).trans
        (up polynomial_rings_le_lem_1128 (core_arithmetic_eq_lem_17394.2.2.1 4 R _ le_rfl))
      have polynomial_rings_exists_lem_148 := abelian_heights_le_lem_14 ArtinGaloisNs2428 M.le.1 (((Nat.add_le_add_left (by decide : 9 ≤ 65536) R).trans a1).trans a2) (a3.trans a2) a2 polynomial_rings_le_lem_1056
        (up (polynomial_rings_le_lem_1128.trans a2) (core_arithmetic_eq_lem_17394.2.2.1 5 R _ le_rfl)) le
      refine ConvexMeasureNs32.mvpoly_poly_eq_lem artin_galois_prop_lem_674 galois_mem_lem_4 M E.convexMeasureDef_696.ne artin_galois_mem_lem_526 IsConvexMeasureExistsPred82 matrix_linear_le_lem_2338 matrix_linear_eventually_lem_124 mvpolyPolyDef_720 pl z (le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg matrix_linear_le_lem_2338.1 zero_le_one)) hU) fun n e => ?_
      · rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_le.2 polynomial_rings_exists_lem_148
      · have f := h3 _ _ m n e
        rw [hΔ, show (· + ((0 : T), c)) '' matrix_linear_le_lem_12 (AddSubgroup.closure S) 0 = matrix_linear_le_lem_12 (AddSubgroup.closure S) c from
          (image_image _ _ _).trans (image_congr fun a _ => Prod.ext (add_zero a) (congrArg (· + c) (add_zero a)))] at f
        exact f
  have hk : ∀ A : AddSubgroup (T × T), ∃ K : AddSubgroup T, ∀ c, c ∈ K ↔ (0, c) ∈ A := fun A => ⟨A.comap (AddMonoidHom.inr T T), fun _ => Iff.rfl⟩
  generalize absDef_436 3 R = matrix_linear_le_lem_2088 at key
  obtain ⟨K, hK⟩ := hk (H ((Z * 2 ^ (R + 1)) ^ matrix_linear_le_lem_2088))
  have IsTensorLiouvilleLePred : IsAbsEqZeroPred2 (4 * (Z * 2 ^ (R + 1)) ^ matrix_linear_le_lem_2088) x K ⊆ K := fun c m => (hK c).2 (h2 _ fun p z => by
    obtain ⟨p', e⟩ := coeffSumDef_2 s (x 0) _ p
    exact (e (x c)).trans ((map_eq_zero s).2 (m p' fun a u => (map_eq_zero s).1 ((e (x a)).symm.trans (z (0, a) ((hK a).1 u))))))
  have artinGaloisDef_710 := artin_galois_mem_lem_526.1 K (fun c m => IsTensorLiouvilleLePred (m _)) fun c m z => key 2 c Nat.prime_two
    ((Nat.le_add_left 2 _).trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)) z ((hK c).1 m)
  by_contra matrix_linear_eq_lem_4104
  obtain ⟨l, n, pl, le, z, nz⟩ := mvpoly_poly_ideal_eq_zero_lem_18 (ncard_eq_lem_16 ι T x β _ K E.convexMeasureDef_696.ne M.inj M.cut IsTensorLiouvilleLePred artinGaloisDef_710) ((hK b).2 (m0 _)) matrix_linear_eq_lem_4104
  refine nz (key l _ pl le z ?_)
  have := nsmul_mem (m0 ((Z * l ^ (R + 1)) ^ matrix_linear_le_lem_2088)) n
  rwa [Prod.smul_mk, smul_zero] at this
