import Proofs.CombinatoricsGraph.AInjSurjStruct
import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.A
open MatrixLinearNs2372 MvPolynomial CoreArithmeticNs1418 CoreArithmeticNs1418.U.ArtinGaloisNs3128
open OptimalSubvarieties.MatrixLinearNs1842 (ht IsMvpolyPolyCoeffNeZeroPred)

theorem ncard_le_lem_102 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) {b : ℕ} (h : ∀ a ∈ s, (f a).ncard ≤ b) :
    (⋃ a ∈ s, f a).ncard ≤ s.ncard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha hs ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem ha hs, add_mul, one_mul, add_comm]
    exact (Set.ncard_union_le _ _).trans (add_le_add (h _ (.inl rfl)) (ih fun a m => h a (.inr m)))

theorem solve {Z x : ℝ} {a m β : ℕ} (IsConvexMeasureExistsPred82 : 2 ≤ Z) (hm : 0 < m) (h : Z ^ (2 * m * (4 * a * m + β + 1)) < x) :
    (Z + a * Real.log (x + β)) ^ m < x := by
  have x1 : 1 ≤ x := (one_le_pow₀ (by linarith)).trans h.le
  obtain ⟨r, abelianHeightsDef_526, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ (2 * m) = x :=
    ⟨x ^ (((2 * m : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  rw [mul_comm, pow_mul] at h
  have h1 := lt_of_pow_lt_pow_left₀ _ abelianHeightsDef_526 h
  have h2 : ((4 * a * m + β : ℕ) : ℝ) + 1 ≤ Z ^ (4 * a * m + β) :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two IsConvexMeasureExistsPred82 _)
  push_cast at h2
  have p1 : (0 : ℝ) ≤ 4 * a * m := by positivity
  have p2 : (0 : ℝ) ≤ β := by positivity
  have h3 : Z + 4 * a * m + β < r := by rw [pow_succ] at h1; nlinarith
  have h4 : r ≤ r ^ (2 * m) := le_self_pow₀ (by linarith) (by omega)
  have h5 : Real.log (r ^ (2 * m) + β) ≤ (2 * m : ℕ) * (2 * r) := by
    refine (Real.log_le_log (by linarith) (y := (2 * r) ^ (2 * m)) ?_).trans ?_
    · have : (2 : ℝ) ≤ 2 ^ (2 * m) := le_self_pow₀ one_le_two (by omega)
      rw [mul_pow]; nlinarith
    · rw [Real.log_pow]; gcongr; exact Real.log_le_self (by linarith)
  rw [pow_mul] at h5 x1 ⊢
  have := Real.log_nonneg (show 1 ≤ (r ^ 2) ^ m + β by linarith)
  refine pow_lt_pow_left₀ ?_ (by positivity) hm.ne'
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg a)
  push_cast at core_arithmetic_eq_lem_23628
  nlinarith

theorem ArtinGaloisNs1916.nat_deg_exists_lem_2 {ι : Type} [Fintype ι] {a : ι → ℂ} {d : ℕ} {H : ℝ} (h : ArtinGaloisNs1916 a d H) : (2 : ℝ) ≤ d + H + 2 := by
  obtain ⟨k, _, y, -, -, h⟩ := h
  have : 0 ≤ ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]
theorem ArtinGaloisNs1916.computable_eq_lem_6 {μ : ℕ} {a : Fin μ → ℂ} {d : ℕ} {H : ℝ} (h : ArtinGaloisNs1916 a d H) (t : ℕ) :
    ArtinGaloisNs1916 (Fin.cons (t : ℂ) a : Fin (μ + 1) → ℂ) d (H + Real.log t) := by
  obtain ⟨k, _, y, h1, h2, h3⟩ := h
  refine ⟨k, ‹_›, Fin.cons t y, h1, fun i => by refine Fin.cases (by simp) h2 i, ?_⟩
  have := Height.logHeight₁_sum_le (Finset.range t) fun _ => (1 : k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one, mul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  rw [ht, Fin.sum_univ_succ, add_div, add_comm]
  exact add_le_add h3 (div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.log_natCast_nonneg t) (this.trans_eq (mul_comm _ _)))

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem artin_galois_prop_of_mvpoly_poly_lem_344 {μ : Type} [Fintype μ] {R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : CoreArithmeticNs1386 R 𝒢) (K : Subfield ℂ) (a : μ → K) :
    PolynomialRingsNs2300 Y θ K R (TensorLiouvilleUltraNs Y θ 𝒢 fun i => (a i : ℂ)) := by
  let φ : MvPolynomial (μ ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ K := aeval (Sum.elim (fun i => C (a i)) X)
  have ev : ∀ (x : κ → ℂ) F, eval x (map (algebraMap K ℂ) (φ F)) = aeval (Sum.elim (fun i => (a i : ℂ)) x) F := fun x F => by
    rw [eval_map, ← aeval_def]
    exact (comp_aeval_apply _ (aeval x : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.toIntAlgHom F).trans
      (congrArg (aeval · F) (_root_.funext fun o => by cases o <;> simp <;> rfl))
  refine ⟨(fun F => map (algebraMap K ℂ) (φ F)) '' 𝒢, Set.forall_mem_image.2 fun F hF => ⟨?_, fun m => by
    rw [coeff_map]; exact Subtype.coe_prop _⟩, by simp only [TensorLiouvilleUltraNs, Set.forall_mem_image, ev]⟩
  obtain ⟨h1, k, h2⟩ := h F hF
  have dg : F.totalDegree ≤ R := (Finset.sup_mono (support_map_of_injective F (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
    (MatrixLinearNs1976.tot_deg_le_of_mvpoly_poly_lem_80 (P := map (algebraMap ℤ ℂ) F) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 t ρ u v)
  refine ⟨min k R, min_le_right _ _, IsHomogeneous.map ?_ _⟩
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have e : ∑ i, m (.inr i) = k := by
    rw [← h2 (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  have l := (le_totalDegree hm).trans dg
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, e] at l
  rw [min_eq_left (by omega), aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← e]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, MvPolynomial.algebraMap_apply]
  exact ((IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow i _).C_mul _).C_mul _

set_option maxHeartbeats 1600000 in
theorem all (fx : SchemesCurvesNs450) (ext : CurveReduction.IsMatrixExistsPred210) : CardNcardAbsStruct2 := by
  intro A κ _ Y θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ R c mvpolyPolyDef_182 hS hR hn hc hY ex mono deg pt
  classical
  obtain ⟨n1, polynomial_rings_not_lem_24, -, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := fx.val_fld_2810 A Y _ (fx.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1
  obtain ⟨⟨-, matrix_linear_le_lem_1054⟩, core_arithmetic_ne_zero_lem_70, -⟩ := fx.val_fld_6206 _ _ _ _ _ _ _ _ _ mvpolyPolyDef_182 hS
  have matrix_linear_prop_lem_860 : IsAlgClosed F.AlgebraicNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have qc : (F.AlgebraicNumbers : Set ℂ).Countable := Algebraic.countable ℚ ℂ |>.mono fun x h => mem_algebraicClosure_iff.1 h
  have detDef_12 := (hS.sub Y hS.top).2
  have mvpoly_poly_diff_on_eq_lem_2 : ∀ {W S}, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S → F.defect Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 W = F.dim Y (F.polynomial_rings_iff_lem_218 θ) S - F.dim Y (F.polynomial_rings_iff_lem_218 θ) W :=
    fun {W S} h => by
      have : IsLeast {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ F.dim Y (F.polynomial_rings_iff_lem_218 θ) S = n} (F.dim Y (F.polynomial_rings_iff_lem_218 θ) S) := ⟨⟨S, h.1.1, h.1.2, rfl⟩, by
        rintro _ ⟨T, a, b, rfl⟩; exact polynomial_rings_le_lem_1608 _ _ (h.2 ⟨a, b⟩)⟩
      rw [F.defect, this.csInf_eq]
  have core_arithmetic_eq_lem_16642 : ∀ {W T}, F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) W → PolynomialRingsNs272 T → W ⊆ T →
      F.defect Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 W ≤ F.dim Y (F.polynomial_rings_iff_lem_218 θ) T - F.dim Y (F.polynomial_rings_iff_lem_218 θ) W := fun a b c => by
    obtain ⟨S, h⟩ := matrix_linear_le_lem_1054 _ a
    have := polynomial_rings_le_lem_1608 _ _ (h.2 ⟨b, c⟩)
    rw [mvpoly_poly_diff_on_eq_lem_2 h]; omega
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ (P : Set A → Prop) W, P W → (∀ W, P W → F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) W) → ∃ W', P W' ∧ ∀ W'', P W'' → ¬ W' ⊂ W'' :=
    fun P W h s => by
      have IsMvpolyPolyCardExistsPred10 : BddAbove {n | ∃ W, P W ∧ F.dim Y (F.polynomial_rings_iff_lem_218 θ) W = n} := ⟨F.dim Y (F.polynomial_rings_iff_lem_218 θ) Y, by
        rintro _ ⟨W, w, rfl⟩; exact polynomial_rings_le_lem_1608 _ _ (by obtain ⟨T, -, e⟩ := (s W w).1; exact fun _ h => (e.le h).1)⟩
      obtain ⟨W', w, e⟩ := Nat.sSup_mem (by exact ⟨_, W, h, rfl⟩) IsMvpolyPolyCardExistsPred10
      exact ⟨W', w, fun W'' a b => ((polynomial_rings_le_lem_1756 _ (s _ w)).2 _ (s _ a) b).not_ge (e ▸ le_csSup IsMvpolyPolyCardExistsPred10 ⟨_, a, rfl⟩)⟩
  have h_step_hyp_22130 : ∀ {V W S}, F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W → IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S → LinearRecurrenceNatNs8 Y θ (V ∩ S) W := fun h l =>
    ⟨⟨h.1, Set.subset_inter h.2.1 l.1.2⟩, fun W' a b => by_contra fun z => by
      have linear_recurrence_eq_lem_486 := h.2.2 W' a.1 ⟨b, z⟩ fun _ m => (a.2 m).1
      have linear_recurrence_eq_lem_500 := core_arithmetic_eq_lem_16642 a.1 l.1.1 fun _ m => (a.2 m).2
      have linear_recurrence_eq_lem_320 := (polynomial_rings_le_lem_1756 _ h.1).2 _ a.1 ⟨b, z⟩
      rw [mvpoly_poly_diff_on_eq_lem_2 l] at linear_recurrence_eq_lem_486; omega⟩
  have c0 : 65536 ≤ c := le_trans hR hc
  have linear_recurrence_eq_lem_476 := artin_galois_le_lem_3174 (Fintype.card κ)
  have hE := card_prop_lem_70 fx mvpolyPolyDef_182 (hS.sub Y hS.top).1 (le_trans (by omega) (Nat.le_self_pow (show c ≠ 0 by omega) (c + 2)))
    ((deg c).2 Y hS.top hY)
  have matrixLinearDef_962 : Le 5 c (IsCoreArithmeticLePred110 (Fintype.card κ)) := by
    have := hn.trans hc
    exact Le.mul (Le.pow .abelian_heights_le_lem_14 (Le.mul (Le.add (.coreArithmeticDef_56 this) .abelian_heights_le_lem_14) (Le.add (.coreArithmeticDef_56 this) .abelian_heights_le_lem_14)))
      (Le.pow (Le.add (.coreArithmeticDef_56 this) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14)
  have matrix_linear_eq_lem_2250 := fun W => @card_prop_lem_8 A κ _ Y θ 𝒯 fx mvpolyPolyDef_182 W
  have co := fun δ => @computable_eq_lem_1272 A κ _ Y θ 𝒯 fx mvpolyPolyDef_182 _ δ hE
  have sl := fun W => @slice A κ _ Y θ 𝒯 fx ext mvpolyPolyDef_182 detDef_12 W
  obtain ⟨β, h_eq_hyp_5792, h_le_hyp_11092, h_le_hyp_1686⟩ : ∃ β, Le 9 c β ∧ ((c + 2) ^ c) ^ IsCoreArithmeticLePred110 (Fintype.card κ) + 1 ≤ β ∧ c + 2 ≤ β :=
    ⟨_ + (c + 2), Le.add (Le.add (Le.pow (Le.pow (Le.add (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 le_rfl)) matrixLinearDef_962.mono) .abelian_heights_le_lem_14)
      (Le.add (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  generalize ((c + 2) ^ c) ^ IsCoreArithmeticLePred110 (Fintype.card κ) = b at co h_le_hyp_11092
  generalize IsCoreArithmeticLePred110 (Fintype.card κ) = k at linear_recurrence_eq_lem_476 matrixLinearDef_962 matrix_linear_eq_lem_2250 co sl
  have linear_recurrence_eq_lem_486 : k ≠ 0 := by rintro rfl; simp at linear_recurrence_eq_lem_476
  have exp_norm_le_lem_88 : ∀ {u}, β ≤ u → β ≤ u ^ k := fun h => h.trans (Nat.le_self_pow linear_recurrence_eq_lem_486 _)
  have ub : ∀ N, β ≤ (N + β) ^ c ∧ (N + 2) ^ c ≤ (N + β) ^ c := fun N =>
    ⟨(Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _), Nat.pow_le_pow_left (by omega) _⟩
  have mvpoly_poly_le_of_card_lem : ∀ {V}, PolynomialRingsNs2300 Y θ Set.univ R V → ∀ N, let 𝒞 := ⋃ T ∈ {S | PolynomialRingsNs272 S ∧ CoreArithmeticNs2664 S N}, {W | LinearRecurrenceNatNs8 Y θ (V ∩ T) W}
      𝒞.Finite ∧ 𝒞.ncard ≤ (N + β) ^ c * (((N + β) ^ c) ^ k) ^ k ∧
        ∀ W ∈ 𝒞, F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) W ∧ ArtinGaloisNs3186 θ (F.dim Y (F.polynomial_rings_iff_lem_218 θ) W) ((((N + β) ^ c) ^ k) ^ k) W := fun {V} hV N => by
    have u := ub N
    have := exp_norm_le_lem_88 u.1
    have h := fun T (h : T ∈ {S | PolynomialRingsNs272 S ∧ CoreArithmeticNs2664 S N}) => co _ (by omega) (by omega) (artin_galois_prop_lem_2422 (tensor_liouville_le_lem_94 hV (by omega))
      (matrix_linear_eq_lem_2250 T (hS.sub T h.1).1 (by omega) (ArtinGaloisNs3186.mono ((deg N).2 T h.1 h.2) u.2)))
    refine ⟨(hS.fin N).biUnion fun T h => (polynomial_rings_not_lem_24 _ (n1 _ _ (hV.submodule_mem_lem_6 subset_rfl) (hS.sub T h.1).1.1)).1,
      (ncard_le_lem_102 (hS.fin N) _ fun T t => (h T t).1).trans (Nat.mul_le_mul_right _ ((deg N).1.trans u.2)), fun W hW => ?_⟩
    obtain ⟨T, t, w⟩ := Set.mem_iUnion₂.1 hW
    exact ⟨w.1.1, (h T t).2 W w⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 8 * (c * (k * k * k * k * 4)) + 2 * β + 2 + c := ⟨_, rfl⟩
  have main : ∀ i μ, μ + i ≤ E 1 R → ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), CoreArithmeticNs1386 R 𝒢 → ∀ a d (H : ℝ), ArtinGaloisNs1916 a d H →
      Module.finrank ℂ (Submodule.span ℂ (θ '' TensorLiouvilleUltraNs Y θ 𝒢 a)) < i → ∀ W S, F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 (TensorLiouvilleUltraNs Y θ 𝒢 a) W →
      IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S → ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ γ ^ 3 ^ i ∧ CoreArithmeticNs2664 S N := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ i ih =>
    intro μ hμ 𝒢 h𝒢 a d H ha hi W S hW hl
    have ArtinGaloisNs2428 := ArtinGaloisNs1916.nat_deg_exists_lem_2 ha
    have h_det_ne_zero_hyp_26 : 0 < γ := by omega
    obtain hw | ⟨w, hw⟩ : F.dim Y (F.polynomial_rings_iff_lem_218 θ) W = 0 ∨ ∃ w, F.dim Y (F.polynomial_rings_iff_lem_218 θ) W = w + 1 :=
      (Nat.eq_zero_or_pos _).imp id fun h => ⟨_, (Nat.sub_add_cancel h).symm⟩
    · obtain ⟨T, t1, t2⟩ := (artin_galois_prop_of_mvpoly_poly_lem_344 (Y := Y) (θ := θ) h𝒢 F.AlgebraicNumbers fun i => ⟨a i, by
        obtain ⟨k, _, y, -, e, -⟩ := ha
        exact mem_algebraicClosure_iff.2 (e i ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap)⟩).submodule_mem_lem_6 subset_rfl
      obtain ⟨p, hp, hg⟩ := (fx.val_fld_3504 _ _ _ _ _ mvpolyPolyDef_182).1 W _ hW.1 qc
      have polynomial_rings_eq_lem_6492 := (hg hp).1
      obtain ⟨l1, sqrtNormIntegralDef⟩ := (fx.val_fld_3504 _ _ _ _ _ mvpolyPolyDef_182).2 detDef_12 _ matrix_linear_prop_lem_860 p polynomial_rings_eq_lem_6492
      obtain ⟨core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := core_arithmetic_ne_zero_lem_70 _ matrix_linear_prop_lem_860 p polynomial_rings_eq_lem_6492
      have e : W = F.core_arithmetic_eq_lem_236 Y θ F.AlgebraicNumbers p := by_contra fun z => by
        have linear_recurrence_eq_lem_486 := hW.2.2 _ l1 (hg.ssubset_of_ne z) fun τ h => t2.ge ⟨h.1, fun f m => h.2 f (t1 m) ((t2.le (hW.2.1 hp)).2 f m)⟩
        have linear_recurrence_eq_lem_500 := (polynomial_rings_le_lem_1756 _ hW.1).2 _ l1 (hg.ssubset_of_ne z)
        rw [core_arithmetic_le_lem_2090 W hp hg, core_arithmetic_le_lem_2090 _ (hg hp) subset_rfl] at linear_recurrence_eq_lem_486; omega
      obtain rfl : S = sp p := (hl.2 ⟨(hS.least p polynomial_rings_eq_lem_6492).1.1, hg.trans core_arithmetic_le_lem_1308⟩).antisymm ((hS.least p polynomial_rings_eq_lem_6492).2 ⟨hl.1.1, hl.1.2 hp⟩)
      obtain ⟨N, a1, a2⟩ := pt μ ((Nat.le_add_right _ _).trans hμ) 𝒢 (fun F m => ⟨polynomial_rings_eq_lem_1320 (h𝒢 F m).1 (core_arithmetic_le_lem_4468 1 R), (h𝒢 F m).2⟩)
        a d H ha p (hW.2.1 hp) (fun i => by
          by_cases z : θ p i.2 = 0
          · simp only [IsMvpolyPolyCoeffNeZeroPred, z, div_zero]; exact isAlgebraic_zero
          by_contra u
          have := ((sqrtNormIntegralDef i.2 z).2 1).2 ⟨fun _ => i.1, algebraicIndependent_unique_type_iff.2
            (Transcendental.algebraicClosure u)⟩
          rw [← e, hw] at this; omega) (by
          rintro ⟨W', abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩
          obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := (polynomial_rings_not_lem_24 _ (n1 _ _ hW.1.1 abelianHeightsDef_260.1)).2.le ⟨hp, complexAnalyticDef_38⟩
          have wittMvpolyPolyDef_84 : W ⊆ U := by_contra fun z => by
            have := (polynomial_rings_le_lem_1756 _ u1.1.1).2 _ hW.1 ⟨fun _ m => (u1.1.2 m).1, z⟩
            omega
          have linear_recurrence_eq_lem_486 := hW.2.2 W' abelianHeightsDef_260 ⟨fun _ m => (u1.1.2 (wittMvpolyPolyDef_84 m)).2, fun z => by have := polynomial_rings_le_lem_1608 _ _ z; omega⟩ complexAnalyticDef_128
          obtain ⟨q, hq, hg'⟩ := (fx.val_fld_3504 _ _ _ _ _ mvpolyPolyDef_182).1 W' _ abelianHeightsDef_260 qc
          have := h_le_hyp_11112 q hq
          rw [core_arithmetic_le_lem_2090 W hp hg, (core_arithmetic_ne_zero_lem_70 _ matrix_linear_prop_lem_860 q (hg' hq).1).2 W' hq hg'] at linear_recurrence_eq_lem_486; omega)
      exact ⟨N, a1.trans (pow_le_pow_right₀ (by linarith) (le_trans (by omega) (Nat.le_self_pow (by positivity) γ))), a2⟩
    have hV : PolynomialRingsNs2300 Y θ Set.univ R (TensorLiouvilleUltraNs Y θ 𝒢 a) := artin_galois_prop_of_mvpoly_poly_lem_344 h𝒢 ⊤ fun i => ⟨a i, trivial⟩
    refine ⟨Nat.find (ex S hl.1.1), not_lt.1 fun lt => ?_, Nat.find_spec (ex S hl.1.1)⟩
    have matrixLinearDef_1608 := Nat.find_spec (ex S hl.1.1)
    have mvpolyPolySumDef_62 : ∀ N, N < Nat.find (ex S hl.1.1) → ¬ CoreArithmeticNs2664 S N := fun N => Nat.find_min _
    generalize Nat.find (ex S hl.1.1) = x at lt matrixLinearDef_1608 mvpolyPolySumDef_62
    have schemesCurvesDef_666 := solve (a := c * (k * k * k * k * 4)) (β := β) ArtinGaloisNs2428 (Nat.pow_pos (n := 3 ^ i) h_det_ne_zero_hyp_26) (lt_of_le_of_lt
      (pow_le_pow_right₀ (by linarith) (by
        have m1 : γ ≤ γ ^ 3 ^ i := Nat.le_self_pow (by positivity) γ
        rw [pow_succ 3, pow_mul]
        generalize γ ^ 3 ^ i = m at m1 ⊢
        generalize c * (k * k * k * k * 4) = α at hγ ⊢
        calc _ = m * (8 * α * m + (2 * β + 2) * 1) := by ring
          _ ≤ m * (8 * α * m + (2 * β + 2) * m) := by gcongr; omega
          _ = m * m * (8 * α + 2 * β + 2) := by ring
          _ ≤ m * m * m := by gcongr; omega
          _ = _ := by ring)) lt)
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := mvpoly_poly_le_of_card_lem hV x
    have u0 := (ub x).1
    have matrixLinearDef_900 : Real.log (((((((x + β) ^ c) ^ k) ^ k) ^ k) ^ k) ^ 4 : ℕ) = (c * (k * k * k * k * 4) : ℕ) * Real.log (x + β) := by
      simp only [← pow_mul]; push_cast; rw [Real.log_pow]; push_cast; ring
    generalize (x + β) ^ c = u at f2 linear_recurrence_eq_lem_228 u0 matrixLinearDef_900
    have core_arithmetic_eq_lem_20322 := exp_norm_le_lem_88 (exp_norm_le_lem_88 u0)
    have wittMvpolyPolyDef_84 := exp_norm_le_lem_88 core_arithmetic_eq_lem_20322
    have matrixLinearDef_622 := (linear_recurrence_eq_lem_228 W (Set.mem_iUnion₂.2 ⟨S, ⟨hl.1.1, matrixLinearDef_1608⟩, h_step_hyp_22130 hW hl⟩)).2
    obtain ⟨c₀, c₁, schemes_curves_prop_lem_1272, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sl W hW.1 hw (by omega) (hw ▸ matrixLinearDef_622)
    set 𝒞 := ⋃ T ∈ {S | PolynomialRingsNs272 S ∧ CoreArithmeticNs2664 S x}, {W | LinearRecurrenceNatNs8 Y θ (TensorLiouvilleUltraNs Y θ 𝒢 a ∩ T) W}
    let B : Set A → Set ℂ := fun U => {t | (∀ p ∈ U, θ p c₁ = t * θ p c₀) ∧ ∃ p ∈ U, θ p c₀ ≠ 0}
    have WittSubspaceNs1172 : ∀ U, (B U).Subsingleton := fun U t ⟨a, p, m, z⟩ t' b => mul_right_cancel₀ z ((a p m).symm.trans (b.1 p m))
    have g1 : (⋃ Y' ∈ 𝒞, {U | LinearRecurrenceNatNs8 Y θ (W ∩ Y') U}).Finite := f1.biUnion fun Y' m => (polynomial_rings_not_lem_24 _ (n1 _ _ hW.1.1 (linear_recurrence_eq_lem_228 _ m).1.1)).1
    have g2 := ncard_le_lem_102 f1 (fun Y' => {U | LinearRecurrenceNatNs8 Y θ (W ∩ Y') U}) fun Y' m => (co _ (by omega) (by omega)
      (artin_galois_prop_lem_2422 (matrix_linear_eq_lem_2250 W hW.1 (by omega) matrixLinearDef_622) (matrix_linear_eq_lem_2250 Y' (linear_recurrence_eq_lem_228 _ m).1 (by omega) (linear_recurrence_eq_lem_228 _ m).2))).1
    have coreArithmeticDef_2204 := ncard_le_lem_102 g1 B fun U _ => (Set.ncard_le_one (WittSubspaceNs1172 U).finite).2 fun a h b h' => WittSubspaceNs1172 U h h'
    have v1 : ((u ^ k) ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := Nat.le_self_pow linear_recurrence_eq_lem_486 _
    have v2 : (u ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := (Nat.le_self_pow linear_recurrence_eq_lem_486 _).trans v1
    have v3 : u ≤ (((u ^ k) ^ k) ^ k) ^ k := ((Nat.le_self_pow linear_recurrence_eq_lem_486 _).trans (Nat.le_self_pow linear_recurrence_eq_lem_486 _)).trans v2
    replace f2 := f2.trans (Nat.mul_le_mul v3 v2)
    replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986.trans v1
    have matrix_linear_le_lem_1238 : 2 ≤ (((u ^ k) ^ k) ^ k) ^ k := by omega
    generalize (((u ^ k) ^ k) ^ k) ^ k = v at g2 f2 mvpoly_poly_eq_lem_1986 matrix_linear_le_lem_1238 matrixLinearDef_900
    obtain ⟨_, ⟨t, t0, rfl⟩, tb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := (Nat.cast : ℕ → ℂ) '' Set.Iic (v ^ 4))
      (s := schemes_curves_prop_lem_1272 ∪ ⋃ U ∈ ⋃ Y' ∈ 𝒞, {U | LinearRecurrenceNatNs8 Y θ (W ∩ Y') U}, B U) (by
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        refine Nat.lt_succ_of_le ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_coe_finset]
        calc _ ≤ v + v * v * v * 1 := add_le_add mvpoly_poly_eq_lem_1986 (coreArithmeticDef_2204.trans (Nat.mul_le_mul_right _ (g2.trans (Nat.mul_le_mul_right _ f2))))
          _ ≤ v * v * v + v * v * v * 1 := by gcongr; nlinarith
          _ = v * v * v * 2 := by ring
          _ ≤ v * v * v * v := by gcongr
          _ = _ := by ring) (schemes_curves_prop_lem_1272.finite_toSet.union (g1.biUnion fun U _ => (WittSubspaceNs1172 U).finite))
    obtain ⟨⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, polynomial_rings_eq_lem_3516⟩ := polynomial_rings_eq_lem_4406 t
    obtain ⟨W₁, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := polynomial_rings_eq_lem_3516 fun h => tb (.inl h)
    let 𝒢' : Set (MvPolynomial (Fin (μ + 1) ⊕ κ) ℤ) :=
      insert (X (.inr c₁) - X (.inl 0) * X (.inr c₀)) (rename (Sum.map Fin.succ id) '' 𝒢)
    have e : ∀ p, p ∈ TensorLiouvilleUltraNs Y θ 𝒢' (Fin.cons t a) ↔ p ∈ TensorLiouvilleUltraNs Y θ 𝒢 a ∧ θ p c₁ = t * θ p c₀ := fun p => by
      simp only [TensorLiouvilleUltraNs, 𝒢', Set.mem_setOf_eq, Set.forall_mem_insert, Set.forall_mem_image, aeval_rename, Sum.elim_comp_map,
        map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, sub_eq_zero]
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have p' : CoreArithmeticNs1386 R 𝒢' := by
      rintro _ (rfl | ⟨F, m, rfl⟩)
      · refine ⟨polynomial_rings_eq_lem_1320 (b := 2) (fun s ρ r1 r2 => ?_) (le_trans (by norm_num) hR), 1, ?_⟩
        · simp only [map_sub, map_mul, aeval_X]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          nlinarith [r2 (.inr c₁), mul_le_mul (r2 (.inl 0)) (r2 (.inr c₀)) (norm_nonneg _) (by linarith)]
        · exact (weightedHomogeneousSubmodule ℤ _ 1).sub_mem (isWeightedHomogeneous_X ℤ _ _)
            ((isWeightedHomogeneous_X ℤ _ _).mul (isWeightedHomogeneous_X ℤ _ _))
      · obtain ⟨h1, n, h2⟩ := h𝒢 F m
        refine ⟨fun s ρ r1 r2 => by rw [aeval_rename]; exact h1 _ ρ r1 fun i => r2 _, n, fun m' hm => ?_⟩
        obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
        rw [← h2 h₀, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
        exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
    obtain ⟨U, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩, core_arithmetic_le_lem_1704⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (fun U => F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) U ∧ U ⊆ TensorLiouvilleUltraNs Y θ 𝒢' (Fin.cons t a) ∧ W₁ ⊆ U ∧
      F.defect Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 U ≤ F.defect Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 W₁) W₁
      ⟨abelianHeightsDef_260, fun p m => (e p).2 ⟨hW.2.1 (complexAnalyticDef_128 p m).1, (complexAnalyticDef_128 p m).2⟩, subset_rfl, le_rfl⟩ fun _ h => h.1
    obtain ⟨T, hT⟩ := matrix_linear_le_lem_1054 U matrix_linear_le_lem_2040
    obtain ⟨N, a1, a2⟩ := ih (μ + 1) (by omega) 𝒢' p' _ d _ (ArtinGaloisNs1916.computable_eq_lem_6 ha t) (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_mono (Set.image_mono fun p m => ((e p).1 m).1)) fun z => core_arithmetic_exists_lem_182 (by
        have := (Submodule.span_le (p := LinearMap.ker ((LinearMap.proj c₁ : (κ → ℂ) →ₗ[ℂ] ℂ) - (t : ℂ) • LinearMap.proj c₀))).2
          (by rintro _ ⟨p, m, rfl⟩; simpa [sub_eq_zero] using ((e p).1 m).2) (z (Submodule.subset_span ⟨q, hW.2.1 witt_subspace_eq_lem_336, rfl⟩))
        simpa [sub_eq_zero] using this))) (Nat.le_of_lt_succ hi)) U T
      ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, fun U' a b c => not_le.1 fun z => core_arithmetic_le_lem_1704 U' ⟨a, c, core_arithmetic_le_lem_1400.trans b.1, z.trans core_arithmetic_le_lem_2942⟩ b⟩ hT
    have MatrixLinearNs814 : N < x := by
      have convexMeasureDef_642 := Real.log_natCast_nonneg t
      have l1 : Real.log t ≤ Real.log (v ^ 4 : ℕ) := by
        rcases t.eq_zero_or_pos with rfl | z
        · simpa using Real.log_natCast_nonneg v
        · exact Real.log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 t0)
      exact_mod_cast (a1.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)).trans_lt schemesCurvesDef_666
    obtain ⟨Y', ⟨core_arithmetic_le_lem_1694, y2⟩, h_val_hyp_172⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (fun Y' => (F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) Y' ∧ Y' ⊆ TensorLiouvilleUltraNs Y θ 𝒢 a ∩ T) ∧ U ⊆ Y') U
      ⟨⟨matrix_linear_le_lem_2040, fun p m => ⟨((e p).1 (polynomial_rings_le_lem_1078 m)).1, hT.1.2 m⟩⟩, subset_rfl⟩ fun _ h => h.1.1
    have core_arithmetic_lt_lem_398 : Y' ∈ 𝒞 := Set.mem_iUnion₂.2 ⟨T, ⟨hT.1.1, mono T N x MatrixLinearNs814.le a2⟩, core_arithmetic_le_lem_1694, fun Z a b =>
      by_contra fun z => h_val_hyp_172 Z ⟨a, y2.trans b⟩ ⟨b, z⟩⟩
    have h_ideal_le_hyp_10 : W ⊆ Y' := by_contra fun z => tb (.inr (Set.mem_iUnion₂.2 ⟨W₁, Set.mem_iUnion₂.2 ⟨Y', core_arithmetic_lt_lem_398,
      ⟨abelianHeightsDef_260, fun p m => ⟨(complexAnalyticDef_128 p m).1, y2 (core_arithmetic_le_lem_1400 m)⟩⟩, fun Z a b => by_contra fun z' => by
        have linear_recurrence_eq_lem_486 := (polynomial_rings_le_lem_1756 _ abelianHeightsDef_260).2 _ a.1 ⟨b, z'⟩
        have linear_recurrence_eq_lem_500 := (polynomial_rings_le_lem_1756 _ a.1).2 _ hW.1 ⟨fun _ m => (a.2 m).1, fun s => z fun _ m => (a.2 (s m)).2⟩
        omega⟩, fun p m => (complexAnalyticDef_128 p m).2, complexAnalyticDef_66⟩))
    have d1 := (polynomial_rings_le_lem_1756 _ matrix_linear_le_lem_2040).2 _ core_arithmetic_le_lem_1694.1 ⟨y2, fun z => core_arithmetic_exists_lem_182 ((e q).1 (polynomial_rings_le_lem_1078 (z (h_ideal_le_hyp_10 witt_subspace_eq_lem_336)))).2⟩
    have d2 := core_arithmetic_eq_lem_16642 abelianHeightsDef_260 hl.1.1 fun p m => hl.1.2 (complexAnalyticDef_128 p m).1
    have d3 := core_arithmetic_eq_lem_16642 core_arithmetic_le_lem_1694.1 hT.1.1 fun p m => (core_arithmetic_le_lem_1694.2 m).2
    rw [mvpoly_poly_diff_on_eq_lem_2 hT] at core_arithmetic_le_lem_2942
    have core_arithmetic_le_lem_3474 : Y' ⊆ W := by_contra fun z => by
      have := hW.2.2 Y' core_arithmetic_le_lem_1694.1 ⟨h_ideal_le_hyp_10, z⟩ fun p m => (core_arithmetic_le_lem_1694.2 m).1
      rw [mvpoly_poly_diff_on_eq_lem_2 hl] at this; omega
    have combinatorics_graph_eq_lem_3330 := polynomial_rings_le_lem_1608 _ _ core_arithmetic_le_lem_3474
    have ST : S ⊆ T := hl.2 ⟨hT.1.1, fun p m => (core_arithmetic_le_lem_1694.2 (h_ideal_le_hyp_10 m)).2⟩
    refine mvpolyPolySumDef_62 N MatrixLinearNs814 ((ST.antisymm (by_contra fun z => ?_)).symm ▸ a2)
    have := (polynomial_rings_le_lem_1756 _ (hS.sub S hl.1.1).1).2 _ (hS.sub T hT.1.1).1 ⟨ST, z⟩
    omega
  intro μ hμ 𝒢 h𝒢 a d H ha
  have ArtinGaloisNs2428 := ArtinGaloisNs1916.nat_deg_exists_lem_2 ha
  have mvpolyPolySumDef_62 := main (R + 1) μ (matrix_linear_prop_of_surj_lem_4 hR (Le.add (.coreArithmeticDef_56 hμ) (Le.add (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14))) 𝒢 h𝒢 a d H ha
    (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simpa using hn)))
  have mvpoly_poly_le_lem_86 : Le 20 c (γ ^ 3 ^ (R + 1)) := by
    rw [hγ]
    repeat' first | exact Le.coreArithmeticDef_56 hc | exact Le.coreArithmeticDef_56 le_rfl | exact Le.mono matrixLinearDef_962 (by decide) | exact Le.mono h_eq_hyp_5792 (by decide) | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow
  generalize γ ^ 3 ^ (R + 1) = m at mvpolyPolySumDef_62 mvpoly_poly_le_lem_86
  have fl := Nat.floor_le (pow_nonneg (show (0 : ℝ) ≤ d + H + 2 by linarith) m)
  have artinGaloisDef_132 : ∀ W S, _ → _ → CoreArithmeticNs2664 S ⌊(d + H + 2 : ℝ) ^ m⌋₊ := fun W S a b =>
    let ⟨N, h1, h2⟩ := mvpolyPolySumDef_62 W S a b; mono S N _ (Nat.le_floor h1) h2
  generalize ⌊(d + H + 2 : ℝ) ^ m⌋₊ = N at fl artinGaloisDef_132
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := mvpoly_poly_le_of_card_lem (artin_galois_prop_of_mvpoly_poly_lem_344 h𝒢 ⊤ fun i => ⟨a i, trivial⟩ : PolynomialRingsNs2300 Y θ Set.univ R (TensorLiouvilleUltraNs Y θ 𝒢 a)) N
  have artin_galois_le_lem_2234 := fun W (h : W ∈ {W | F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 (TensorLiouvilleUltraNs Y θ 𝒢 a) W}) => (matrix_linear_le_lem_1054 W h.1).elim fun S l =>
    (Set.mem_iUnion₂.2 ⟨S, ⟨l.1.1, artinGaloisDef_132 W S h l⟩, h_step_hyp_22130 h l⟩ : W ∈ ⋃ T ∈ {S | PolynomialRingsNs272 S ∧ CoreArithmeticNs2664 S N}, {W | LinearRecurrenceNatNs8 Y θ (TensorLiouvilleUltraNs Y θ 𝒢 a ∩ T) W})
  have u0 : 0 < (N + β) ^ c := Nat.pow_pos (by omega)
  refine ⟨_, ?_, f1.subset artin_galois_le_lem_2234, (Set.ncard_le_ncard artin_galois_le_lem_2234 f1).trans f2, fun W h => ⟨ArtinGaloisNs3186.mono (linear_recurrence_eq_lem_228 W (artin_galois_le_lem_2234 W h)).2
    (Nat.le_mul_of_pos_left _ u0), (matrix_linear_le_lem_1054 W h.1).imp fun S l => ⟨l, mono S N _ (((Nat.le_add_right _ β).trans
      (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))) (artinGaloisDef_132 W S h l)⟩⟩⟩
  have h1 : (β : ℝ) + 1 ≤ (d + H + 2) ^ β := le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two ArtinGaloisNs2428 _)
  have h2 : (1 : ℝ) ≤ (d + H + 2) ^ m := one_le_pow₀ (by linarith)
  have h3 : (N : ℝ) + β ≤ (d + H + 2) ^ (m + β) := by rw [pow_add]; nlinarith [Nat.cast_nonneg (α := ℝ) β]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (up (matrix_linear_prop_of_surj_lem_4 c0 (Le.mul (Le.add mvpoly_poly_le_lem_86.mono h_eq_hyp_5792.mono)
    (Le.add (.coreArithmeticDef_56 le_rfl) (Le.mul (.coreArithmeticDef_56 le_rfl) (Le.mul matrixLinearDef_962.mono matrixLinearDef_962.mono))))))

end ArtinGaloisNs298.A
