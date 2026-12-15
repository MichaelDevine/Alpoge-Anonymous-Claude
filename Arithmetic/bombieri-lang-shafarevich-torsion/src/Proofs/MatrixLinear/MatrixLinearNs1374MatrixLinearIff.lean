import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.MatrixLinearNs1374DescMvpolyPolySubmodule

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1374
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Module UniformBounds.MatrixLinearResNs
open DynamicalSetting (ArtinGaloisStruct462)
theorem matrix_linear_iff_lem_996 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ tensor_liouville_le_lem_2 φ G ↔ ∃ g ∈ G, (g, b) ∈ matrixLinearDef_1292 φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, matrix_linear_iff_lem_474.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (matrix_linear_iff_lem_474.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem prime_val_lt_lem_2 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (core_arithmetic_eq_lem_20596 : IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : IsCardAbsIffPred8) (psi : IsSubmoduleAbsExistsPred60) (core_arithmetic_eq_lem_9736 : IsPolynomialRingsExistsPred90) {k F K σ β κ : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra ArtinGaloisStruct462 k] [Algebra ArtinGaloisStruct462 F] [IsScalarTower ArtinGaloisStruct462 k F] (matrix_linear_le_lem_842 : ArtinGaloisNs ArtinGaloisStruct462 k) (ge : CoreArithmeticNs184 k K) [Fintype σ] [DecidableEq σ]
    {z : σ → K} {D : σ → Derivation k K K} (f : ArtinGaloisNs1316 z D) {n N : ℕ} (artin_galois_eq_lem_2998 : Box k F (CombinatoricsGraphNs470 D n : Set K) N) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {s : β → F} {y : κ → K}
    (core_arithmetic_eq_lem_17954 : IsTranscendenceBasis ArtinGaloisStruct462 s) (ty : IsTranscendenceBasis F y) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra ArtinGaloisStruct462 S) (_ : IsScalarTower F K S) (_ : IsScalarTower ArtinGaloisStruct462 F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation ArtinGaloisStruct462 S S) (a : K), ArtinGaloisNs1316 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ ∧ a ≠ 0 ∧ ∀ M (x : Fin M → K),
      ∃ Ψ : ℕ → ℕ → Submodule F S, Ab (algebraMap F S ∘ s) Δ (algebraMap K S ∘ x) Ψ ∧ MatrixLinearNs1050 (Ψ n 0) (algebraMap K S a) ξ N ∧
        (IsEmpty κ → ∀ w, 1 ∈ Ψ w 0 → (∀ i, ξ i ∈ Ψ w 0) → ConvexMeasureSitesNs k K w) ∧
        (GeneralType k K → ∃ m, ∀ w c, ∃ θ ≠ 0, ∀ g, algebraMap K S g ∈ Ψ w c → θ * g ∈ span F (CombinatoricsGraphNs470 D (w + c * m) : Set K)) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, val_fld_48, j, a, fr, MatrixLinearSizeNs, hξ, polynomial_rings_eq_lem_5232, tt, artin_galois_exists_lem_586, un, mvpoly_poly_ideal_mem_lem_34, lo, hc, hs, hx, hj, hF, polynomial_rings_eq_lem_3548, hV, a0, hγ⟩ :=
    core_arithmetic_eq_lem_9736 k F K matrix_linear_le_lem_842 f.fg ge _ N artin_galois_eq_lem_2998 β κ s y core_arithmetic_eq_lem_17954 ty
  have := submoduleDef_248 k Ω
  have h_step_hyp_61240 : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ y)) := MatrixLinearStruct224 artin_galois_exists_lem_586.1 tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := Option β), add_comm])
  obtain ⟨absDef_460, fL, -⟩ := (matrixLinearDef_1116 Ω L (ArtinGaloisNs.top Ω polynomial_rings_eq_lem_5232) _ _ h_step_hyp_61240).1
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 k K f.fg _ _ (artin_galois_prop_lem_1352 MatrixLinearSizeNs ty)).1
  obtain ⟨c, c0, hc0⟩ := (matrix_linear_eq_lem_10882 k K f.fg σ z D f 0).2.2.1 _ _ D' f'
  have R := rel core_arithmetic_eq_lem_20596 ge fr f' fL (by
    rintro (i | i)
    exacts [hξ i, ⟨1, one_ne_zero, 0, by simp⟩])
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ y) i, h⟩ = Sum.elim val_fld_48 (algebraMap K S ∘ y) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨artin_galois_eq_lem_2464, h_step_hyp_54890⟩ := absDef_256 val_abs_ne_zero_lem_4 polynomial_rings_eq_lem_5232 artin_galois_exists_lem_586 mvpoly_poly_ideal_mem_lem_34 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, h_finite_hyp_72, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 S artin_galois_eq_lem_2464 _ _ h_step_hyp_54890).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, val_fld_48, Δ, c ^ n * a, h_finite_hyp_72, mul_ne_zero (pow_ne_zero _ c0) a0, fun M x => ?_⟩
  obtain ⟨Ψ, matrixLinearDef_184, hΨ⟩ := psi Ω L S β (τ ⊕ κ) O φ t _ absDef_460 (algebraMap F S ∘ s) _ Δ polynomial_rings_eq_lem_5232 tt fL artin_galois_exists_lem_586 un mvpoly_poly_ideal_mem_lem_34 lo hc hs hY h_finite_hyp_72 F (Fin M) (fun i => ⟨j (x i), (hj (x i)).1⟩) hF.le
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap K S ∘ x := funext fun i => (hj (x i)).2
  rw [ex] at matrixLinearDef_184
  have h_iff_hyp_28 : ∀ w c b, b ∈ Ψ w c ↔ ∃ g, ArtinGaloisNs636 absDef_460 w (fun O' => ht (j ∘ x) O' ^ c) g ∧ (g, b) ∈ matrixLinearDef_1292 φ := fun w c b => by
    rw [← SetLike.mem_coe, hΨ, matrix_linear_iff_lem_996]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' CombinatoricsGraphNs470 D' w), (g, b) ∈ matrixLinearDef_1292 φ := fun w b => by
    simp only [h_iff_hyp_28, pow_zero, ← R, matrix_linear_iff_lem_834]
  have gj : ∀ g, (j g, algebraMap K S g) ∈ matrixLinearDef_1292 φ := fun g => matrix_linear_iff_lem_474.2 (hj g)
  refine ⟨Ψ, matrixLinearDef_184, ⟨(map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ c0) a0), fun γ l => ?_⟩, fun _ w h1 h2 => ?_, fun gt => ?_⟩
  · obtain ⟨G, m, e⟩ := matrix_linear_iff_lem_996.1 (hγ γ l)
    refine (m0 _ _).2 ⟨j (c ^ n) * G, mvpoly_poly_submodule_le_lem_10 _ ?_ m, ?_⟩
    · rintro _ ⟨g, p, rfl⟩
      exact subset_span ⟨_, (hc0 n g).1 p, map_mul _ _ _⟩
    · rw [map_mul, mul_assoc]
      exact mul_mem (gj (c ^ n)) e
  · obtain ⟨G, m, e⟩ := (m0 _ _).1 h1
    choose G' m' e' using fun i => (m0 _ _).1 (h2 i)
    have ne : CombinatoricsGraphNs470 D' w ≠ ⊥ := fun q => by
      have : G = 0 := by simpa [q] using m
      exact one_ne_zero (matrix_linear_eq_zero_lem_1398 (this ▸ e))
    refine (matrix_linear_eq_lem_10882 k K f.fg _ _ D' f' w).2.2.2.1.2 ⟨ne, matrix_linear_prop_of_card_lem_18 j _ f'.tb (up (φ := φ) (E := K) (fun c b h => ?_) (r' := val_fld_48) (fun i => ?_) polynomial_rings_eq_lem_3548) (fun i => artin_galois_eq_lem_56 j ne (m' i) m) (by simp)⟩
    · obtain ⟨d, rfl⟩ := hF.ge (matrix_linear_iff_lem_996.2 ⟨_, ⟨c, rfl⟩, h⟩)
      exact ⟨_, (IsScalarTower.algebraMap_apply F K S d).symm⟩
    · simpa using mul_mem (e' i) (matrix_linear_mem_lem_1616 e one_ne_zero)
  · obtain ⟨m, -, g, matrixLinearDef_936, hg⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 k K f.fg _ _ D' f' _ x).1 gt
    have hg' : ArtinGaloisNs636 absDef_460 m (fun O => (ht (j ∘ x) O)⁻¹) (j g) := artin_galois_exists_lem_16.2 fun o => by
      rw [R]
      refine subset_span ⟨_, artin_galois_exists_lem_16.1 hg o, ?_⟩
      cases o <;> simp
    refine ⟨m, fun w c' => ⟨(c ^ (w + c' * m))⁻¹ * g ^ c', mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) (pow_ne_zero _ matrixLinearDef_936), fun u p => ?_⟩⟩
    obtain ⟨G, q, e⟩ := (h_iff_hyp_28 _ _ _).1 p
    have r := matrix_linear_eq_zero_of_det_lem hg' q
    rw [R] at r
    have e' : (j g ^ c' * G, algebraMap K S (g ^ c' * u)) ∈ matrixLinearDef_1292 φ := by
      rw [map_mul, ← map_pow]
      exact mul_mem (gj (g ^ c')) e
    rw [mul_assoc]
    refine mvpoly_poly_submodule_le_lem_10 _ (fun v p => subset_span ((hc0 _ _).2 ?_)) (finrank_exists_of_card_abs_lem polynomial_rings_eq_lem_3548 (hV _ (matrix_linear_iff_lem_996.2 ⟨_, r, e'⟩)))
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ c0)]

theorem matrix_linear_eq_lem_6428 : UniformBounds.IsPolynomialRingsEqPred52 := by
  intro matrixLinearDef_1116 val_abs_ne_zero_lem_4 _ matrix_linear_mem_of_mvpoly_poly_lem_134 _ core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 psi matrix_linear_eq_lem_1048 artin_galois_eq_lem_9700 matrix_linear_eq_lem_2380 core_arithmetic_eq_lem_9736 k F K _ _ _ _ _ _ _ _ _ _ _ matrix_linear_le_lem_842 fg ge σ _ _ z D lam W f CoreArithmeticNs2152 artin_galois_eq_lem_2998
  classical
  have := submoduleDef_248 k F
  have IsArtinGaloisExistsPred252 : ArtinGaloisNs k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := artin_galois_eq_lem_2998
    exact T.fg
  obtain ⟨β, _, s, core_arithmetic_eq_lem_17954⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 (matrix_linear_le_lem_842.trans IsArtinGaloisExistsPred252)
  have := Fintype.ofFinite β
  refine ⟨fun mvpoly_poly_ideal_mem_lem_34 => ?_, fun gt m m0 d lv mvpolyPolyIdealDef_142 => ?_⟩
  · let y : Empty → K := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) K := ⟨fun a => by
      obtain ⟨c, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range y)) c)⟩
    have ty : IsTranscendenceBasis F y := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y (by simp)
    obtain ⟨CoreArithmeticNs834, polynomial_rings_eq_lem_7266, -⟩ := (matrixLinearDef_1116 F K (ArtinGaloisNs.top F fg) _ _ ty).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, h_finite_hyp_72, a0, H⟩ := prime_val_lt_lem_2 matrixLinearDef_1116 val_abs_ne_zero_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 psi core_arithmetic_eq_lem_9736 matrix_linear_le_lem_842 ge f artin_galois_eq_lem_2998 core_arithmetic_eq_lem_17954 ty
    obtain ⟨Ψ, matrixLinearDef_184, matrixDef_896, H, -⟩ := H 2 ![1, a]
    have sc : ∀ (u : K) w b, b ∈ Ψ w 0 → algebraMap K S u * b ∈ Ψ w 0 := fun u w b p => by
      obtain ⟨c, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ p
    have sc' : ∀ (u : K) w b, algebraMap K S u * b ∈ Ψ w 0 → u ≠ 0 → b ∈ Ψ w 0 := fun u w b p n => by
      have := sc u⁻¹ _ _ p
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    have mvpolyPolyDef_950 : IsDerivExistsPred14 CoreArithmeticNs834 y = 1 := Matrix.det_isEmpty
    have st := matrix_linear_eq_lem_1048 F K S β τ Empty s ξ y CoreArithmeticNs834 Δ core_arithmetic_eq_lem_17954 polynomial_rings_eq_lem_7266 h_finite_hyp_72 2 ![1, a] Ψ a 1 1 (fun _ => a) y (fun _ => 1) lam W 1 0 0 0 matrixLinearDef_184 (by
        rintro _ (rfl | ⟨i, -⟩)
        exacts [⟨0, rfl⟩, i.elim]) (top_le_iff.1 fun u _ => (mvpoly_poly_ideal_mem_lem_34 u).elim fun c e => e ▸ IntermediateField.algebraMap_mem _ c)
      ⟨⟨one_ne_zero, fun _ => a0⟩, ⟨⟨0, rfl⟩, fun _ => ⟨1, by simp⟩⟩, ⟨by simp, fun i => i.elim⟩⟩ (mvpolyPolyDef_950.trans_ne one_ne_zero) CoreArithmeticNs2152 matrixDef_896
      (fun v _ => by simpa using sc v _ _ matrixLinearDef_184.one.1)
    have st' : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 1) → ∏ i, ξ i ^ γ i ∈ Ψ (lam + 1) 0 := fun γ l => by
      have := sc' _ _ _ (st γ l 1 (by simp)) (by simp [matrixLinearDef_900, mvpolyPolyDef_950, a0, zpow_ne_zero])
      rwa [zero_add] at this
    refine H inferInstance _ (by simpa using st' 0 fun _ => Nat.zero_le _) fun i => ?_
    have := st' (Pi.single i 1) fun j => by rw [Pi.single_apply]; split_ifs <;> simp
    rwa [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one] at this
  · obtain ⟨κ, _, _, y, CoreArithmeticNs834, polynomial_rings_eq_lem_7266, g, matrixLinearDef_936, hg⟩ := lv
    obtain rfl : Fintype.card κ = d := by
      rw [← polynomial_rings_eq_lem_7266.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at mvpolyPolyIdealDef_142
      exact_mod_cast mvpolyPolyIdealDef_142
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, h_finite_hyp_72, a0, H⟩ := prime_val_lt_lem_2 matrixLinearDef_1116 val_abs_ne_zero_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 psi core_arithmetic_eq_lem_9736 matrix_linear_le_lem_842 ge f artin_galois_eq_lem_2998 core_arithmetic_eq_lem_17954 polynomial_rings_eq_lem_7266.tb
    let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨M, x, core_arithmetic_eq_lem_4136⟩ := artin_galois_eq_lem_9700 F K polynomial_rings_eq_lem_7266.fg κ y CoreArithmeticNs834 polynomial_rings_eq_lem_7266 m m0 a a0 _ (fun i => g * (e i).elim 1 y) fun i => artin_galois_exists_lem_16.1 hg _
    obtain ⟨Ψ, matrixLinearDef_184, matrixDef_896, -, H⟩ := H M x
    obtain ⟨c, hc⟩ := matrix_linear_eq_lem_2380 F K S β τ κ s ξ y CoreArithmeticNs834 Δ core_arithmetic_eq_lem_17954 polynomial_rings_eq_lem_7266 h_finite_hyp_72 M x Ψ a m _ _ lam W matrixLinearDef_184 core_arithmetic_eq_lem_4136 CoreArithmeticNs2152 matrixDef_896
    obtain ⟨m', H⟩ := H gt
    refine ⟨c * m', fun J => ?_⟩
    obtain ⟨θ, t0, H⟩ := H ((lam + 1) * m * W * J) c
    obtain ⟨T, hT⟩ := (matrix_linear_eq_lem_10882 k K fg σ z D f ((lam + 1) * m * W * J + c * m')).1
    refine count_2 polynomial_rings_eq_lem_7266.tb.1 matrixLinearDef_936 (mul_ne_zero t0 (pow_ne_zero (m * J) a0)) ⟨T, by rw [← hT, span_span_of_tower]⟩ (U := coreArithmeticDef_62 F fun i => g * (e i).elim 1 y)
      (fun o => subset_span ⟨e.symm o, by simp⟩) fun u p => ?_
    rw [mul_assoc θ]
    exact H _ (hc J u p)

end UniformBounds.MatrixLinearNs1374
