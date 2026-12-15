module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype
open scoped Nat

variable {g M : ℕ}

private theorem polynomial_rings_prop_lem_1390 {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e : A₁ ≃+* A₂) (f : B₁ ≃+* B₂)
    (hf : ∀ a, f (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (e a)) [Algebra.Smooth A₁ B₁] :
    Algebra.Smooth A₂ B₂ := by
  let _ : Algebra A₂ A₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := ((algebraMap A₁ B₁).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : A₂ ≃ₐ[A₂] A₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Algebra.Smooth A₂ A₁ :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e'
      finitePresentation := Algebra.FinitePresentation.equiv e' }
  have : Algebra.Smooth A₂ B₁ := Algebra.Smooth.comp A₂ A₁ B₁
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := f) fun a => by
    change f (algebraMap A₁ B₁ (e.symm a)) = _
    rw [hf, RingEquiv.apply_symm_apply])

private theorem polynomial_rings_prop_of_inj_lem_12 {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂] [Algebra A₁ K]
    [Algebra A₂ K] (h₁ : Function.Injective (algebraMap A₁ K)) (h₂ : Function.Injective (algebraMap A₂ K))
    (hr : ∀ x : K, (∃ a, algebraMap A₁ K a = x) ↔ ∃ b, algebraMap A₂ K b = x) (S : Set K)
    (hs : Algebra.Smooth A₁ (Algebra.adjoin A₁ S)) : Algebra.Smooth A₂ (Algebra.adjoin A₂ S) := by
  choose toB h_step_hyp_30300 using fun a : A₁ => (hr (algebraMap A₁ K a)).1 ⟨a, rfl⟩
  choose toA h_step_hyp_8282 using fun b : A₂ => (hr (algebraMap A₂ K b)).2 ⟨b, rfl⟩
  let e : A₁ ≃+* A₂ :=
    { toFun := toB
      invFun := toA
      left_inv := fun a => h₁ (by rw [h_step_hyp_8282, h_step_hyp_30300])
      right_inv := fun b => h₂ (by rw [h_step_hyp_30300, h_step_hyp_8282])
      map_mul' := fun a b => h₂ (by rw [h_step_hyp_30300, map_mul, map_mul, h_step_hyp_30300, h_step_hyp_30300])
      map_add' := fun a b => h₂ (by rw [h_step_hyp_30300, map_add, map_add, h_step_hyp_30300, h_step_hyp_30300]) }
  have hR : Set.range (algebraMap A₁ K) = Set.range (algebraMap A₂ K) := Set.ext fun y => hr y
  have hS : ∀ x : K, x ∈ Algebra.adjoin A₁ S ↔ x ∈ Algebra.adjoin A₂ S := fun x => by
    rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hR]
  let f : Algebra.adjoin A₁ S ≃+* Algebra.adjoin A₂ S :=
    { toFun := fun x => ⟨x, (hS x).1 x.2⟩
      invFun := fun x => ⟨x, (hS x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact polynomial_rings_prop_lem_1390 e f fun a => Subtype.ext (h_step_hyp_30300 a).symm

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_240 {σ K : Type} [CommRing K] (v : σ → K) (F : MvPolynomial σ ℤ) :
    aeval v F ∈ Subring.closure (Set.range v) := by
  induction F using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_514 (T : PolynomialRingsNs1592 g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    coreArithmeticDef_1292 g (T.ρ F) = aeval (fun l => coreArithmeticDef_1292 g (T.ρ (X l))) F := by
  have h : (coreArithmeticDef_1292 g).comp T.ρ =
      (aeval fun l => coreArithmeticDef_1292 g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (((coreArithmeticDef_1292 g).comp T.ρ).comp C)
      ((aeval fun l => coreArithmeticDef_1292 g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).toRingHom.comp C)) n)
      (fun l => (aeval_X (fun l => coreArithmeticDef_1292 g (T.ρ (X l))) l).symm)
  exact RingHom.congr_fun h F

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 _ (Option τ) a b H H).1 h hb, he⟩

theorem polynomial_rings_prop_lem_1140 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : IsWittSubspaceEqPred448 G) {s : ℕ} {T : PolynomialRingsNs1592 g M} (hL : IsWittSubspaceExistsPred62 g M)
    (hs : PolynomialRingsBoundsNs2 T s) {N : ℕ} (val_fld_4070 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r) :
    IsWittSubspaceEqPred300 (T.WittSubspaceStruct212 N k) (coreArithmeticDef_2682 (g := g) M) := by
  classical
  obtain ⟨-, hM, h4, -, ht, -⟩ := hL
  have h2 : 2 ∣ M := (by norm_num : (2 : ℕ) ∣ 4).trans h4
  obtain ⟨⟨h_eq_hyp_746, -⟩, -, h_eq_hyp_7482⟩ := hA
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := h_eq_hyp_746.2.1
  have hSA : IsMatrixLinearNeZeroPred40 G := h_eq_hyp_7482.2.2.2.1
  have h_le_hyp_6126 : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_add_right b 2).trans (h_le_hyp_6126 b)
  have core_arithmetic_le_of_exp_norm_lem : Monotone fun n => G^[n] s := fun i j hij => Function.monotone_iterate_of_id_le coreArithmeticDef_2274 hij s
  have hs1 : 1 ≤ s := by have := hs.level; omega
  have h_le_hyp_13034 : G s ≤ G^[10] s := core_arithmetic_le_of_exp_norm_lem (by norm_num : 1 ≤ 10)
  have val_fld_4718 : G (G s) ≤ G^[10] s := core_arithmetic_le_of_exp_norm_lem (by norm_num : 2 ≤ 10)
  have hfac : (s + 2)! ∣ N := (Nat.factorial_dvd_factorial ((h_le_hyp_6126 s).trans h_le_hyp_13034)).trans hN
  have h_step_hyp_18246 : 2 * T.N₀ ∣ N := by
    have h1 : s ! * 2 ∣ (s + 2)! := Nat.factorial_mul_factorial_dvd_factorial_add s 2
    have h3 : T.N₀ * 2 ∣ s ! * 2 := mul_dvd_mul_right hs.matrix_linear_le_lem_2140.2.2.2.2 2
    rw [mul_comm]
    exact h3.trans (h1.trans hfac)
  have h_dvd_hyp_128 : (G (G s))! ∣ N := (Nat.factorial_dvd_factorial val_fld_4718).trans hN
  obtain ⟨τ, _, y, hy, sumDef_588⟩ := hs.sized
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy
  have h_step_hyp_18154 : E.ConvexMeasureNs1988 s (IsCardAbsSumLePred2 T) := sumDef_588
  have hN' : (N : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 val_fld_4070.ne'
  have h_le_hyp_8654 : coreArithmeticDef_1292 g (T.ρ (T.ch k)) ≠ 0 := T.witt_subspace_ne_zero_lem_56 k
  have h_step_hyp_54714 : algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) = coreArithmeticDef_1292 g (T.ρ (T.ch k)) :=
    rfl
  have h_poly_hyp_84 := polynomial_rings_eq_of_mvpoly_poly_lem_514 T
  have hx : ∀ l, AlgOfSize s E.y (coreArithmeticDef_1292 g (T.ρ (X l))) := fun l => h_step_hyp_18154.2.2 (.inl l)
  have hB1 : Bounded2 s (1 : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) := by
    simpa using (combinatorics_graph_eq_lem_6106 _ (T.cone.θ ⊕ T.cone.η) s s 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hBX : ∀ (σ : Type) (i : σ), Bounded2 s (X i : MvPolynomial σ ℤ) := fun σ i =>
    (combinatorics_graph_eq_lem_6106 σ σ 1 s (X i) 0).1 hs1 ((combinatorics_graph_eq_lem_6106 σ σ 1 s 0 0).2.2.1 i)
  let w : Option (T.cone.θ ⊕ T.cone.η) → CoreArithmeticStruct348 g :=
    fun o => o.elim (coreArithmeticDef_1292 g (T.ρ (T.ch k)))⁻¹ fun l => coreArithmeticDef_1292 g (T.ρ (X l))
  have h_step_hyp_45446 : ∀ o, AlgOfSize (G s) E.y (w o) := by
    rintro (_ | l)
    · refine (h_step_hyp_56674 E s (T.cone.θ ⊕ T.cone.η)).1 _ _ hx ⟨1, T.ch k, hB1, hs.forms.2.2.1 k, ?_, ?_⟩
      · rw [← h_poly_hyp_84]; exact h_le_hyp_8654
      · rw [← h_poly_hyp_84, map_one]; exact mul_inv_cancel₀ h_le_hyp_8654
    · exact artin_galois_prop_lem_3028 (coreArithmeticDef_2274 s) (hx l)
  have h_step_hyp_40286 : E.ConvexMeasureNs1988 (G s) w := by
    refine ⟨h_step_hyp_18154.1.trans (coreArithmeticDef_2274 s), ?_, h_step_hyp_45446⟩
    have hc := h_step_hyp_18154.2.1
    have := h_le_hyp_6126 s
    simp only [Fintype.card_option, Fintype.card_sum] at hc ⊢
    omega
  have hI : ∀ t : CoreArithmeticStruct348 g, t ∈ matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k) ↔ t ∈ mvpolyPolyIdealDef_44 N w := by
    intro t
    constructor
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [T.witt_subspace_eq_lem_2588, mul_inv]
        exact mul_mem (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨none, rfl⟩))
      | algebraMap r =>
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
        change coreArithmeticDef_1292 g (T.ρ F) ∈ _
        rw [h_poly_hyp_84]
        refine Subring.closure_mono ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_240 _ F)
        rintro u ⟨l, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨some l, rfl⟩
      | add u v _ _ hu core_arithmetic_eq_lem_15176 => exact add_mem hu core_arithmetic_eq_lem_15176
      | mul u v _ _ hu core_arithmetic_eq_lem_15176 => exact mul_mem hu core_arithmetic_eq_lem_15176
    · intro ht
      refine (Subring.closure_le (t := (matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k)).toSubring)).2 ?_ ht
      rintro u (rfl | ⟨o, rfl⟩)
      · have e : (N : CoreArithmeticStruct348 g)⁻¹ = algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) *
            (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k))⁻¹ := by
          rw [T.witt_subspace_eq_lem_2588, h_step_hyp_54714]
          field_simp
        change (N : CoreArithmeticStruct348 g)⁻¹ ∈ matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k)
        rw [e]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rcases o with _ | l
        · have e : (coreArithmeticDef_1292 g (T.ρ (T.ch k)))⁻¹ = (N : CoreArithmeticStruct348 g) *
              (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k))⁻¹ := by
            rw [T.witt_subspace_eq_lem_2588, h_step_hyp_54714]
            field_simp
          change (coreArithmeticDef_1292 g (T.ρ (T.ch k)))⁻¹ ∈ matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k)
          rw [e]
          exact mul_mem (natCast_mem _ N) (Algebra.subset_adjoin rfl)
        · exact Subalgebra.algebraMap_mem _ (T.cone.zmodDef_152 (X l))
  have hsub : ∀ t, t ∈ mvpolyPolyIdealDef_44 N w → t ∈ matrixLinearDef_1596 w := fun t ht => by
    refine (Subring.closure_le (t := (matrixLinearDef_1596 w).toSubring)).2 ?_ ht
    rintro u (rfl | ⟨o, rfl⟩)
    · have e : (N : CoreArithmeticStruct348 g)⁻¹ = algebraMap ℚ (CoreArithmeticStruct348 g) (N : ℚ)⁻¹ := by simp
      change (N : CoreArithmeticStruct348 g)⁻¹ ∈ matrixLinearDef_1596 w
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨o, rfl⟩
  have h_step_hyp_47430 : ∀ t : CoreArithmeticStruct348 g, t ∈ coreArithmeticDef_690 (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) ↔ t ∈ matrixLinearDef_1596 w := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, b, hn, hb⟩ := (core_arithmetic_iff_lem_768 _ _).1 ht
      have hb' : (b : CoreArithmeticStruct348 g) ∈ matrixLinearDef_1596 w := hsub _ ((hI _).1 b.2)
      have hn' : (n : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have e : t = algebraMap ℚ (CoreArithmeticStruct348 g) (n : ℚ)⁻¹ * (b : CoreArithmeticStruct348 g) := by
        rw [map_inv₀, map_natCast]
        change t = (n : CoreArithmeticStruct348 g)⁻¹ * algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) b
        rw [← hb]
        field_simp
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hb'
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨o, rfl⟩ := hu
        exact Subalgebra.algebraMap_mem (coreArithmeticDef_690 (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g))
          (⟨w o, (hI _).2 (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨o, rfl⟩))⟩ : T.WittSubspaceStruct212 N k)
      | algebraMap q =>
        refine (core_arithmetic_iff_lem_768 _ _).2 ⟨q.den, (q.num : T.WittSubspaceStruct212 N k), q.den_pos, ?_⟩
        rw [map_intCast, eq_ratCast, Rat.cast_def]
        have hd : (q.den : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        field_simp
      | add u v _ _ hu core_arithmetic_eq_lem_15176 => exact add_mem hu core_arithmetic_eq_lem_15176
      | mul u v _ _ hu core_arithmetic_eq_lem_15176 => exact mul_mem hu core_arithmetic_eq_lem_15176
  obtain ⟨IsValExistsPred50⟩ := T.witt_subspace_nonempty_lem_6 val_fld_4070 h_step_hyp_18246 k
  obtain ⟨P, hP, -⟩ := IsValExistsPred50.deriv_eq_lem_824 hM h2
  intro c
  have hc0 : coreArithmeticDef_2682 (g := g) M c ≠ 0 := core_arithmetic_ne_zero_lem_476 M c
  let z : CoreArithmeticNs3768 g M → CoreArithmeticStruct348 g := fun a => coreArithmeticDef_2682 (g := g) M a / coreArithmeticDef_2682 M c
  have h_step_hyp_12176 : E.ConvexMeasureNs1988 (G s) z := by
    refine ⟨h_step_hyp_18154.1.trans (coreArithmeticDef_2274 s), ?_, fun a => ?_⟩
    · have hc := h_step_hyp_18154.2.1
      have := h_le_hyp_6126 s
      simp only [Fintype.card_sum] at hc
      omega
    · refine (h_step_hyp_56674 E s (CoreArithmeticNs3768 g M)).1 (coreArithmeticDef_2682 M) _ (fun a => h_step_hyp_18154.2.2 (.inr a))
        ⟨X a, X c, hBX _ a, hBX _ c, ?_, ?_⟩
      · rw [aeval_X]; exact hc0
      · rw [aeval_X, aeval_X]
        change coreArithmeticDef_2682 M c * (coreArithmeticDef_2682 M a / coreArithmeticDef_2682 M c) = _
        field_simp
  have hQ := (T.matrix_linear_prop_of_deriv_lem_6 hM h2 ht val_fld_4070 h_step_hyp_18246 k P hP).1 c
  have hQ' : Algebra.Smooth (matrixLinearDef_1596 w) (Algebra.adjoin (matrixLinearDef_1596 w) (Set.range z)) :=
    polynomial_rings_prop_of_inj_lem_12 Subtype.val_injective Subtype.val_injective
      (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (h_step_hyp_47430 u).1 (ha ▸ a.2)⟩, rfl⟩,
        fun ⟨a, ha⟩ => ⟨⟨u, (h_step_hyp_47430 u).2 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hQ
  have IsConvexMeasureExistsPred82 := hSA E (G s) _ _ w z h_step_hyp_40286 h_step_hyp_12176 hQ'.formallySmooth N val_fld_4070.ne' h_dvd_hyp_128
  exact polynomial_rings_prop_of_inj_lem_12 Subtype.val_injective Subtype.val_injective
    (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hI u).2 (ha ▸ a.2)⟩, rfl⟩,
      fun ⟨a, ha⟩ => ⟨⟨u, (hI u).1 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) IsConvexMeasureExistsPred82

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
