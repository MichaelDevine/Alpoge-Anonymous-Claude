import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticMem
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing MvPolynomial
variable {Λ : ArtinGaloisFramesNs l} {y y₀ : IsPolynomialRingsEqPred490 n R} {t t' : Fin l → R} {g u : CoreArithmeticNs1920 n R} {w : coreArithmeticDef_664 l}

def matrix_det_sum_eq_lem (v : Fin l → ℤ) (t : Fin l → R) : R := (fun k => (v k : R)) ⬝ᵥ t
theorem linear_recurrence_eq_lem_186 (k) (t : Fin l → R) : matrix_det_sum_eq_lem (Pi.single k 1) t = t k := by simp [matrix_det_sum_eq_lem, dotProduct, Pi.single_apply]
theorem linear_recurrence_eq_lem_634 {ω : InjTypeclass l} (h : ∀ k, matrix_det_sum_eq_lem (ω (Pi.single k 1)) t = t' k) (v) : matrix_det_sum_eq_lem (ω v) t = matrix_det_sum_eq_lem v t' := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [matrix_det_sum_eq_lem, dotProduct, ← h, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem Std.linear_recurrence_eq_lem_390 (σ : Std H) : (coreArithmeticDef_392 H Λ : Set (InjTypeclass l)).Finite :=
  Set.Finite.of_injOn (f := fun (w : InjTypeclass l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h b => (σ.abs_mem_lem_18 h).1 _ ⟨b, rfl⟩)
    (fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b) (Set.Finite.pi' fun _ => Set.finite_range _)
def ConvexMeasureNs736 (s : Finset (InjTypeclass l)) (t : Fin l → R) : MvPolynomial (Option (Fin l)) R :=
  ∏ ω ∈ s, (X none - ∑ k, C (matrix_det_sum_eq_lem (ω (Pi.single k 1)) t) * X (some k))
variable (H) in
def CoreArithmeticNs42 (y : IsPolynomialRingsEqPred490 n R) (t : Fin l → R) : Prop :=
  ∃ g ∈ G H ⊤ (⊤ : Subring R), ∃ y₀ ∈ submoduleDef_222 H R {0}, g *ᵥ y - y₀ ∈ submoduleDef_222 H R (IsAbsLtPred38 1) ∧ ad H.L R y₀ = matrix_linear_le_lem_12 H t
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem core_arithmetic_eq_lem_13012 (s) (t : Fin l → R) : map φ (ConvexMeasureNs736 s t) = ConvexMeasureNs736 s (φ ∘ t) := by simp [ConvexMeasureNs736, matrix_det_sum_eq_lem, dotProduct]
theorem polynomial_rings_eq_lem_6472 (t : Fin l → R) : φ.mapMatrix (matrix_linear_le_lem_12 H t) = matrix_linear_le_lem_12 H (φ ∘ t) := by simp [matrix_linear_le_lem_12, diagonal_map, dotProduct]
theorem CoreArithmeticNs42.map (h2 : IsUnit (2 : R)) (h : CoreArithmeticNs42 H y t) : CoreArithmeticNs42 H (φ ∘ y) (φ ∘ t) :=
  let ⟨_, a, y₀, b, c, d⟩ := h
  ⟨_, matrix_surj_le_lem φ h2 a, _, inj_mem_lem φ b, by rw [matrix_ne_zero_lem_2]; exact fun i e => (map_sub φ _ _).symm.trans (inj_mem_lem φ c i e), by rw [← matrix_sum_eq_lem_132, d, polynomial_rings_eq_lem_6472]⟩
end
theorem Std.linear_recurrence_eq_lem_792 (σ : Std H) (h : matrix_linear_le_lem_12 H t = matrix_linear_le_lem_12 H t') : t = t' := funext fun k => by
  obtain ⟨b, e⟩ := σ.base.1 k
  rw [← linear_recurrence_eq_lem_186 k t, ← linear_recurrence_eq_lem_186 k t', ← e]; exact congrFun (diagonal_injective h) b
theorem Std.rep (σ : Std H) (hg : g ∈ G H ⊤ ⊤) (h : g *ᵥ y ∈ submoduleDef_222 H R (ArtinGaloisNs2926 (l := l) 1)) : ∃ t, CoreArithmeticNs42 H y t :=
  let ⟨p, a, b⟩ := matrix_linear_exists_lem_1362 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 σ) h; let ⟨t, c⟩ := σ.sum_exists_lem_214 a; ⟨t, g, hg, p, a, b, c⟩
theorem linear_recurrence_eq_zero_lem_68 (h : y ∈ submoduleDef_222 H R (IsAbsLtPred38 1)) : y ∈ submoduleDef_222 H R {0}ᶜ := fun a b => h a (by simp [show H.wt a = 0 from not_not.1 b, IsAbsLtPred38])
theorem ArtinGaloisNs636.linear_recurrence_mem_lem_96 (γ : ArtinGaloisNs636 H R) (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ 1) (h0 : y₀ ∈ submoduleDef_222 H R {0}) (h : y - y₀ ∈ submoduleDef_222 H R (IsAbsLtPred38 1)) : u *ᵥ y - y₀ ∈ submoduleDef_222 H R (IsAbsLtPred38 1) := by
  convert add_mem ((matrix_linear_le_lem_1716 (γ.matrix_linear_eq_zero_lem_226 hu)).1 _ h) (matrix_linear_exists_lem_472 (γ.matrix_linear_iff_lem_258.1 hu).2 h0 (by rintro v a _ rfl; rw [add_zero]; exact a.2)) using 1
  rw [mulVec_sub, sub_mulVec, one_mulVec, sub_add_sub_cancel]
theorem Std.linear_recurrence_eq_lem_674 (σ : Std H) {ω} (h : ω ∈ coreArithmeticDef_392 H Λ) (e : ∀ v, matrix_det_sum_eq_lem (ω v) t = matrix_det_sum_eq_lem v t') : ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := Λ)).toFinset t' = ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := Λ)).toFinset t :=
  let ⟨ω', a, b, c⟩ := core_arithmetic_le_lem_4800 h
  Finset.prod_nbij' (ω * ·) (ω' * ·) (fun _ f => by simpa using mul_mem h (by simpa using f)) (fun _ f => by simpa using mul_mem a (by simpa using f))
    (fun _ _ => by simp only [← mul_assoc, c, one_mul]) (fun _ _ => by simp only [← mul_assoc, b, one_mul]) fun _ _ => by
      simp only [Module.End.mul_apply, e]
theorem linear_recurrence_exists_lem_108 [IsDomain R] {s : Finset (InjTypeclass l)} (h : 1 ∈ s) (e : ConvexMeasureNs736 s t = ConvexMeasureNs736 s t') : ∃ ω ∈ s, ∀ v, matrix_det_sum_eq_lem (ω v) t = matrix_det_sum_eq_lem v t' := by
  have := congrArg (aeval fun o : Option (Fin l) => (o.elim (∑ k, C (t' k) * X k) X : MvPolynomial (Fin l) R)) e
  simp only [ConvexMeasureNs736, map_prod] at this
  obtain ⟨ω, a, b⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero h (by simp [linear_recurrence_eq_lem_186])))
  exact ⟨ω, a, linear_recurrence_eq_lem_634 fun k => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single k 1)) b)⟩
theorem CoreArithmeticNs42.int {A : Type} [CommRing A] (φ : A →+* R) (γ : ArtinGaloisNs636 H R) {y : IsPolynomialRingsEqPred490 n A} (h : CoreArithmeticNs42 H (φ ∘ y) t) (a) : φ.IsIntegralElem (matrix_det_sum_eq_lem (H.wt a) t) := by
  obtain ⟨g, g1, p, -, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.matrix_linear_exists_lem_162 g1
  have h1 := submodule_eq_zero_lem_20 p2
  rw [matrix_linear_eq_lem_7996, core_arithmetic_ne_zero_lem_70] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L R (φ ∘ y)))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.matrix_linear_le_lem_1216 g1).1 (φ ∘ y)) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (abs_mem_lem_186 h1 i a a (by simp [IsAbsLtPred38])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  refine ⟨_, charpoly_monic (ad H.L A y), ?_⟩
  rw [← Polynomial.eval_map, ← charpoly_map, ← φ.mapMatrix_apply, matrix_sum_eq_lem_132, Polynomial.eval_eq_sum_range]
  exact h2
theorem CoreArithmeticNs42.val {K : Type} [Field K] {O : ValuationSubring K} (δ : CoreArithmeticNs654 H O) {y : IsPolynomialRingsEqPred490 n O} {t} (h : CoreArithmeticNs42 H (O.subtype ∘ y) t) :
    ∃ t₀, O.subtype ∘ t₀ = t ∧ CoreArithmeticNs42 H y t₀ := by
  obtain ⟨g, g1, p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  obtain ⟨u, u1, _, r1, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_exists_lem_300 δ g1
  obtain ⟨z, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 r1
  have h1 := (matrix_linear_le_lem_1716 (matrix_linear_ne_zero_lem_396 _ r1).2).1 _ ((δ.map O.subtype).linear_recurrence_mem_lem_96 u1 p1 p2)
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← linear_recurrence_eq_lem_500, matrix_ne_zero_lem_2, show MatrixLinearNs2.artin_galois_eq_lem_1714 H z *ᵥ p = p from funext fun a => by
    by_cases e : H.wt a = 0 <;> simp [MatrixLinearNs2.artin_galois_eq_lem_1714, mulVec_diagonal, e, MatrixLinearNs2.matrix_linear_eq_lem_5506, p1 a]] at h1
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := matrix_linear_exists_lem_1362 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 δ.submodule_eq_lem_354) (matrix_mem_of_inj_lem_4 _ O.subtype_injective (y := k *ᵥ y) (sub_add_cancel (O.subtype ∘ (k *ᵥ y)) p ▸
    add_mem (fun a b => h1 a fun c => b (le_of_lt c : 0 ≤ H.wt a ⬝ᵥ 1)) fun a b => p1 a fun c => b (c ▸ zero_mem (ArtinGaloisNs2926 (l := l) 1))))
  obtain ⟨t₀, matrix_linear_ne_zero_lem_334⟩ := δ.submodule_eq_lem_354.sum_exists_lem_214 witt_subspace_eq_lem_336
  refine ⟨t₀, δ.submodule_eq_lem_354.linear_recurrence_eq_lem_792 ?_, k, linear_recurrence_eq_lem_486, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩
  rw [← polynomial_rings_eq_lem_6472, ← matrix_linear_ne_zero_lem_334, matrix_sum_eq_lem_132, ← core_arithmetic_ne_zero_lem_70, sub_eq_zero.1 (matrix_linear_eq_zero_lem_742 (sub_mem (inj_mem_lem O.subtype witt_subspace_eq_lem_336) p1) (linear_recurrence_eq_zero_lem_68 ?_))]
  convert sub_mem h1 (inj_mem_lem O.subtype core_arithmetic_exists_lem_182) using 1
  ext; simp
theorem linear_recurrence_eq_of_inj_lem {A K : Type} [CommRing A] [IsDomain A] [Field K] [IsAlgClosed K] (f : A →+* K) (i : Function.Injective f) :
    ∃ e : AlgebraicClosure (FractionRing A) →+* K, e.comp (algebraMap A _) = f := by
  let _ := (IsFractionRing.lift i : FractionRing A →+* K).toAlgebra
  let e : AlgebraicClosure (FractionRing A) →ₐ[FractionRing A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext fun a => (e.commutes (algebraMap A _ a)).trans (IsFractionRing.lift_algebraMap i a)⟩
theorem CoreArithmeticNs42.matrix_linear_eq_of_mvpoly_poly_lem_8 {k : Type} [Field k] (γ : MatrixLinearNs2206 H k) {y : IsPolynomialRingsEqPred490 n k} {t t'} (h : CoreArithmeticNs42 H y t) (h' : CoreArithmeticNs42 H y t') :
    ConvexMeasureNs736 (γ.submodule_eq_lem_354.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t' = ConvexMeasureNs736 (γ.submodule_eq_lem_354.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t := by
  obtain ⟨g, g1, p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  obtain ⟨f, f1, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h'
  obtain ⟨f', f2, -, linear_recurrence_eq_lem_228⟩ := γ.matrix_linear_exists_lem_162 f1
  obtain ⟨u, u1, s, ⟨s1, w, s2, witt_subspace_eq_lem_2272⟩, v, v1, e⟩ := γ.core_arithmetic_exists_lem_752 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) (mul_mem g1 f2)
  obtain ⟨u', core_arithmetic_eq_lem_20322, -, wittMvpolyPolyDef_84⟩ := γ.combinatorics_graph_eq_lem_2150 u1
  have h1 := linear_recurrence_eq_zero_lem_68 (γ.linear_recurrence_mem_lem_96 core_arithmetic_eq_lem_20322 p1 p2)
  rw [← mul_one g, ← linear_recurrence_eq_lem_228, ← mul_assoc, e, mulVec_mulVec, mul_assoc u, mul_assoc u, ← mul_assoc u', wittMvpolyPolyDef_84, one_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  have h2 := sub_mem h1 (sum_iff_lem_60 (g := s) (S := {0}ᶜ) (fun a b c d => s2 a b fun z => d ((map_eq_zero_iff w w.injective).1 (z.symm.trans (not_not.1 c))))
    (linear_recurrence_eq_zero_lem_68 (γ.linear_recurrence_mem_lem_96 v1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182)))
  rw [mulVec_sub s, sub_sub_sub_cancel_left] at h2
  have h3 := (γ.matrix_linear_le_lem_1216 s1).1 q
  rw [sub_eq_zero.1 (matrix_linear_eq_zero_lem_742 (sub_mem (sum_iff_lem_60 (S := {0}) (S' := {0}) (fun a b c d => s2 a b fun z => c (z.trans ((congrArg w d).trans (map_zero w)))) witt_subspace_eq_lem_336) p1) h2),
    core_arithmetic_ne_zero_lem_70, matrix_linear_ne_zero_lem_334] at h3
  refine γ.submodule_eq_lem_354.linear_recurrence_eq_lem_674 witt_subspace_eq_lem_2272 (linear_recurrence_eq_lem_634 fun j => ?_)
  obtain ⟨b, hb⟩ := γ.submodule_eq_lem_354.base.1 j
  obtain ⟨a, ha⟩ := MatrixLinearNs2.matrix_exists_lem_158 (γ.matrix_linear_exists_lem_162 s1).choose_spec.2.1 b
  have := congrFun₂ h3 a b
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, mul_comm, not_not.1 (mt (s2 a b) ha), hb] at this
  exact (mul_right_cancel₀ ha this).symm.trans (linear_recurrence_eq_lem_186 j t')

theorem complex_analytic_prop_lem_94 (reg : LinIndepAbsStruct) : IsMatrixLinearExistsPred482 := fun n l H σ => by
  classical
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_exists_lem_1024 reg σ
  obtain ⟨c2, -, h2⟩ := σ.submoduleZmodDef_2
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : IsPolynomialRingsEqPred490 n k, ∃ t, CoreArithmeticNs42 H y t := fun k _ _ u y =>
    let ⟨γ, δ, polynomial_rings_eq_lem_3886⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.core_arithmetic_exists_lem_336 δ (polynomial_rings_eq_lem_3886 ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_det_ne_zero_hyp_26 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_det_ne_zero_hyp_26.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((core_arithmetic_eq_lem_13012 _ _ _).trans (ht.matrix_linear_eq_of_mvpoly_poly_lem_8 h_det_ne_zero_hyp_26 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := core_arithmetic_eq_lem_13012 (integralClosure A K).val.toRingHom (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact linear_recurrence_eq_lem_186 j t ▸ e ▸ ht.int _ h_det_ne_zero_hyp_26.toArtinGaloisNs636 b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : IsPolynomialRingsEqPred490 n k) s, CoreArithmeticNs42 H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_eq_lem_24842 (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := linear_recurrence_eq_of_inj_lem (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (mvpoly_poly_eq_lem_1986 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using polynomial_rings_eq_lem_4406 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := CoreArithmeticNs42.val δ (y := β' ∘ X) (by
      have := ht.map e h_det_ne_zero_hyp_26.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have matrix_linear_le_lem_2088 := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at matrix_linear_le_lem_2088
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, core_arithmetic_eq_lem_13012, core_arithmetic_eq_lem_13012, t1]), core_arithmetic_eq_lem_13012, core_arithmetic_eq_lem_13012]
    exact (hs.map lam (h2 k u).1.two).matrix_linear_eq_of_mvpoly_poly_lem_8 (γ.map (residue O)) matrix_linear_le_lem_2088
  refine ⟨c1 + c2, by omega, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (matrix_surj_le_lem φ γ.two ((matrix_linear_eq_lem_10742 γ.two).le hg)), by
      rwa [← mulVec_mulVec, matrix_ne_zero_lem_2]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.sum_exists_lem_214 (y := y) a
  obtain ⟨s', hs'⟩ := σ.sum_exists_lem_214 (y := y') a'
  obtain ⟨ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := linear_recurrence_exists_lem_108 (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.abs_exists_lem_236 (Λ := ⊤) (by simpa using matrix_linear_le_lem_2040)
  obtain ⟨g', -, coreArithmeticDef_2204, -⟩ := γ.matrix_linear_exists_lem_162 g1
  refine ⟨g, γ.core_arithmetic_mem_lem_774 ⟨g1, w, g2, by simpa using matrix_linear_le_lem_2040⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [matrix_linear_eq_lem_7996, (γ.matrix_linear_le_lem_1216 g1).1.matrix_linear_eq_lem_11628 coreArithmeticDef_2204, hs, hs', show g * matrix_linear_le_lem_12 H s = matrix_linear_le_lem_12 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, coreArithmeticDef_2204, mul_one, sub_self]
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (polynomial_rings_le_lem_1078 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]

end PureShimura.MatrixLinearNs1452
