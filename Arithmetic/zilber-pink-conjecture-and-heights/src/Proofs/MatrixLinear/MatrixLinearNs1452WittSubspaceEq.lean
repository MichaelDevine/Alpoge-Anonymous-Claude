import Proofs.MatrixLinear.MatrixLinearNs1452CoreArithmeticNs3006
import Proofs.PolynomialRings.EPolynomialRingsEqPart11
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing MvPolynomial PureShimura.E.PolynomialRingsNs2110
variable {Λ : ArtinGaloisFramesNs l} {k : Type} [Field k] {g g' θ θ' : CoreArithmeticNs1920 n k}

def ev (c : k →+* R) (P : CoreArithmeticNs1920 n R) : MvPolynomial (Fin n × Fin n) k →+* R := eval₂Hom c fun i => P i.1 i.2
theorem witt_subspace_eq_lem_746 {A : Type} [CommRing A] (φ : R →+* A) (c : k →+* R) (P : CoreArithmeticNs1920 n R) (f) : φ (ev c P f) = ev (φ.comp c) (φ.mapMatrix P) f :=
  map_eval₂Hom _ _ φ f
theorem ideal_eq_lem_354 (g : CoreArithmeticNs1920 n k) : (ev (.id k) g).mapMatrix (of fun i j => X (i, j)) = g := by ext; simp [ev]
theorem matrix_linear_eq_lem_2896 (g h : CoreArithmeticNs1920 n k) : (ev (.id k) g).mapMatrix ((C : k →+* _).mapMatrix h) = h := by ext; simp [ev]
theorem matrix_linear_exists_of_mvpoly_poly_lem_46 [IsAlgClosed k] {S : Submonoid (CoreArithmeticNs1920 n k)} (core_arithmetic_iff_lem_206 : S ≤ MatrixLinearNs2386 S) (𝔭 : Ideal (MvPolynomial (Fin n × Fin n) k)) [𝔭.IsPrime]
    (hS : ∀ A, A ∈ S ↔ ∀ f ∈ 𝔭, ev (.id k) A f = 0) {q : ℕ} (hq : 2 ≤ q) (e : θ * θ' = 1) (hF : ∀ g ∈ S, θ * g.map (· ^ q) * θ' ∈ S)
    (hg : g ∈ S) : ∃ h ∈ S, h * g = θ * h.map (· ^ q) * θ' := by
  let π := Ideal.Quotient.mkₐ k 𝔭
  let c := algebraMap k (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭)
  let x : CoreArithmeticNs1920 n (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) := of fun i j => π (X (i, j))
  have e1 : ∀ (χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k) (y : CoreArithmeticNs1920 n _) f, ev (.id k) (χ.toRingHom.mapMatrix y) f = χ (ev c y f) := fun χ y f =>
    ((witt_subspace_eq_lem_746 χ.toRingHom c y f).trans (by rw [show χ.toRingHom.comp c = .id k from RingHom.ext χ.commutes])).symm
  have pt : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x ∈ S := fun χ => (hS _).2 fun f hf => (e1 χ x f).trans
    ((congrArg χ ((DFunLike.congr_fun (aeval_unique π).symm f).trans (Ideal.Quotient.eq_zero_iff_mem.2 hf))).trans (map_zero χ))
  have hd : IsUnit x.det := by_contra fun e => by
    obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred⟩ := exists_max_ideal_of_mem_nonunits e
    obtain ⟨χ, hχ⟩ := mvpoly_poly_ne_zero_lem_8 (k := k) Q CoreArithmeticNs1878
    exact (isUnit_det_of_right_inverse (core_arithmetic_iff_lem_206 (pt χ)).choose_spec.2.1).ne_zero ((χ.toRingHom.map_det x).symm.trans ((hχ _).2 IsValProdExistsPred))
  obtain ⟨y, hy⟩ : ∃ y, x * y = c.mapMatrix θ * x.map (· ^ q) * c.mapMatrix θ' := ⟨_, mul_nonsing_inv_cancel_left x _ hd⟩
  have hχ : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x * χ.toRingHom.mapMatrix y = θ * (χ.toRingHom.mapMatrix x).map (· ^ q) * θ' := fun χ => by
    rw [← map_mul, hy, map_mul, map_mul]
    exact congrArg₂ _ (congrArg₂ _ (Matrix.ext fun _ _ => χ.commutes _) (Matrix.ext fun i j => map_pow χ _ _)) (Matrix.ext fun _ _ => χ.commutes _)
  let φ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => y i.1 i.2) fun f hf => by
    refine Ideal.mem_bot.1 ((IsJacobsonRing.out inferInstance Ideal.isRadical_bot).le (Ideal.mem_sInf.2 fun {Q} hQ => ?_))
    obtain ⟨χ, h1⟩ := mvpoly_poly_ne_zero_lem_8 (k := k) Q hQ.2
    obtain ⟨r, r1, -, r2⟩ := core_arithmetic_iff_lem_206 (pt χ)
    have := mul_mem r1 (hF _ (pt χ))
    rw [← hχ, ← mul_assoc, r2, one_mul] at this
    exact (h1 _).1 ((e1 χ y f).symm.trans ((hS _).1 this f hf))
  have hφ : ∀ i j, φ (x i j) = y i j := fun i j => aeval_X _ (i, j)
  have hx : x.map (· ^ q) = c.mapMatrix θ' * (x * (y * c.mapMatrix θ)) := by
    rw [← mul_assoc x, hy, mul_assoc, ← map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 e, map_one, one_mul, mul_one]
  have hi : φ.toRingHom.IsIntegral := fun z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k 𝔭 z
    induction f using MvPolynomial.induction_on with
    | C c => exact ((φ.commutes c).trans (π.commutes c).symm) ▸ φ.toRingHom.isIntegralElem_map
    | add f g hf hg => rw [map_add]; exact hf.add _ hg
    | mul_X f i hf =>
      rw [map_mul]
      refine hf.mul _ (polynomial_rings_prop_of_sum_lem_16 φ.toRingHom hq (fun j : Fin n × Fin n => x j.1 j.2)
        (fun a j => c (θ' j.1 a.1) * ∑ s, x a.2 s * c (θ s j.2)) (fun j => (congrFun₂ hx j.1 j.2).trans ?_) i)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, c, AlgHom.commutes,
        RingHom.mapMatrix_apply, map_apply, Finset.mul_sum _ _ (algebraMap k _ (θ' _ _)), ← Finset.mul_sum _ _ (x _ _)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_left_comm]
  let ψ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => g i.1 i.2) ((hS _).1 hg)
  obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred⟩ := @Ideal.exists_ideal_over_maximal_of_isIntegral _ _ _ _ φ.toRingHom.toAlgebra
    (@Algebra.IsIntegral.mk _ _ _ _ φ.toRingHom.toAlgebra hi) (RingHom.ker ψ)
    (RingHom.ker_isMaximal_of_surjective ψ fun c => ⟨_, ψ.commutes c⟩) ((polynomial_rings_eq_lem_2922 _ hi).le.trans bot_le)
  obtain ⟨χ, h1⟩ := mvpoly_poly_ne_zero_lem_8 (k := k) Q CoreArithmeticNs1878
  refine ⟨_, pt χ, (congrArg _ (Matrix.ext fun i j => Eq.symm ?_)).trans (hχ χ)⟩
  have h2 : χ (φ (x i j - algebraMap k _ (g i j))) = 0 := (h1 _).2 (IsValProdExistsPred.ge (RingHom.mem_ker.2 (by
    rw [map_sub, ψ.commutes, show ψ (x i j) = g i j from aeval_X _ (i, j)]
    exact sub_self _)))
  rwa [map_sub, map_sub, hφ, φ.commutes, χ.commutes, sub_eq_zero] at h2
theorem matrix_linear_exists_of_ideal_lem_12 {O M : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] [AddCommGroup M] [Module O M] [IsNoetherian O M]
    (φ : M →+ M) {q : ℕ} (hq : 2 ≤ q) (z : ∀ a ∈ maximalIdeal O, ∀ v : M, a • v = 0) (s : ∀ (a : O) v, φ (a • v) = a ^ q • φ v) (y : M) :
    ∃ v, v + y = φ v := by
  obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨fun r => Submodule.span O ((fun i => φ^[i] y) '' (Finset.range r : Set ℕ)),
    fun a b e => Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.range_mono e)))⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' O).1 ((hr _ r.le_succ).ge (Submodule.subset_span ⟨r, by simp, rfl⟩))
  let b : ℕ → Polynomial O := fun i => i.rec (-1) fun i p => (p + Polynomial.C (c i) * Polynomial.X) ^ q
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root ((b r - Polynomial.X).map (residue O)) fun e => by
    have := congrArg Polynomial.natDegree (sub_eq_iff_eq_add'.1 ((Polynomial.map_sub _).symm.trans (Polynomial.eq_C_of_degree_eq_zero e)))
    rw [Polynomial.map_X, Polynomial.natDegree_X_add_C] at this
    cases r with
    | zero => simp [b] at this
    | succ r =>
      rw [Polynomial.map_pow, Polynomial.natDegree_pow] at this
      have := Nat.eq_one_of_mul_eq_one_right this; omega
  obtain ⟨t, rfl⟩ := residue_surjective t
  have h1 := z _ ((residue_eq_zero_iff _).1 ((Polynomial.eval_map_apply _ _).symm.trans ht)) (φ^[r] y)
  have h2 := (Finset.sum_range_succ (fun i => (b i).eval t • φ^[i] y) r).symm.trans (Finset.sum_range_succ' _ r)
  rw [Polynomial.eval_sub, Polynomial.eval_X, sub_smul, sub_eq_zero] at h1
  refine ⟨∑ i ∈ Finset.range r, ((b i).eval t + t * c i) • φ^[i] y, ?_⟩
  rw [map_sum]
  simp only [s]
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hc, ← h1, h2]
  simp [b, Function.iterate_succ_apply', mul_comm t, -Function.iterate_succ]
theorem Std.polynomial_rings_eq_lem_2 (σ : Std H) {a} (h : 0 < H.wt a ⬝ᵥ 1) : 0 ≤ H.wt a :=
  (σ.base.2 a).resolve_right fun c => h.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
variable (γ : MatrixLinearNs2206 H k) (δ : CoreArithmeticNs654 H k) (μ : MatrixLinearNs556 H k)
include γ δ μ
theorem MatrixLinearNs2206.matrix_linear_mem_lem_2278 (hm : MatrixLinearNs2814 H.L θ) (e : θ * θ' = 1) (p : θ ∈ CoreArithmeticNs2718 H k Λ) (p' : θ ∈ CoreArithmeticNs2718 H k (Λ : Set _)ᶜ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ G H Λ ⊤ := by
  have e' := mul_eq_one_comm.1 e
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.matrix_linear_exists_lem_1282 μ (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) (hm.core_arithmetic_eq_lem_90 e) e' p p'
  obtain ⟨u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := γ.matrix_linear_exists_lem_162 (matrix_linear_le_lem_2096 u1)
  obtain ⟨v', v2, v3, matrix_linear_le_lem_1238⟩ := γ.matrix_linear_exists_lem_162 (matrix_linear_le_lem_2096 v1)
  have e1 := MatrixLinearNs2.matrix_linear_exists_lem_1462 (MatrixLinearNs2.matrix_linear_exists_lem_1462 wittMvpolyPolyDef_84 e') v3
  have e2 := mul_eq_one_comm.1 e1
  have abs_ne_zero_lem_140 : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ CoreArithmeticNs2718 H k Λ := fun a _ b => matrix_linear_exists_lem_472 (γ.matrix_linear_le_lem_1216 a).2 b (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ)
  have := mul_mem (mul_mem (matrix_linear_le_lem_2096 v1) (matrix_linear_mem_lem_2414 δ ((γ.matrix_linear_le_lem_1216 v2).1.mul (hm.mul (γ.matrix_linear_le_lem_1216 core_arithmetic_eq_lem_20322).1)) e2 (h.core_arithmetic_eq_lem_90 e1) (core_arithmetic_exists_lem_678 (h.core_arithmetic_eq_lem_90 e1) e2) (fun b f => by
    obtain ⟨a, ha⟩ := MatrixLinearNs2.matrix_exists_lem_158 e2 b
    exact not_not.1 (mt (h.core_arithmetic_eq_lem_90 e1 a b) ha) ▸ by_contra fun z => ha (polynomial_rings_iff_lem_564.1 (mul_mem (abs_ne_zero_lem_140 v2) (mul_mem p (abs_ne_zero_lem_140 core_arithmetic_eq_lem_20322))) a b z f))
    (mul_mem (mul_mem (matrix_linear_le_lem_2096 u1) hg) core_arithmetic_eq_lem_20322))) v2
  simpa only [mul_assoc, ← mul_assoc v v', ← mul_assoc u' u, v3, u4, one_mul, mul_one] using this
theorem MatrixLinearNs2206.matrix_linear_mem_lem_2818 (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (hs : g ∈ PolynomialRingsNs1658 H k Λ) (h1 : lead H 1 g ≠ 0) (h2 : ∀ j, lead H (Pi.single j 1) g ≠ 0) :
    g ∈ G H Λ ⊤ := by
  obtain ⟨u, u1, v, v1, m, m1, rfl, log_sum_prod_exists_lem⟩ := γ.matrix_linear_mem_of_mvpoly_poly_lem_134 hm e hs (matrix_linear_mem_lem_1974 e hs) h1.isUnit
  obtain ⟨m', abelian_heights_eq_lem_2914⟩ := m1.1.exists_right_inv
  have val_fld_1812 := mul_eq_one_comm.1 abelian_heights_eq_lem_2914
  have r := fun a b => MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) γ.submodule_eq_lem_354 a b trivial
  obtain ⟨w, h⟩ := γ.prod_eq_lem_2 μ m1.2 abelian_heights_eq_lem_2914 (polynomial_rings_iff_lem_564.2 fun a b p q => log_sum_prod_exists_lem a b (by simpa [show H.wt b = 0 from q] using r a p))
    (γ.core_arithmetic_eq_of_tendsto_lem (S' := {0}ᶜ) (MatrixLinearNs2814.core_arithmetic_eq_lem_90 m1.2 abelian_heights_eq_lem_2914) val_fld_1812 (by simp) (polynomial_rings_iff_lem_564.2 fun a b p q => log_sum_prod_exists_lem a b (Ne.symm (by simpa [show H.wt a = 0 from not_not.1 p] using r b q))))
  have q : ∀ j b, 0 ≤ H.wt b j → 0 ≤ w (H.wt b) j := fun j b f => by_contra fun t => h2 j (by
    rw [coeff_eq_zero_lem_26 (Or.inr (matrix_linear_le_lem_1716 (γ.matrix_linear_le_lem_968 (fun a _ c => show 0 ≤ H.wt a ⬝ᵥ Pi.single j 1 by simpa using γ.submodule_eq_lem_354.polynomial_rings_eq_lem_2 c.2 j) v1).2).2),
      coeff_eq_zero_lem_26 (Or.inl (matrix_linear_le_lem_1716 (γ.matrix_linear_le_lem_968 (fun a z c => show 0 ≤ H.wt a ⬝ᵥ -Pi.single j 1 by
        simpa using (γ.submodule_eq_lem_354.base.2 a).resolve_left (fun s => (MatrixLinearNs2.val_le_lem_114 s z).not_gt (by simpa using c.2)) j) u1).2).1),
      show lead H _ m = 0 from det_eq_zero_of_column_eq_zero ⟨b, by simpa using f⟩ fun a => h a b fun s => t (by simpa [s] using a.2),
      mul_zero, zero_mul])
  have d := (γ.submodule_eq_lem_354.matrix_eq_lem_1490 (core_arithmetic_exists_lem_678 h abelian_heights_eq_lem_2914) (core_arithmetic_exists_lem_678 (h.core_arithmetic_eq_lem_90 abelian_heights_eq_lem_2914) val_fld_1812) (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩; exact Finset.sum_nonneg fun j _ => by simpa using q j b (γ.submodule_eq_lem_354.polynomial_rings_eq_lem_2 f j))).2.2
  have abelianHeightsDef_260 : ∀ j, w (Pi.single j 1) = Pi.single j 1 := fun j => by
    obtain ⟨b, hb⟩ := γ.submodule_eq_lem_354.base.1 j
    obtain ⟨a, ha⟩ := γ.submodule_eq_lem_354.core_arithmetic_mem_lem_964 ⟨b, hb⟩
    have z : ∀ i, i ≠ j → w (Pi.single j 1) i = 0 := fun i f =>
      le_antisymm (by simpa [ha] using q i a (by simp [ha, f])) (hb ▸ q i b (by simp [hb, f]))
    have := d (Pi.single j 1)
    rw [dotProduct, Finset.sum_eq_single j (fun i _ f => by simp [z i f]) (by simp)] at this
    exact funext fun i => (em (i = j)).elim (fun f => by simpa [f] using this) fun f => by simp [z i f, f]
  refine mul_mem (mul_mem (matrix_linear_le_lem_2096 u1) (matrix_linear_ne_zero_lem_222 (δ.tor m1.2 abelian_heights_eq_lem_2914 (fun a b f => h a b fun s => f (sub_eq_zero.2 (s.trans ?_))) fun _ => trivial))) (matrix_linear_le_lem_2096 v1)
  rw [pi_eq_sum_univ' (H.wt b), map_sum]
  simp only [map_zsmul, abelianHeightsDef_260]
theorem MatrixLinearNs2206.submodule_mem_lem_6 (h : ∀ f, (∀ a ∈ G H Λ ⊤, ev (.id k) a f = 0) → ev (.id k) g f = 0) : g ∈ G H Λ ⊤ := by
  have z : ∀ {M}, (∀ a ∈ G H Λ ⊤, (ev (.id k) a).mapMatrix M = (0 : CoreArithmeticNs1920 n k)) → (ev (.id k) g).mapMatrix M = 0 := fun a =>
    Matrix.ext fun p q => h _ fun b c => congrFun₂ (a b c) p q
  have hm : MatrixLinearNs2814 H.L g := polynomial_rings_prop_lem_102 fun i => sub_eq_zero.1 (by
    rw [← ideal_eq_lem_354 g, ← matrix_eq_lem_306]; exact z fun a b => by rw [matrix_eq_lem_306, ideal_eq_lem_354, (γ.matrix_linear_le_lem_1216 b).1, sub_self])
  have hs : g ∈ PolynomialRingsNs1658 H k Λ := fun p q c => by simpa [ev] using h (X (p, q)) fun a b => by simpa [ev] using (γ.matrix_linear_le_lem_1216 b).2 p q c
  obtain ⟨g', e⟩ : ∃ g', g' * g = 1 := ((isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one g.det (sub_eq_zero.1 (by
    have := h ((of fun i j => X (i, j)).det * (of fun i j => X (i, j)).det - 1)
    simp only [map_sub, map_mul, map_one, RingHom.map_det, ideal_eq_lem_354] at this
    refine this fun a b => sub_eq_zero.2 (γ.matrix_linear_mem_lem_2370.mul_right_cancel ?_)
    rw [one_mul, mul_right_comm, ← det_transpose a, ← det_mul, det_transpose, ← det_mul, (γ.matrix_linear_le_lem_1216 b).1.matrix_linear_mem_lem_2370 (γ.matrix_linear_exists_lem_162 b).choose_spec.2.1])))).exists_left_inv
  have e' := mul_eq_one_comm.1 e
  have := mt (h (lead H 1 ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j)) *
    ∏ j, lead H (Pi.single j 1) ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j))))
  simp only [map_mul, map_prod, polynomial_rings_prop_of_mvpoly_poly_lem_858, ideal_eq_lem_354, matrix_linear_eq_lem_2896, e, mvpoly_poly_le_lem_306, not_forall] at this
  obtain ⟨a, a1, a2⟩ := this (by simp)
  obtain ⟨a', a3, polynomial_rings_le_lem_1128, -⟩ := γ.matrix_linear_exists_lem_162 a1
  obtain ⟨r, r1, r2, -⟩ := γ.matrix_linear_exists_lem_162 (γ.matrix_linear_mem_lem_2818 δ μ ((hm.core_arithmetic_eq_lem_90 e').mul (γ.matrix_linear_le_lem_1216 a1).1) (MatrixLinearNs2.matrix_linear_exists_lem_1462 e polynomial_rings_le_lem_1128) (matrix_abs_lt_lem_56 (matrix_linear_mem_lem_1974 e' hs) (γ.matrix_linear_le_lem_1216 a1).2 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ))
    (left_ne_zero_of_mul a2) fun j => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul a2) j (Finset.mem_univ j))
  exact right_inv_eq_right_inv (mul_assoc g' a r ▸ r2) e ▸ mul_mem a1 r1
omit δ μ in
theorem MatrixLinearNs2206.prime_eventually_lem [IsAlgClosed k] : (⨅ a ∈ G H Λ (⊤ : Subring k), RingHom.ker (ev (.id k) a)).IsPrime := by
  refine ⟨fun e => RingHom.ker_ne_top _ (top_le_iff.1 (e.ge.trans (iInf₂_le 1 (one_mem _)))), fun {f f'} h => by_contra fun z => ?_⟩
  simp only [Ideal.mem_iInf, RingHom.mem_ker, not_or, not_forall] at h z
  obtain ⟨⟨a, a1, a2⟩, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := z
  obtain ⟨a', a3, -, polynomial_rings_le_lem_1128⟩ := γ.matrix_linear_exists_lem_162 a1
  obtain ⟨F, _, ι, O, B, j, c, s, -, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := tot_deg_exists_lem k
  obtain ⟨p, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_exists_lem_2 c (PowerSeries.constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [core_arithmetic_ne_zero_lem_70]) matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 γ.two (mul_mem mvpoly_poly_eq_lem_1986 a3)
  have i := IsFractionRing.injective B (FractionRing B)
  have n0 : ev ((algebraMap B (FractionRing B)).comp c) ((algebraMap B _).mapMatrix (p * c.mapMatrix a)) (f * f') ≠ 0 := by
    rw [← witt_subspace_eq_lem_746, map_ne_zero_iff _ i, map_mul]
    refine mul_ne_zero (fun z => a2 ?_) fun z => polynomial_rings_eq_lem_4406 ((((residue O).comp j).comp c).injective ?_)
    · have := congrArg (PowerSeries.constantCoeff.comp B.subtype) z
      rwa [witt_subspace_eq_lem_746, map_mul, core_arithmetic_exists_lem_182, one_mul, complexAnalyticDef_6, RingHom.comp_assoc, p2, PowerSeries.constantCoeff_comp_C, map_zero] at this
    · have := congrArg ((residue O).comp j) z
      rw [witt_subspace_eq_lem_746, map_mul, matrix_linear_ne_zero_lem_334, complexAnalyticDef_6, ← map_mul, mul_assoc, polynomial_rings_le_lem_1128, mul_one, map_zero] at this
      rwa [witt_subspace_eq_lem_746, map_zero]
  obtain ⟨w, hw⟩ := n0.isUnit.exists_right_inv
  obtain ⟨A, c', χ, e1, e2, abelianHeightsDef_260, g, g1, g2⟩ := spec ((algebraMap B (FractionRing B)).comp c) γ.two
    (matrix_surj_le_lem (algebraMap B _) (γ.map c).two (mul_mem witt_subspace_eq_lem_336 (matrix_surj_le_lem c γ.two a1))) w
  rw [g2, ← e1, ← witt_subspace_eq_lem_746] at hw
  have := congrArg χ (Subtype.ext hw : ev c' g (f * f') * ⟨w, abelianHeightsDef_260⟩ = 1)
  rw [map_mul χ, witt_subspace_eq_lem_746, e2, h _ (matrix_surj_le_lem χ (γ.map c').two g1), zero_mul, map_one] at this
  exact zero_ne_one this
omit γ δ μ
theorem schemes_curves_eq_lem_3002 : IsIdealIffPred6 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.submoduleZmodDef_2
  obtain ⟨c2, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_614 (H := H)
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut matrixLinearDef_486 g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have abs_ne_zero_lem_140 : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ CoreArithmeticNs2718 H A Λ ∧ φ.mapMatrix θ ∈ CoreArithmeticNs2718 H A (Λ : Set _)ᶜ := fun φ =>
    ⟨polynomial_rings_iff_lem_564.2 fun a b p q => (congrArg φ (by_contra fun z => p ((matrixLinearDef_486 a b z).2 q))).trans (map_zero φ),
      polynomial_rings_iff_lem_564.2 fun a b p q => (congrArg φ (by_contra fun z => q ((matrixLinearDef_486 a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : CoreArithmeticNs1920 n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.prime_eventually_lem (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := matrix_linear_exists_of_mvpoly_poly_lem_46 γ'.matrix_linear_exists_lem_162 (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.submodule_mem_lem_6 (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := matrix_exists_lem_8 (residue O) γ.two residue_surjective b
      exact γ'.matrix_linear_mem_lem_2278 (δ.map (residue O)) μ (matrix_eq_lem_2416 (residue O) aut.2) e1 (abs_ne_zero_lem_140 (residue O)).1 (abs_ne_zero_lem_140 (residue O)).2
        (by rw [fr]; exact matrix_surj_le_lem _ γ.two (matrix_surj_le_lem τ γ.two c))) (matrix_surj_le_lem (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := matrix_exists_lem_8 (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.matrix_linear_prop_of_ideal_matrix_lem δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (abs_ne_zero_lem_140 (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ witt_subspace_eq_lem_3180 y core_arithmetic_le_lem_1694 _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (IsSubmoduleMemPred14 H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (IsSubmoduleMemPred14 H Λ J).restrictScalars O →+ (IsSubmoduleMemPred14 H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, sum_eq_zero_lem_214 ρ witt_subspace_eq_lem_3180 (abs_ne_zero_lem_140 (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_of_ideal_lem_12 f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, core_arithmetic_le_lem_1694⟩
      exact ⟨v, v.2, (congrArg Subtype.val core_arithmetic_eq_lem_15176).trans (hf v)⟩) a3 (ideal_matrix_prime_iff_lem_2.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩

end PureShimura.MatrixLinearNs1452
