import Proofs.Polynomial.PolyMatrixDetEq64
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem10
import Proofs.Polynomial.PolyMatrixIdeal3
import Proofs.Matrix.MatrixLinearMapRingHomIff3
import Proofs.Polynomial.PolyRingHomAlgHom22
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.X
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_10430 Eqv aux_sym_3395 aux_decl_38)
open AuxNs465 (AuxNs231 aux_lem_17201)
variable {n m r : ℕ} {L : MatrixSumStruct n} {O : Subring ℂ}

theorem aux_sym_261 {ι κ R : Type} {A B : Matrix ι κ R} (h : A = B) (i j) : A i j = B i j := h ▸ rfl
theorem complex_eq_lem_441 (x : aux_sym_3583 n ℚ) : aux_sym_135 (aux_sym_8218 x) = Rat.castHom ℂ ∘ x := funext fun _ => Complex.ofReal_ratCast _
theorem aux_sym_192 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : aux_sym_3583 n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem aux_decl_282 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : aux_sym_3583 n R) : ad L S (f ∘ x) = (ad L R x).map f :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem eq_of_ring_hom_lem_180 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {L' : MatrixSumStruct m} {A : Matrix (Fin m) (Fin n) R}
    (h : ∀ x, A * ad L R x = ad L' R (A *ᵥ x) * A) (x) : A.map f * ad L S x = ad L' S (A.map f *ᵥ x) * A.map f := by
  rw [pi_eq_sum_univ' x]
  simp only [sum_eq_of_finset_lem_161, aux_sym_8511, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show Pi.single i 1 = f ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply], aux_sym_192, aux_decl_282, aux_decl_282, ← Matrix.map_mul, h, Matrix.map_mul]
theorem aux_decl_497 {R : Type} [CommRing R] {z : aux_sym_5046 n ℤ} (h : ∀ x, z * ad L ℤ x = ad L ℤ x * z) (x) : Commute (z.map (Int.cast : ℤ → R)) (ad L R x) :=
  .sum_right _ _ _ fun i _ => (Commute.map (show z * L.c i = L.c i * z by simpa [ad, Pi.single_apply, show (Int.cast : ℤ → ℤ) = id from rfl] using h (Pi.single i 1))
    (Int.castRingHom R).mapMatrix).smul_right _
theorem complex_mem_lem_67 {x : aux_sym_3583 n ℂ} (h : ∀ i, x i ∈ O) : ad L ℂ x ∈ O.matrix := sum_mem fun i _ => aux_sym_10448 (h i) fun _ _ => intCast_mem O _
theorem mem_of_matrix_lem_42 {ι κ μ : Type} [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (h : ∀ i j, A i j ∈ O) (k : ∀ i j, B i j ∈ O) (i j) :
    (A * B) i j ∈ O := mul_apply (M := A) ▸ sum_mem fun _ _ => mul_mem (h _ _) (k _ _)
theorem co {ι : Type} (e : Module.Basis ι ℂ (aux_sym_3583 n ℂ)) {A : aux_sym_5046 n ℂ} {l : ι → ℂ} (h : ∀ i, A *ᵥ e i = l i • e i) {v k} (q : A *ᵥ v = k • v)
    {i} (z : l i ≠ k) : e.repr v i = 0 := by
  classical
  have : e.repr (A *ᵥ v) i = l i * e.repr v i := DFunLike.congr_fun (e.ext (f₁ := e.coord i ∘ₗ A.mulVecLin) (f₂ := l i • e.coord i)
    fun j => by by_cases c : j = i <;> simp [h, c, Finsupp.single_apply]) v
  rw [q, map_smul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left z.symm
theorem aux_sym_9569 {A : Type} [Ring A] [Algebra ℚ A] {x w : A} (h : IsIntegral ℤ x) {d : ℕ} (z : 0 < d) (c : Commute w ((1 + 3 * x) ^ d)) :
    Commute w (1 + 3 * x) := by
  obtain ⟨p, q, e⟩ := h
  haveI := (AdjoinRoot.powerBasis' (q.map (algebraMap ℤ ℚ))).finite
  let φ : AdjoinRoot (p.map (algebraMap ℤ ℚ)) →ₐ[ℚ] A := Ideal.Quotient.liftₐ _ (Polynomial.aeval x) fun f k => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 k
    rw [map_mul, Polynomial.aeval_map_algebraMap, show Polynomial.aeval x p = 0 from e, zero_mul]
  have k : φ (1 + 3 * .root _) = 1 + 3 * x := by
    rw [map_add, map_mul, map_one, map_ofNat, show φ (.root _) = x from Polynomial.aeval_X (R := ℚ) x]
  have := Subalgebra.mem_map.2 ⟨_, aux_sym_2962.AuxNs5166.aux_lem_16176 d z _ ⟨p, q, (Polynomial.aeval_map_algebraMap ℚ _ p).symm.trans
    ((AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self)⟩ (fun s => by rw [AdjoinRoot.adjoinRoot_eq_top]; trivial) _, k⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, map_pow, k] at this
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute this c
theorem den {ι : Type} [Fintype ι] {x : ι → ℂ} (h : ∀ i, x i ∈ aux_sym_4014) : ∃ (K : aux_sym_6424) (N : ℕ), FiniteDimensional ℚ K ∧ 0 < N ∧
    ∀ i, x i ∈ K ∧ IsIntegral ℤ (N * x i) := by
  classical
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := .range x) (by rintro _ ⟨i, rfl⟩; exact h i)
  have m := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (f := x) i)
  obtain ⟨y, z, k⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun i => (⟨_, m i⟩ : IntermediateField.adjoin ℚ (.range x)))
  refine ⟨_, y.natAbs ^ 2, this, pow_pos (Int.natAbs_pos.2 z) 2, fun i => ⟨m i, ?_⟩⟩
  rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, sq, Int.cast_mul, mul_assoc]
  exact (isIntegral_intCast y).mul (by simpa using map_isIntegral_int (IntermediateField.val _) (k _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
theorem aux_iff_lem_1594 (z : r ≠ 0) {x : ℂ} : x ∈ AuxNs231 ℂ r ↔ ∀ V : ValuationSubring ℂ, (r : ℂ)⁻¹ ∈ V → x ∈ V := by
  have z' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨fun ⟨k, h⟩ V i => by simpa [z] using mul_mem (pow_mem i k) (AuxNs465.aux_lem_7563 V h), fun h => ?_⟩
  letI := (IsLocalization.Away.lift (S := Localization.Away (r : ℤ)) (r : ℤ) (g := algebraMap ℤ ℂ) (by simpa using z)).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Localization.Away (r : ℤ)) (A := ℂ) (RingHom.ext_int _ _)
  obtain ⟨⟨_, k, rfl⟩, q⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (.powers (r : ℤ)) x
    (AuxNs462.T.aux_lem_19363 (R := Localization.Away (r : ℤ)) fun V i => h V (by
      have := congrArg (algebraMap _ ℂ) (IsLocalization.Away.mul_invSelf (S := Localization.Away (r : ℤ)) (r : ℤ))
      rw [map_mul, map_one, eq_intCast, map_intCast, Int.cast_natCast] at this
      exact eq_inv_of_mul_eq_one_right this ▸ i _))
  exact ⟨k, by simpa [Submonoid.smul_def] using q⟩
theorem complex_mem_lem_76 {D : AuxStruct54} {j α} (h : aux_sym_10430 D D (r ^ j) α) (i k) : aux_decl_38 α i k ∈ AuxNs231 ℂ r := let ⟨_, _, _, _, q⟩ := h.2.2; ⟨j, by
  convert isIntegral_intCast (B := ℂ) (((r ^ j : ℕ) * α i k).num) using 1
  rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (q i k).1]; simp⟩
theorem ne_zero_of_complex_lem_65 (V : ValuationSubring ℂ) {N : ℕ} {a b c d : ℂ} (e : a * d - b * c = 1) (h : ∀ i j, N ^ 2 * aux_sym_998 a b c d i j ∈ V) :
    N * a ∈ V ∧ N * b ∈ V ∧ N * c ∈ V ∧ N * d ∈ V ∧ (a ≠ 0 ∧ N / a ∈ V ∨ c ≠ 0 ∧ N / c ∈ V) := by
  have s : ∀ x : ℂ, N ^ 2 * x ^ 2 ∈ V → N * x ∈ V := fun x q => (V.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1
    (by rwa [← map_pow, mul_pow, V.valuation_le_one_iff]))
  have p := s b (by simpa [aux_sym_998] using h 0 2)
  have q := s d (h 2 2)
  refine ⟨s a (h 0 0), p, s c (by simpa [aux_sym_998] using h 2 0), q, (le_total (V.valuation c) (V.valuation a)).imp (fun l => ?_) fun l => ?_⟩ <;>
    obtain ⟨t, rfl⟩ := (V.valuation_le_iff _ _).1 l
  · have z : a ≠ 0 := fun z => by simp [z] at e
    exact ⟨z, by convert sub_mem q (mul_mem p t.2) using 1; field_simp; linear_combination -N * e⟩
  · have z : c ≠ 0 := fun z => by simp [z] at e
    exact ⟨z, by convert sub_mem (mul_mem q t.2) p using 1; field_simp; linear_combination -N * e⟩

variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} (ρ : aux_sym_9152 D 𝔱)
abbrev aux_sym_1733 : aux_sym_5046 D.n ℂ := ρ.ω.map Int.cast
structure aux_sym_4952 where
  P : Fin ρ.r → Matrix (Fin D.n) (Fin 3) ℂ
  Q : Fin ρ.r → Matrix (Fin 3) (Fin D.n) ℂ
  alg : ∀ σ i j, P σ i j ∈ aux_sym_4014 ∧ Q σ j i ∈ aux_sym_4014
  aux_sym_9366 : ∑ σ, P σ * Q σ = 1
  qp : ∀ σ τ, Q σ * P τ = if σ = τ then 1 else 0
  aux_sym_1028 : ∀ σ τ x, ad D.L ℂ (P σ *ᵥ x) * P τ = if σ = τ then P τ * aux_decl_396 x else 0
  om : ∀ σ, aux_sym_1733 ρ * P σ = ρ.a σ • P σ
  tor : ∀ σ, (P σ).col 1 ∈ aux_sym_13 𝔱
theorem aux_lem_16391 : Nonempty (aux_sym_4952 ρ) := by
  have o := ρ.aux_sym_5619.2.2
  have c : ∀ x j, aux_sym_1733 ρ *ᵥ ad D.L ℂ x *ᵥ ρ.e j = ρ.a j.1 • ad D.L ℂ x *ᵥ ρ.e j := fun x j => by
    rw [mulVec_mulVec, (aux_decl_497 ρ.aux_sym_5619.2.1 x).eq, ← mulVec_mulVec, o, mulVec_smul]
  have c0 : ∀ i j, i.1 ≠ j.1 → ad D.L ℂ (ρ.e i) *ᵥ ρ.e j = 0 := fun i j z => by
    have := c (ρ.e j) i
    rw [aux_eq_lem_10312, mulVec_neg, smul_neg, neg_inj, c, ← sub_eq_zero, ← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left fun q => z (ρ.aux_sym_5619.1 (sub_eq_zero.1 q)).symm
  have aux_sym_6643 : ∀ σ, ad D.L ℂ (ρ.e (σ, 1)) *ᵥ ρ.e (σ, 0) = ρ.e (σ, 0) := fun σ => by simp [ρ.wt]
  have aux_sym_2416 : ∀ σ, ad D.L ℂ (ρ.e (σ, 1)) *ᵥ ρ.e (σ, 2) = -ρ.e (σ, 2) := fun σ => by simp [ρ.wt]; module
  have al : ∀ i j, ρ.e i j ∈ aux_sym_4014 := fun i j => mem_algebraicClosure_iff.2 (ρ.alg i j)
  choose μ μ1 aux_sym_3731 μ2 using fun σ => show ∃ μ ∈ aux_sym_4014, μ ≠ 0 ∧ ad D.L ℂ (ρ.e (σ, 0)) *ᵥ ρ.e (σ, 2) = μ • ρ.e (σ, 1) by
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, ad D.L ℂ (ρ.e (σ, 0)) *ᵥ ρ.e (σ, 2) = μ • ρ.e (σ, 1) := ⟨ρ.e.repr _ (σ, 1), ρ.e.ext_elem fun ⟨τ, i⟩ => by
      obtain rfl | z := eq_or_ne τ σ
      · obtain rfl | z := eq_or_ne i 1
        · simp; rfl
        rw [co ρ.e (ρ.wt τ) (k := 0) (by rw [aux_sym_211, aux_sym_6643, aux_sym_2416, mulVec_neg, add_neg_cancel, zero_smul]) (by
          fin_cases i <;> simp at z ⊢; norm_num)]
        simp [z]
      · rw [co ρ.e o (c _ _) (ρ.aux_sym_5619.1.ne z)]; simp [z]⟩
    obtain ⟨k, z⟩ := Function.ne_iff.1 (ρ.e.ne_zero (σ, 1))
    refine ⟨μ, (eq_div_iff z).2 (congrFun q k).symm ▸ div_mem (sum_mem (t := .univ) fun j _ => aux_sym_4014.mul_mem (complex_mem_lem_67 (L := D.L) (O := aux_sym_4014.toSubring)
      (al (σ, 0)) k j) (al (σ, 2) j))
      (al _ k), fun m => ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun y => ?_)), q⟩
    rw [dotProduct_comm, aux_eq_lem_3627, ← ρ.e.sum_repr y, mulVec_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun ⟨τ, i⟩ _ => ?_
    rw [mulVec_smul, dotProduct_smul, ← aux_sym_6643, aux_eq_lem_10312, neg_dotProduct, aux_eq_lem_8861, neg_neg]
    obtain rfl | z := eq_or_ne σ τ
    · fin_cases i
      · simp [aux_sym_6513]
      · simp [aux_eq_lem_10312 (ρ.e (σ, 0)), mulVec_neg, ← aux_eq_lem_8861, aux_sym_6513, -neg_eq_zero, -mulVec_mulVec]
      · simp [q, m]
    · simp [c0 (σ, 0) (τ, i) z]
  obtain ⟨e, s, he, s0, s1, s2, aux_sym_7098⟩ : ∃ (e : Module.Basis (Fin ρ.r × Fin 3) ℂ _) (s : _ → ℂ), (∀ i, e i = s i • ρ.e i) ∧ (∀ σ, s (σ, 0) = 1) ∧
      (∀ σ, s (σ, 1) = 1) ∧ (∀ σ, s (σ, 2) * μ σ = 2) ∧ ∀ i, s i ∈ aux_sym_4014 := ⟨_, fun i => if i.2 = 2 then 2 / μ i.1 else 1,
    Module.Basis.isUnitSMul_apply fun i => by split_ifs <;> simp [aux_sym_3731], by simp, by simp, by simp [aux_sym_3731], fun i => by
      dsimp only; split_ifs; exacts [div_mem (ofNat_mem _ 2) (μ1 _), one_mem _]⟩
  have b := (Pi.basisFun ℂ _).toMatrix_mul_toMatrix_flip e
  have b' := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have hb : ∀ i j, (Pi.basisFun ℂ _).toMatrix e i j = e j i := fun _ _ => rfl
  generalize (Pi.basisFun ℂ _).toMatrix e = B, e.toMatrix (Pi.basisFun ℂ _) = C at b b' hb
  have aux_sym_9084 : ∀ i j, B i j ∈ aux_sym_4014 := fun i j => by rw [hb, he]; exact mul_mem (aux_sym_7098 _) (al _ _)
  obtain ⟨π, p⟩ := (Algebra.linearMap aux_sym_4014 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have : B * C.map (fun x => (π x).1) = 1 := Matrix.ext fun i j => by
    have := congrArg (fun x => (π x).1) (show ∑ k, (⟨_, aux_sym_9084 i k⟩ : aux_sym_4014) • C k j = algebraMap aux_sym_4014 ℂ ((1 : aux_sym_5046 _ aux_sym_4014) i j) from
      (aux_sym_261 b i j).trans (by simp [one_apply, apply_ite]))
    simp only [show ∀ x : aux_sym_4014, π (algebraMap aux_sym_4014 ℂ x) = x from LinearMap.congr_fun p] at this
    simpa [mul_apply, one_apply, apply_ite Subtype.val] using this
  replace this : C = C.map fun x => (π x).1 := by simpa [← Matrix.mul_assoc, b'] using congrArg (C * ·) this.symm
  have v : ∀ σ x, B.submatrix id (σ, ·) *ᵥ x = ∑ j, x j • e (σ, j) := fun σ x => funext fun i => by
    simp [mulVec, dotProduct, hb, mul_comm]
  refine ⟨fun σ => B.submatrix id (σ, ·), fun σ => C.submatrix (σ, ·) id, fun σ i j => ⟨aux_sym_9084 _ _, Set.mem_of_eq_of_mem (aux_sym_261 this _ _) (π _).2⟩,
    Matrix.ext fun i j => ?_, fun σ τ => Matrix.ext fun i j => (aux_sym_261 b' (σ, i) (τ, j)).trans ?_, fun σ τ x => mulVec_injective
      (funext fun y => ?_), fun σ => mulVec_injective (funext fun y => ?_), fun σ => ?_⟩
  · simp [← b, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]
  · split_ifs with q <;> simp [q, one_apply]
  · rw [← mulVec_mulVec, v, v]
    split_ifs with q
    · subst q
      simp only [← mulVec_mulVec, v, eq_of_complex_lem_788, Fin.sum_univ_three, he, s0, s1, one_smul, aux_sym_5935, aux_sym_8511, add_mulVec, mulVec_add, smul_mulVec,
        mulVec_smul, aux_sym_6513, aux_eq_lem_10312 (ρ.e (σ, 0)) (ρ.e (σ, 1)), aux_eq_lem_10312 (ρ.e (σ, 2)) (ρ.e (σ, 1)), aux_eq_lem_10312 (ρ.e (σ, 2)) (ρ.e (σ, 0)), aux_sym_6643, aux_sym_2416, μ2]
      simp only [cons_val, cons_val_zero, cons_val_one, ← s2 σ]
      module
    · simp [sum_eq_of_finset_lem_161, aux_sym_8511, he, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, c0 (σ, _) (τ, _) q]
  · rw [← mulVec_mulVec]; simp [v, smul_mulVec, mulVec_sum, mulVec_smul, he, o, Finset.smul_sum, smul_comm (ρ.a σ)]
  · convert ρ.tor σ using 1
    exact funext fun i => by simp [hb, he, s1]

namespace aux_sym_4952
variable {ρ} (t : aux_sym_4952 ρ) {z : aux_sym_5046 D.n ℂ}
theorem ext {ι : Type} {A B : Matrix ι (Fin D.n) ℂ} (h : ∀ σ, A * t.P σ = B * t.P σ) : A = B := by
  rw [← A.mul_one, ← B.mul_one, ← t.aux_sym_9366]; simp only [Matrix.mul_sum, ← Matrix.mul_assoc, h]
theorem aux_sym_1323 (σ) : t.Q σ * t.P σ = 1 := (t.qp σ σ).trans (if_pos rfl)
theorem aux_sym_7739 (h : Commute (aux_sym_1733 ρ) z) (σ) : z * t.P σ = t.P σ * (t.Q σ * z * t.P σ) := by
  rw [← (z * t.P σ).one_mul, ← t.aux_sym_9366, Matrix.sum_mul, Finset.sum_eq_single σ (fun τ _ q => ?_) (by simp)]
  · simp only [Matrix.mul_assoc]
  have : t.Q τ * aux_sym_1733 ρ = ρ.a τ • t.Q τ := t.ext fun υ => by
    rw [Matrix.mul_assoc, t.om, Matrix.mul_smul, Matrix.smul_mul, t.qp]; split_ifs with c <;> simp [c]
  have : (ρ.a τ - ρ.a σ) • (t.Q τ * (z * t.P σ)) = 0 := by
    rw [sub_smul, ← Matrix.smul_mul, ← this, Matrix.mul_assoc, ← Matrix.mul_assoc _ z, h.eq, Matrix.mul_assoc z, t.om]; simp
  rw [Matrix.mul_assoc, (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (ρ.aux_sym_5619.1.ne q)), Matrix.mul_zero]
theorem inj {σ} {ι : Type} {A B : Matrix (Fin 3) ι ℂ} (h : t.P σ * A = t.P σ * B) : A = B := by
  simpa [← Matrix.mul_assoc, t.aux_sym_1323] using congrArg (t.Q σ * ·) h
theorem aux_sym_5619 (h : ∀ x, Commute z (ad D.L ℂ x)) (σ) : ∃ l : ℂ, z * t.P σ = l • t.P σ := by
  have c : Commute (aux_sym_1733 ρ) z := aux_sym_2962.AuxNs4467.aux_sym_9224.aux_lem_290 (fun x => (aux_decl_497 ρ.aux_sym_5619.2.1 x).symm) fun x => (h x).symm
  have b := t.aux_sym_7739 c σ
  generalize t.Q σ * z * t.P σ = M at b
  have q := fun k => aux_sym_261 (show M * aux_decl_396 (Pi.single k 1) = aux_decl_396 (Pi.single k 1) * M from t.inj (σ := σ) (by
    simp only [← Matrix.mul_assoc, ← b, ← (t.aux_sym_1028 σ σ _).trans (if_pos rfl)]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← (t.aux_sym_1028 σ σ _).trans (if_pos rfl), ← Matrix.mul_assoc, (h _).eq, Matrix.mul_assoc]))
  have a := And.intro (q 1) (q 0)
  simp [aux_decl_396, mul_apply, Fin.sum_univ_three, Fin.forall_fin_succ, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at a
  refine ⟨M 0 0, b.trans ((congrArg _ (?_ : M = M 0 0 • 1)).trans (by simp))⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind
include t in
theorem aux_sym_1126 (p : r.Prime) (q : r ≠ 3) {d α} (h : aux_sym_10430 D D d α) (e : Eqv r 3 α 1) : Commute (aux_sym_1733 ρ) (aux_decl_38 α) := by
  obtain ⟨-, a, β, -, b, b', -⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : (aux_sym_5046 D.n ℂ)ˣ, u = aux_decl_38 α := ⟨Units.map (Rat.castHom ℂ).mapMatrix.toMonoidHom ⟨α, β, b', b⟩, rfl⟩
  have a : ∀ k : ℕ, aux_sym_10576 D.L (u ^ k).1 := fun k => Nat.rec (fun x => by simp) (fun k i => pow_succ u k ▸ i.mul (hu ▸ aux_lem_17201 (Rat.castHom ℂ) a.1)) k
  obtain ⟨i, j, l, c⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (u ^ k).1 * aux_sym_1733 ρ * (u ^ k)⁻¹.1) (fun k => by
    intro σ
    obtain ⟨l, c⟩ := t.aux_sym_5619 (z := (u ^ k).1 * aux_sym_1733 ρ * (u ^ k)⁻¹.1) (fun x => by
      have := (a k).aux_eq_lem_13733 (u ^ k).mul_inv ((u ^ k)⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
      rw [this]
      exact (aux_decl_497 ρ.aux_sym_5619.2.1 _).map (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (u ^ k)))) σ
    refine ⟨l, Module.End.hasEigenvalue_of_hasEigenvector (x := ((u ^ k)⁻¹.1 * t.P σ) *ᵥ 1) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => ?_⟩, c.symm⟩
    · rw [toLin'_apply, mulVec_mulVec, ← smul_mulVec, ← Matrix.mul_smul, ← c]; simp only [← Matrix.mul_assoc, Units.inv_mul, one_mul]
    · have := congrArg ((t.Q σ * (u ^ k).1) *ᵥ ·) z
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, mulVec_zero] at this
      rw [Matrix.mul_assoc _ (u ^ k).1, Units.mul_inv, Matrix.mul_one, t.aux_sym_1323, one_mulVec] at this
      exact one_ne_zero this)
    ((Set.Finite.pi' fun σ => (Module.End.finite_hasEigenvalue (toLin' (aux_sym_1733 ρ))).image (· • t.P σ)).preimage
      (f := fun (z : aux_sym_5046 D.n ℂ) σ => z * t.P σ) fun _ _ _ _ q => t.ext (congrFun q))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
  replace c : Commute (aux_sym_1733 ρ) (u ^ (j + 1)).1 := show _ = _ by
    have := congrArg (fun M => (u ^ i)⁻¹.1 * M * (u ^ (i + j + 1)).1) c
    simpa only [mul_assoc, add_assoc, pow_add u i, Units.val_mul, Units.inv_mul_cancel_left, _root_.mul_inv_rev, Units.inv_mul, mul_one] using this
  obtain ⟨k, A, e⟩ := e
  obtain ⟨s, w⟩ : (3 : ℤ) ∣ (r ^ 2) ^ k - 1 ^ k := .trans (by
    have := mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).1 q.symm
    obtain ⟨s, w | w⟩ : ∃ s : ℤ, r = 3 * s + 1 ∨ r = 3 * s + 2 := ⟨r / 3, by omega⟩
    exacts [⟨3 * s ^ 2 + 2 * s, by rw [w]; ring⟩, ⟨3 * s ^ 2 + 4 * s + 1, by rw [w]; ring⟩]) (sub_dvd_pow_sub_pow _ 1 k)
  have : 1 + 3 * (Int.castRingHom ℂ).mapMatrix (s • 1 + r ^ k • A) = ((r : ℂ) ^ 2) ^ k • aux_decl_38 α := Matrix.ext fun i j => by
    have e := congrArg (Rat.cast : ℚ → ℂ) (aux_sym_261 e i j)
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [show ∀ B : aux_sym_5046 D.n ℂ, 3 * B = (3 : ℕ) • B from fun B => by simp]
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases c : i = j <;> simp [c, one_apply] at e w ⊢
    exacts [by linear_combination -w - r ^ k * e, by linear_combination -r ^ k * e]
  have c := aux_sym_9569 (w := aux_sym_1733 ρ) (map_isIntegral_int ((Int.castRingHom ℂ).mapMatrix (m := Fin D.n)) (Matrix.isIntegral (s • 1 + r ^ k • A))) j.succ_pos (by
    rw [this, smul_pow, ← hu]; exact c.smul_right _)
  rw [this] at c
  exact (Commute.smul_right_iff₀ (by simp [p.ne_zero])).1 c
theorem aux_sym_120 (c : Commute (aux_sym_1733 ρ) z) (h : aux_sym_10576 D.L z) (u : IsUnit z) (σ) : ∃ a b c d, a * d - b * c = 1 ∧ z * t.P σ = t.P σ * aux_sym_998 a b c d := by
  have b := t.aux_sym_7739 c σ
  generalize t.Q σ * z * t.P σ = M at b
  obtain ⟨a, b', c, d, e, rfl⟩ := aux_lem_11257 (M := M) (fun x => t.inj (σ := σ) (by
    simp only [← Matrix.mul_assoc, ← b, ← (t.aux_sym_1028 σ σ _).trans (if_pos rfl)]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← (t.aux_sym_1028 σ σ _).trans (if_pos rfl), ← Matrix.mul_assoc, h, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, b])) fun q => by
    have := congrArg (fun A => (t.Q σ * (z⁻¹ * A)) *ᵥ Pi.single 0 1) b
    simp only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det z).1 u), t.aux_sym_1323] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec, mulVec_single_one M, q] at this
    simpa using congrFun this 0
  exact ⟨a, b', c, d, e, b⟩
end aux_sym_4952

section
variable {c : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {D₁ : AuxStruct54} {h_step_7904 : aux_sym_5898 D₁.n} {φ z} (f : AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z)
include f
theorem aux_decl_27 (x) : φ.map (Int.cast : ℤ → ℂ) * ad D₁.L ℂ x = ad D.L ℂ (φ.map (Int.cast : ℤ → ℂ) *ᵥ x) * φ.map (Int.cast : ℤ → ℂ) := by
  convert eq_of_ring_hom_lem_180 (Rat.castHom ℂ) f.aux_sym_4565.1.lie x <;> simp [Function.comp_def]
theorem aux_sym_4391 : aux_sym_13 U = LinearMap.range (φ.map (Int.cast : ℤ → ℂ)).mulVecLin := by
  have e : ∀ x, aux_sym_135 (aux_sym_8218 (aux_sym_7755 (φ *ᵥ x))) = φ.map (Int.cast : ℤ → ℂ) *ᵥ (Int.castRingHom ℂ ∘ x) := fun x =>
    (funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]).trans (aux_sym_192 (Int.castRingHom ℂ) φ x).symm
  refine le_antisymm (Submodule.span_le.2 ?_) ((range_mulVecLin _).trans_le (Submodule.span_le.2 ?_))
  · rintro _ ⟨x, h, rfl⟩
    obtain ⟨d, A, -, p, q, -⟩ := aux_sym_2902.aux_lt_lem_566 x x
    obtain ⟨y, rfl⟩ := (f.aux_sym_4565.2.2 A).1 (q ▸ U.smul_mem _ h)
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 p.ne' : (d : ℂ) ≠ 0)).1 ⟨_, (e y).symm.trans (funext fun i => by simp [q, aux_sym_135, aux_sym_8218])⟩
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, (f.aux_sym_4565.2.2 _).2 ⟨Pi.single i 1, rfl⟩, funext fun j => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]⟩
theorem complex_lt_of_prime_lem (aux_sym_8154 : auxDef_1136) (aux_sym_3644 : complexDef_81) (p : r.Prime) (q : r ≠ 3) : ∃ (K : aux_sym_6424) (d : ℕ), FiniteDimensional ℚ K ∧ 0 < d ∧ ∀ α, aux_sym_9512 D₁ r 3 α →
    ∃ g ∈ aux_sym_11009 D.L (aux_sym_13 U), g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * aux_decl_38 α ∧ aux_sym_5701 K.toSubring 1 g ∧ aux_sym_5701 (AuxNs231 ℂ r) d g := by
  obtain ⟨ρ⟩ := aux_sym_8154 _ _ f.one.1
  obtain ⟨t⟩ := aux_lem_16391 ρ
  obtain ⟨K, N, fd, aux_sym_3759, k⟩ := den (x := fun i : Bool × _ × _ × _ => cond i.1 (t.P i.2.1 i.2.2.1 i.2.2.2) (t.Q i.2.1 i.2.2.2 i.2.2.1))
    (by rintro ⟨_ | _, i⟩; exacts [(t.alg _ _ _).2, (t.alg _ _ _).1])
  obtain ⟨F, h_step_28277, s⟩ := aux_sym_3644 K (N * r) fd (mul_pos aux_sym_3759 p.pos)
  have le : K ≤ F := fun x m => s x (pow_mem m 2) fun _ _ => ⟨x, m, rfl⟩
  refine ⟨F, ((D.n.factorial * (N ^ 3) ^ D.n) ^ 4) ^ (Finset.univ : Finset (Fin ρ.r)).card, h_step_28277, by positivity, fun α ⟨⟨j, h⟩, e⟩ => ?_⟩
  choose a b c d e w using t.aux_sym_120 (t.aux_sym_1126 p q h e) (aux_lem_17201 (Rat.castHom ℂ) h.2.1.1) (let ⟨β, _, b, b', _⟩ := h.2.2
    (Units.isUnit ⟨α, β, b', b⟩).map (Rat.castHom ℂ).mapMatrix)
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := card_eq_of_matrix_complex_lem (L := D.L) (W := aux_sym_13 U) (P := fun σ => φ.map (Int.cast : ℤ → ℂ) * t.P σ) (fun σ τ x => by
    rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← aux_decl_27 f, Matrix.mul_assoc, t.aux_sym_1028]; split_ifs <;> simp [Matrix.mul_assoc])
    (fun σ x => aux_sym_4391 f ▸ ⟨_, mulVec_mulVec x _ (t.P σ)⟩) e .univ
  have x : ∀ (O : Subring ℂ) (N : ℕ), (∀ σ i j, N * t.P σ i j ∈ O ∧ N * t.Q σ j i ∈ O) → (∀ i j, aux_decl_38 α i j ∈ O) → ∀ σ,
      (∀ i, (N : ℂ) • ad D.L ℂ ((φ.map (Int.cast : ℤ → ℂ) * t.P σ).col i) ∈ O.matrix) ∧ ∀ i j, N ^ 2 * aux_sym_998 (a σ) (b σ) (c σ) (d σ) i j ∈ O :=
    fun O N u v σ => ⟨fun i => aux_sym_8511 (N : ℂ) _ ▸ complex_mem_lem_67 fun j => by
      simpa using mem_of_matrix_lem_42 (A := φ.map Int.cast) (B := (N : ℂ) • t.P σ) (fun _ _ => intCast_mem _ _) (fun i j => (u σ i j).1) j i, fun i j => by
      simpa [w, ← Matrix.mul_assoc (t.Q σ) (t.P σ), t.aux_sym_1323, ← mul_assoc, ← sq] using mem_of_matrix_lem_42 (A := (N : ℂ) • t.Q σ) (fun i j => (u σ j i).2)
        (mem_of_matrix_lem_42 (B := (N : ℂ) • t.P σ) v fun i j => (u σ i j).1) i j⟩
  have y := fun (V : ValuationSubring ℂ) i σ => (x V.toSubring N (fun σ i j => ⟨AuxNs465.aux_lem_7563 V (k (true, σ, i, j)).2, AuxNs465.aux_lem_7563 V (k (false, σ, i, j)).2⟩)
    (fun a b => (aux_iff_lem_1594 p.ne_zero).1 (complex_mem_lem_76 h a b) V i) σ).imp_right (ne_zero_of_complex_lem_65 V (e σ))
  have u := aux_sym_8244 F.toSubring 1 fun σ => by
    obtain ⟨x, m⟩ := x K.toSubring 1 (fun σ i j => by simpa using And.intro (k (true, σ, i, j)).1 (k (false, σ, i, j)).1)
      (fun _ _ => SubfieldClass.ratCast_mem K _) σ
    replace m : ∀ (s t : ℚ) i j, s * aux_sym_998 (a σ) (b σ) (c σ) (d σ) i j + t ∈ K := fun s t i j =>
      add_mem (mul_mem (SubfieldClass.ratCast_mem K s) (by simpa using m i j)) (SubfieldClass.ratCast_mem K t)
    have s : ∀ x, x ^ 2 ∈ K → x * a σ ∈ K → x * c σ ∈ K → (1 : ℕ) * x ∈ F.toSubring := fun x x0 x1 aux_sym_9368 => mul_mem (natCast_mem _ _) (s x x0 fun V v => by
      have l := fun n : ℕ => (V.valuation_le_one_iff n).2 (natCast_mem V n)
      obtain ⟨v, v'⟩ := aux_sym_9078.aux_sym_6397.aux_sym_6978 _ (l N) (l r) (Nat.cast_mul (α := ℂ) N r ▸ v)
      have o : ∀ a : ℂ, N * a ∈ V → a ≠ 0 ∧ N / a ∈ V → V.valuation x = V.valuation (x * a) := fun a i j => by
        simp only [← V.valuation_le_one_iff, map_mul, map_div₀, v, one_mul] at i j
        rw [map_mul, i.antisymm ((div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 j.1))).1 j.2), mul_one]
      obtain ⟨-, aux_sym_3129, -, aux_sym_2778, -, y | y⟩ := y V ((V.valuation_le_one_iff _).1 (by rw [map_inv₀, v', inv_one])) σ
      exacts [⟨_, x1, o _ aux_sym_3129 y⟩, ⟨_, aux_sym_9368, o _ aux_sym_2778 y⟩])
    have e := e σ
    have a1 := s (a σ) (by simpa [aux_sym_998] using m 1 0 0 0) (by simpa [aux_sym_998, sq] using m 1 0 0 0) (by convert m (-2⁻¹) 0 1 0 using 1; simp [aux_sym_998]; ring)
    have c1 := s (c σ) (by simpa [aux_sym_998] using m 1 0 2 0) (by convert m (-2⁻¹) 0 1 0 using 1; simp [aux_sym_998]; ring) (by simpa [aux_sym_998, sq] using m 1 0 2 0)
    refine ⟨fun i j l => le (x i j l), a1,
      s _ (by simpa [aux_sym_998] using m 1 0 0 2) (by simpa [aux_sym_998, mul_comm] using m 1 0 0 1)
        (by convert m 2⁻¹ (-2⁻¹) 1 1 using 1; simp [aux_sym_998]; linear_combination -2⁻¹ * e), c1,
      s _ (by simpa [aux_sym_998] using m 1 0 2 2) (by convert m 2⁻¹ 2⁻¹ 1 1 using 1; simp [aux_sym_998]; linear_combination 2⁻¹ * e)
        (by simpa [aux_sym_998, mul_comm] using m 1 0 2 1), (ne_or_eq (a σ) 0).imp (⟨·, by simpa using a1⟩) fun z => ⟨fun z' => ?_, by simpa using c1⟩⟩
    simp [z, z'] at e
  have v : ∀ (A : aux_sym_5046 D.n ℂ) (d : ℕ), 0 < d → (d : ℂ) • A ∈ F.toSubring.matrix → ((1 : ℕ) : ℂ) • A ∈ F.toSubring.matrix := fun A d z m => by
    simpa [smul_smul, z.ne'] using aux_sym_10448 (F.inv_mem (natCast_mem F d)) m
  exact ⟨g, g1, t.ext fun σ => by simpa [Matrix.mul_assoc, w] using g2 σ, u.imp (v _ _ (by positivity)) (v _ _ (by positivity)),
    fun a b => (aux_iff_lem_1594 p.ne_zero).2 fun V i => (aux_sym_8244 _ N (y V i)).1 a b, fun a b => (aux_iff_lem_1594 p.ne_zero).2 fun V i => (aux_sym_8244 _ N (y V i)).2 a b⟩
end
theorem complex_lem_18 {U V : aux_sym_5898 n} {W : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ v ∈ V, ∀ x ∈ U, aux_sym_135 (aux_sym_8218 (ad L ℚ x *ᵥ v)) ∈ W) :
    ∀ v ∈ aux_sym_13 V, ∀ x ∈ aux_sym_13 U, ad L ℂ x *ᵥ v ∈ W := fun v a x b => (Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin)).2 (by
  rintro _ ⟨v, a, rfl⟩
  refine Set.mem_of_eq_of_mem (s := W) (aux_eq_lem_10312 (L := L) x (aux_sym_135 (aux_sym_8218 v))) (W.neg_mem ((Submodule.span_le (p := W.comap (ad L ℂ (aux_sym_135 (aux_sym_8218 v))).mulVecLin)).2 ?_ b))
  rintro _ ⟨x, b, rfl⟩
  change ad L ℂ (aux_sym_135 (aux_sym_8218 v)) *ᵥ aux_sym_135 (aux_sym_8218 x) ∈ W
  rw [aux_eq_lem_10312, complex_eq_lem_441, complex_eq_lem_441, aux_decl_282, aux_sym_192, ← complex_eq_lem_441]; exact neg_mem (h v a x b)) a
theorem aux_eq_lem_5959 {U : aux_sym_5898 D.n} {g} (h : g ∈ aux_sym_11009 D.L (aux_sym_13 U)) : ∀ a ∈ aux_sym_13 (D.aux_sym_5619 U), g *ᵥ a = a := fun a m => sub_eq_zero.1
  (aux_lem_1662 (W' := ⊥) h (by simp) a (complex_lem_18 (fun v a x b => by rw [aux_iff_lem_1823.1 a x b]; exact funext fun i => by simp [aux_sym_135, aux_sym_8218]) a m))
theorem aux_sym_5902 (aux_sym_8154 : auxDef_1136) (aux_sym_3644 : complexDef_81) : complexDef_108 := by
  intro D c 𝔱 U D₁ h_step_7904 φ z r f p q
  obtain ⟨K, d, fd, d0, h⟩ := complex_lt_of_prime_lem f aux_sym_8154 aux_sym_3644 p q
  refine ⟨K, d, fd, d0, fun α a => ?_⟩
  obtain ⟨g, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := h α a
  refine ⟨g, (det_complex_mem_lem g1).2.2.2, (det_complex_mem_lem g1).1, (det_complex_mem_lem g1).2.1.ne_zero, aux_eq_lem_5959 g1, g2, fun i j => ⟨by simpa using aux_sym_8244.1 i j, ?_⟩⟩
  obtain ⟨k, a⟩ := aux_sym_10718 i j
  obtain ⟨l, b⟩ := aux_sym_1654 i j
  exact ⟨k + l, by rw [mul_assoc]; exact AuxNs465.aux_lem_1413 a le_self_add, by rw [mul_assoc]; exact AuxNs465.aux_lem_1413 b le_add_self⟩

end aux_sym_6671.aux_sym_3000.X
