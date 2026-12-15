module
public import Proofs.ArtinGalois.CurveReductionActionArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open IntermediateField Module ArtinGaloisNs1868.V ArtinGaloisNs2170

variable (F : Type) {K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]

def submoduleDef_2 (x : K) (n : ℕ) : Submodule F K :=
  ((submoduleDef_316 k (algebraMap K L x) n).restrictScalars F).comap (IsScalarTower.toAlgHom F K L).toLinearMap

variable {F k L}

theorem artin_galois_iff_lem_2 {x h : K} {n : ℕ} :
    h ∈ submoduleDef_2 F k L x n ↔ algebraMap K L h ∈ submoduleDef_316 k (algebraMap K L x) n := Iff.rfl

variable [IsAlgClosed k] [CoreArithmeticNs2252 k L]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem artin_galois_mem_lem_1006 {x h h' : K} {m n : ℕ} (hh : h ∈ submoduleDef_2 F k L x m) (hh' : h' ∈ submoduleDef_2 F k L x n) :
    h * h' ∈ submoduleDef_2 F k L x (m + n) := by
  rw [artin_galois_iff_lem_2, map_mul]
  unfold submoduleDef_316 at *
  rw [Nat.cast_add, add_smul]
  exact artin_galois_mem_lem_690 hh hh'

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem prod_mem_lem_30 {x : K} {m n : ℕ} {h : Fin m → K} (hh : ∀ i, h i ∈ submoduleDef_2 F k L x n) :
    ∏ i, h i ∈ submoduleDef_2 F k L x (n * m) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_zero, artin_galois_iff_lem_2, map_one]
    exact fun P => by simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, show n * (m + 1) = n + n * m by ring]
    exact artin_galois_mem_lem_1006 (hh 0) (ih fun i => hh i.succ)

variable [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

omit [IsGalois F k] [CharZero F] in
variable (F K k L) in
include k L in
theorem artin_galois_eq_lem_4776 : ∃ x : K, Transcendental F x := by
  by_contra hK
  push Not at hK
  obtain ⟨t, ht, -⟩ := card_dvd_lem (k := k) (F := L)
  have hle : ⊤ ≤ algebraicClosure k L := by
    rw [← matrix_linear_eq_lem_8826 k L (adjoin_univ F K), adjoin_le_iff]
    rintro _ ⟨y, -, rfl⟩
    rw [SetLike.mem_coe, mem_algebraicClosure_iff]
    by_contra h
    exact hK y ((matrix_linear_iff_lem_856 k L).1 h)
  exact ht (mem_algebraicClosure_iff.1 (hle (mem_top (x := t))))

omit [IsAlgClosed k] [IsGalois F k] in
variable (k L) in
theorem artin_galois_eq_lem_8542 {x : K} (hx : Transcendental F x) : IsDerivCoeffExistsPred2 k (algebraMap K L x) := by
  have ht := (matrix_linear_iff_lem_856 k L).2 hx
  have := separable_exists_lem_6 ht
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : CharZero k⟮algebraMap K L x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact ⟨ht, inferInstance⟩

omit [IsAlgClosed k] [IsGalois F k] [CharZero F] in
variable (k L) in
include k L in
theorem artin_galois_eq_lem_4130 {x : K} (hx : Transcendental F x) : FiniteDimensional F⟮x⟯ K := by
  have := separable_exists_lem_6 ((matrix_linear_iff_lem_856 k L).2 hx)
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_eq_lem_252 k L hx]
  exact Module.finrank_pos

omit [IsGalois F k] in
private theorem artin_galois_eq_zero_lem_830 {x : K} [FiniteDimensional F⟮x⟯ K] (d : Derivation F K K)
    (hd : d x = 0) : d = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  let E : IntermediateField F K :=
    { carrier := {y | d y = 0}
      mul_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [Derivation.leibniz, ha, hb]
      add_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [ha, hb]
      algebraMap_mem' := fun c => d.map_algebraMap c
      inv_mem' := fun a (ha : d a = 0) => by simp [Derivation.leibniz_inv, ha] }
  have hE : ∀ c : F⟮x⟯, d c = 0 := fun c => (adjoin_simple_le_iff.2 (show x ∈ E from hd)) c.2
  let d' : Derivation F⟮x⟯ K K := Derivation.mk'
    { toFun := d, map_add' := d.map_add,
      map_smul' := fun c y => by simp [Algebra.smul_def, Derivation.leibniz, hE] }
    (fun a b => d.leibniz a b)
  ext y
  have hy := d'.map_aeval (minpoly F⟮x⟯ y) y
  rw [minpoly.aeval, map_zero] at hy
  exact (smul_eq_zero.1 hy.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable F⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _))

variable (k L) in
theorem artin_galois_eq_lem_6052 {x : K} (hx : Transcendental F x) (f : K) :
    algebraMap K L (matrixLinearDef_196 F x f) = matrixLinearDef_196 k (algebraMap K L x) (algebraMap K L f) := by
  have hsep := artin_galois_eq_lem_8542 k L hx
  have := artin_galois_eq_lem_4130 k L hx
  set matrixLinearDef_724 := matrixLinearDef_196 k (algebraMap K L x)
  obtain ⟨act, hact⟩ := artin_galois_eq_lem_9468 F K k L
  have hfix (f : K) : ∃ g : K, algebraMap K L g = matrixLinearDef_724 (algebraMap K L f) := by
    refine (artin_galois_iff_lem_152 hact).1 fun s => ?_
    set φ := act s
    have hφ (c : k) : φ.symm (algebraMap k L c) = algebraMap k L (s.symm c) :=
      φ.injective (by rw [AlgEquiv.apply_symm_apply, hact, AlgEquiv.apply_symm_apply])
    have hφ' (c : k) : φ (algebraMap k L c) = algebraMap k L (s c) := hact s c
    let d' : Derivation k L L := Derivation.mk'
      { toFun := fun u => φ (matrixLinearDef_724 (φ.symm u))
        map_add' := fun u v => by simp
        map_smul' := fun c u => by
          simp [Algebra.smul_def, hφ, hφ', Derivation.leibniz] }
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
    have h1 : d' = matrixLinearDef_724 := by
      have h0 : d' (algebraMap K L x) = 1 := by
        simp [d', AlgEquiv.commutes, matrixLinearDef_724, artin_galois_eq_lem_9070 hsep]
      rw [artin_galois_eq_lem_10390 hsep d', h0, one_smul]
    have h2 : d' (algebraMap K L f) = matrixLinearDef_724 (algebraMap K L f) := by rw [h1]
    simpa [d', AlgEquiv.commutes] using h2
  choose g hg using hfix
  have hc (c : F) : matrixLinearDef_724 (algebraMap K L (algebraMap F K c)) = 0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F k L, Derivation.map_algebraMap]
  let D : Derivation F K K := Derivation.mk'
    { toFun := g
      map_add' := fun a b => (algebraMap K L).injective (by simp [hg])
      map_smul' := fun c a => (algebraMap K L).injective (by
        simp [hg, Algebra.smul_def, Derivation.leibniz, hc]) }
    (fun a b => (algebraMap K L).injective (by simp [hg, Derivation.leibniz, smul_eq_mul]))
  have hD : D x = 1 := (algebraMap K L).injective (by simp [D, hg, matrixLinearDef_724, artin_galois_eq_lem_9070 hsep])
  have hex : ∃ d : Derivation F K K, d x = 1 := ⟨D, hD⟩
  have hdx : matrixLinearDef_196 F x = D := by
    rw [matrixLinearDef_196, dite_eq_left_of_eq_true (eq_true hex)]
    exact sub_eq_zero.1 (artin_galois_eq_zero_lem_830 (hex.choose - D)
      (by rw [Derivation.coe_sub, Pi.sub_apply, hex.choose_spec, hD, sub_self]))
  rw [hdx]
  exact hg f

theorem artin_galois_iff_lem_846 {x z : K} (hx : Transcendental F x) (hz : Transcendental F z) {h : K} {n : ℕ} :
    h ∈ submoduleDef_2 F k L x n ↔ h * matrixLinearDef_196 F z x ^ n ∈ submoduleDef_2 F k L z n := by
  have hxs := artin_galois_eq_lem_8542 k L hx
  have hzs := artin_galois_eq_lem_8542 k L hz
  set b := matrixLinearDef_196 k (algebraMap K L z) (algebraMap K L x)
  have hab : b * matrixLinearDef_196 k (algebraMap K L x) (algebraMap K L z) = 1 := by
    have := artin_galois_eq_lem_5720 hzs hxs (algebraMap K L z)
    rw [artin_galois_eq_lem_9070 hzs] at this
    exact this.symm
  have hb : b ≠ 0 := left_ne_zero_of_mul_eq_one hab
  rw [artin_galois_iff_lem_2, artin_galois_iff_lem_2, map_mul, map_pow, artin_galois_eq_lem_6052 k L hz]
  rcases eq_or_ne (algebraMap K L h) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact iff_of_true (zero_mem _) (zero_mem _)
  have core_arithmetic_prop_lem_3428 : b ^ n ≠ 0 := pow_ne_zero _ hb
  have e1 : val_iff_lem_160 k (b ^ n) = (n : ℤ) • val_iff_lem_160 k b := by rw [← zpow_natCast, artin_galois_iff_lem_230]
  have e2 : val_iff_lem_160 k b⁻¹ = -val_iff_lem_160 k b := by rw [← zpow_neg_one, artin_galois_iff_lem_230, neg_one_smul]
  unfold submoduleDef_316
  rw [artin_galois_iff_lem_658 h0, artin_galois_iff_lem_658 (mul_ne_zero h0 core_arithmetic_prop_lem_3428), witt_subspace_ne_zero_lem_262 h0 core_arithmetic_prop_lem_3428, artin_galois_eq_lem_1198 hxs hzs,
    eq_inv_of_mul_eq_one_right hab, e1, e2, smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero]

end Arithmetic2.CurveReduction
