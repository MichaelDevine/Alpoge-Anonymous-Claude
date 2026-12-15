import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearMem
import Proofs.SchemesCurves.MatrixLinearNs1040Log18

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ArtinGaloisNs80 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

def matrixLinearDef_362 (D : CoreArithmeticNs244 Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (i : Fin D.R) : SchemesCurvesStruct252 k K :=
  (Y.x b ^ (D.e - 1))⁻¹ • D.ν i

def matrixLinearDef_1092 (D : CoreArithmeticNs244 Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (a : Fin D.P) :
    Module.Dual K (SchemesCurvesStruct252 k K) :=
  (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a

variable (D : CoreArithmeticNs244 Y₀ Y g d b₀) (b : Fin (Y.M + 1))

theorem submodule_mem_lem_242 (i : Fin D.R) : matrixLinearDef_362 D b i ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b := by
  rw [D.prop_fld_1682 b]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem submodule_mem_lem_418 (a : Fin D.P) : matrixLinearDef_1092 D b a ∈ formsOn Y₀ Y g d b₀ b := by
  rw [D.prop_fld_1230 b]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem matrix_linear_eq_lem_912 (i : Fin D.R) : D.ν i = Y.x b ^ (D.e - 1) • matrixLinearDef_362 D b i :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem submodule_eq_lem_378 (a : Fin D.P) : D.ω a = Y.x b ^ (D.kf + 1) • matrixLinearDef_1092 D b a :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem submodule_eq_lem_446 :
    submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b = Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range (matrixLinearDef_362 D b)) :=
  D.prop_fld_1682 b

theorem submodule_eq_lem_270 :
    formsOn Y₀ Y g d b₀ b = Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range (matrixLinearDef_1092 D b)) :=
  D.prop_fld_1230 b

variable {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} {v : Module.Basis (Fin (n + 1)) K (SchemesCurvesStruct252 k K)}

theorem sum_eq_lem_256 (i : Fin D.R) (l : Fin (Y.M + 1)) :
    aeval Y.x (D.σ i l) / Y.x b ^ D.e =
      ∑ m, v.repr (matrixLinearDef_362 D b i) m * (primeDef_18 (v m) (Y.x l) / Y.x b) := by
  have hxb := Y.x_ne b
  have h2 : matrixLinearDef_1628 (Y.x l) (matrixLinearDef_362 D b i) =
      ∑ m, v.repr (matrixLinearDef_362 D b i) m * primeDef_18 (v m) (Y.x l) := by
    conv_lhs => rw [← v.sum_repr (matrixLinearDef_362 D b i)]
    simp only [map_sum, map_smul, submodule_iff_lem_184, smul_eq_mul]
  have he : Y.x b ^ D.e = Y.x b ^ (D.e - 1) * Y.x b := by
    rw [← pow_succ, Nat.sub_add_cancel D.abs_le_lem_1178]
  rw [D.prop_fld_384, ← submodule_iff_lem_184, matrix_linear_eq_lem_912 D b i, map_smul, h2, he, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

theorem sum_eq_lem_154 (i : Fin D.R) (a : Fin D.P) :
    aeval Y.x (D.θ i a) / Y.x b ^ (D.e + D.kf) =
      ∑ m, v.repr (matrixLinearDef_362 D b i) m * matrixLinearDef_1092 D b a (v m) := by
  have hxb := Y.x_ne b
  have h2 : matrixLinearDef_1092 D b a (matrixLinearDef_362 D b i) =
      ∑ m, v.repr (matrixLinearDef_362 D b i) m * matrixLinearDef_1092 D b a (v m) := by
    conv_lhs => rw [← v.sum_repr (matrixLinearDef_362 D b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he : Y.x b ^ (D.e + D.kf) = Y.x b ^ (D.kf + 1) * Y.x b ^ (D.e - 1) := by
    rw [← pow_add]
    congr 1
    have := D.abs_le_lem_1178
    omega
  rw [D.prop_fld_322, submodule_eq_lem_378 D b a, matrix_linear_eq_lem_912 D b i, LinearMap.smul_apply, map_smul, h2, he,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable {z : Fin n → K} {a : Fin n → ℕ} {AbelianHeightsNs490 : Fin n → Derivation k K K}

theorem matrix_linear_eq_lem_894 (core_arithmetic_eq_lem_15176 : ⇑v = schemesCurvesDef_386 (logDef_18 z a) AbelianHeightsNs490 (Y.x b)) (c : Fin D.P) :
    aeval Y.x (D.u c) / Y.x b ^ (D.kf + 1) = matrixLinearDef_1092 D b c (v 0) := by
  have hxb := Y.x_ne b
  rw [D.abelian_heights_ne_zero_lem_56, submodule_eq_lem_378 D b c, core_arithmetic_eq_lem_15176]
  simp only [schemesCurvesDef_386, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem matrix_linear_eq_lem_10466 (core_arithmetic_eq_lem_15176 : ⇑v = schemesCurvesDef_386 (logDef_18 z a) AbelianHeightsNs490 (Y.x b)) (l : Fin (Y.M + 1)) :
    primeDef_18 (v 0) (Y.x l) / Y.x b = Y.x l / Y.x b := by
  rw [core_arithmetic_eq_lem_15176]
  simp [schemesCurvesDef_386, primeDef_18]

theorem matrix_linear_eq_lem_4788 (core_arithmetic_eq_lem_15176 : ⇑v = schemesCurvesDef_386 (logDef_18 z a) AbelianHeightsNs490 (Y.x b)) (m : Fin n)
    (l : Fin (Y.M + 1)) :
    primeDef_18 (v m.succ) (Y.x l) / Y.x b = logDef_18 z a m * AbelianHeightsNs490 m (Y.x l / Y.x b) := by
  have hxb := Y.x_ne b
  rw [core_arithmetic_eq_lem_15176, Derivation.leibniz_div]
  simp only [schemesCurvesDef_386, Fin.cons_succ, primeDef_18, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

section Regular

variable (ht : ∀ m, ∃ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b)
  (hreg : ∀ w ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRing b q)

include hreg in
theorem matrix_linear_mem_lem_876 (i : Fin D.R) (m : Fin (n + 1)) :
    v.repr (matrixLinearDef_362 D b i) m ∈ Y.localRing b q :=
  hreg _ (submodule_mem_lem_242 D b i) m

include ht in
theorem matrix_linear_mem_lem_284 (c : Fin D.P) (m : Fin (n + 1)) :
    matrixLinearDef_1092 D b c (v m) ∈ Y.localRing b q := by
  obtain ⟨t, polynomial_rings_le_lem_1402, htv⟩ := ht m
  refine ⟨t, polynomial_rings_le_lem_1402, ?_⟩
  have := matrix_linear_iff_of_submodule_lem_44.mp (submodule_mem_lem_418 D b c) _ htv
  simpa only [map_smul, smul_eq_mul] using this

include ht in
theorem matrix_linear_mem_lem_2710 (m : Fin (n + 1)) (l : Fin (Y.M + 1)) :
    primeDef_18 (v m) (Y.x l) / Y.x b ∈ Y.localRing b q := by
  obtain ⟨t, polynomial_rings_le_lem_1402, htv⟩ := ht m
  refine ⟨t, polynomial_rings_le_lem_1402, ?_⟩
  have := matrix_linear_mem_of_submodule_lem_14 htv l
  rw [← submodule_iff_lem_184, map_smul, smul_eq_mul, submodule_iff_lem_184, mul_div_assoc] at this
  exact this

include ht in
theorem sum_eq_of_ideal_lem (m : Fin (n + 1)) : ∃ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal ∧
    ∃ r : Fin D.R → Y.artin_galois_eq_lem_7100 b, ∀ m', ∑ i, (r i : K) * v.repr (matrixLinearDef_362 D b i) m' =
      if m = m' then (t : K) else 0 := by
  obtain ⟨t, polynomial_rings_le_lem_1402, htv⟩ := ht m
  rw [submodule_eq_lem_446 D b] at htv
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.artin_galois_eq_lem_7100 b)).mp htv
  refine ⟨t, polynomial_rings_le_lem_1402, r, fun m' => ?_⟩
  have := congrArg (fun w => v.repr w m') hr
  simp only [map_sum, Subalgebra.smul_def, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

include hreg in
theorem sum_eq_of_ideal_lem_8 : ∃ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal ∧ ∀ m, ∃ r : Fin D.P → Y.artin_galois_eq_lem_7100 b,
    ∀ m', ∑ c, (r c : K) * matrixLinearDef_1092 D b c (v m') = if m' = m then (t : K) else 0 := by
  classical
  have hP := fun i m => matrix_linear_mem_lem_876 D b hreg i m
  choose s hsq hsP using hP
  let t : Y.artin_galois_eq_lem_7100 b := ∏ i, ∏ m, s i m
  have polynomial_rings_le_lem_1402 : t ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    obtain ⟨m, -, hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hsq i m hm
  have htP : ∀ i m, (t : K) * v.repr (matrixLinearDef_362 D b i) m ∈ Y.artin_galois_eq_lem_7100 b := by
    intro i m
    obtain ⟨c, hc⟩ : s i m ∣ t :=
      (Finset.dvd_prod_of_mem (fun m => s i m) (Finset.mem_univ m)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ m, s i m) (Finset.mem_univ i))
    rw [hc, Subalgebra.coe_mul, mul_comm (s i m : K), mul_assoc]
    exact mul_mem c.2 (hsP i m)
  refine ⟨t, polynomial_rings_le_lem_1402, fun m => ?_⟩
  have sumDef_264 : (t : K) • v.coord m ∈ formsOn Y₀ Y g d b₀ b := by
    rw [matrix_linear_iff_of_submodule_lem_44]
    intro w hw
    rw [submodule_eq_lem_446 D b] at hw
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.artin_galois_eq_lem_7100 b)).mp hw
    simp only [LinearMap.smul_apply, map_sum, Subalgebra.smul_def, map_smul,
      Module.Basis.coord_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (r i).2 (htP i m)
  rw [submodule_eq_lem_270 D b] at sumDef_264
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.artin_galois_eq_lem_7100 b)).mp sumDef_264
  refine ⟨r, fun m' => ?_⟩
  have := congrArg (fun f : Module.Dual K (SchemesCurvesStruct252 k K) => f (v m')) hr
  simp only [LinearMap.sum_apply, Subalgebra.smul_def, LinearMap.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

end Regular

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
