import Proofs.SchemesCurves.TorsionPointsIntegralExists
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart8

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearNs70
open Matrix CoreArithmeticNs2522 SchemesCurvesGaloisNs4

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g : ℕ} (F : SchemesCurvesNs684 A e g)

theorem sum_eq_lem_4 (N : ℕ+) (m m' : ConvexMeasureNs60 g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.prop_fld_370 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def tau_2 (N : ℕ+) : (ConvexMeasureNs60 g → ZMod N) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((sum_eq_lem_4 F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem inj_eq_lem_404 (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ) : tau_2 F N (fun i => m i) = F.torsion fun i => m i / N :=
  (sum_eq_lem_4 F N _ m).2 (funext fun i => by simp)

theorem inj_prop_of_lin_indep_lem_4 (N : ℕ+) : Function.Injective (tau_2 F N) := fun a b h => by simpa using (sum_eq_lem_4 F N _ _).1 h

theorem core_arithmetic_exists_of_zmod_lem_2 (s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) (N : ℕ+) (p : ConvexMeasureNs60 g → ZMod N) : s • tau_2 F N p = tau_2 F N ((F.law s).map (· N) *ᵥ p) :=
  (F.prop_fld_370 s N _ _).2 (by simp)

theorem inj_exists_lem_12 (N : ℕ+) (R : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A) (o : (N : ℕ) • R = 0) : ∃ p, tau_2 F N p = R := by
  have inj : Function.Injective (ArtinGaloisNs1088.map A (i := algebraMap K AlgebraicNumbers) e rfl) := SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e rfl
  obtain ⟨z, hz⟩ := F.val_fld_6328.surj (ArtinGaloisNs1088.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [inj_eq_lem_404, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem core_arithmetic_ne_zero_lem_468 (s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) (i j : ConvexMeasureNs60 g) : F.law s i j ∈ CoreArithmeticNs2548 := by
  simp only [CoreArithmeticNs2548, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : ConvexMeasureNs60 g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : ConvexMeasureNs60 g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.prop_fld_370 s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.prop_fld_370 s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end TorsionPoints.P.MatrixLinearNs70

open TorsionPoints.P.MatrixLinearNs70 CategoryTheory MonObj Multiplicative in
theorem TorsionPoints.P.matrixLinearDef_1116 (_ : TorsionPoints.IsPolynomialRingsExistsPred32) : TorsionPoints.MvpolyPolyCoeffStruct60 := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((CoreArithmeticNs2522.matrix_linear_eq_lem_10028 K).2 (IsIntegralExistsPred A) e).1
  let h : Multiplicative (SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)) →* CoreArithmeticNs1034 A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : CoreArithmeticNs92 K → Matrix (MatrixLinearNs2372.artinGaloisDef_1040 A.primeSpectrumDef_2) (MatrixLinearNs2372.artinGaloisDef_1040 A.primeSpectrumDef_2) CoreArithmeticNs2548 := fun s => .of fun i j => ⟨F.law (galois_mem_lem_4 s) i j, core_arithmetic_ne_zero_lem_468 F _ i j⟩
  have sum_le_lem_556 := Matrix.map_injective (m := MatrixLinearNs2372.artinGaloisDef_1040 A.primeSpectrumDef_2) (n := MatrixLinearNs2372.artinGaloisDef_1040 A.primeSpectrumDef_2) (f := CoreArithmeticNs2548.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, sum_le_lem_556 (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    sum_le_lem_556 ((F.law.map_mul (galois_mem_lem_4 s) (galois_mem_lem_4 t)).trans (Matrix.map_mul (f := CoreArithmeticNs2548.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (tau_2 F n)), fun n => ⟨hi.comp (inj_prop_of_lin_indep_lem_4 F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg SchemesCurvesGaloisNs4.ArtinGaloisNs1088.hom (core_arithmetic_exists_of_zmod_lem_2 F (galois_mem_lem_4 s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg SchemesCurvesGaloisNs4.ArtinGaloisNs1088.hom (inj_eq_lem_404 F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := inj_exists_lem_12 F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg SchemesCurvesGaloisNs4.ArtinGaloisNs1088.hom q⟩
