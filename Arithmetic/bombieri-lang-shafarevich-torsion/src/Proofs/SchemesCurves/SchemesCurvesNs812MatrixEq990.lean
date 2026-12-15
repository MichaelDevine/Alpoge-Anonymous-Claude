import Proofs.SchemesCurves.TorsionPointsIntegralExists
import Proofs.SchemesCurves.SchemesCurvesNs812ConvexMeasureExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SchemesCurvesNs812
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open CoreArithmeticNs2522 (SchemesCurvesNs684 ConvexMeasureNs60 IsInjEqPred4)

section
variable {α β κ : Type}

theorem matrix_eq_lem_990 [Fintype β] (n : ℕ+) (x : Matrix α β CoreArithmeticNs2548) (y : Matrix β κ CoreArithmeticNs2548) : matrix_linear_exists_lem_470 n (x * y) = matrix_linear_exists_lem_470 n x * matrix_linear_exists_lem_470 n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp CoreArithmeticNs2548.subtype)

theorem matrix_zmod_eq_lem_28 (n : ℕ+) (a : Matrix α β ℤ) : matrix_linear_exists_lem_470 n (IsAbsPropPred2 CoreArithmeticNs2548 a) = IsAbsPropPred2 (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp CoreArithmeticNs2548.subtype) _

theorem matrix_eq_lem_2808 [Fintype β] [DecidableEq β] {x y : Matrix α β CoreArithmeticNs2548} (h : ∀ n p, matrix_linear_exists_lem_470 n x *ᵥ p = matrix_linear_exists_lem_470 n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem schemes_curves_eq_of_matrix_lem_28 (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (IsAbsPropPred2 R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_iff_lem [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : IsAbsPropPred2 ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : IsAbsPropPred2 ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← schemes_curves_eq_of_matrix_lem_28, ← k, mulVec_mulVec, ← matrix_eq_lem_372, h, o, smul_mulVec, one_mulVec]

theorem schemes_curves_eq_of_matrix_lem_2 [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((IsAbsPropPred2 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} {e : Algebraic2 →+* ℂ}

def ad (P : CoreArithmeticNs1034 A) : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) := Additive.ofMul P

def schemesCurvesDef_112 (f : A.toGrp ⟶ B.toGrp) : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => schemes_curves_eq_lem_26 f P.hom Q.hom

theorem schemes_curves_eq_lem_1032 (f : A.toGrp ⟶ B.toGrp) : IsInjEqPred4 (schemesCurvesDef_112 f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem schemes_curves_eq_lem_4064 (f : A.toGrp ⟶ B.toGrp) (s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) (P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)) :
    schemesCurvesDef_112 f (s • P) = s • schemesCurvesDef_112 f P :=
  Category.assoc (SchemesCurvesGaloisNs4.schemesCurvesDef_860 _ (SchemesCurvesGaloisNs4.schemes_curves_eq_lem_3324 s)) P.hom f.hom.hom

theorem inj : Function.Injective (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ _) :=
  SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 (IsIntegralExistsPred A)) e rfl

variable {Φ : MatrixLinearNs718 A g} {Φ' : MatrixLinearNs718 B g'} {F : SchemesCurvesNs684 (IsIntegralExistsPred A) e g} {F' : SchemesCurvesNs684 (IsIntegralExistsPred B) e g'}
  {φ ψ : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B)} {a : Matrix (ConvexMeasureNs60 g') (ConvexMeasureNs60 g) ℤ}

variable (Φ Φ' φ a) in
def IsZmodEqPred : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (IsAbsPropPred2 (ZMod n) a *ᵥ p)))

theorem zmod_eq_lem_808 (h : CoreArithmeticNs918 F F' φ a)
    (t : ∀ (n : ℕ+) (m : ConvexMeasureNs60 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : ConvexMeasureNs60 g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    IsZmodEqPred Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, schemes_curves_eq_of_matrix_lem_2])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (schemes_curves_eq_of_matrix_lem_28 (ZMod n) a m)).trans (t' n _))).symm)

theorem schemes_curves_eq_lem_2 (Φ : MatrixLinearNs718 A g) (s : CoreArithmeticNs92 K) (n : ℕ+) (p) :
    galois_mem_lem_4 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (matrix_linear_exists_lem_470 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem schemes_curves_eq_lem_32 (h : IsZmodEqPred Φ Φ' φ a) (s : CoreArithmeticNs92 K) (k : ∀ P, φ (galois_mem_lem_4 s • P) = galois_mem_lem_4 s • φ P) :
    IsAbsPropPred2 CoreArithmeticNs2548 a * Φ.L.ρ s = Φ'.L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a := matrix_eq_lem_2808 fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [schemes_curves_eq_lem_2, h, h, schemes_curves_eq_lem_2] at this
  have : IsAbsPropPred2 (ZMod n) a *ᵥ matrix_linear_exists_lem_470 n (Φ.L.ρ s) *ᵥ p = matrix_linear_exists_lem_470 n (Φ'.L.ρ s) *ᵥ IsAbsPropPred2 (ZMod n) a *ᵥ p := (Φ'.IsMatrixMatrixExistsPred12 n).1 this
  rw [matrix_eq_lem_990, matrix_eq_lem_990, matrix_zmod_eq_lem_28, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem schemes_curves_eq_lem_4004 (Φ : MatrixLinearNs718 A g) (h : IsInjEqPred4 φ) (k : IsInjEqPred4 ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  CoreArithmeticNs2522.schemes_curves_eq_lem_598 h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.IsMatrixMatrixExistsPred12 ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem schemes_curves_eq_lem_8 (p : IsInjEqPred4 φ) (h : IsZmodEqPred Φ Φ' φ a) (c : ∀ s, IsAbsPropPred2 CoreArithmeticNs2548 a * Φ.L.ρ s = Φ'.L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a)
    (s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) (P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', galois_mem_lem_4 s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := schemes_curves_eq_lem_4004 Φ (SchemesCurvesNs36.SchemesCurvesNs582.schemes_curves_prop_lem_1668 p (galois_mem_lem_4 s)⁻¹) p fun n q => by
    change (galois_mem_lem_4 s)⁻¹ • φ ((galois_mem_lem_4 s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, schemes_curves_eq_lem_2, h, h, schemes_curves_eq_lem_2, mulVec_mulVec, mulVec_mulVec, ← matrix_zmod_eq_lem_28, ← matrix_eq_lem_990, ← matrix_eq_lem_990, c]
  have : (galois_mem_lem_4 s)⁻¹ • φ ((galois_mem_lem_4 s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem schemes_curves_eq_zero_lem_152 (h : CoreArithmeticNs918 F F' φ a) {δ : ℕ} (i : AbelianHeightsNs216 a δ) {P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.val_fld_6328.surj (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl P)
  obtain ⟨x, rfl⟩ := F.val_fld_1082.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : IsAbsPropPred2 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.val_fld_1082.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (matrix_iff_lem ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end TorsionPoints.P.SchemesCurvesNs812

open TorsionPoints.P.SchemesCurvesNs812 CategoryTheory in
theorem TorsionPoints.P.schemes_curves_eq_lem_1618 (_ : TorsionPoints.IsPolynomialRingsExistsPred32) (lin : TorsionPoints.SumStruct4) : TorsionPoints.IsSchemesCurvesEqPred294 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, convex_measure_eq_lem_5758 AbelianSetting.Algebraic2⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (schemes_curves_eq_lem_1032 f)
    have m := zmod_eq_lem_808 r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => schemes_curves_eq_lem_32 m s (schemes_curves_eq_lem_4064 f _)⟩, m, fun δ i P hP => ?_⟩
    exact schemes_curves_eq_zero_lem_152 r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := zmod_eq_lem_808 r t t'
    obtain ⟨f, hf⟩ := SchemesCurvesNs36.TensorLiouvilleNs146.schemes_curves_eq_lem_1538 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 (IsIntegralExistsPred A)) (B := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 (IsIntegralExistsPred B)) (φ := φ)
      ⟨p, schemes_curves_eq_lem_8 p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := artin_galois_eq_lem_14 AbelianSetting.Algebraic2 (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A))).symm.trans ((congrArg SchemesCurvesGaloisNs4.ArtinGaloisNs1088.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := schemes_curves_eq_lem_4004 Φ (schemes_curves_eq_lem_1032 f) (schemes_curves_eq_lem_1032 f') fun n q => (h n q).trans (h' n q).symm
    exact schemes_curves_eq_lem_92 (SchemesCurvesNs36.TensorLiouvilleNs146.inj_eq_of_mvpoly_poly_lem (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 (IsIntegralExistsPred A)) (B := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 (IsIntegralExistsPred B)) fun P => DFunLike.congr_fun this P)
