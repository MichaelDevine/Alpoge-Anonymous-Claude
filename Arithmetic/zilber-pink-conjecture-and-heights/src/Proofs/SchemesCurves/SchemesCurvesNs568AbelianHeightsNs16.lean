import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280
import Proofs.MatrixLinear.PMatrixEq466
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs568
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 Subring ArtinGaloisNs530
section
variable {F : Type} [Field F] {S T Q : Subring F} {a : F} (δ : Derivation ℤ F F)
def AbelianHeightsNs16 (Q : Subring F) : Subring F where
  carrier := {a | a ∈ Q ∧ δ a ∈ Q}
  mul_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨mul_mem a c, by rw [δ.leibniz]; exact add_mem (mul_mem a d) (mul_mem c b)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨add_mem a c, by rw [map_add]; exact add_mem b d⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨neg_mem a, by rw [map_neg]; exact neg_mem b⟩
def IsMvpolyPolyTotDegEqZeroPred2 : Subfield F where
  carrier := {a | δ a = 0}
  mul_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  zero_mem' := map_zero δ
  neg_mem' := fun (a : δ _ = 0) => by simp [a]
  inv_mem' := fun _ (a : δ _ = 0) => (δ.leibniz_inv _).trans (by rw [a, smul_zero])
def schemesCurvesDef_762 (e : F ≃+* F) : Derivation ℤ F F := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => e (δ (e.symm a))) (by simp)))
  fun a b => show e (δ (e.symm _)) = a * e (δ (e.symm b)) + b * e (δ (e.symm a)) by simp
variable {δ}
theorem schemes_curves_le_lem_292 (h : a ∈ AbelianHeightsNs16 δ Q) (i : a⁻¹ ∈ Q) : a⁻¹ ∈ AbelianHeightsNs16 δ Q :=
  ⟨i, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem i 2)) h.2⟩
theorem schemes_curves_mem_lem_358 (l : S ≤ T) (e : (inclusion l).Etale) (h : ∀ s ∈ S, δ s ∈ T) (m : a ∈ T) : δ a ∈ T := by
  letI := (inclusion l).toAlgebra
  haveI : Algebra.Etale S T := RingHom.etale_algebraMap.1 e
  haveI : IsScalarTower S T F := .of_algebraMap_eq fun _ => rfl
  let d : Derivation S T (F ⧸ (1 : Submodule T F)) := .mk' ⟨⟨fun a => Submodule.Quotient.mk (δ a),
    fun a b => congrArg Submodule.Quotient.mk (δ.map_add a b)⟩, fun c x => (Submodule.Quotient.eq _).2
      (Submodule.mem_one.2 ⟨x * ⟨_, h c c.2⟩, eq_sub_of_add_eq' (δ.leibniz c x).symm⟩)⟩
    fun a b => congrArg Submodule.Quotient.mk (δ.leibniz a b)
  obtain ⟨b, k⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((d.liftKaehlerDifferential_comp_D ⟨a, m⟩).symm.trans
    (by rw [Subsingleton.elim (KaehlerDifferential.D S T _) 0, map_zero])))
  exact (show b.1 = δ a from k) ▸ b.2
variable [CharZero F]
theorem schemes_curves_mem_lem_250 (l : S ≤ (IsMvpolyPolyTotDegEqZeroPred2 δ).toSubring) (i : IsIntegral S a) : a ∈ IsMvpolyPolyTotDegEqZeroPred2 δ := by
  replace i : IsIntegral (IsMvpolyPolyTotDegEqZeroPred2 δ) a := matrix_linear_prop_lem_234 l i
  let d : Derivation (IsMvpolyPolyTotDegEqZeroPred2 δ) F F := .mk' ⟨δ.toLinearMap.toAddHom, fun c x => (δ.leibniz c.1 x).trans (by
    rw [show δ c.1 = 0 from c.2, smul_zero, add_zero]; rfl)⟩ δ.leibniz
  have := d.map_aeval (minpoly (IsMvpolyPolyTotDegEqZeroPred2 δ) a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem schemes_curves_le_lem_420 [Algebra AlgebraicNumbers F] {O} : IsAbelianHeightsLePred24 F O ≤ (IsMvpolyPolyTotDegEqZeroPred2 δ).toSubring := abelian_heights_le_lem_778 fun c _ => schemes_curves_mem_lem_250 le_rfl
  (((algebraicClosure.isAlgebraic ℚ ℂ).1 c).isIntegral.map_of_comp_eq (Rat.castHom (IsMvpolyPolyTotDegEqZeroPred2 δ)) (algebraMap AlgebraicNumbers F) (RingHom.ext_rat _ _))
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {a : W.F} {S : Subring W.F} {O : Subring ℂ} {M d : ℕ}
  {α β : CoreArithmeticNs1920 D.n ℚ} {j j' : Fin W.n} {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {b : Fin s.m} {δ : Derivation ℤ W.F W.F}
theorem schemes_curves_mem_lem_114 (a : 𝓞 K) : W.κ a ∈ W.artinGaloisDef_822 S := a.isIntegral.map_of_comp_eq (Int.castRingHom S) W.κ (RingHom.ext_int _ _)
theorem core_arithmetic_eq_zero_lem_70 : ∀ a ∈ S ⊔ IsAbelianHeightsLePred24 W.F O, W.π α a ∈ W.pS α S ⊔ IsAbelianHeightsLePred24 W.F O :=
  sup_le (c := comap (W.π α : W.F →+* W.F) (W.pS α S ⊔ IsAbelianHeightsLePred24 W.F O))
    (fun a m => (le_sup_left : _ ≤ W.pS α S ⊔ IsAbelianHeightsLePred24 W.F O) (mvpoly_poly_iff_lem_50.2 ⟨a, m, rfl⟩))
    (abelian_heights_le_lem_778 fun c m => (le_sup_right : _ ≤ W.pS α S ⊔ IsAbelianHeightsLePred24 W.F O) (artin_galois_le_lem_1544.2 ⟨c, m, ((W.π α).commutes c).symm⟩))
variable (W j j' α O d) in
abbrev Qq : Subring W.F := W.ConvexMeasureSitesNs (3 * d ^ 2) ⊓ W.artinGaloisDef_822 (W.S j ⊔ W.pS α (W.S j') ⊔ IsAbelianHeightsLePred24 W.F O)
variable (W j j' α) in
def MatrixLinearNs1444 : CoreArithmeticNs1920 s.m W.F := of fun i c => W.π α (W.d j' c ((W.π α).symm ((W.P j).t i)))
variable (A : W.SchemesCurvesNs726 H N)
include A
theorem matrix_linear_eq_lem_8044 (m : 3 ∣ M) : W.S j ⊔ W.B O M (W.i j) = W.ConvexMeasureSitesNs M ⊓ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F O) := by
  refine le_antisymm (sup_le (le_inf (A.schemes_curves_le_lem_446 m) (le_sup_left.trans schemes_curves_le_lem_326)) (inf_le_inf_left _ (schemes_curves_le_lem_360 A.schemes_curves_le_lem_56))) fun a u => ?_
  have h1 : W.h (W.i j) j 1 ∈ W.artinGaloisDef_822 (W.Z O (W.i j)) := core_arithmetic_le_lem_10 schemes_curves_mem_lem_114 (fun l => schemes_curves_le_lem_326 (schemes_curves_le_lem_324 l)) _
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  have g1 := mul_mem (natCast_mem _ N) h1
  have g2 := A.schemes_curves_le_lem_446 m (mul_mem (natCast_mem _ N) (A.schemes_curves_mem_lem_284 (j := j) j))
  obtain ⟨n, k⟩ := schemes_curves_le_lem_72 g1 (sup_le (A.convex_measure_le_lem_3748.2 ⟨⟨fun a => schemes_curves_le_lem_84 _ (schemes_curves_mem_lem_114 a), fun l => schemes_curves_le_lem_84 _ (schemes_curves_le_lem_326 (schemes_curves_le_lem_324 l))⟩,
    ⟨1, by rwa [pow_one, mul_right_comm, mul_inv_cancel₀ n0, one_mul]⟩, ⟨1, by
      rw [pow_one, mul_inv_cancel_right₀ h0]; exact natCast_mem _ N⟩⟩) ((le_sup_left.trans schemes_curves_le_lem_326).trans (schemes_curves_le_lem_84 _))) u.2
  exact schemes_curves_ne_zero_lem_34 (S := W.B O M (W.i j)) ⟨g2, g1⟩ (mul_ne_zero n0 h0) le_sup_right (le_sup_left (a := W.S j) (by
    rw [mul_inv]; exact mul_mem (A.convex_measure_le_lem_3748.1 le_rfl).2.1 (A.convex_measure_le_lem_3748.1 le_rfl).2.2)) ⟨n, mul_mem (pow_mem g2 n) u.1, k⟩
theorem IsZmodEqPred32 (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.measurableDef_2 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2
theorem artin_galois_exists_of_submodule_lem (e : W.SchemesCurvesNs856 O M) (m : a ∈ W.S j ⊔ W.B O M (W.i j)) : W.d j b a ∈ W.S j ⊔ W.B O M (W.i j) :=
  let ⟨l, e, _⟩ := e j
  schemes_curves_mem_lem_358 l e (fun _ k => (sup_le (c := AbelianHeightsNs16 (W.d j b) _) (fun _ m => ⟨l (le_sup_left (a := W.S j) m), le_sup_left (a := W.S j) (IsZmodEqPred32 A m)⟩)
    (fun x m => ⟨l (le_sup_right (a := W.S j) m), (show W.d j b x = 0 from schemes_curves_le_lem_420 m).symm ▸ zero_mem _⟩) k).2) m
theorem schemes_curves_mem_lem_344 (m : a ∈ W.S j ⊔ W.S j') : W.d j b a ∈ W.S j ⊔ W.S j' := schemes_curves_mem_lem_358 le_sup_left
  (schemes_curves_eq_lem_3726 _ (A.schemes_curves_ne_zero_lem_90 complex_analytic_ne_zero_lem_18 (A.prod_ne_zero_lem_6 j)) (A.schemes_curves_eq_lem_3494 le_rfl j') _) (fun _ k => le_sup_left (a := W.S j) (IsZmodEqPred32 A k)) m
variable (h : ArtinGaloisNs3002 D D d α)
include h
theorem schemes_curves_le_lem_436 : W.AbsStruct68 ⊤ d := ⟨A.mvpoly_poly_tot_deg_exists_lem_44 _ ⟨by have := h.1; positivity, dvd_mul_right _ _⟩, fun α k i l => (A.val d α k i l).1⟩
theorem core_arithmetic_eq_lem_5852 : W.S j ≤ Qq W O d α j j' ∧ W.pS α (W.S j') ≤ Qq W O d α j j' :=
  ⟨le_inf (A.schemes_curves_le_lem_446 (dvd_mul_right _ _)) ((le_sup_left.trans le_sup_left).trans schemes_curves_le_lem_326),
    le_inf (fun _ ⟨_, m, e⟩ => e ▸ A.schemes_curves_mem_lem_222 h (A.schemes_curves_le_lem_446 dvd_rfl m)) ((le_sup_right.trans le_sup_left).trans schemes_curves_le_lem_326)⟩
section
variable (o : W.AbsStruct68 O d)
include o
theorem abs_le_of_sum_lem (l) : W.ζ 1 l / W.ζ α (W.i j') ∈ W.artinGaloisDef_822 (W.pS α (W.S j') ⊔ IsAbelianHeightsLePred24 W.F O) := by
  rw [← core_arithmetic_eq_lem_21856 h, ← (A.IsAbsPropPred42 _ _ _ _ h (core_arithmetic_eq_lem_25606 h)).1]
  exact schemes_curves_le_lem_248 (W.π α : W.F →+* W.F) (fun x m => schemes_curves_le_lem_326 (core_arithmetic_eq_zero_lem_70 x (A.schemes_curves_le_lem_56 m))) (o.2 _ (core_arithmetic_eq_lem_25606 h) _ l)
theorem schemes_curves_mem_lem_48 : (W.h (W.i j) j' α)⁻¹ ∈ Qq W O d α j j' := ⟨schemes_curves_le_lem_386 (A.schemes_curves_le_lem_448 h), schemes_curves_le_lem_360 (sup_le_sup_right le_sup_right _) (by
  obtain ⟨e, k⟩ := A.schemes_curves_eq_lem_188 h (W.i j) j'
  rw [k, mul_inv, ← inv_pow, inv_div, ← map_inv₀]
  exact mul_mem (pow_mem (abs_le_of_sum_lem A h o _) e) (schemes_curves_le_lem_326 (le_sup_left (a := W.pS α _) ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.2, rfl⟩)))⟩
theorem schemes_curves_exists_lem_42 : ∃ m, Qq W O d α j j' ≤ matrix_linear_iff_lem_906 (W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)) (W.h (W.i j) j' α) m := by
  have w : ∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F O) := fun l => schemes_curves_le_lem_360 A.schemes_curves_le_lem_56 (o.2 α h _ l)
  have m : W.h (W.i j) j' α ∈ _ := core_arithmetic_le_lem_10 schemes_curves_mem_lem_114 w _
  have s1 := (le_sup_left.trans schemes_curves_le_lem_326).trans (schemes_curves_le_lem_84 m)
  rw [matrix_linear_eq_lem_8044 A (dvd_mul_right _ _)]
  exact ⟨⟨A.schemes_curves_le_lem_448 h, m⟩, fun a u => (schemes_curves_le_lem_72 m (sup_le (sup_le s1 (A.schemes_curves_le_lem_126 h (A.prod_ne_zero_lem_6 j) (fun a => s1 (A.schemes_curves_mem_lem_20 a))
    (s1 (A.convex_measure_le_lem_3748.1 le_rfl).2.1) (fun l => schemes_curves_le_lem_84 _ (w l)) (abs_ne_zero_lem_48 _))) ((le_sup_right.trans schemes_curves_le_lem_326).trans (schemes_curves_le_lem_84 m))) u.2).imp
      fun n k => ⟨mul_mem (pow_mem (A.schemes_curves_le_lem_448 h) n) u.1, k⟩⟩
theorem schemes_curves_mem_lem_360 (u : a ∈ Qq W O d α j j') : W.d j b a ∈ Qq W O d α j j' := by
  obtain ⟨m, k⟩ := schemes_curves_exists_lem_42 A h o (j := j) (j' := j')
  have l : W.S j ⊔ W.B O (3 * d ^ 2) (W.i j) ≤ Qq W O d α j j' := (matrix_linear_eq_lem_8044 A (dvd_mul_right _ _)).le.trans
    (inf_le_inf_left _ (schemes_curves_le_lem_360 (sup_le_sup_right le_sup_left _)))
  have l' : _ ≤ AbelianHeightsNs16 (W.d j b) _ := fun _ m => ⟨l m, l (artin_galois_exists_of_submodule_lem A o.1 m)⟩
  exact (schemes_curves_ne_zero_lem_34 m (A.schemes_curves_ne_zero_lem_90 h (A.prod_ne_zero_lem_6 j)) l' (schemes_curves_le_lem_292 (l' m) (schemes_curves_mem_lem_48 A h o)) (k u)).2
end
theorem schemes_curves_le_lem_136 (l : W.S j ≤ (IsMvpolyPolyTotDegEqZeroPred2 δ).toSubring) : Qq W ⊤ d α j j' ≤ (IsMvpolyPolyTotDegEqZeroPred2 δ).toSubring := by
  obtain ⟨m, k⟩ := schemes_curves_exists_lem_42 A h (schemes_curves_le_lem_436 A h) (j := j) (j' := j')
  have l' := (matrix_linear_eq_lem_8044 A (dvd_mul_right 3 (d ^ 2))).le.trans fun _ u => schemes_curves_mem_lem_250 (sup_le l (schemes_curves_le_lem_420 (O := ⊤))) u.2
  exact k.trans (schemes_curves_ne_zero_lem_34 m (A.schemes_curves_ne_zero_lem_90 h (A.prod_ne_zero_lem_6 j)) l' ((IsMvpolyPolyTotDegEqZeroPred2 δ).inv_mem (l' m)))
theorem matrix_linear_eq_lem_128 : (of fun b i => W.d j i (W.π α ((W.P j').t b))) * MatrixLinearNs1444 W α j j' = 1 := mul_eq_one_comm.1 (Matrix.ext fun c i => by
  obtain ⟨δ, e⟩ : ∃ δ : Derivation ℤ W.F W.F, ∀ a, δ a = W.d j i a - ∑ b, W.d j i (W.π α ((W.P j').t b)) *
      W.π α (W.d j' b ((W.π α).symm a)) := ⟨W.d j i - ∑ b, W.d j i (W.π α ((W.P j').t b)) • schemesCurvesDef_762 (W.d j' b) (W.π α).toRingEquiv,
    fun a => congrArg (_ - ·) (MatrixLinearNs2048.P.core_arithmetic_eq_lem_10620 _ _ a)⟩
  have k : ∀ l, W.ζ 1 l / W.ζ α (W.i j') ∈ IsMvpolyPolyTotDegEqZeroPred2 δ := fun l => schemes_curves_mem_lem_250 (sup_le (by
    rintro _ ⟨x, m, rfl⟩
    refine (e _).trans (sub_eq_zero.2 ((((A.hk j j' d α h).1.ext i).2 ⟨x, m⟩).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (_ * W.π α ·) (((A.measurableDef_2 j').2.2.2.1 b _).trans (congrArg _ ((W.π α).symm_apply_apply x).symm)))))) schemes_curves_le_lem_420)
    (abs_le_of_sum_lem A h (schemes_curves_le_lem_436 A h) l)
  have linear_recurrence_eq_lem_486 : ∀ a, W.κ a ∈ (IsMvpolyPolyTotDegEqZeroPred2 δ).toSubring := fun a => schemes_curves_le_lem_420 (A.schemes_curves_mem_lem_334 ⊤ a)
  have linear_recurrence_eq_lem_500 : ∀ l, W.f (W.i j) l ∈ (IsMvpolyPolyTotDegEqZeroPred2 δ).toSubring := fun l =>
    (div_div_div_cancel_right₀ (A.schemes_curves_ne_zero_lem_82 h (A.prod_ne_zero_lem_6 j')) _ _ ▸ div_mem (k l) (k (W.i j)) : _ / _ ∈ IsMvpolyPolyTotDegEqZeroPred2 δ)
  have : δ _ = 0 := A.convex_measure_le_lem_3748.2 ⟨⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, (IsMvpolyPolyTotDegEqZeroPred2 δ).inv_mem (natCast_mem _ N), (IsMvpolyPolyTotDegEqZeroPred2 δ).inv_mem (core_arithmetic_le_lem_10 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 _)⟩ ((W.P j).t c).2
  rw [e, sub_eq_zero, ← (A.measurableDef_2 j).2.2.2.1, ((A.measurableDef_2 j).2.1.dt i c).1] at this
  rw [Matrix.mul_apply, one_apply, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact this.symm.trans ((em (i = c)).elim (fun z => by simp [z]) fun z => by simp [z, show ¬c = i from Ne.symm z]))
variable (int : MatrixLinearNs2048.CoreArithmeticNs1416)
include int
theorem matrix_linear_mem_lem_932 (l : W.S j ≤ S) (l' : W.pS α (W.S j') ≤ S) (t : ∀ b, ∀ a ∈ S, W.d j b a ∈ S) (J : ∀ a b, MatrixLinearNs1444 W α j j' a b ∈ S) (a b) :
    (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S := ((int _ _ _ _ _ _ _ _ _ _ _ _ (A.measurableDef_2 j).2.1 (A.measurableDef_2 j').2.1 (A.hk j j' d α h).1
  (matrix_linear_eq_lem_128 A h)).2 S (fun _ ⟨x, e⟩ => e ▸ l x.2) (fun _ ⟨x, e⟩ => l' ⟨x, x.2, e⟩) t J a b).symm
theorem artin_galois_mem_lem_32 (o : W.AbsStruct68 O d) : ∀ a b, (W.c j j' α)⁻¹ a b ∈ Qq W O d α j j' ∧ W.c j j' α a b ∈ Qq W O d α j j' :=
  matrix_linear_mem_lem_932 A h int (core_arithmetic_eq_lem_5852 A h).1 (core_arithmetic_eq_lem_5852 A h).2 (fun _ _ => schemes_curves_mem_lem_360 A h o) fun a b => ⟨schemes_curves_iff_lem_6.2 fun γ m => by
    have := congrArg (·.map (W.π (matrixMatrixDef_106 γ.1))) (matrix_linear_eq_lem_128 A h (j := j) (j' := j'))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [show (of fun b i => W.d j i (W.π α ((W.P j').t b))).map (W.π (matrixMatrixDef_106 γ.1)) = of fun b i => W.d j i (W.π α ((W.P j').t b)) from
      Matrix.ext fun b i =>
      schemes_curves_iff_lem_6.1 (schemes_curves_mem_lem_360 A h o ((core_arithmetic_eq_lem_5852 A h).2 ⟨_, ((W.P j').t b).2, rfl⟩)).1 γ m] at this
    exact Matrix.ext_iff.2 (left_inv_eq_right_inv (mul_eq_one_comm.1 this) (matrix_linear_eq_lem_128 A h)) a b,
  by
    have l : W.pS α (W.S j' ⊔ W.pS α⁻¹ (W.S j)) ≤ W.S j ⊔ W.pS α (W.S j') := map_le_iff_le_comap.2 (sup_le
      (fun x m => (le_sup_right : _ ≤ W.S j ⊔ W.pS α (W.S j')) (mvpoly_poly_iff_lem_50.2 ⟨x, m, rfl⟩)) (by
        rintro _ ⟨x, m, rfl⟩
        exact (le_sup_left : _ ≤ W.S j ⊔ W.pS α (W.S j')) (show W.π α (W.π α⁻¹ x) ∈ W.S j from (A.combinatorics_graph_eq_lem_44 h x).symm ▸ m)))
    exact schemes_curves_le_lem_248 (W.π α : W.F →+* W.F) (fun x m => schemes_curves_le_lem_326 (sup_le_sup_right l _ (core_arithmetic_eq_zero_lem_70 x m))) (schemes_curves_mem_lem_360 A (core_arithmetic_eq_lem_25606 h) o
      ((core_arithmetic_eq_lem_5852 A (core_arithmetic_eq_lem_25606 h)).2 (mvpoly_poly_iff_lem_50.2 ⟨_, ((W.P j).t a).2, (W.π α).eq_symm_apply.2 (A.combinatorics_graph_eq_lem_44 h _)⟩))).2⟩
omit A h

theorem matrixDef_8 : LinIndepAbsStruct := fun D C s K W l H N A j j' => by
  refine ⟨fun b a u => ?_, fun γ m => ?_, fun d α h => ⟨schemes_curves_le_lem_436 A h, fun O o => ⟨artin_galois_mem_lem_32 A h int o, A.schemes_curves_ne_zero_lem_90 h (A.prod_ne_zero_lem_6 j), schemes_curves_mem_lem_48 A h o,
    (core_arithmetic_eq_lem_5852 A h).2, fun a u => (schemes_curves_exists_lem_42 A h o).elim fun m k => (k u).imp fun n k => by
      rw [pow_succ' (W.h _ _ _) n, mul_assoc]; exact mul_mem m k⟩⟩⟩
  · obtain ⟨M, m, k⟩ := A.polynomial_rings_prop_lem_952 a
    exact ((matrix_linear_eq_lem_8044 A m.2).le (artin_galois_exists_of_submodule_lem A (A.mvpoly_poly_tot_deg_exists_lem_44 M m) ((matrix_linear_eq_lem_8044 A m.2).ge ⟨k, u⟩))).2
  have f : ∀ a ∈ W.S j' ⊔ W.S j, W.π (matrixMatrixDef_106 γ.1) a = a := fun a u => schemes_curves_iff_lem_6.1 (sup_le (A.schemes_curves_le_lem_446 dvd_rfl) (A.schemes_curves_le_lem_446 dvd_rfl) u) γ m
  refine matrix_linear_mem_lem_932 A (matrix_linear_mem_lem_924 m) int le_sup_left (fun _ ⟨x, u, e⟩ => le_sup_right (a := W.S j) ((e.symm.trans (A.schemes_curves_exists_lem_186 m u)).symm ▸ u))
    (fun _ _ => schemes_curves_mem_lem_344 A) fun a b => ?_
  have := schemes_curves_mem_lem_344 A (b := b) (le_sup_right (a := W.S j') ((W.P j).t a).2)
  rw [MatrixLinearNs1444, of_apply, (W.π _).symm_apply_eq.2 (A.schemes_curves_exists_lem_186 m ((W.P j).t a).2).symm, f _ this, sup_comm]
  exact this
omit int
theorem schemes_curves_le_lem_462 (A : W.SchemesCurvesNs726 H N) {σ u Ψ} (f : ConvexMeasureConeNs2 K σ) (t : W.ConvexMeasureNs1594 σ u Ψ) {e e' : W.F →+* W.F} (k : ∀ a, e (W.κ a) = W.κ a)
    (k' : ∀ a, e' (W.κ a) = W.κ a) (q : ∀ l, Ψ (e (W.f (W.i j) l)) = e' (W.f (W.i j) l)) : ∀ a ∈ W.S j, Ψ (e a) = e' a := by
  have linear_recurrence_eq_lem_486 : ∀ a, W.κ a ∈ ((Ψ.toRingHom.comp e).eqLocusField e').toSubring := fun a => by
    obtain ⟨c, p, -, r⟩ := A.ackermannBound a
    show Ψ (e _) = _
    rw [k, k', r]
    exact t.cs c c (p ▸ (f _ (a : K).2).symm)
  exact A.convex_measure_le_lem_3748.2 ⟨⟨linear_recurrence_eq_lem_486, q⟩, Subfield.inv_mem _ (natCast_mem _ N), Subfield.inv_mem _ (core_arithmetic_le_lem_10 linear_recurrence_eq_lem_486 q _)⟩
theorem sum_eq_lem_676 (A : W.SchemesCurvesNs726 H N) {σ u Ψ y y' z} (t : W.ConvexMeasureNs1594 σ u Ψ) (m : C.SchemesCurvesNs244 σ y y' u) (e : W.PolynomialRingsNs1928 y a z) : W.PolynomialRingsNs1928 y' (Ψ a) (σ z) :=
  let ⟨M, k, v⟩ := A.polynomial_rings_prop_lem_952 a; (t.lv M k a).2 v y y' u z m artin_galois_eq_lem_6518 e
theorem schemes_curves_le_lem_6 (A : W.SchemesCurvesNs726 H N) {σ u y y'} (f : ConvexMeasureConeNs2 K σ) (m : C.SchemesCurvesNs244 σ y y' u) (l : W.S j ≤ W.L y) : W.S j ≤ W.L y' := fun a k => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have := (sum_eq_lem_676 (a := a) A t m (matrix_linear_eq_lem_6814 (C.wf _ _ _ _ m).1 ⟨a, l k⟩)).convex_measure_mem_lem_12
  rwa [show Ψ a = a from schemes_curves_le_lem_462 A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _) a k] at this
theorem schemes_curves_eq_lem_2044 (A : W.SchemesCurvesNs726 H N) {y} (m : y ∈ D.X) (l : W.S j ≤ W.L y) {g g' : CoreArithmeticNs1920 s.N ℂ} (e : g * W.E j y = g' * W.E j y) : g = g' := by
  obtain ⟨⟨k, a⟩, b, -⟩ := A.fr j y _ (artin_galois_eq_of_prime_lem_122 m l)
  have : LinearMap.range (W.E j y).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (((rank_mul_eq_right_of_isUnit_det k _
    ((isUnit_iff_isUnit_det k).1 a.1.1)).symm.trans (b k a).1.1).trans (Module.finrank_fin_fun ℂ).symm)
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this v
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, e]
theorem schemes_curves_eq_lem_220 (int : MatrixLinearNs2048.CoreArithmeticNs1416) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) : IsSchemesCurvesLePred34 := fun D C s K W l H N A j j' σ d α β y y' u u' f h m m' abs_exists_lem_148 => by
  obtain ⟨β', h', k, -⟩ := (polynomial_rings_eq_lem_5700 D C σ d α y y' u h m).1 _ _ m'
  obtain rfl := ((polynomial_rings_eq_lem_5700 D C σ d α y y' u h m).2.1 _ _ _ _ m' abs_exists_lem_148).1 _ k
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have z := t.hk d α β' _ _ _ h h' m' abs_exists_lem_148
  have s1 : ∀ a ∈ W.S j, Ψ a = a := schemes_curves_le_lem_462 A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _)
  have s2 : ∀ a ∈ W.S j', Ψ (W.π α a) = W.π β' a := schemes_curves_le_lem_462 A f t (e := W.π α) (e' := W.π β') A.schemes_curves_iff_lem_160 A.schemes_curves_iff_lem_160 fun l => by
    show Ψ (W.π α _) = W.π β' _
    rw [A.schemes_curves_mem_lem_142 h, A.schemes_curves_mem_lem_142 h', ← div_div_div_cancel_right₀ (A.prod_ne_zero_lem_6 j), map_div₀, z, z, div_div_div_cancel_right₀ (A.prod_ne_zero_lem_6 j)]
  have witt_subspace_eq_lem_2272 : ∀ b, ∀ a ∈ Qq W ⊤ d α j j', Ψ (W.d j b a) = W.d j b (Ψ a) := fun b a v => Ψ.eq_symm_apply.1 (sub_eq_zero.1
    (schemes_curves_le_lem_136 A h (δ := W.d j b - schemesCurvesDef_762 (W.d j b) Ψ.symm) (fun x k => sub_eq_zero.2 (Ψ.eq_symm_apply.2
      ((s1 _ (IsZmodEqPred32 A k)).trans (congrArg _ (s1 x k).symm)))) v))
  have c : (W.c j j' α).map Ψ.toRingHom = W.c j j' β' := by
    have r := (A.hk j j' d α h).1
    have r' := (A.hk j j' d β' h').1
    have e1 : Ψ.toRingHom.comp (W.S j).subtype = (W.S j).subtype := RingHom.ext fun a => s1 _ a.2
    have e2 : Ψ.toRingHom.comp ((W.π α : W.F →+* W.F).comp (W.S j').subtype) = (W.π β' : W.F →+* W.F).comp (W.S j').subtype :=
      RingHom.ext fun a => s2 _ a.2
    have matrix_linear_eq_lem_9940 : ∀ i a, Ψ.toRingHom (W.d j i ((W.π α : W.F →+* W.F).comp (W.S j').subtype a)) =
        W.d j i ((W.π β' : W.F →+* W.F).comp (W.S j').subtype a) := fun i a =>
      (witt_subspace_eq_lem_2272 i _ ((core_arithmetic_eq_lem_5852 A h).2 ⟨_, a.2, rfl⟩)).trans (congrArg _ (s2 _ a.2))
    have matrix_linear_eq_lem_662 : ∀ i, ((W.c j j' α).map (W.d j i)).map Ψ.toRingHom = ((W.c j j' α).map Ψ.toRingHom).map (W.d j i) := fun i =>
      Matrix.ext fun a b => witt_subspace_eq_lem_2272 i _ (artin_galois_mem_lem_32 A h int (schemes_curves_le_lem_436 A h) a b).2
    refine (int _ _ _ _ _ _ _ _ _ _ _ _ (A.measurableDef_2 j).2.1 (A.measurableDef_2 j').2.1 r' (matrix_linear_eq_lem_128 A h')).1 _ ?_
    generalize (W.π α : W.F →+* W.F).comp (W.S j').subtype = φ at *
    generalize (W.π β' : W.F →+* W.F).comp (W.S j').subtype = φ' at *
    generalize (W.S j).subtype = φ₀ at *
    generalize Ψ.toRingHom = ψ at *
    have m1 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ₀).map ψ = X.map φ₀ := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e1)
    have log_sum_prod_exists_lem : ∀ {p q : Type} (X : Matrix p q _), (X.map φ).map ψ = X.map φ' := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e2)
    refine ⟨r'.ext, ⟨r.lie.1.map ψ.mapMatrix, ?_⟩, ?_, fun i => ?_, ?_⟩
    · have := MatrixLinearNs2048.P.core_arithmetic_eq_of_matrix_lem_398 r.lie.2 ψ
      simp only [m1, log_sum_prod_exists_lem] at this
      exact this
    · have := congrArg (ψ ∘ ·) r.convexMeasureDef_370
      simp only [MatrixLinearNs2048.MatrixLinearNs1610.ad, MatrixLinearNs2048.P.sum_eq_lem_322, MatrixLinearNs2048.P.matrix_eq_lem_374, log_sum_prod_exists_lem, map_comp_sub, ← Function.comp_assoc, ← RingHom.coe_comp, e1, e2] at this
      exact this
    · have := congrArg ψ.mapMatrix (r.flat i)
      rw [map_add, map_mul, map_mul, MatrixLinearNs2048.MatrixLinearNs1610.convex_measure_le_lem_46, map_sum] at this
      simp only [RingHom.mapMatrix_apply, matrix_linear_eq_lem_662, m1, Matrix.map_smul' _ _ _ ψ.map_mul, log_sum_prod_exists_lem, matrix_linear_eq_lem_9940] at this
      exact this
    · have := congrArg (·.map ψ) r.jac
      simp only [Matrix.map_mul, m1, log_sum_prod_exists_lem] at this
      exact this.trans (congrArg (· * _) (Matrix.ext fun b i => matrix_linear_eq_lem_9940 i _))
  have c1 : ∀ a b z, W.PolynomialRingsNs1928 y (W.c j j' α a b) z → W.PolynomialRingsNs1928 y' (W.c j j' β' a b) (σ z) := fun a b z e => c ▸ sum_eq_lem_676 A t m e
  refine ⟨h', c1, fun i l w e => z i l ▸ sum_eq_lem_676 A t m e, fun g g' k l l' e => ?_⟩
  obtain ⟨c₀, p, q⟩ := (A.hk j j' d α h).2 y (C.wf _ _ _ _ m).1 l l'
  obtain ⟨c₁, p', q'⟩ := (A.hk j j' d β' h').2 y' (C.wf _ _ _ _ m).2.1 (schemes_curves_le_lem_6 A f m l) (schemes_curves_le_lem_6 A f m' l')
  rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← schemes_curves_eq_lem_2044 A (C.wf _ _ _ _ m).1 l e,
    Matrix.map_mul, show c₁ = c₀.map σ from Matrix.ext fun a b => (p' a b).matrix_linear_eq_of_mvpoly_poly_lem_8 (c1 a b _ (p a b))]
end PureShimura.PolynomialRingsNs526.SchemesCurvesNs568
