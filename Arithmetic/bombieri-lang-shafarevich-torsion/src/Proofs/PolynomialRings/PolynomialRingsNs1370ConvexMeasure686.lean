import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs2040
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial PolynomialRingsNs
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

abbrev convexMeasureDef_686 : Filter ℕ := hyperfilter ℕ
def IsMvpolyPolyCoeffEventuallyPred {X : Type} (a : Germ convexMeasureDef_686 X) : ℕ → X := Quotient.out a
section
variable {X : Type}
theorem polynomial_rings_eventually_lem_26 (a : Germ convexMeasureDef_686 X) : ((IsMvpolyPolyCoeffEventuallyPred a : ℕ → X) : Germ convexMeasureDef_686 X) = a := Quotient.out_eq' a
theorem polynomial_rings_iff_lem_82 (f : ℕ → X) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (f : Germ convexMeasureDef_686 X) n = f n := Germ.coe_eq.1 (polynomial_rings_eventually_lem_26 _)
theorem polynomial_rings_iff_lem_360 {a b : Germ convexMeasureDef_686 X} : a = b ↔ ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n = IsMvpolyPolyCoeffEventuallyPred b n :=
  ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h => (polynomial_rings_eventually_lem_26 a).symm.trans ((Germ.coe_eq.2 h).trans (polynomial_rings_eventually_lem_26 b))⟩
theorem polynomial_rings_eventually_lem_32 (c : ℕ) : ∀ᶠ n in convexMeasureDef_686, c ≤ n := (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop c)
theorem polynomial_rings_eventually_lem_54 {p : ℕ → Prop} (h : ¬ ∀ᶠ n in convexMeasureDef_686, p n) : ∀ᶠ n in convexMeasureDef_686, ¬ p n := Ultrafilter.eventually_not.2 h
theorem artin_galois_eventually_lem_20 {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in convexMeasureDef_686, m n ≤ b) : ∃ e ≤ b, ∀ᶠ n in convexMeasureDef_686, m n = e := by
  obtain ⟨e, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun e n => m n = e)
    (Set.finite_Iic b)).1 (h.mono fun n h => ⟨_, h, rfl⟩)
  exact ⟨e, h1, h2⟩
theorem artin_galois_eventually_lem_82 {p : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in convexMeasureDef_686, p n (x n)) : ∀ᶠ n in convexMeasureDef_686, ∀ x, p n x := by
  by_contra e
  obtain ⟨x, hx⟩ := ((polynomial_rings_eventually_lem_54 e).mono fun _ => not_forall.1).choice
  obtain ⟨n, a, b⟩ := (hx.and (h x)).exists
  exact a b
def suppCoeffDef {τ : Type} (n : ℕ) (y : τ → Germ convexMeasureDef_686 X) : τ → X := fun i => IsMvpolyPolyCoeffEventuallyPred (y i) n
theorem polynomial_rings_eventually_lem_4 {τ : Type} [Finite τ] (x : ℕ → τ → X) : ∃ y : τ → Germ convexMeasureDef_686 X, ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n y = x n :=
  ⟨fun i => (fun n => x n i : ℕ → X), (eventually_all.2 fun i => polynomial_rings_iff_lem_82 fun n => x n i).mono fun _ => _root_.funext⟩
theorem polynomial_rings_eventually_lem_46 {τ : Type} [Finite τ] {p : ℕ → (τ → X) → Prop} (h : ∀ y : τ → Germ convexMeasureDef_686 X, ∀ᶠ n in convexMeasureDef_686, p n (suppCoeffDef n y)) :
    ∀ᶠ n in convexMeasureDef_686, ∀ x, p n x := artin_galois_eventually_lem_82 fun x => (polynomial_rings_eventually_lem_4 x).elim fun y e => (e.and (h y)).mono fun _ a => a.1 ▸ a.2
end

variable {K τ τ' : Type} [Field K]
abbrev artinGaloisDef_1108 (K : Type) [Field K] : (ℕ → K) →+* Germ convexMeasureDef_686 K := Germ.coeRingHom convexMeasureDef_686
abbrev polynomialRingsDef_508 (K : Type) [Field K] : Algebra K (Germ convexMeasureDef_686 K) := ((artinGaloisDef_1108 K).comp (Pi.constRingHom ℕ K)).toAlgebra
instance [CharZero K] : CharZero (Germ convexMeasureDef_686 K) := ((artinGaloisDef_1108 K).comp (Pi.constRingHom ℕ K)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
instance [IsAlgClosed K] : IsAlgClosed (Germ convexMeasureDef_686 K) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := artinGaloisDef_1108 K) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => K) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨artinGaloisDef_1108 K x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from _root_.funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => K) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
theorem polynomial_rings_eventually_lem_76 {a : Germ convexMeasureDef_686 K} {f : ℕ → K} (h : a = f) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n = f n := h ▸ polynomial_rings_iff_lem_82 f
theorem core_arithmetic_eq_zero_lem_248 : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (0 : Germ convexMeasureDef_686 K) n = 0 := polynomial_rings_iff_lem_82 fun _ => 0
theorem polynomial_rings_eventually_lem_12 : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (1 : Germ convexMeasureDef_686 K) n = 1 := polynomial_rings_iff_lem_82 fun _ => 1
theorem polynomial_rings_eventually_lem_44 (a b : Germ convexMeasureDef_686 K) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (a + b) n = IsMvpolyPolyCoeffEventuallyPred a n + IsMvpolyPolyCoeffEventuallyPred b n :=
  polynomial_rings_eventually_lem_76 (f := IsMvpolyPolyCoeffEventuallyPred a + IsMvpolyPolyCoeffEventuallyPred b) (by rw [Germ.coe_add, polynomial_rings_eventually_lem_26, polynomial_rings_eventually_lem_26])
theorem polynomial_rings_eventually_lem_20 (a b : Germ convexMeasureDef_686 K) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (a * b) n = IsMvpolyPolyCoeffEventuallyPred a n * IsMvpolyPolyCoeffEventuallyPred b n :=
  polynomial_rings_eventually_lem_76 (f := IsMvpolyPolyCoeffEventuallyPred a * IsMvpolyPolyCoeffEventuallyPred b) (by rw [Germ.coe_mul, polynomial_rings_eventually_lem_26, polynomial_rings_eventually_lem_26])
theorem polynomial_rings_eventually_lem (a : Germ convexMeasureDef_686 K) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (-a) n = -IsMvpolyPolyCoeffEventuallyPred a n := polynomial_rings_eventually_lem_76 (f := -IsMvpolyPolyCoeffEventuallyPred a) (by rw [Germ.coe_neg, polynomial_rings_eventually_lem_26])
theorem polynomial_rings_eventually_lem_62 (a : Germ convexMeasureDef_686 K) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a⁻¹ n = (IsMvpolyPolyCoeffEventuallyPred a n)⁻¹ := polynomial_rings_eventually_lem_76 (f := (IsMvpolyPolyCoeffEventuallyPred a)⁻¹) (by rw [Germ.coe_inv, polynomial_rings_eventually_lem_26])
theorem polynomial_rings_eventually_lem_48 (a b : Germ convexMeasureDef_686 K) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (a / b) n = IsMvpolyPolyCoeffEventuallyPred a n / IsMvpolyPolyCoeffEventuallyPred b n :=
  polynomial_rings_eventually_lem_76 (f := IsMvpolyPolyCoeffEventuallyPred a / IsMvpolyPolyCoeffEventuallyPred b) (by rw [Germ.coe_div, polynomial_rings_eventually_lem_26, polynomial_rings_eventually_lem_26])
theorem polynomial_rings_iff_lem_116 {a : Germ convexMeasureDef_686 K} : a = 0 ↔ ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n = 0 :=
  ⟨fun h => h ▸ core_arithmetic_eq_zero_lem_248, fun h => (polynomial_rings_eventually_lem_26 a).symm.trans (Germ.coe_eq.2 h)⟩
theorem polynomial_rings_eventually_lem_28 {a : Germ convexMeasureDef_686 K} (h : a ≠ 0) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n ≠ 0 := polynomial_rings_eventually_lem_54 (mt polynomial_rings_iff_lem_116.2 h)
theorem abelian_heights_ne_zero_lem_360 {y : τ → Germ convexMeasureDef_686 K} (h : y ≠ 0) : ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n y ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i hi => (polynomial_rings_eventually_lem_28 hi).mono fun _ a => Function.ne_iff.2 ⟨i, a⟩
def polynomialRingsDef_926 (E : ℕ → Subfield K) : Subfield (Germ convexMeasureDef_686 K) where
  carrier := {a | ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n ∈ E n}
  mul_mem' {a b} h h' := by filter_upwards [h, h', polynomial_rings_eventually_lem_20 a b] with n x y z using z ▸ mul_mem x y
  one_mem' := polynomial_rings_eventually_lem_12.mono fun _ h => by rw [h]; exact one_mem _
  add_mem' {a b} h h' := by filter_upwards [h, h', polynomial_rings_eventually_lem_44 a b] with n x y z using z ▸ add_mem x y
  zero_mem' := core_arithmetic_eq_zero_lem_248.mono fun _ h => by rw [h]; exact zero_mem _
  neg_mem' {a} h := by filter_upwards [h, polynomial_rings_eventually_lem a] with n x z using z ▸ neg_mem x
  inv_mem' a h := by filter_upwards [h, polynomial_rings_eventually_lem_62 a] with n x z using z ▸ inv_mem x

def val_mem_lem (n : ℕ) (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) : MvPolynomial τ K := ∑ α ∈ A.support, monomial α (IsMvpolyPolyCoeffEventuallyPred (A.coeff α) n)
variable {A B : MvPolynomial τ (Germ convexMeasureDef_686 K)}
open Classical in
theorem mvpoly_poly_supp_eventually_lem (n : ℕ) (α : τ →₀ ℕ) : (val_mem_lem n A).coeff α = if α ∈ A.support then IsMvpolyPolyCoeffEventuallyPred (A.coeff α) n else 0 := by
  simp only [val_mem_lem, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
theorem mvpoly_poly_coeff_eventually_lem_4 : ∀ᶠ n in convexMeasureDef_686, ∀ (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) α, (val_mem_lem n A).coeff α = IsMvpolyPolyCoeffEventuallyPred (A.coeff α) n :=
  (core_arithmetic_eq_zero_lem_248 (K := K)).mono fun n h A α => by
    rw [mvpoly_poly_supp_eventually_lem]
    split_ifs with e
    exacts [rfl, by rw [notMem_support_iff.1 e, h]]
theorem weighted_homog_supp_coeff_ne_zero_lem {n : ℕ} {α : τ →₀ ℕ} (h : (val_mem_lem n A).coeff α ≠ 0) : A.coeff α ≠ 0 := fun e =>
  h (by rw [mvpoly_poly_supp_eventually_lem, if_neg (notMem_support_iff.2 e)])
theorem weighted_homog_prop_lem_6 {M : Type} [AddCommMonoid M] {w : τ → M} {e : M} (h : A.IsWeightedHomogeneous w e) (n : ℕ) :
    (val_mem_lem n A).IsWeightedHomogeneous w e := fun _ a => h (weighted_homog_supp_coeff_ne_zero_lem a)
theorem mvpoly_poly_supp_eventually_lem_16 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (val_mem_lem n A).IsHomogeneous e := weighted_homog_prop_lem_6 h n
theorem supp_eventually_of_mvpoly_poly_lem (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) : ∀ᶠ n in convexMeasureDef_686, (val_mem_lem n A).support = A.support := by
  filter_upwards [mvpoly_poly_coeff_eventually_lem_4 (τ := τ) (K := K), (eventually_all_finset A.support).2 fun α h => polynomial_rings_eventually_lem_28 (mem_support_iff.1 h)]
    with n a b
  exact Finset.ext fun α => ⟨fun h => mem_support_iff.2 (weighted_homog_supp_coeff_ne_zero_lem (mem_support_iff.1 h)),
    fun h => mem_support_iff.2 ((a A α).trans_ne (b α h))⟩
theorem tot_deg_eventually_of_mvpoly_poly_lem (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) : ∀ᶠ n in convexMeasureDef_686, (val_mem_lem n A).totalDegree = A.totalDegree :=
  (supp_eventually_of_mvpoly_poly_lem A).mono fun _ h => by rw [totalDegree, h, totalDegree]
theorem supp_iff_lem_60 {e : ℕ} (h : ∀ᶠ n in convexMeasureDef_686, (val_mem_lem n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (h.and (supp_eventually_of_mvpoly_poly_lem A)).exists.elim fun _ a _ b => a.1 (mem_support_iff.1 (a.2.ge (mem_support_iff.2 b)))
theorem mvpoly_poly_iff_lem_28 : A = B ↔ ∀ᶠ n in convexMeasureDef_686, val_mem_lem n A = val_mem_lem n B := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  MvPolynomial.ext _ _ fun α => polynomial_rings_iff_lem_360.2 ((h.and mvpoly_poly_coeff_eventually_lem_4).mono fun _ a => by rw [← a.2, ← a.2, a.1])⟩
theorem mvpoly_poly_eventually_lem_26 (n : ℕ) : val_mem_lem n (0 : MvPolynomial τ (Germ convexMeasureDef_686 K)) = 0 := by simp [val_mem_lem]
theorem polynomial_rings_eventually_lem_50 (h : A ≠ 0) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n A ≠ 0 := polynomial_rings_eventually_lem_54 fun e => h (mvpoly_poly_iff_lem_28.2 (e.mono fun n a => a.trans (mvpoly_poly_eventually_lem_26 n).symm))
theorem mvpoly_poly_eventually_lem_28 (h : PolynomialRingsNs232 A) : ∀ᶠ n in convexMeasureDef_686, PolynomialRingsNs232 (val_mem_lem n A) :=
  (polynomial_rings_eventually_lem_50 h.1).mono fun n a => (PolynomialRingsNs232.tot_deg_eq_lem_24 (mvpoly_poly_supp_eventually_lem_16 h.2 n) a).1
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_28 (P : MvPolynomial τ (ℕ → K)) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (map (artinGaloisDef_1108 K) P) = map (Pi.evalRingHom (fun _ => K) n) P := by
  filter_upwards [mvpoly_poly_coeff_eventually_lem_4 (τ := τ) (K := K), (eventually_all_finset P.support).2 fun α _ => polynomial_rings_iff_lem_82 (P.coeff α),
    core_arithmetic_eq_zero_lem_248 (K := K)] with n a b c
  ext α
  rw [a, coeff_map, coeff_map]
  by_cases e : α ∈ P.support
  exacts [b α e, by rw [notMem_support_iff.1 e, map_zero, c, map_zero]]
theorem mvpoly_poly_eventually_lem_34 (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) : ∃ P, map (artinGaloisDef_1108 K) P = A := map_surjective _ Quot.mk_surjective A
theorem mvpoly_poly_eventually_lem_10 (P : MvPolynomial τ K) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (map ((artinGaloisDef_1108 K).comp (Pi.constRingHom ℕ K)) P) = P :=
  (polynomial_rings_eventually_of_mvpoly_poly_lem_28 (map (Pi.constRingHom ℕ K) P)).mono fun _ h => by rw [← map_map, h, map_map]; exact map_id P
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_12 [Finite τ] (F : τ → MvPolynomial τ' (Germ convexMeasureDef_686 K)) (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) :
    ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (bind₁ F A) = bind₁ (fun i => val_mem_lem n (F i)) (val_mem_lem n A) := by
  obtain ⟨A, rfl⟩ := mvpoly_poly_eventually_lem_34 A
  choose G e using fun i => mvpoly_poly_eventually_lem_34 (F i)
  obtain rfl := _root_.funext e
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_28 A, polynomial_rings_eventually_of_mvpoly_poly_lem_28 (bind₁ G A), eventually_all.2 fun i => polynomial_rings_eventually_of_mvpoly_poly_lem_28 (G i)] with n a b c
  rw [← map_bind₁, a, b, map_bind₁, _root_.funext c]
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_14 (A B : MvPolynomial τ (Germ convexMeasureDef_686 K)) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (A + B) = val_mem_lem n A + val_mem_lem n B := by
  obtain ⟨A, rfl⟩ := mvpoly_poly_eventually_lem_34 A
  obtain ⟨B, rfl⟩ := mvpoly_poly_eventually_lem_34 B
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_28 A, polynomial_rings_eventually_of_mvpoly_poly_lem_28 B, polynomial_rings_eventually_of_mvpoly_poly_lem_28 (A + B)] with n a b c
  rw [← map_add, a, b, c, map_add]
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_10 (A B : MvPolynomial τ (Germ convexMeasureDef_686 K)) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (A * B) = val_mem_lem n A * val_mem_lem n B := by
  obtain ⟨A, rfl⟩ := mvpoly_poly_eventually_lem_34 A
  obtain ⟨B, rfl⟩ := mvpoly_poly_eventually_lem_34 B
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_28 A, polynomial_rings_eventually_of_mvpoly_poly_lem_28 B, polynomial_rings_eventually_of_mvpoly_poly_lem_28 (A * B)] with n a b c
  rw [← map_mul, a, b, c, map_mul]
theorem mvpoly_poly_eventually_lem_36 (c : Germ convexMeasureDef_686 K) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (C c : MvPolynomial τ _) = C (IsMvpolyPolyCoeffEventuallyPred c n) :=
  (polynomial_rings_eventually_of_mvpoly_poly_lem_28 (C (IsMvpolyPolyCoeffEventuallyPred c) : MvPolynomial τ _)).mono fun _ h => by
    rw [map_C, map_C, show artinGaloisDef_1108 K (IsMvpolyPolyCoeffEventuallyPred c) = c from polynomial_rings_eventually_lem_26 c] at h; exact h
theorem mvpoly_poly_deriv_eventually_lem_6 (i : τ) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (X i : MvPolynomial τ (Germ convexMeasureDef_686 K)) = X i :=
  (polynomial_rings_eventually_of_mvpoly_poly_lem_28 (X i : MvPolynomial τ (ℕ → K))).mono fun _ h => by rwa [map_X, map_X] at h
theorem deriv_eventually_of_mvpoly_poly_lem (i : τ) (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n (pderiv i A) = pderiv i (val_mem_lem n A) := by
  obtain ⟨A, rfl⟩ := mvpoly_poly_eventually_lem_34 A
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_28 A, polynomial_rings_eventually_of_mvpoly_poly_lem_28 (pderiv i A)] with n a b
  rw [pderiv_map, a, b, pderiv_map]
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_18 (y : τ → Germ convexMeasureDef_686 K) (A : MvPolynomial τ (Germ convexMeasureDef_686 K)) :
    ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (eval y A) n = eval (suppCoeffDef n y) (val_mem_lem n A) := by
  obtain ⟨A, rfl⟩ := mvpoly_poly_eventually_lem_34 A
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_28 A, polynomial_rings_eventually_lem_76 (a := eval y (map (artinGaloisDef_1108 K) A)) (f := eval (fun i => IsMvpolyPolyCoeffEventuallyPred (y i)) A) (by
    refine Eq.trans ?_ (eval₂_comp (artinGaloisDef_1108 K) (fun i => IsMvpolyPolyCoeffEventuallyPred (y i)) A).symm
    rw [eval_map]
    exact congrArg (eval₂ _ · A) (_root_.funext fun i => (polynomial_rings_eventually_lem_26 (y i)).symm))] with n a b
  rw [a, b, eval_map]
  exact eval₂_comp (Pi.evalRingHom (fun _ => K) n) _ A
theorem artin_galois_eq_zero_of_mvpoly_poly_lem_94 {y : τ → Germ convexMeasureDef_686 K} : eval y A = 0 ↔ ∀ᶠ n in convexMeasureDef_686, eval (suppCoeffDef n y) (val_mem_lem n A) = 0 :=
  polynomial_rings_iff_lem_116.trans (eventually_congr ((polynomial_rings_eventually_of_mvpoly_poly_lem_18 y A).mono fun _ h => by rw [h]))

variable [Finite τ]
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_24 (P : ℕ → MvPolynomial τ K) {b : ℕ} (h : ∀ᶠ n in convexMeasureDef_686, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in convexMeasureDef_686, val_mem_lem n A = P n := by
  classical
  refine ⟨_, ((polynomial_rings_eventually_of_mvpoly_poly_lem_28 (∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset,
    monomial α fun n => (P n).coeff α)).and h).mono fun n a => a.1.trans (MvPolynomial.ext _ _ fun α => ?_)⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  · rfl
  · exact (map_zero _).trans (notMem_support_iff.1 fun q => e ((Set.Finite.mem_toFinset _).2
      ((le_totalDegree q).trans a.2))).symm
theorem abs_iff_lem_190 : A ∣ B ↔ ∀ᶠ n in convexMeasureDef_686, val_mem_lem n A ∣ val_mem_lem n B := by
  refine ⟨fun ⟨c, h⟩ => (polynomial_rings_eventually_of_mvpoly_poly_lem_10 A c).mono fun n a => ⟨_, h ▸ a⟩, fun h => ?_⟩
  rcases eq_or_ne B 0 with rfl | b
  · exact dvd_zero A
  obtain ⟨c, hc⟩ := h.choice
  obtain ⟨c', e⟩ := polynomial_rings_eventually_of_mvpoly_poly_lem_24 c (b := B.totalDegree) (by
    filter_upwards [hc, polynomial_rings_eventually_lem_50 b, tot_deg_eventually_of_mvpoly_poly_lem B] with n x y z
    exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
  exact ⟨c', mvpoly_poly_iff_lem_28.2 (by filter_upwards [hc, e, polynomial_rings_eventually_of_mvpoly_poly_lem_10 A c'] with n x y z using by rw [z, y, x])⟩
theorem mvpoly_poly_prime_iff_lem_2 : IsUnit A ↔ ∀ᶠ n in convexMeasureDef_686, IsUnit (val_mem_lem n A) := by
  rw [isUnit_iff_dvd_one, abs_iff_lem_190]
  exact eventually_congr ((mvpoly_poly_eventually_lem_10 (1 : MvPolynomial τ K)).mono fun _ h => by
    rw [map_one] at h; rw [h, isUnit_iff_dvd_one])
theorem prime_iff_lem_34 : Prime A ↔ ∀ᶠ n in convexMeasureDef_686, Prime (val_mem_lem n A) := by
  simp only [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun h => ⟨fun u => ((mvpoly_poly_prime_iff_lem_2.1 u).and h).exists.elim fun _ a => a.2.not_isUnit a.1,
    fun b c e => ?_⟩⟩
  · filter_upwards [polynomial_rings_eventually_lem_54 (mt mvpoly_poly_prime_iff_lem_2.2 h.not_isUnit), artin_galois_eventually_lem_82 (p := fun n (x : _ × _) => val_mem_lem n A = x.1 * x.2 →
      IsUnit x.1 ∨ IsUnit x.2) fun x => by
        by_cases e : ∀ᶠ n in convexMeasureDef_686, val_mem_lem n A = (x n).1 * (x n).2
        · obtain ⟨b, hb⟩ := polynomial_rings_eventually_of_mvpoly_poly_lem_24 (fun n => (x n).1) (b := A.totalDegree) (by
            filter_upwards [e, polynomial_rings_eventually_lem_50 h.ne_zero, tot_deg_eventually_of_mvpoly_poly_lem A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro _ x.symm) y)
          obtain ⟨c, hc⟩ := polynomial_rings_eventually_of_mvpoly_poly_lem_24 (fun n => (x n).2) (b := A.totalDegree) (by
            filter_upwards [e, polynomial_rings_eventually_lem_50 h.ne_zero, tot_deg_eventually_of_mvpoly_poly_lem A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
          rcases h.isUnit_or_isUnit (mvpoly_poly_iff_lem_28.2 (by
            filter_upwards [e, hb, hc, polynomial_rings_eventually_of_mvpoly_poly_lem_10 b c] with n x y z w using by rw [w, y, z, x])) with u | u
          exacts [((mvpoly_poly_prime_iff_lem_2.1 u).and hb).mono fun _ a _ => .inl (a.2 ▸ a.1),
            ((mvpoly_poly_prime_iff_lem_2.1 u).and hc).mono fun _ a _ => .inr (a.2 ▸ a.1)]
        · exact (polynomial_rings_eventually_lem_54 e).mono fun _ a b => (a b).elim] with n a b
    exact ⟨a, fun x y => b (x, y)⟩
  · exact (Ultrafilter.eventually_or.1 ((h.and (polynomial_rings_eventually_of_mvpoly_poly_lem_10 b c)).mono fun _ a => a.1.isUnit_or_isUnit (e ▸ a.2))).imp
      mvpoly_poly_prime_iff_lem_2.2 mvpoly_poly_prime_iff_lem_2.2

theorem transfer [IsAlgClosed K] {Z : Set (MvPolynomial τ K)} {H : MvPolynomial τ K}
    (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y H = 0) {L : Type} [Field L] [Algebra K L] (y : τ → L)
    (hy : ∀ G ∈ Z, aeval y G = 0) : aeval y H = 0 := by
  obtain ⟨n, hn⟩ : H ∈ (Ideal.span Z).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x fun G e => hx G (Ideal.subset_span e)
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial τ K →ₐ[K] L))).2 hy hn))

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
