import Proofs.Derivation.DerivationMvpolyPoly12
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_10004.AuxNs3998
open MvPolynomial AuxNs
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

abbrev auxDef_11078 : Filter ℕ := hyperfilter ℕ
def aux_sym_5381 {X : Type} (a : Germ auxDef_11078 X) : ℕ → X := Quotient.out a
section
variable {X : Type}
theorem aux_eq_lem_6385 (a : Germ auxDef_11078 X) : ((aux_sym_5381 a : ℕ → X) : Germ auxDef_11078 X) = a := Quotient.out_eq' a
theorem eventually_eq_lem_13 (f : ℕ → X) : ∀ᶠ n in auxDef_11078, aux_sym_5381 (f : Germ auxDef_11078 X) n = f n := Germ.coe_eq.1 (aux_eq_lem_6385 _)
theorem eventually_iff_lem_19 {a b : Germ auxDef_11078 X} : a = b ↔ ∀ᶠ n in auxDef_11078, aux_sym_5381 a n = aux_sym_5381 b n :=
  ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h => (aux_eq_lem_6385 a).symm.trans ((Germ.coe_eq.2 h).trans (aux_eq_lem_6385 b))⟩
theorem aux_lem_13779 (c : ℕ) : ∀ᶠ n in auxDef_11078, c ≤ n := (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop c)
theorem eventually_lem_17 {p : ℕ → Prop} (h : ¬ ∀ᶠ n in auxDef_11078, p n) : ∀ᶠ n in auxDef_11078, ¬ p n := Ultrafilter.eventually_not.2 h
theorem aux_sym_904 {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in auxDef_11078, m n ≤ b) : ∃ e ≤ b, ∀ᶠ n in auxDef_11078, m n = e := by
  obtain ⟨e, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun e n => m n = e)
    (Set.finite_Iic b)).1 (h.mono fun n h => ⟨_, h, rfl⟩)
  exact ⟨e, h1, h2⟩
theorem aux_sym_4951 {p : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in auxDef_11078, p n (x n)) : ∀ᶠ n in auxDef_11078, ∀ x, p n x := by
  by_contra e
  obtain ⟨x, hx⟩ := ((eventually_lem_17 e).mono fun _ => not_forall.1).choice
  obtain ⟨n, a, b⟩ := (hx.and (h x)).exists
  exact a b
def aux_sym_317 {τ : Type} (n : ℕ) (y : τ → Germ auxDef_11078 X) : τ → X := fun i => aux_sym_5381 (y i) n
theorem eventually_eq_lem_3 {τ : Type} [Finite τ] (x : ℕ → τ → X) : ∃ y : τ → Germ auxDef_11078 X, ∀ᶠ n in auxDef_11078, aux_sym_317 n y = x n :=
  ⟨fun i => (fun n => x n i : ℕ → X), (eventually_all.2 fun i => eventually_eq_lem_13 fun n => x n i).mono fun _ => _root_.funext⟩
theorem eventually_lem_14 {τ : Type} [Finite τ] {p : ℕ → (τ → X) → Prop} (h : ∀ y : τ → Germ auxDef_11078 X, ∀ᶠ n in auxDef_11078, p n (aux_sym_317 n y)) :
    ∀ᶠ n in auxDef_11078, ∀ x, p n x := aux_sym_4951 fun x => (eventually_eq_lem_3 x).elim fun y e => (e.and (h y)).mono fun _ a => a.1 ▸ a.2
end

variable {K τ τ' : Type} [Field K]
abbrev aux_sym_7426 (K : Type) [Field K] : (ℕ → K) →+* Germ auxDef_11078 K := Germ.coeRingHom auxDef_11078
abbrev auxDef_5732 (K : Type) [Field K] : Algebra K (Germ auxDef_11078 K) := ((aux_sym_7426 K).comp (Pi.constRingHom ℕ K)).toAlgebra
instance [CharZero K] : CharZero (Germ auxDef_11078 K) := ((aux_sym_7426 K).comp (Pi.constRingHom ℕ K)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
instance [IsAlgClosed K] : IsAlgClosed (Germ auxDef_11078 K) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := aux_sym_7426 K) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => K) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨aux_sym_7426 K x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from _root_.funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => K) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
theorem eventually_eq_lem_49 {a : Germ auxDef_11078 K} {f : ℕ → K} (h : a = f) : ∀ᶠ n in auxDef_11078, aux_sym_5381 a n = f n := h ▸ eventually_eq_lem_13 f
theorem aux_eq_zero_lem_498 : ∀ᶠ n in auxDef_11078, aux_sym_5381 (0 : Germ auxDef_11078 K) n = 0 := eventually_eq_lem_13 fun _ => 0
theorem eventually_eq_lem_14 : ∀ᶠ n in auxDef_11078, aux_sym_5381 (1 : Germ auxDef_11078 K) n = 1 := eventually_eq_lem_13 fun _ => 1
theorem eventually_eq_lem_37 (a b : Germ auxDef_11078 K) : ∀ᶠ n in auxDef_11078, aux_sym_5381 (a + b) n = aux_sym_5381 a n + aux_sym_5381 b n :=
  eventually_eq_lem_49 (f := aux_sym_5381 a + aux_sym_5381 b) (by rw [Germ.coe_add, aux_eq_lem_6385, aux_eq_lem_6385])
theorem eventually_eq_lem_26 (a b : Germ auxDef_11078 K) : ∀ᶠ n in auxDef_11078, aux_sym_5381 (a * b) n = aux_sym_5381 a n * aux_sym_5381 b n :=
  eventually_eq_lem_49 (f := aux_sym_5381 a * aux_sym_5381 b) (by rw [Germ.coe_mul, aux_eq_lem_6385, aux_eq_lem_6385])
theorem eventually_eq_lem (a : Germ auxDef_11078 K) : ∀ᶠ n in auxDef_11078, aux_sym_5381 (-a) n = -aux_sym_5381 a n := eventually_eq_lem_49 (f := -aux_sym_5381 a) (by rw [Germ.coe_neg, aux_eq_lem_6385])
theorem eventually_eq_lem_44 (a : Germ auxDef_11078 K) : ∀ᶠ n in auxDef_11078, aux_sym_5381 a⁻¹ n = (aux_sym_5381 a n)⁻¹ := eventually_eq_lem_49 (f := (aux_sym_5381 a)⁻¹) (by rw [Germ.coe_inv, aux_eq_lem_6385])
theorem eventually_eq_lem_40 (a b : Germ auxDef_11078 K) : ∀ᶠ n in auxDef_11078, aux_sym_5381 (a / b) n = aux_sym_5381 a n / aux_sym_5381 b n :=
  eventually_eq_lem_49 (f := aux_sym_5381 a / aux_sym_5381 b) (by rw [Germ.coe_div, aux_eq_lem_6385, aux_eq_lem_6385])
theorem eventually_iff_lem_7 {a : Germ auxDef_11078 K} : a = 0 ↔ ∀ᶠ n in auxDef_11078, aux_sym_5381 a n = 0 :=
  ⟨fun h => h ▸ aux_eq_zero_lem_498, fun h => (aux_eq_lem_6385 a).symm.trans (Germ.coe_eq.2 h)⟩
theorem eventually_ne_zero_lem_8 {a : Germ auxDef_11078 K} (h : a ≠ 0) : ∀ᶠ n in auxDef_11078, aux_sym_5381 a n ≠ 0 := eventually_lem_17 (mt eventually_iff_lem_7.2 h)
theorem aux_ne_zero_lem_1108 {y : τ → Germ auxDef_11078 K} (h : y ≠ 0) : ∀ᶠ n in auxDef_11078, aux_sym_317 n y ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i hi => (eventually_ne_zero_lem_8 hi).mono fun _ a => Function.ne_iff.2 ⟨i, a⟩
def subfieldEventuallyDef_2 (E : ℕ → Subfield K) : Subfield (Germ auxDef_11078 K) where
  carrier := {a | ∀ᶠ n in auxDef_11078, aux_sym_5381 a n ∈ E n}
  mul_mem' {a b} h h' := by filter_upwards [h, h', eventually_eq_lem_26 a b] with n x y z using z ▸ mul_mem x y
  one_mem' := eventually_eq_lem_14.mono fun _ h => by rw [h]; exact one_mem _
  add_mem' {a b} h h' := by filter_upwards [h, h', eventually_eq_lem_37 a b] with n x y z using z ▸ add_mem x y
  zero_mem' := aux_eq_zero_lem_498.mono fun _ h => by rw [h]; exact zero_mem _
  neg_mem' {a} h := by filter_upwards [h, eventually_eq_lem a] with n x z using z ▸ neg_mem x
  inv_mem' a h := by filter_upwards [h, eventually_eq_lem_44 a] with n x z using z ▸ inv_mem x

def aux_sym_158 (n : ℕ) (A : MvPolynomial τ (Germ auxDef_11078 K)) : MvPolynomial τ K := ∑ α ∈ A.support, monomial α (aux_sym_5381 (A.coeff α) n)
variable {A B : MvPolynomial τ (Germ auxDef_11078 K)}
open Classical in
theorem coeff_eq_lem_59 (n : ℕ) (α : τ →₀ ℕ) : (aux_sym_158 n A).coeff α = if α ∈ A.support then aux_sym_5381 (A.coeff α) n else 0 := by
  simp only [aux_sym_158, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
theorem mvpoly_eventually_eq_lem_5 : ∀ᶠ n in auxDef_11078, ∀ (A : MvPolynomial τ (Germ auxDef_11078 K)) α, (aux_sym_158 n A).coeff α = aux_sym_5381 (A.coeff α) n :=
  (aux_eq_zero_lem_498 (K := K)).mono fun n h A α => by
    rw [coeff_eq_lem_59]
    split_ifs with e
    exacts [rfl, by rw [notMem_support_iff.1 e, h]]
theorem aux_ne_zero_lem_212 {n : ℕ} {α : τ →₀ ℕ} (h : (aux_sym_158 n A).coeff α ≠ 0) : A.coeff α ≠ 0 := fun e =>
  h (by rw [coeff_eq_lem_59, if_neg (notMem_support_iff.2 e)])
theorem aux_lem_11344 {M : Type} [AddCommMonoid M] {w : τ → M} {e : M} (h : A.IsWeightedHomogeneous w e) (n : ℕ) :
    (aux_sym_158 n A).IsWeightedHomogeneous w e := fun _ a => h (aux_ne_zero_lem_212 a)
theorem aux_lem_33040 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (aux_sym_158 n A).IsHomogeneous e := aux_lem_11344 h n
theorem eventually_eq_of_mvpoly_lem_5 (A : MvPolynomial τ (Germ auxDef_11078 K)) : ∀ᶠ n in auxDef_11078, (aux_sym_158 n A).support = A.support := by
  filter_upwards [mvpoly_eventually_eq_lem_5 (τ := τ) (K := K), (eventually_all_finset A.support).2 fun α h => eventually_ne_zero_lem_8 (mem_support_iff.1 h)]
    with n a b
  exact Finset.ext fun α => ⟨fun h => mem_support_iff.2 (aux_ne_zero_lem_212 (mem_support_iff.1 h)),
    fun h => mem_support_iff.2 ((a A α).trans_ne (b α h))⟩
theorem mvpoly_eventually_eq_lem_6 (A : MvPolynomial τ (Germ auxDef_11078 K)) : ∀ᶠ n in auxDef_11078, (aux_sym_158 n A).totalDegree = A.totalDegree :=
  (eventually_eq_of_mvpoly_lem_5 A).mono fun _ h => by rw [totalDegree, h, totalDegree]
theorem of_eventually_lem_8 {e : ℕ} (h : ∀ᶠ n in auxDef_11078, (aux_sym_158 n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (h.and (eventually_eq_of_mvpoly_lem_5 A)).exists.elim fun _ a _ b => a.1 (mem_support_iff.1 (a.2.ge (mem_support_iff.2 b)))
theorem aux_sym_2381 : A = B ↔ ∀ᶠ n in auxDef_11078, aux_sym_158 n A = aux_sym_158 n B := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  MvPolynomial.ext _ _ fun α => eventually_iff_lem_19.2 ((h.and mvpoly_eventually_eq_lem_5).mono fun _ a => by rw [← a.2, ← a.2, a.1])⟩
theorem mvpoly_eq_zero_lem_28 (n : ℕ) : aux_sym_158 n (0 : MvPolynomial τ (Germ auxDef_11078 K)) = 0 := by simp [aux_sym_158]
theorem eventually_ne_zero_lem_9 (h : A ≠ 0) : ∀ᶠ n in auxDef_11078, aux_sym_158 n A ≠ 0 := eventually_lem_17 fun e => h (aux_sym_2381.2 (e.mono fun n a => a.trans (mvpoly_eq_zero_lem_28 n).symm))
theorem eventually_lem_10 (h : AuxNs781 A) : ∀ᶠ n in auxDef_11078, AuxNs781 (aux_sym_158 n A) :=
  (eventually_ne_zero_lem_9 h.1).mono fun n a => (AuxNs781.mvpoly_eq_lem_164 (aux_lem_33040 h.2 n) a).1
theorem eventually_eq_of_mvpoly_lem_9 (P : MvPolynomial τ (ℕ → K)) : ∀ᶠ n in auxDef_11078, aux_sym_158 n (map (aux_sym_7426 K) P) = map (Pi.evalRingHom (fun _ => K) n) P := by
  filter_upwards [mvpoly_eventually_eq_lem_5 (τ := τ) (K := K), (eventually_all_finset P.support).2 fun α _ => eventually_eq_lem_13 (P.coeff α),
    aux_eq_zero_lem_498 (K := K)] with n a b c
  ext α
  rw [a, coeff_map, coeff_map]
  by_cases e : α ∈ P.support
  exacts [b α e, by rw [notMem_support_iff.1 e, map_zero, c, map_zero]]
theorem eq_of_mvpoly_lem_195 (A : MvPolynomial τ (Germ auxDef_11078 K)) : ∃ P, map (aux_sym_7426 K) P = A := map_surjective _ Quot.mk_surjective A
theorem eventually_eq_of_mvpoly_lem_2 (P : MvPolynomial τ K) : ∀ᶠ n in auxDef_11078, aux_sym_158 n (map ((aux_sym_7426 K).comp (Pi.constRingHom ℕ K)) P) = P :=
  (eventually_eq_of_mvpoly_lem_9 (map (Pi.constRingHom ℕ K) P)).mono fun _ h => by rw [← map_map, h, map_map]; exact map_id P
theorem eventually_eq_of_mvpoly_lem_3 [Finite τ] (F : τ → MvPolynomial τ' (Germ auxDef_11078 K)) (A : MvPolynomial τ (Germ auxDef_11078 K)) :
    ∀ᶠ n in auxDef_11078, aux_sym_158 n (bind₁ F A) = bind₁ (fun i => aux_sym_158 n (F i)) (aux_sym_158 n A) := by
  obtain ⟨A, rfl⟩ := eq_of_mvpoly_lem_195 A
  choose G e using fun i => eq_of_mvpoly_lem_195 (F i)
  obtain rfl := _root_.funext e
  filter_upwards [eventually_eq_of_mvpoly_lem_9 A, eventually_eq_of_mvpoly_lem_9 (bind₁ G A), eventually_all.2 fun i => eventually_eq_of_mvpoly_lem_9 (G i)] with n a b c
  rw [← map_bind₁, a, b, map_bind₁, _root_.funext c]
theorem aux_lem_12587 (A B : MvPolynomial τ (Germ auxDef_11078 K)) : ∀ᶠ n in auxDef_11078, aux_sym_158 n (A + B) = aux_sym_158 n A + aux_sym_158 n B := by
  obtain ⟨A, rfl⟩ := eq_of_mvpoly_lem_195 A
  obtain ⟨B, rfl⟩ := eq_of_mvpoly_lem_195 B
  filter_upwards [eventually_eq_of_mvpoly_lem_9 A, eventually_eq_of_mvpoly_lem_9 B, eventually_eq_of_mvpoly_lem_9 (A + B)] with n a b c
  rw [← map_add, a, b, c, map_add]
theorem eventually_eq_of_mvpoly_lem (A B : MvPolynomial τ (Germ auxDef_11078 K)) : ∀ᶠ n in auxDef_11078, aux_sym_158 n (A * B) = aux_sym_158 n A * aux_sym_158 n B := by
  obtain ⟨A, rfl⟩ := eq_of_mvpoly_lem_195 A
  obtain ⟨B, rfl⟩ := eq_of_mvpoly_lem_195 B
  filter_upwards [eventually_eq_of_mvpoly_lem_9 A, eventually_eq_of_mvpoly_lem_9 B, eventually_eq_of_mvpoly_lem_9 (A * B)] with n a b c
  rw [← map_mul, a, b, c, map_mul]
theorem mvpoly_eventually_eq_lem_3 (c : Germ auxDef_11078 K) : ∀ᶠ n in auxDef_11078, aux_sym_158 n (C c : MvPolynomial τ _) = C (aux_sym_5381 c n) :=
  (eventually_eq_of_mvpoly_lem_9 (C (aux_sym_5381 c) : MvPolynomial τ _)).mono fun _ h => by
    rw [map_C, map_C, show aux_sym_7426 K (aux_sym_5381 c) = c from aux_eq_lem_6385 c] at h; exact h
theorem mvpoly_eventually_eq_lem_7 (i : τ) : ∀ᶠ n in auxDef_11078, aux_sym_158 n (X i : MvPolynomial τ (Germ auxDef_11078 K)) = X i :=
  (eventually_eq_of_mvpoly_lem_9 (X i : MvPolynomial τ (ℕ → K))).mono fun _ h => by rwa [map_X, map_X] at h
theorem mvpoly_eventually_eq_lem (i : τ) (A : MvPolynomial τ (Germ auxDef_11078 K)) : ∀ᶠ n in auxDef_11078, aux_sym_158 n (pderiv i A) = pderiv i (aux_sym_158 n A) := by
  obtain ⟨A, rfl⟩ := eq_of_mvpoly_lem_195 A
  filter_upwards [eventually_eq_of_mvpoly_lem_9 A, eventually_eq_of_mvpoly_lem_9 (pderiv i A)] with n a b
  rw [pderiv_map, a, b, pderiv_map]
theorem eventually_eval_eq_of_mvpoly_lem (y : τ → Germ auxDef_11078 K) (A : MvPolynomial τ (Germ auxDef_11078 K)) :
    ∀ᶠ n in auxDef_11078, aux_sym_5381 (eval y A) n = eval (aux_sym_317 n y) (aux_sym_158 n A) := by
  obtain ⟨A, rfl⟩ := eq_of_mvpoly_lem_195 A
  filter_upwards [eventually_eq_of_mvpoly_lem_9 A, eventually_eq_lem_49 (a := eval y (map (aux_sym_7426 K) A)) (f := eval (fun i => aux_sym_5381 (y i)) A) (by
    refine Eq.trans ?_ (eval₂_comp (aux_sym_7426 K) (fun i => aux_sym_5381 (y i)) A).symm
    rw [eval_map]
    exact congrArg (eval₂ _ · A) (_root_.funext fun i => (aux_eq_lem_6385 (y i)).symm))] with n a b
  rw [a, b, eval_map]
  exact eval₂_comp (Pi.evalRingHom (fun _ => K) n) _ A
theorem aux_sym_8031 {y : τ → Germ auxDef_11078 K} : eval y A = 0 ↔ ∀ᶠ n in auxDef_11078, eval (aux_sym_317 n y) (aux_sym_158 n A) = 0 :=
  eventually_iff_lem_7.trans (eventually_congr ((eventually_eval_eq_of_mvpoly_lem y A).mono fun _ h => by rw [h]))

variable [Finite τ]
theorem eventually_eq_of_mvpoly_lem_7 (P : ℕ → MvPolynomial τ K) {b : ℕ} (h : ∀ᶠ n in auxDef_11078, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in auxDef_11078, aux_sym_158 n A = P n := by
  classical
  refine ⟨_, ((eventually_eq_of_mvpoly_lem_9 (∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset,
    monomial α fun n => (P n).coeff α)).and h).mono fun n a => a.1.trans (MvPolynomial.ext _ _ fun α => ?_)⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  · rfl
  · exact (map_zero _).trans (notMem_support_iff.1 fun q => e ((Set.Finite.mem_toFinset _).2
      ((le_totalDegree q).trans a.2))).symm
theorem eventually_iff_lem_25 : A ∣ B ↔ ∀ᶠ n in auxDef_11078, aux_sym_158 n A ∣ aux_sym_158 n B := by
  refine ⟨fun ⟨c, h⟩ => (eventually_eq_of_mvpoly_lem A c).mono fun n a => ⟨_, h ▸ a⟩, fun h => ?_⟩
  rcases eq_or_ne B 0 with rfl | b
  · exact dvd_zero A
  obtain ⟨c, hc⟩ := h.choice
  obtain ⟨c', e⟩ := eventually_eq_of_mvpoly_lem_7 c (b := B.totalDegree) (by
    filter_upwards [hc, eventually_ne_zero_lem_9 b, mvpoly_eventually_eq_lem_6 B] with n x y z
    exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
  exact ⟨c', aux_sym_2381.2 (by filter_upwards [hc, e, eventually_eq_of_mvpoly_lem A c'] with n x y z using by rw [z, y, x])⟩
theorem eventually_iff_lem_28 : IsUnit A ↔ ∀ᶠ n in auxDef_11078, IsUnit (aux_sym_158 n A) := by
  rw [isUnit_iff_dvd_one, eventually_iff_lem_25]
  exact eventually_congr ((eventually_eq_of_mvpoly_lem_2 (1 : MvPolynomial τ K)).mono fun _ h => by
    rw [map_one] at h; rw [h, isUnit_iff_dvd_one])
theorem prime_eventually_iff_lem_2 : Prime A ↔ ∀ᶠ n in auxDef_11078, Prime (aux_sym_158 n A) := by
  simp only [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun h => ⟨fun u => ((eventually_iff_lem_28.1 u).and h).exists.elim fun _ a => a.2.not_isUnit a.1,
    fun b c e => ?_⟩⟩
  · filter_upwards [eventually_lem_17 (mt eventually_iff_lem_28.2 h.not_isUnit), aux_sym_4951 (p := fun n (x : _ × _) => aux_sym_158 n A = x.1 * x.2 →
      IsUnit x.1 ∨ IsUnit x.2) fun x => by
        by_cases e : ∀ᶠ n in auxDef_11078, aux_sym_158 n A = (x n).1 * (x n).2
        · obtain ⟨b, hb⟩ := eventually_eq_of_mvpoly_lem_7 (fun n => (x n).1) (b := A.totalDegree) (by
            filter_upwards [e, eventually_ne_zero_lem_9 h.ne_zero, mvpoly_eventually_eq_lem_6 A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro _ x.symm) y)
          obtain ⟨c, hc⟩ := eventually_eq_of_mvpoly_lem_7 (fun n => (x n).2) (b := A.totalDegree) (by
            filter_upwards [e, eventually_ne_zero_lem_9 h.ne_zero, mvpoly_eventually_eq_lem_6 A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
          rcases h.isUnit_or_isUnit (aux_sym_2381.2 (by
            filter_upwards [e, hb, hc, eventually_eq_of_mvpoly_lem b c] with n x y z w using by rw [w, y, z, x])) with u | u
          exacts [((eventually_iff_lem_28.1 u).and hb).mono fun _ a _ => .inl (a.2 ▸ a.1),
            ((eventually_iff_lem_28.1 u).and hc).mono fun _ a _ => .inr (a.2 ▸ a.1)]
        · exact (eventually_lem_17 e).mono fun _ a b => (a b).elim] with n a b
    exact ⟨a, fun x y => b (x, y)⟩
  · exact (Ultrafilter.eventually_or.1 ((h.and (eventually_eq_of_mvpoly_lem b c)).mono fun _ a => a.1.isUnit_or_isUnit (e ▸ a.2))).imp
      eventually_iff_lem_28.2 eventually_iff_lem_28.2

theorem transfer [IsAlgClosed K] {Z : Set (MvPolynomial τ K)} {H : MvPolynomial τ K}
    (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y H = 0) {L : Type} [Field L] [Algebra K L] (y : τ → L)
    (hy : ∀ G ∈ Z, aeval y G = 0) : aeval y H = 0 := by
  obtain ⟨n, hn⟩ : H ∈ (Ideal.span Z).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x fun G e => hx G (Ideal.subset_span e)
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial τ K →ₐ[K] L))).2 hy hn))

end
end aux_sym_10004.AuxNs3998
