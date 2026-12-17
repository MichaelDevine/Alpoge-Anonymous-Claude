import Proofs.Valuation.ValuationMvpolyPoly14
import Proofs.Matrix.MatrixEq12
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4
import Proofs.Polynomial.PolyMatrixSubmoduleEq10
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501)
open aux_sym_6671.aux_sym_2902.aux_sym_6501 (aux_lem_26092)
variable {D D' E : AuxStruct54} {α : aux_sym_9930 D'.n D.n ℚ} {β : aux_sym_9930 D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}

theorem aux_lem_12298 (β : aux_sym_9930 E.n D'.n ℚ) (α : aux_sym_9930 D'.n D.n ℚ) (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (β * α) y = aux_sym_79 β (aux_sym_79 α y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_15563 β α)).trans (mulVec_mulVec _ _ _).symm
theorem aux_lem_7875 (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (D' := D) 1 y = y := (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_eq_lem_2869 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (D' := D) (aux_sym_3395 γ.1) y = aux_sym_47 γ y := congrFun (aux_sym_122.aux_eq_lem_9447 γ) y
theorem aux_lem_4254 {β : aux_sym_9930 E.n D'.n ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨aux_lem_4545 h.1 h'.1, fun y m => (aux_lem_12298 β α y).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem aux_iff_lem_1642 {m n : ℕ} {A : aux_sym_9930 m n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B, aux_sym_3395 B = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => by rw [show d * A i j = B i j from (congrFun₂ e i j).symm, Rat.den_intCast]⟩
theorem aux_lem_460 {x : ℚ} (h : (d * x).den = 1) (c : d ∣ N) : (N * x).den = 1 := by
  obtain ⟨c, rfl⟩ := c
  rw [Nat.cast_mul, mul_right_comm, ← Rat.coe_int_num_of_den_eq_one h, ← Int.cast_natCast c, ← Int.cast_mul, Rat.den_intCast]
theorem aux_lem_15810 (h : aux_sym_10430 D D' d α) (p : 0 < N) (c : d ∣ N) : aux_sym_10430 D D' N α :=
  ⟨p, h.2.1, h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨a, b, e, fun i j => ⟨aux_lem_460 (f i j).1 c, aux_lem_460 (f i j).2 c⟩⟩⟩
theorem aux_exists_lem_109 (h : D.Hom D' α) (h' : D'.Hom D β) (a : β * α = 1) (b : α * β = 1) : ∃ d, aux_sym_10430 D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := aux_lt_lem_165 α βᵀ
  ⟨d, p, h, β, h', a, b, fun i j => ⟨aux_iff_lem_1642.2 ⟨A, e⟩ i j, aux_iff_lem_1642.2 ⟨B, e'⟩ i j⟩⟩
theorem aux_eq_lem_13270 (h : aux_sym_10430 D D' d α) : ∃ β, aux_sym_10430 D' D d β ∧ β * α = 1 ∧ α * β = 1 :=
  h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨⟨h.1, a, α, h.2.1, e, b, fun i j => (f j i).symm⟩, b, e⟩
theorem aux_lem_9608 (h : aux_sym_10430 D D' d α) : ∃ A, aux_sym_3395 A = (d : ℚ) • α := aux_iff_lem_1642.1 fun i j => (h.2.2.choose_spec.2.2.2 i j).1
theorem aux_lem_5129 {β : aux_sym_9930 E.n D'.n ℚ} (h : aux_sym_10430 D D' d α) (h' : aux_sym_10430 D' E N β) : ∃ d, aux_sym_10430 D E d (β * α) :=
  let ⟨α', a, b, c⟩ := aux_eq_lem_13270 h; let ⟨β', a', b', c'⟩ := aux_eq_lem_13270 h'
  aux_exists_lem_109 (aux_lem_4254 h.2.1 h'.2.1) (aux_lem_4254 a'.2.1 a.2.1) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', b', Matrix.one_mul, b])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc α, c, Matrix.one_mul, c'])
theorem aux_lem_9989 (h : aux_sym_10430 D D' d α) : D.AuxNs199 D' α := by
  obtain ⟨β, -, a, b⟩ := aux_eq_lem_13270 h
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [a, rank_one, Fintype.card_fin] at e
  rw [b, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.2.1⟩
theorem aux_exists_lem_317 (h : D.AuxNs199 D' α) : ∃ d, aux_sym_10430 D D' d α := by
  obtain ⟨β, a, b⟩ := aux_lem_26548 h.1 h.2.1
  refine aux_exists_lem_109 h.2.2 ⟨aux_lem_33335 h.2.2.1 a b, fun y m => ?_⟩ b a
  obtain ⟨x, k, rfl⟩ := (matrix_subset_lem h).2 m
  exact ((aux_lem_12298 β α x).symm.trans (by rw [b, aux_lem_7875])).symm.subst (motive := (· ∈ D.X)) k
theorem aux_eq_lem_10355 {n : ℕ} (c : ℤ) (A : aux_sym_5046 n ℤ) : aux_sym_3395 (c • A) = (c : ℚ) • aux_sym_3395 A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem aux_eq_lem_3650 {n : ℕ} (A B : aux_sym_5046 n ℤ) : aux_sym_3395 (A + B) = aux_sym_3395 A + aux_sym_3395 B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem aux_eq_lem_1477 {n : ℕ} : aux_sym_3395 (1 : aux_sym_5046 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_10651 {A : aux_sym_9930 D'.n D.n ℤ} {B : aux_sym_9930 D.n D'.n ℤ} (a : aux_sym_3395 A = (d : ℚ) • α) (b : aux_sym_3395 B = (d : ℚ) • β) (e : α * β = 1) :
    A * B = ((d ^ 2 : ℕ) : ℤ) • (1 : aux_sym_5046 D'.n ℤ) := aux_lem_3805 (by
  rw [aux_eq_lem_7136, a, b, Matrix.smul_mul, Matrix.mul_smul, e, aux_eq_lem_10355, aux_eq_lem_1477, smul_smul, Int.cast_natCast, pow_two, Nat.cast_mul])
theorem aux_sym_8451 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_2711 M γ.1 1 := (((aux_lem_8125 D M).1 γ).1 h).2
theorem aux_lem_26490 (h : γ ∈ D.aux_sym_5807 N) (c : aux_sym_2711 M γ.1 1) : γ ∈ D.aux_sym_5807 M := Subgroup.subset_closure ⟨(((aux_lem_8125 D N).1 γ).1 h).1, c⟩
theorem aux_exists_lem_302 (h : γ ∈ D.aux_sym_5807 M) : ∃ d, aux_sym_10430 D D d (aux_sym_3395 γ.1) := aux_exists_lem_317 ((aux_lem_8125 D M).2 γ (((aux_lem_8125 D M).1 γ).1 h).1)
theorem aux_lem_24660 {B : aux_sym_5046 D.n ℤ} (h : D.AuxNs199 D (aux_sym_3395 B)) (c : aux_sym_2711 M B 1) : ∃ γ ∈ D.aux_sym_5807 M, γ.1 = B := by
  obtain ⟨β, a, -⟩ := aux_lem_26548 h.1 rfl
  have k := congrArg det (aux_sym_10576.aux_sym_9261 h.2.2.1 a)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_7 D.mem), ← Int.cast_det, ← Int.cast_mul] at k
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 (.of_mul_eq_one _ (Int.cast_eq_one.1 k))
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => aux_lem_3805 ?_, ?_⟩, c⟩, rfl⟩
  · rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12811, aux_eq_lem_12811, aux_eq_lem_11509]; exact h.2.2.1 _
  · rw [← aux_sym_122.aux_eq_lem_9447]; exact (aux_lem_290 D D _ h).1
theorem aux_lem_22516 {n : ℕ} {A B U : aux_sym_5046 n ℤ} (e : A * B = 1) (c : aux_sym_2711 M U 1) : aux_sym_2711 M (A * (U * B)) 1 := by
  simpa [e] using aux_sym_6724 (aux_sym_6933 (A := A)) (aux_sym_6724 c (aux_sym_6933 (A := B)))
theorem aux_lem_15686 {n : ℕ} {A : aux_sym_5046 n ℤ} (c : aux_sym_2711 M A 1) (e : ℕ) : aux_sym_2711 M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact aux_sym_6933
  | succ e a => simpa [pow_succ] using aux_sym_6724 a c
theorem aux_lem_20453 {n : ℕ} {A B : aux_sym_5046 n ℤ} (a : aux_sym_2711 M A 1) (c : aux_sym_2711 M (A * B) 1) : aux_sym_2711 M B 1 := by
  simpa using aux_lem_30736 (aux_lem_4726 (aux_sym_6724 a (aux_sym_6933 (A := B)))) c
theorem aux_lem_24486 {n : ℕ} (a : M ∈ auxDef_501 n p) (b : N ∈ auxDef_501 n p) : M * N ∈ auxDef_501 n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem aux_lem_21119 {n : ℕ} (a : M ∈ auxDef_501 n p) (j : ℕ) : M ^ j ∈ auxDef_501 n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem aux_mem_lem_972 (n : ℕ) (h : 0 < Q) : aux_sym_3372 fun p _ => Q ∈ auxDef_501 n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem aux_sym_61 {n : ℕ} (hp : p.Prime) (a : M ∈ auxDef_501 n p) {A B : aux_sym_5046 n ℤ} (c : aux_sym_2711 M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ aux_sym_2711 M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (aux_sym_9260 (Dvd.intro_left _ rfl) c)
    have c' := aux_lem_1067.1 (aux_sym_9260 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have aux_sym_7858 : aux_sym_2711 l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := aux_lem_1067.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => aux_lem_15686 (aux_sym_9260 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : aux_sym_5046 n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact aux_lem_15686 aux_sym_7858 e i j)
        (by rw [pow_mul]; exact aux_lem_15686 e2 _ i j)
theorem aux_lem_13051 {x : ℤ} (d : ℕ) : 0 < d → (M : ℤ) ^ (d + 1) ∣ d * x → (M : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p h
    by_cases c : M.Coprime d
    · exact (Nat.isCoprime_iff_coprime.2 c).dvd_of_dvd_mul_left ((dvd_pow_self _ d.succ_ne_zero).trans h)
    obtain ⟨l, lp, a, e, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have e0 := Nat.pos_of_mul_pos_left p
    have lt : e < l * e := (Nat.lt_mul_iff_one_lt_left e0).2 lp.one_lt
    refine ih e lt e0 ((pow_dvd_pow _ lt).trans ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 lp.ne_zero)).1 ?_))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (pow_succ' (M : ℤ) _ ▸ mul_dvd_mul_right (Int.natCast_dvd_natCast.2 a) _).trans h

variable {C : D.AuxNs171} {C' : D'.AuxNs171} {σ : ℂ ≃+* ℂ} {u u' : ℕ → aux_sym_5046 D.n ℤ}
theorem aux_sym_6375 (m : C.AuxNs1714 σ y y' u) : AuxNs6696 u := (C.wf _ _ _ _ m).2.2.2.1
theorem aux_lem_11859 {n : ℕ} {u : ℕ → aux_sym_5046 n ℤ} (c : AuxNs6696 u) (p : 0 < N) (d : M ∣ N) : aux_sym_2711 M (u M) 1 ↔ aux_sym_2711 M (u N) 1 :=
  ⟨aux_lem_30736 (aux_lem_4726 (c M N p d)), aux_lem_30736 (c M N p d)⟩
theorem aux_lem_18143 (m : C.AuxNs1714 σ y y' u) (h : γ ∈ D.aux_sym_5807 3) : C.AuxNs1714 σ y (aux_sym_47 γ y') fun N => γ.1 * u N := ((aux_lem_419 D (auxDef_13783 C) σ y y' u m).2.2.1 γ h).1
theorem aux_lt_lem_509 {z : aux_sym_3583 D.n ℝ} (m : C.AuxNs1714 σ y y' u) (m' : C.AuxNs1714 σ y z u') :
    ∃ β ∈ D.aux_sym_5807 3, z = aux_sym_47 β y' ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N) (β.1 * u N) := by
  simpa using (aux_lem_419 D (auxDef_13783 C) σ y y' u m).2.1 1 (one_mem _) z u' ((aux_sym_122.aux_sym_324 y).symm ▸ m')
theorem aux_lem_29374 (f : auxDef_13982) (m : C.AuxNs1714 σ y y' u) (m' : C.AuxNs1714 σ y y' u') (p : 0 < N) : aux_sym_2711 N (u' N) (u N) := by
  obtain ⟨β, a, b, c⟩ := aux_lt_lem_509 m m'
  simpa [f D β a _ (C.wf _ _ _ _ m).2.1 b.symm] using c N p
theorem aux_eq_lem_4433 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.AuxNs1714 σ y y' u) (c : aux_sym_2711 M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (aux_lem_26092 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem aux_exists_lem_387 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_2711 M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (aux_eq_lem_4433 p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using aux_lem_18143 m (aux_sym_10111 d a), by simpa using aux_sym_6724 (aux_sym_8451 a) c⟩
theorem aux_lem_11204 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {x : ℂ} {S : Set ℂ} (c : S.Countable) (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, IsAlgebraic ℚ a → σ a = a) → σ x ∈ S) :
    IsAlgebraic ℚ x := IsAlgebraic.restrictScalars ℚ (show IsAlgebraic aux_sym_4014 x from (aux_sym_1524 aux_sym_9078.F.aux_sym_4014 ((Algebraic.countable ℚ ℂ).mono fun _ a =>
  mem_algebraicClosure_iff.1 a).to_subtype).2.1 x (c.mono fun _ ⟨σ, s, e⟩ => e ▸ h σ fun a k => s a (mem_algebraicClosure_iff.2 k)))
theorem aux_lem_6417 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (p : 0 < M) (d : 3 ∣ M) (h : aux_sym_9507 C y) (i j) : IsAlgebraic ℚ (C.θ M y i / C.θ M y j) :=
  haveI : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  aux_lem_11204 aux_sym_1524 (Set.countable_range fun γ : aux_sym_5527 D.n => C.θ M (aux_sym_47 γ y) i / C.θ M (aux_sym_47 γ y) j) fun σ s => by
    obtain ⟨u, m, -⟩ := aux_exists_lem_387 three_pos dvd_rfl (s _ (C.base 3 three_pos dvd_rfl).2) h.1 fun i j => s _ (h.2 i j)
    obtain ⟨y', v, m', c⟩ := (C.ex M σ p d (s _ (C.base M p d).2)).1 y h.1
    obtain ⟨β, -, rfl, -⟩ := aux_lt_lem_509 m m'
    exact ⟨β, (aux_eq_lem_4433 p d (s _ (C.base M p d).2) m' c i j).symm⟩

theorem aux_sym_192 (fn : auxDef_5492) {α₁ : aux_sym_9930 D'.n D.n ℚ} {u₀ : ℕ → aux_sym_5046 D.n ℤ} {v v₀ v₁ : ℕ → aux_sym_5046 D'.n ℤ} {z : aux_sym_3583 D'.n ℝ} (h : aux_sym_10430 D D' d α)
    (h₁ : aux_sym_10430 D D' N α₁) (p : 0 < M) (t : 3 ∣ M) (c₀ : AuxNs6696 u₀) (c₁ : AuxNs6696 v₁) (i : aux_sym_41 v₀ * aux_sym_41 v₁ = 1) (l : aux_sym_41 v₀ * aux_sym_7848 α = aux_sym_7848 α₁ * aux_sym_41 u₀)
    (m : C.AuxNs1714 σ y y' u) (m' : C'.AuxNs1714 σ (aux_sym_79 α y) z v) (a : aux_sym_2711 (M * d ^ 2) (u (M * d ^ 2)) (u₀ (M * d ^ 2))) (b : aux_sym_2711 M (v M * v₁ M) 1) :
    ∃ w, C'.AuxNs1714 σ (aux_sym_79 α y) (aux_sym_79 α₁ y') w ∧ aux_sym_5838 u w α α₁ ∧ aux_sym_2711 M (w M) (v M) := by
  obtain ⟨β, hb, li, rfl⟩ := fn D D' C C' σ α y y' z u v h.2.1 m m'
  obtain ⟨u', w, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u m).1
  obtain ⟨v', w', -⟩ := (aux_lem_419 D' (auxDef_13783 C') σ _ _ v m').1
  obtain ⟨α', k, -, aux_sym_5555⟩ := aux_eq_lem_13270 h
  obtain ⟨β₁, j, aux_sym_7167, -⟩ := aux_eq_lem_13270 h₁
  obtain ⟨A, eA⟩ := aux_lem_9608 h
  obtain ⟨B, eB⟩ := aux_lem_9608 k
  obtain ⟨_, hc⟩ := aux_lem_5129 j (aux_exists_lem_317 ⟨((aux_sym_1390 D D' u u' v v' α w w').1 β li).1.trans (aux_lem_9989 h).1, (aux_lem_9989 h).2.1, hb⟩).choose_spec
  rw [aux_iff_lem_888 w.c w'.c] at li
  have q := Nat.mul_pos p (pow_pos h.1 2)
  have co := (w'.c.mul (((AuxNs6696.const A).mul (w.symm.c.mul c₀)).mul (.const B))).mul c₁
  have e1 : aux_sym_7848 β = aux_sym_41 v * (aux_sym_7848 α * aux_sym_41 u') := by rw [← Matrix.mul_assoc, li, Matrix.mul_assoc, w.i, Matrix.mul_one]
  have e2 : aux_sym_7848 β₁ = aux_sym_41 u₀ * (aux_sym_7848 α' * aux_sym_41 v₁) := by
    rw [← Matrix.one_mul (aux_sym_41 u₀), ← aux_eq_lem_885, ← aux_sym_7167, aux_eq_lem_11842, Matrix.mul_assoc (aux_sym_7848 β₁), ← l, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (aux_sym_7848 α), ← aux_eq_lem_11842, aux_sym_5555, aux_eq_lem_885, Matrix.one_mul, i, Matrix.mul_one]
  have aux_sym_7858 : aux_sym_41 (fun N => v N * (A * (u' N * u₀ N) * B) * v₁ N) = aux_sym_7848 (((d ^ 2 : ℕ) : ℚ) • (β * β₁)) := by
    simp only [aux_eq_lem_308, aux_lem_10617, eA, eB, map_smul, aux_eq_lem_11842, e1, e2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two,
      Nat.cast_mul]
  obtain ⟨G, h_step_37178⟩ := aux_eq_lem_8362 co aux_sym_7858
  have aux_sym_1303 : A * (1 : aux_sym_5046 D.n ℤ) * B = ((d ^ 2 : ℕ) : ℤ) • (1 : aux_sym_5046 D'.n ℤ) := by rw [Matrix.mul_one, aux_eq_lem_10651 eA eB aux_sym_5555]
  have g := aux_lem_30736 (aux_lem_4726 ((aux_iff_lem_1224 co (.const G)).2 (by rw [aux_sym_7858, h_step_37178, aux_lem_10617]) _ q)) (aux_sym_6724 (aux_sym_6724 aux_sym_6933 (aux_sym_6724 (aux_sym_6724 aux_sym_6933
    (aux_lem_30736 (aux_sym_6724 aux_sym_6933 (aux_lem_4726 a)) (w.inv _ q).1)) aux_sym_6933)) aux_sym_6933)
  rw [aux_sym_1303, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at g
  choose Z aux_sym_5944 using g
  have aux_sym_755 : aux_sym_3395 (v (M * d ^ 2) * v₁ (M * d ^ 2) + (M : ℤ) • of Z) = β * β₁ := (aux_decl_336 (pow_pos h.1 2)).1 (by
    rw [h_step_37178]; ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.add_apply, of_apply] at this ⊢
    push_cast at this ⊢; linear_combination -this)
  obtain ⟨γ, g1, g2⟩ := aux_lem_24660 (M := M) (aux_sym_755 ▸ aux_lem_9989 hc) (aux_lem_30736 (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl)
    (aux_lem_30736 (aux_lem_4726 ((w'.c.mul c₁) M _ q (Dvd.intro _ rfl))) b))
  have aux_sym_6595 : aux_sym_3395 γ⁻¹.1 * β = α₁ := by
    rw [← Matrix.mul_one β, ← aux_sym_7167, ← Matrix.mul_assoc β, ← aux_sym_755, ← g2, ← Matrix.mul_assoc, (aux_eq_lem_10532 γ).2, Matrix.one_mul]
  have n := aux_lem_18143 m' (inv_mem (aux_sym_10111 t g1))
  rw [← aux_eq_lem_2869] at n
  refine ⟨_, (aux_sym_6595 ▸ aux_lem_12298 _ β y' :).symm ▸ n, (aux_iff_lem_888 w.c (aux_sym_6375 n)).2 ?_, by simpa using aux_sym_6724 (aux_sym_8451 (inv_mem g1)) aux_sym_6933⟩
  rw [aux_eq_lem_308, aux_lem_10617, Matrix.mul_assoc, li, ← Matrix.mul_assoc, ← aux_eq_lem_11842, aux_sym_6595]
theorem move (fn : auxDef_5492) : auxDef_899 := by
  intro D D' C C' σ d α y y' u h z m c
  obtain ⟨_, v, m', c'⟩ := (C'.ex 3 σ three_pos dvd_rfl z).1 _ (h.2.1.2 y (C.wf _ _ _ _ m).1)
  obtain ⟨w, a, l, -⟩ := aux_sym_192 fn (v₀ := fun _ => 1) h h three_pos dvd_rfl (.const 1) (.const 1) (by simp [aux_lem_25729]) (by simp [aux_lem_25729]) m m' c
    (by simpa using c')
  refine ⟨w, a, l, fun Q q k j => ?_⟩
  obtain ⟨β, b, -, aux_sym_6691⟩ := aux_eq_lem_13270 h
  obtain ⟨A, eA⟩ := aux_lem_9608 h
  obtain ⟨B, eB⟩ := aux_lem_9608 b
  rw [aux_iff_lem_888 (aux_sym_6375 m) (aux_sym_6375 a)] at l
  have t := pow_pos q (j * (d ^ 2 + 1))
  have e := aux_lem_30736 ((aux_iff_lem_1443 (aux_sym_6375 m) (aux_sym_6375 a)).2 (by rw [eA, map_smul, Matrix.mul_smul, Matrix.smul_mul, l]) _ t) (aux_sym_6724 aux_sym_6933 (k _))
  refine (aux_lem_11859 (aux_sym_6375 a) t (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).2 fun r s => aux_lem_13051 _ (pow_pos h.1 2) ?_
  have := aux_sym_6724 e (aux_sym_6933 (A := B)) r s
  rwa [Matrix.mul_one, Matrix.mul_assoc, ← sub_one_mul, aux_eq_lem_10651 eA eB aux_sym_6691,
    Matrix.mul_smul, Matrix.mul_one, Nat.cast_pow, pow_mul, ← Nat.cast_pow] at this

variable {V : ValuationSubring ℂ} {s : Finset ℂ}
theorem aux_lem_2618 {s' : Finset ℂ} (l : s ⊆ s') (h : aux_sym_3254 V C Q s y) : aux_sym_3254 V C Q s' y := ⟨h.1, fun σ i k => h.2 σ i fun a m => k a (l m)⟩
theorem aux_lem_13670 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1403 : auxDef_899) (h : aux_sym_10430 D D' d α) (q : 0 < Q) (z : C'.ζ 3 ∈ s) (n : aux_sym_3254 V C Q s y)
    (k : ∀ σ u, (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → C.AuxNs1714 σ y y u → (∀ j, aux_sym_2711 (Q ^ j) (u (Q ^ j)) 1) → aux_sym_2711 (3 * d ^ 2) (u (3 * d ^ 2)) 1) :
    aux_sym_3254 V C' Q s (aux_sym_79 α y) := by
  have p := Nat.mul_pos three_pos (pow_pos h.1 2)
  have z' := (C'.base 3 three_pos dvd_rfl).2
  refine ⟨⟨h.2.1.2 y n.1.1, fun i j => aux_lem_11204 aux_sym_1524 (Set.countable_singleton (C'.θ 3 (aux_sym_79 α y) i / C'.θ 3 (aux_sym_79 α y) j)) fun σ f => ?_⟩, fun σ i f => ?_⟩
  · obtain ⟨u, m, c⟩ := aux_exists_lem_387 p (Dvd.intro _ rfl) (f _ (C.base _ p (Dvd.intro _ rfl)).2) n.1.1 fun i j =>
      f _ (aux_lem_6417 aux_sym_1524 p (Dvd.intro _ rfl) n.1 i j)
    obtain ⟨v, m', -⟩ := aux_sym_1403 D D' C C' σ d α y y u h (f _ z') m c
    exact aux_eq_lem_4433 three_pos dvd_rfl (f _ z') m' (C'.wf _ _ _ _ m').2.2.1 i j
  · obtain ⟨u, m, c⟩ := n.2 σ i f
    obtain ⟨v, m', -, e⟩ := aux_sym_1403 D D' C C' σ d α y y u h (f _ z z') m (k σ u f m c)
    exact ⟨v, m', e Q q c⟩
open Classical in
def aux_sym_10951 (C : D.AuxNs171) (M : ℕ) (y : aux_sym_3583 D.n ℝ) : Finset ℂ :=
  insert (C.ζ M) (Finset.univ.image fun a : _ × _ => C.θ M y a.1 / C.θ M y a.2)
theorem aux_exists_lem_509 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (p : 0 < M) (d : 3 ∣ M) (h : aux_sym_9507 C y) (f : ∀ a ∈ aux_sym_10951 C M y, IsAlgebraic ℚ a → σ a = a) :
    ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_2711 M (u M) 1 := by
  classical
  exact aux_exists_lem_387 p d (f _ (by simp [aux_sym_10951]) (C.base M p d).2) h.1 fun i j => f _ (by simp [aux_sym_10951]) (aux_lem_6417 aux_sym_1524 p d h i j)

end aux_sym_6671.aux_sym_7922
