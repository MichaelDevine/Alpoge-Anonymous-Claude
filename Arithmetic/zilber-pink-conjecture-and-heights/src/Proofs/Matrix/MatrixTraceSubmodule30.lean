import Proofs.Polynomial.PolyMatrixDetDefs5
import Proofs.Measure.MeasurableMeasureIntegralDefs12
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_6424
open Matrix Set aux_sym_6671.aux_sym_5566.aux_sym_5531
open IsNilpotent (exp)
variable {n : ℕ} {K : Type} [Field K] [CharZero K] {A : aux_sym_1473 n K} {g g' ω ω' ε : aux_sym_5046 n K} {h s x y : aux_sym_3583 n K} {c d : Fin n → ℤ}
variable (A) in
def aux_sym_2554 : Subalgebra K (aux_sym_5046 n K) := .centralizer K (range A)
theorem aux_sym_3892 : ω ∈ aux_sym_2554 A ↔ ∀ x, A x * ω = ω * A x := forall_mem_range
theorem aux_eq_lem_5397 (w : ω ∈ aux_sym_2554 A) (x y) : A x *ᵥ ω *ᵥ y = ω *ᵥ A x *ᵥ y := by rw [mulVec_mulVec, aux_sym_3892.1 w, mulVec_mulVec]
theorem AuxStruct291.aux_eq_lem_2242 (l : AuxStruct291 A) (w : ω ∈ aux_sym_2554 A) (x) : A (ω *ᵥ x) = ω * A x := Matrix.ext_of_mulVec_single fun b => by
  rw [l.alt, aux_eq_lem_5397 w, ← mulVec_neg, ← l.alt, mulVec_mulVec]
theorem AuxStruct291.aux_eq_lem_2951 (l : AuxStruct291 A) (w : ω ∈ aux_sym_2554 A) (w' : ω' ∈ aux_sym_2554 A) (x) : ω *ᵥ ω' *ᵥ x = ω' *ᵥ ω *ᵥ x := sub_eq_zero.1 (l.inj (by
  rw [map_sub, l.aux_eq_lem_2242 w, ← aux_sym_3892.1 w, l.aux_eq_lem_2242 w', l.aux_eq_lem_2242 w', l.aux_eq_lem_2242 w, mul_assoc, aux_sym_3892.1 w, sub_self]))
theorem aux_mem_lem_2007 (e : aux_sym_9322 K c * g = g * aux_sym_9322 K c) : g ∈ aux_sym_10453 K c {0} := fun a b f => by
  have := aux_sym_6188 e a b
  rw [aux_sym_9322, diagonal_mul, mul_diagonal] at this
  exact (mul_eq_zero.1 (show ((c a - c b : ℤ) : K) * g a b = 0 by push_cast; linear_combination this)).resolve_left (Int.cast_ne_zero.2 f)
theorem aux_iff_lem_1392 {k : ℤ} : y ∈ aux_sym_8288 K c {k} ↔ aux_sym_9322 K c *ᵥ y = (k : K) • y := ⟨fun a => funext fun b => by
    rw [aux_sym_9322, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases f : c b = k
    · rw [f]
    · rw [a b f, mul_zero, mul_zero], fun e b f => by
  have := congrFun e b
  rw [aux_sym_9322, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left fun z => f (Int.cast_injective z)⟩
theorem aux_lem_24582 (r : aux_sym_10287 A d) {k : ℤ} (a : y ∈ aux_sym_8288 K d {k}) (e : k ≠ 0) : IsNilpotent (A y) :=
  e.lt_or_gt.elim (fun c => aux_lem_32131 (aux_sym_9641 r fun b f => a b fun z => f (lt_of_eq_of_lt z c))) fun c =>
    aux_lem_32131 (d := -d) (aux_sym_9641 (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) fun b f => a b fun z =>
      f (neg_neg_of_pos (lt_of_lt_of_eq c z.symm)))
theorem AuxStruct291.aux_sym_92 (l : AuxStruct291 A) (r : aux_sym_10287 A c) : ∃ s, A s = aux_sym_9322 K c := (l.aux_decl_300 fun x => by
  rw [aux_sym_7428 x, aux_sym_7428, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp only [aux_sym_9322, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases z : A (Pi.single i 1) a b = 0
  · simp [z]
  · rw [r i a b z]; push_cast; ring).imp fun _ => Eq.symm
abbrev aux_sym_4952 (B : aux_sym_5046 n K) : Prop := ⨆ i : ℤ, Module.End.eigenspace B.mulVecLin i = ⊤
theorem aux_lem_2422 {B : aux_sym_5046 n K} (e : g * g' = 1) (f : g * aux_sym_9322 K c = B * g) : aux_sym_4952 B := eq_top_iff.2 fun v _ => by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, pi_eq_sum_univ' (g' *ᵥ v), mulVec_sum]
  refine sum_mem fun b _ => Submodule.mem_iSup_of_mem (c b) (Module.End.mem_eigenspace_iff.2 ?_)
  rw [mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, mulVec_smul, aux_sym_9322, aux_eq_lem_11262, smul_comm, mulVec_smul]
theorem low {E X Y : aux_sym_5046 n K} (z : IsNilpotent E) (r1 : E * X = X * E + Y) (r2 : E * Y = Y * E - (2 : K) • E) {v w : aux_sym_3583 n K} (k i : ℕ)
    (p : 0 < k + i) (a : E *ᵥ v = 0) (b : Y *ᵥ v = -((k : K) • v)) (e : E ^ i *ᵥ w = v) : v = 0 := by
  have : ∀ j : ℕ, ∃ w, E ^ (i + j) *ᵥ w = v := fun j => by
    induction j with
    | zero => exact ⟨w, e⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      have := congrArg (· *ᵥ w) (aux_eq_lem_3277 r1 r2 (i + j))
      have a' : E ^ (i + j + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
      simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, b] at this
      have q : (i + j + 1 : K) ≠ 0 := by exact_mod_cast (i + j).succ_ne_zero
      have q' : (k + i + j : K) ≠ 0 := by exact_mod_cast (show k + i + j ≠ 0 by omega)
      refine ⟨(-((i + j + 1) * (k + i + j) : K)⁻¹) • X *ᵥ w, ?_⟩
      rw [mulVec_smul, ← add_assoc, this]
      match_scalars; field_simp; ring
  obtain ⟨j, hj⟩ := z
  obtain ⟨w, hw⟩ := this j
  rw [← hw, pow_add, hj, mul_zero, zero_mulVec]
variable (A d) in
def aux_sym_235 : AddSubgroup (Fin n → ℤ) where
  carrier := {c | aux_sym_10287 A c ∧ ∀ a, d a = 0 → c a = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun p q => ⟨fun i a b z => by simp only [Pi.add_apply, p.1 i a b z, q.1 i a b z]; ring, fun a z => by simp [p.2 a z, q.2 a z]⟩
  neg_mem' := fun p => ⟨fun i a b z => by simp only [Pi.neg_apply, p.1 i a b z, neg_add], fun a z => by simp [p.2 a z]⟩
variable (A h) in
def aux_sym_4881 (s : aux_sym_3583 n K) : Prop := aux_sym_4952 (A s) ∧ ∀ b, A h *ᵥ b = 0 → A s *ᵥ b = 0
variable (A d) in
def aux_sym_7418 (χ : (Fin n → ℤ) → ℤ) : Submodule K (aux_sym_3583 n K) := ⨅ c ∈ aux_sym_235 A d, aux_sym_8288 K c {χ c}
variable {χ χ' h_step_18065 : (Fin n → ℤ) → ℤ}
theorem aux_iff_lem_1556 : y ∈ aux_sym_7418 A d χ ↔ ∀ c ∈ aux_sym_235 A d, y ∈ aux_sym_8288 K c {χ c} := by simp only [aux_sym_7418, Submodule.mem_iInf]
theorem aux_mem_lem_1383 (a : x ∈ aux_sym_7418 A d χ) (b : y ∈ aux_sym_7418 A d χ') (e : ∀ c ∈ aux_sym_235 A d, χ c + χ' c = h_step_18065 c) : A x *ᵥ y ∈ aux_sym_7418 A d h_step_18065 :=
  aux_iff_lem_1556.2 fun c p => aux_sym_8623 (aux_sym_9641 p.1 (aux_iff_lem_1556.1 a c p)) (aux_iff_lem_1556.1 b c p) (by rintro _ rfl _ rfl; exact e c p)
theorem aux_mem_lem_1260 (a) : (Pi.single a 1 : aux_sym_3583 n K) ∈ aux_sym_7418 A d (· a) := aux_iff_lem_1556.2 fun _ _ => aux_sym_5512 rfl
theorem aux_mem_lem_2216 (k : ∀ c ∈ aux_sym_235 A d, g ∈ aux_sym_10453 K c {0}) (b : y ∈ aux_sym_7418 A d χ) : g *ᵥ y ∈ aux_sym_7418 A d χ :=
  aux_iff_lem_1556.2 fun c p => aux_sym_8623 (k c p) (aux_iff_lem_1556.1 b c p) (by rintro _ rfl _ rfl; exact zero_add _)
theorem AuxStruct291.aux_mem_lem_498 (l : AuxStruct291 A) (w : ω ∈ aux_sym_2554 A) (r : aux_sym_10287 A c) : ω ∈ aux_sym_10453 K c {0} := let ⟨s, e⟩ := l.aux_sym_92 r; aux_mem_lem_2007 (e ▸ aux_sym_3892.1 w s)
variable (A) in
def aux_sym_2916 : Submonoid (aux_sym_5046 n K) := .closure {g | ∃ z, IsNilpotent (A z) ∧ g = exp (A z)}
theorem exp_mem_lem_15 (z : IsNilpotent (A x)) (t : K) : exp (t • A x) ∈ aux_sym_2916 A := Submonoid.subset_closure ⟨t • x, by
  rw [map_smul]; exact ⟨z.smul t, rfl⟩⟩
theorem of_exp_lem_3 {P : aux_sym_5046 n K → Prop} (o : P 1) (r : ∀ z, IsNilpotent (A z) → P (exp (A z))) (m : ∀ a b, P a → P b → P (a * b)) (k : g ∈ aux_sym_2916 A) :
    P g := Submonoid.closure_induction (motive := fun g _ => P g) (by rintro _ ⟨z, a, rfl⟩; exact r z a) o (fun a b _ _ => m a b) k
theorem aux_eq_lem_7765 (k : g ∈ aux_sym_2916 A) : ∃ g' ∈ aux_sym_2916 A, g * g' = 1 := of_exp_lem_3 (P := fun g => ∃ g' ∈ aux_sym_2916 A, g * g' = 1) ⟨1, one_mem _, one_mul _⟩
  (fun z a => ⟨_, exp_mem_lem_15 a (-1), by rw [neg_one_smul, a.exp_mul_exp_neg_self]⟩)
  (fun a b ⟨_, p, q⟩ ⟨_, r, t⟩ => ⟨_, mul_mem r p, by rw [mul_assoc, ← mul_assoc b, t, one_mul, q]⟩) k
theorem aux_lem_19826 (k : g ∈ aux_sym_2916 A) (w : ω ∈ aux_sym_2554 A) : Commute ω g :=
  of_exp_lem_3 (.one_right _) (fun z _ => exp_lem_35 (aux_sym_3892.1 w z).symm) (fun _ _ => .mul_right) k
theorem AuxStruct291.aux_sym_255 (l : AuxStruct291 A) (k : g ∈ aux_sym_2916 A) : aux_sym_10576 A g := of_exp_lem_3 (fun x => by simp) (fun _ => l.aux_sym_4200) (fun _ _ => aux_sym_10576.mul) k
theorem aux_sym_10576.aux_sym_255 (a : aux_sym_10576 A g) (e : g * g' = 1) {u} (k : u ∈ aux_sym_2916 A) : ∃ v ∈ aux_sym_2916 A, g * u = v * g :=
  of_exp_lem_3 (P := fun u => ∃ v ∈ aux_sym_2916 A, g * u = v * g) ⟨1, one_mem _, by simp⟩
    (fun z b => ⟨_, Submonoid.subset_closure ⟨_, b.imp fun _ => a.aux_sym_209 e, rfl⟩, a.cexp e b⟩)
    (fun _ _ ⟨y, aux_sym_2778, y2⟩ ⟨z, aux_sym_7014, aux_sym_619⟩ => ⟨y * z, mul_mem aux_sym_2778 aux_sym_7014, by rw [← mul_assoc, y2, mul_assoc, aux_sym_619, mul_assoc]⟩) k
def aux_sym_358 (t : K) (c : Fin n → ℤ) : aux_sym_5046 n K := diagonal fun a => t ^ c a
theorem aux_lem_14930 {t : K} (t0 : t ≠ 0) (c c' : Fin n → ℤ) : aux_sym_358 t c * aux_sym_358 t c' = aux_sym_358 t (c + c') := by simp [aux_sym_358, zpow_add₀ t0]
theorem aux_eq_lem_6622 (t : K) : aux_sym_358 t (0 : Fin n → ℤ) = 1 := by simp [aux_sym_358]
variable (A h d ε) in
structure aux_sym_5458 : Prop extends AuxStruct291 A where
  aux_sym_8744 : A h = aux_sym_9322 K d
  aux_sym_5619 : ε ∈ aux_sym_2554 A
  idem : ε * ε = ε
  fix : ε *ᵥ h = h
  aux_sym_4696 : ∀ ω ∈ aux_sym_2554 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0
  aux_sym_9828 : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span K {v | ∃ ω ∈ aux_sym_2554 A, ∃ s, aux_sym_4881 A h s ∧ v = ω *ᵥ s}
  aux_sym_5505 : ∀ s, aux_sym_4881 A h s → ∃ c, A s = aux_sym_9322 K c
variable (σ : aux_sym_5458 A ε h d)
include σ
theorem aux_sym_5458.aux_sym_4684 : d ∈ aux_sym_235 A d := ⟨σ.toAuxStruct291.aux_sym_8177 σ.aux_sym_8744, fun _ => id⟩
theorem aux_sym_5458.aux_sym_256 : A h *ᵥ y = 0 ↔ y ∈ aux_sym_8288 K d {0} := by rw [aux_iff_lem_1392, σ.aux_sym_8744, Int.cast_zero, zero_smul]
theorem aux_sym_5458.aux_sym_92 (k : aux_sym_4881 A h s) : ∃ c ∈ aux_sym_235 A d, A s = aux_sym_9322 K c := by
  obtain ⟨c, e⟩ := σ.aux_sym_5505 s k
  refine ⟨c, ⟨σ.toAuxStruct291.aux_sym_8177 e, fun a z => ?_⟩, e⟩
  simpa [e, aux_sym_9322] using congrFun (k.2 (Pi.single a 1) (σ.aux_sym_256.2 (aux_sym_5512 z))) a
theorem aux_sym_5458.aux_sym_7356 (k : c ∈ aux_sym_235 A d) : ∃ s, aux_sym_4881 A h s ∧ A s = aux_sym_9322 K c := by
  obtain ⟨s, e⟩ := σ.toAuxStruct291.aux_sym_92 k.1
  refine ⟨s, ⟨aux_lem_2422 (one_mul 1) (by rw [e, one_mul, mul_one]), fun b z => ?_⟩, e⟩
  rw [e, aux_iff_lem_1392.1 (show b ∈ aux_sym_8288 K c {0} from fun a f => σ.aux_sym_256.1 z a fun y => f (k.2 a y)), Int.cast_zero, zero_smul]
theorem aux_sym_5458.aux_decl_401 (a : y ∈ aux_sym_7418 A d χ) (e : χ d ≠ 0) : ε *ᵥ y = y := smul_right_injective _ (Int.cast_ne_zero (α := K).2 e) (by
  have := aux_iff_lem_1392.1 (aux_iff_lem_1556.1 a d σ.aux_sym_4684)
  show (χ d : K) • ε *ᵥ y = (χ d : K) • y
  rw [← mulVec_smul, ← this, mulVec_mulVec, ← σ.aux_sym_8744, ← σ.toAuxStruct291.aux_eq_lem_2242 σ.aux_sym_5619, σ.fix])
theorem aux_sym_5458.aux_sym_47 (χ) (a : ε *ᵥ x = x) (b : x ∈ aux_sym_7418 A d 0) : (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ aux_sym_2554 A, (∀ y ∈ aux_sym_7418 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ aux_sym_7418 A d (-χ), A x *ᵥ y = -(φ *ᵥ y) := by
  refine Submodule.span_induction (p := fun x _ => (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ aux_sym_2554 A, (∀ y ∈ aux_sym_7418 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ aux_sym_7418 A d (-χ), A x *ᵥ y = -(φ *ᵥ y)) ?_ ⟨by simp, 0, zero_mem _, by simp⟩
    (fun x x' _ _ ⟨p, φ, p1, p2, aux_sym_838⟩ ⟨q, ψ, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ => ⟨fun y z => by rw [map_add, add_mulVec, p y z, q y z, add_zero], _, add_mem p1 aux_sym_1323,
      fun y z => by rw [map_add, add_mulVec, add_mulVec, p2 y z, aux_sym_1492 y z], fun y z => by
        rw [map_add, add_mulVec, add_mulVec, aux_sym_838 y z, aux_sym_4257 y z, neg_add]⟩)
    (fun t x _ ⟨p, φ, p1, p2, aux_sym_838⟩ => ⟨fun y z => by rw [map_smul, smul_mulVec, p y z, smul_zero], _, Subalgebra.smul_mem _ p1 t,
      fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, p2 y z], fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, aux_sym_838 y z, smul_neg]⟩)
    (σ.aux_sym_9828 x a (σ.aux_sym_256.2 (aux_iff_lem_1556.1 b d σ.aux_sym_4684)))
  rintro _ ⟨ω, w, s, k, rfl⟩
  obtain ⟨c, p, e⟩ := σ.aux_sym_92 k
  simp only [σ.toAuxStruct291.aux_eq_lem_2242 w, ← mulVec_mulVec]
  exact ⟨fun y z => by rw [k.2 y z, mulVec_zero], _, Subalgebra.smul_mem _ w (χ c), fun y z => by
    rw [e, aux_iff_lem_1392.1 (aux_iff_lem_1556.1 z c p), mulVec_smul, smul_mulVec], fun y z => by
    rw [e, aux_iff_lem_1392.1 (aux_iff_lem_1556.1 z c p), mulVec_smul, smul_mulVec, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem aux_sym_5458.aux_sym_196 (ex : aux_sym_10278.expISupDef) {t : K} (t0 : t ≠ 0) {a} (f : d a ≠ 0) : (∀ x ∈ aux_sym_7418 A d (· a), ∃ φ ∈ aux_sym_2554 A, x = φ *ᵥ Pi.single a 1) ∧
    ∃ η ∈ aux_sym_235 A d, η a = 2 ∧ aux_sym_358 t η ∈ aux_sym_2916 A ∧ ∀ c ∈ aux_sym_235 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b := by
  classical
  have l := σ.toAuxStruct291
  have x1 := aux_mem_lem_1260 (A := A) (d := d) a
  have x0 : (Pi.single a 1 : aux_sym_3583 n K) ≠ 0 := by simp
  have aux_sym_8270 := aux_lem_5456 σ.aux_sym_4684.1 f
  obtain ⟨y, aux_sym_2778, y2⟩ : ∃ y ∈ aux_sym_7418 A d (-(· a)), A (Pi.single a 1) *ᵥ A (Pi.single a 1) *ᵥ y = -((2 : K) • (Pi.single a 1 : aux_sym_3583 n K)) := by
    obtain ⟨z, hz⟩ := l.aux_sym_273 aux_sym_8270
    refine ⟨-((2 : K) • (aux_sym_294 K fun b => ∀ c ∈ aux_sym_235 A d, c b = -c a) *ᵥ z), neg_mem (Submodule.smul_mem _ _ (aux_iff_lem_1556.2 fun c p b q => ?_)), ?_⟩
    · rw [aux_sym_294, mulVec_diagonal, if_neg fun r => q (r c p), zero_mul]
    have : A (Pi.single a 1) * A (Pi.single a 1) * (aux_sym_294 K fun b => ∀ c ∈ aux_sym_235 A d, c b = -c a) = (aux_sym_294 K fun b => ∀ c ∈ aux_sym_235 A d, c b = c a) * (A (Pi.single a 1) * A (Pi.single a 1)) :=
      Matrix.ext fun s r => by
        rw [aux_sym_294, aux_sym_294, mul_diagonal, diagonal_mul, mul_comm]
        by_cases z : (A (Pi.single a 1) * A (Pi.single a 1)) s r = 0
        · rw [z, mul_zero, mul_zero]
        refine congrArg (· * _) (if_congr (forall₂_congr fun c p => ?_) rfl rfl)
        have : c s - c r = c a + c a := by_contra fun q => z (aux_lem_2140 (S'' := {c a + c a}) (aux_sym_9641 p.1 (aux_sym_5512 (S := {c a}) rfl))
          (aux_sym_9641 p.1 (aux_sym_5512 (S := {c a}) rfl)) (by rintro _ rfl _ rfl; rfl) s r q)
        omega
    rw [mulVec_neg, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, this, ← mulVec_mulVec, ← mulVec_mulVec, hz, aux_sym_294, aux_eq_lem_11262,
      if_pos fun _ _ => rfl, one_smul]
  generalize (Pi.single a 1 : aux_sym_3583 n K) = x at *
  have ny := aux_lem_24582 σ.aux_sym_4684.1 (aux_iff_lem_1556.1 aux_sym_2778 d σ.aux_sym_4684) (neg_ne_zero.2 f)
  have aux_sym_5223 := σ.aux_decl_401 aux_sym_2778 (neg_ne_zero.2 f)
  have aux_sym_6612 := l.aux_sym_1028 x y
  have r1 := l.alt y x
  obtain ⟨p0, φ, p1, p2, aux_sym_838⟩ := σ.aux_sym_47 (· a) (x := A x *ᵥ y) (by rw [← aux_eq_lem_5397 σ.aux_sym_5619, aux_sym_5223]) (aux_mem_lem_1383 x1 aux_sym_2778 fun _ _ => add_neg_cancel _)
  have tr := l.aux_decl_130 x y
  generalize A x *ᵥ y = H at *
  have hx : A H *ᵥ x = (2 : K) • x := by rw [l.alt, y2, neg_neg]
  have aux_sym_2364 : ∀ v, ε *ᵥ v = v → φ *ᵥ v = (2 : K) • v := fun v e => by
    have := congrArg (· *ᵥ v) (σ.aux_sym_4696 (φ - (2 : K) • 1) (sub_mem p1 (Subalgebra.smul_mem _ (one_mem _) _)) x (σ.aux_decl_401 x1 f) x0 (by
      rw [sub_mulVec, ← p2 x x1, hx, smul_mulVec, one_mulVec, sub_self]))
    simpa only [← mulVec_mulVec, e, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, sub_eq_zero] using this
  have hy : A H *ᵥ y = -((2 : K) • y) := by rw [aux_sym_838 y aux_sym_2778, aux_sym_2364 y aux_sym_5223]
  have r2 : A H * A y - A y * A H = -((2 : K) • A y) := by rw [← l.aux_sym_1028, hy, map_neg, map_smul]
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (ex K n _ _ _ aux_sym_8270 ny aux_sym_6612.symm).2 (by rw [← l.aux_sym_1028, hx, map_smul]) r2
  obtain ⟨η, e1, e2⟩ := σ.aux_sym_92 ⟨aux_sym_1323, p0⟩
  have aux_sym_3501 : ∀ c ∈ aux_sym_235 A d, aux_sym_9322 K c *ᵥ x = (c a : K) • x := fun c p => aux_iff_lem_1392.1 (aux_iff_lem_1556.1 x1 c p)
  have aux_sym_7858 : η a = 2 := Int.cast_injective (α := K) (smul_left_injective K x0 (((aux_sym_3501 η e1).symm.trans (e2 ▸ hx)).trans (by simp)))
  refine ⟨fun x' aux_sym_3055 => ?_, η, e1, aux_sym_7858, ?_, ?_⟩
  · obtain ⟨-, ψ, s1, -, aux_sym_7098⟩ := σ.aux_sym_47 (· a) (x := A y *ᵥ x') (by rw [← aux_eq_lem_5397 σ.aux_sym_5619, σ.aux_decl_401 aux_sym_3055 f]) (aux_mem_lem_1383 aux_sym_2778 aux_sym_3055 fun _ _ => neg_add_cancel _)
    have aux_sym_2416 := add_mem aux_sym_3055 (Submodule.smul_mem _ (2 : K)⁻¹ (aux_mem_lem_2216 (fun c p => l.aux_mem_lem_498 s1 p.1) x1))
    have lw := @low n K _ _ (A y) (A x) (-A H) ny (by rw [aux_sym_6612]; abel) (by rw [mul_neg, neg_mul]; linear_combination (norm := abel1) r2)
    have z := lw (w := x' + (2 : K)⁻¹ • ψ *ᵥ x) 0 1 one_pos (by
      rw [l.alt, mulVec_add, mulVec_smul, aux_eq_lem_5397 s1, r1, map_add, map_smul, l.aux_eq_lem_2242 s1, map_neg, add_mulVec, aux_sym_7098 y aux_sym_2778, smul_mulVec,
        ← mulVec_mulVec, neg_mulVec, hy, neg_neg, mulVec_smul, inv_smul_smul₀ two_ne_zero, neg_add_cancel, neg_zero]) (by
      rw [neg_mulVec, p0 _ (σ.aux_sym_256.2 (aux_iff_lem_1556.1 (aux_mem_lem_1383 (h_step_18065 := 0) aux_sym_2778 aux_sym_2416 fun _ _ => neg_add_cancel _) d σ.aux_sym_4684)), Nat.cast_zero, zero_smul])
      (congrArg (· *ᵥ _) (pow_one _))
    have := lw 2 0 two_pos z (by rw [neg_mulVec, p2 _ aux_sym_2416, aux_sym_2364 _ (σ.aux_decl_401 aux_sym_2416 f), Nat.cast_ofNat]) (by rw [pow_zero, one_mulVec])
    exact ⟨_, neg_mem (Subalgebra.smul_mem _ s1 (2 : K)⁻¹), by rw [neg_mulVec, smul_mulVec]; exact eq_neg_of_add_eq_zero_left this⟩
  · have m := exp_mem_lem_15 aux_sym_8270 (-1)
    have m' := exp_mem_lem_15 ny 1
    rw [neg_one_smul] at m
    rw [one_smul] at m'
    convert mul_mem (mul_mem (mul_mem (exp_mem_lem_15 aux_sym_8270 t) (exp_mem_lem_15 ny (-t⁻¹))) (exp_mem_lem_15 aux_sym_8270 t)) (mul_mem (mul_mem m m') m) using 1
    exact Matrix.ext_of_mulVec_single fun b => (aux_eq_lem_11262 _ _).trans (aux_sym_1492 t (η b) _ t0 (by rw [e2, aux_sym_9322, aux_eq_lem_11262])).symm
  have k : ∀ c ∈ aux_sym_235 A d, ((∑ b, η b * c b : ℤ) : K) = c a * (A y * A x).trace := fun c p => by
    obtain ⟨s, -, e⟩ := σ.aux_sym_7356 p
    have := tr s
    rw [l.alt x, e, e2, aux_sym_3501 c p, map_neg, map_smul, mul_neg, trace_neg, neg_neg, mul_smul_comm, trace_smul, aux_sym_9322, aux_sym_9322, diagonal_mul_diagonal,
      trace_diagonal] at this
    push_cast; exact this
  exact fun c p => Int.cast_injective (α := K) (by rw [Int.cast_mul, Int.cast_mul, k c p, k η e1, aux_sym_7858]; ring)
omit σ in
theorem aux_decl_82 (D : AddSubgroup (Fin n → ℤ)) (η : Fin n → Fin n → ℤ) (m : ∀ a, η a ∈ D)
    (f : ∀ c ∈ D, ∀ a, 2 * ∑ b, η a b * c b = c a * ∑ b, η a b * η a b ∧ (∑ b, η a b * η a b = 0 → c a = 0)) (N : ℕ) :
    ∃ C : ℤ, ∀ c ∈ D, ∃ k : Fin n → ℤ, N ≠ 0 → ∀ b, -C ≤ c b - N * (2 * (∑ a, k a • η a) b) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun b => ∑ a, 2 * N * |η a b|
  refine ⟨C, fun c p => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℚ, ∀ a, r a * (∑ b, η a b * η a b : ℤ) = c a := ⟨fun a => c a / (∑ b, η a b * η a b : ℤ), fun a =>
    div_mul_cancel_of_imp fun z => Int.cast_eq_zero.2 ((f c p a).2 (Int.cast_eq_zero.1 z))⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℚ, ∀ b, δ b = c b - ∑ a, 2 * r a * η a b := ⟨_, fun _ => rfl⟩
  have o : ∀ e : Fin n → ℚ, ∑ b, δ b * e b = ∑ b, c b * e b - ∑ a, r a * (2 * ∑ b, η a b * e b) := fun e => by
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm]
  have aux_sym_9003 : ∀ e ∈ D, ∑ b, (e b : ℚ) * δ b = 0 := fun e q => by
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ (δ b), o, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrArg (Int.cast : ℤ → ℚ) (f e q a).1
    have t := hr a
    push_cast at this t
    rw [this, ← t]; ring
  have aux_sym_6212 := o δ
  simp only [aux_sym_9003 c p, aux_sym_9003 _ (m _), mul_zero, Finset.sum_const_zero, sub_zero] at aux_sym_6212
  refine ⟨fun a => ⌊r a / N⌋, fun aux_sym_3759 b => (neg_le_neg (hC b)).trans ((Int.cast_le (R := ℚ)).1 ?_)⟩
  have aux_sym_10678 : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero aux_sym_3759)
  have e := hδ b
  rw [(Finset.sum_mul_self_eq_zero_iff _ _).1 aux_sym_6212 b (Finset.mem_univ b), eq_comm, sub_eq_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := (le_div_iff₀ aux_sym_10678).1 (Int.floor_le (r a / N))
  have h2 := (div_lt_iff₀ aux_sym_10678).1 (Int.lt_floor_add_one (r a / N))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 (neg_abs_le (η a b : ℚ))), mul_nonneg (sub_nonneg.2 h2.le) (abs_nonneg (η a b : ℚ))]

end aux_sym_6671.aux_sym_2639.aux_sym_6424
