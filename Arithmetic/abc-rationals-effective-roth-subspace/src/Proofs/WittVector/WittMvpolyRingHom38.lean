import Proofs.WittVector.WittMvpolyPoly56
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyIdeal3
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyFinrankLt
import Foundations.WittVector.WittMvpolyPoly2

noncomputable section

namespace aux_sym_4781.AuxNs6637
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section aux_sym_8158

def aux_sym_8158 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : aux_sym_384 dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem finsupp_le_lem_15 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    0 ≤ Finsupp.weight (aux_sym_8158 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [aux_sym_8158, nsmul_eq_mul]; positivity

theorem finsupp_le_lem_4 {ι : Type} {dep : ι → ℕ} {a : aux_sym_87 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (aux_sym_8158 p) a := by
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) aux_sym_6589)
  · simp only [aux_sym_8158, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 aux_sym_6589)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [aux_sym_8158, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem finsupp_sum_eq_lem_17 {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : aux_sym_87 dep) : Finsupp.weight (aux_sym_8158 p) J = ∑ l, (aux_sym_8248 p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [aux_sym_8248]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [aux_sym_8248, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [aux_sym_8248, aux_sym_8158, Finsupp.weight_single]
    · intro l _ hl
      simp [aux_sym_8248, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem aux_eq_lem_10467 {ι : Type} (n : ℕ) (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (aux_sym_8158 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, aux_sym_3308]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem aux_iff_lem_100 {ι : Type} {n : ℕ} (hn : 0 < n) (a : aux_sym_87 fun _ : ι => n) (k : ℝ) :
    aux_sym_377 p 1 a ≤ k ↔ (Finsupp.weight (aux_sym_8158 p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (aux_sym_8158 p) a : ℝ) = aux_sym_377 p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← aux_eq_lem_10467, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem aux_mem_lem_1207 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : aux_sym_8528.auxDef_4972 K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ submoduleDef_45 p _ K 1 c := by
  refine aux_sym_6919.2 fun a ha => (aux_iff_lem_100 hn a c).2 ?_
  exact_mod_cast (aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hf a ha).trans hx

end aux_sym_8158

section auxDef_10656
variable {σ S : Type} [CommRing S]

def auxDef_10656 (Φ : aux_sym_6310.aux_sym_6440 S) (w : (σ →₀ ℕ) →+ ℤ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem aux_sym_665 {Φ : aux_sym_6310.aux_sym_6440 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (auxDef_10656 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem aux_mono_lem_61 {Φ : aux_sym_6310.aux_sym_6440 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (auxDef_10656 Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((aux_sym_665.1 hP) J)

theorem aux_mem_lem_2498 {Φ : aux_sym_6310.aux_sym_6440 S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (auxDef_10656 Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem aux_mem_lem_874 {Φ : aux_sym_6310.aux_sym_6440 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (auxDef_10656 Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end auxDef_10656

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem witt_iff_lem_2 {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    aux_sym_8528.wittCoeffDef_15 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem ring_hom_eq_lem_88 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (aux_eq_lem_16167 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem aux_eq_lem_2413 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : aux_sym_87 dep) : ev K dep (aux_sym_3790 p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := aux_eq_lem_5603 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem ring_hom_coeff_lem {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : aux_sym_3628 p ι B) (R : AuxStruct4 K dep) (I : aux_sym_87 dep) :
    (ev K dep (aux_sym_3628.map (C : B →+* AuxStruct4 B dep) x + aux_sym_3790 p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [aux_decl_174 (aux_sym_3628.map C x) (aux_sym_3790 p dep B) R (s := insert I (aux_sym_1175 p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [ring_hom_eq_lem_88, aux_eq_lem_2413, coeff_C_mul]
  · intro J _ aux_sym_5952
    simp [ring_hom_eq_lem_88, aux_eq_lem_2413, coeff_C_mul, coeff_monomial, aux_sym_5952]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem aux_lem_25494 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : aux_sym_384 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    aux_sym_6310.aux_sym_3264 Φ γ m (aux_sym_3790 p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [aux_sym_3790, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [aux_sym_3790, hj]

omit [Fact p.Prime] in
theorem aux_mem_lem_2644 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : aux_sym_6310.aux_sym_6440 S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : aux_sym_3628 p ι S} {γ : ℤ}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 Φ γ (n - 1) (z l)) (a : aux_sym_87 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (aux_sym_8158 p) a) := by
  refine Φ.aeval_of_mvpoly_alg_hom_lem hm hK (fun v => γ * aux_sym_8158 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end aux_sym_4781.AuxNs6637
