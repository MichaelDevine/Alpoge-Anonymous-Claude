import Proofs.WittVector.WittMvpolyPoly64
import Proofs.MvPolynomial.MvpolySubmoduleFinsuppMem
import Foundations.WittVector.WittMvpolyPoly2

section

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem aux_lem_8859 : Monotone (submoduleDef_114 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => aux_sym_6919.2 fun d hd => (aux_sym_6919.1 hQ d hd).trans hab

variable (p n x) in
theorem alg_hom_mem_lem_21 (c : K) : algebraMap K S c ∈ submoduleDef_114 p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, aux_sym_6919.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [aux_sym_377]

variable (p K n x) in
theorem aux_mem_lem_2056 : (1 : S) ∈ submoduleDef_114 p K n x 0 := by
  simpa using alg_hom_mem_lem_21 p n x (1 : K)

theorem aux_mem_lem_1003 {a b : ℝ} {y z : S} (hy : y ∈ submoduleDef_114 p K n x a)
    (hz : z ∈ submoduleDef_114 p K n x b) : y * z ∈ submoduleDef_114 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, aux_sym_3570 hQ hR, by simp⟩

theorem aux_lem_4412 {a : ℝ} {y : S} (hy : y ∈ submoduleDef_114 p K n x a) (e : ℕ) :
    y ^ e ∈ submoduleDef_114 p K n x (e * a) := by
  induction e with
  | zero => simpa using aux_mem_lem_2056 p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact aux_mem_lem_1003 ih hy

theorem aux_mem_lem_1123 (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ submoduleDef_114 p K n x k) :
    (m : S) * y ∈ submoduleDef_114 p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem aeval_mem_of_mvpoly_finsupp_lem {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ submoduleDef_114 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ submoduleDef_114 p K n x k :=
  aux_sym_4781.AuxNs2057.mvpoly_aeval_mem_of_submodule_lem _ (aux_lem_8859 p K n x) (aux_mem_lem_2056 p K n x)
    (fun _ _ _ _ => aux_mem_lem_1003) u g hg P k hP

variable (p K) in
theorem aux_mem_lem_2330 (v : aux_sym_384 fun _ : η => n) :
    (MvPolynomial.X v : AuxStruct4 K fun _ : η => n) ∈ submoduleDef_45 p (fun _ : η => n) K 1 (aux_sym_3308 p v) :=
  aux_sym_6919.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, aux_sym_377, Finsupp.weight_single]

variable (K x) in
theorem coeff_mem_lem_59 (v : aux_sym_384 fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ submoduleDef_114 p K n x (aux_sym_3308 p v) :=
  ⟨MvPolynomial.X v, aux_mem_lem_2330 p K v, by simp [ev]⟩

variable (K n x) in
theorem aux_lem_13677 (l : η) : AuxNs4910 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact coeff_mem_lem_59 K x ⟨(l, j), hj⟩

variable (K n x) in
theorem witt_lem_56 (m : ℤ) : AuxNs4910 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact alg_hom_mem_lem_21 p n x _

variable (p K n x) in
private def auxDef_7991 : aux_sym_6310.aux_sym_6440 S where
  F z := (submoduleDef_114 p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using aux_mem_lem_2056 p K n x
  mul ha hb := by simpa [add_div] using aux_mem_lem_1003 ha hb

private theorem iff_of_witt_lem {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    AuxNs4910 p K n x c a ↔ aux_sym_6310.aux_sym_3264 (auxDef_7991 p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem AuxNs4910.aux_lem_583 {c : ℝ} {a : WittVector p S}
    (h : 0 < n → AuxNs4910 p K n x c a) : AuxNs4910 p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem AuxNs4910.add {c : ℕ} {a b : WittVector p S} (ha : AuxNs4910 p K n x c a)
    (hb : AuxNs4910 p K n x c b) : AuxNs4910 p K n x c (a + b) :=
  .aux_lem_583 fun hn => (iff_of_witt_lem hn).2
    (((iff_of_witt_lem hn).1 ha).add ((iff_of_witt_lem hn).1 hb))

theorem AuxNs4910.aux_sym_191 {c : ℕ} {a : WittVector p S} (ha : AuxNs4910 p K n x c a) :
    AuxNs4910 p K n x c (-a) :=
  .aux_lem_583 fun hn => (iff_of_witt_lem hn).2 ((iff_of_witt_lem hn).1 ha).aux_sym_191

theorem AuxNs4910.mul {c c' : ℕ} {a b : WittVector p S} (ha : AuxNs4910 p K n x c a)
    (hb : AuxNs4910 p K n x c' b) : AuxNs4910 p K n x (c + c' : ℕ) (a * b) :=
  .aux_lem_583 fun hn => (iff_of_witt_lem hn).2
    ((((iff_of_witt_lem hn).1 ha).mul ((iff_of_witt_lem hn).1 hb)).aux_lem_439 (by push_cast; rfl))

theorem le_of_witt_lem_8 {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, AuxNs4910 p K n x c (y l)) (k : ℝ) :
    submoduleDef_114 p K n y k ≤ submoduleDef_114 p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine aeval_mem_of_mvpoly_finsupp_lem (fun v : aux_sym_384 fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * aux_sym_3308 p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, aux_sym_3308] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : aux_sym_384 fun _ : η' => n => (c : ℝ) * aux_sym_3308 p v) d =
        c * aux_sym_377 p 1 d := by
      simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ d hd) c.cast_nonneg

end CharP

theorem aux_lem_4830 : wittPrimeDef_15 := fun p _ K _ _ n _ _ _ _ x =>
  ⟨aux_lem_8859 p K n x, aux_mem_lem_2056 p K n x, fun _ _ _ _ => aux_mem_lem_1003,
    aux_lem_13677 K n x, witt_lem_56 K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.aux_sym_191⟩,
    fun _ _ _ _ => AuxNs4910.mul, fun _ _ _ k hy => le_of_witt_lem_8 hy k⟩

end aux_sym_4781.aux_sym_5760
