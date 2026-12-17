module
public import Proofs.WittVector.WittMvpolyPoly18
public import Foundations.WittVector.WittMvpolyPoly8

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section aux_sym_8186
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem aux_lem_8859 : Monotone (submoduleDef_114 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => aux_sym_6919.2 fun d hd => (aux_sym_6919.1 hQ d hd).trans hab

theorem alg_hom_mem_lem_21 (c : K) : algebraMap K S c ∈ submoduleDef_114 p K n x 0 := by
  classical
  refine ⟨C c, aux_sym_6919.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [aux_sym_377]
    · exact absurd rfl hd
  · simp

theorem aux_mem_lem_2056 : (1 : S) ∈ submoduleDef_114 p K n x 0 := by
  simpa using alg_hom_mem_lem_21 p K n x 1

theorem aux_mem_lem_1003 {a b : ℝ} {y z : S} (hy : y ∈ submoduleDef_114 p K n x a) (hz : z ∈ submoduleDef_114 p K n x b) :
    y * z ∈ submoduleDef_114 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, aux_sym_3570 hQ hR, by simp⟩

theorem aux_lem_4412 {a : ℝ} {y : S} (hy : y ∈ submoduleDef_114 p K n x a) (e : ℕ) :
    y ^ e ∈ submoduleDef_114 p K n x (e * a) := by
  induction e with
  | zero => simpa using aux_mem_lem_2056 p K n x
  | succ e ih =>
    have h := aux_mem_lem_1003 p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem aeval_mem_of_mvpoly_finsupp_lem {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ submoduleDef_114 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ submoduleDef_114 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_lem_8859 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ submoduleDef_114 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using aux_mem_lem_2056 p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact aux_mem_lem_1003 p K n x (aux_lem_4412 p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem aux_mem_lem_2330 (v : aux_sym_384 fun _ : η => n) : (X v : AuxStruct4 K fun _ : η => n) ∈ submoduleDef_45 p (fun _ : η => n) K 1 (aux_sym_3308 p v) :=
  aux_sym_6919.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [aux_sym_377, Finsupp.weight_single]

theorem aux_lem_29231 (l : η) : AuxNs1362 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, aux_mem_lem_2330 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem witt_lem_47 (m : ℤ) : AuxNs1362 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact alg_hom_mem_lem_21 p K n x _

def auxDef_8255 : aux_sym_6310.aux_sym_6440 S where
  F z := (submoduleDef_114 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using aux_mem_lem_2056 p K n x
  mul := fun ha hb => by
    have h := aux_mem_lem_1003 p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem iff_of_witt_lem_2 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    AuxNs1362 p K n x c a ↔ aux_sym_6310.aux_sym_3264 (auxDef_8255 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end aux_sym_8186

theorem aux_sym_10562 : wittPrimeDef_11 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨aux_lem_8859 p K n x, aux_mem_lem_2056 p K n x, fun a b y z => aux_mem_lem_1003 p K n x,
    aux_lem_29231 p K n x, witt_lem_47 p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (iff_of_witt_lem_2 p K n x hn).1 ha
      have hb' := (iff_of_witt_lem_2 p K n x hn).1 hb
      exact ⟨(iff_of_witt_lem_2 p K n x hn).2 (ha'.add hb'), (iff_of_witt_lem_2 p K n x hn).2 ha'.aux_sym_191⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (iff_of_witt_lem_2 p K n x hn).1 ha
      have hb' := (iff_of_witt_lem_2 p K n x hn).1 hb
      exact (iff_of_witt_lem_2 p K n x hn).2 ((ha'.mul hb').aux_lem_439 (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine aeval_mem_of_mvpoly_finsupp_lem p K n x (fun v : aux_sym_384 fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * aux_sym_3308 p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : aux_sym_384 fun _ : η' => n => (c : ℝ) * aux_sym_3308 p v) d = c * aux_sym_377 p 1 d := by
        rw [aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ d hd) (Nat.cast_nonneg c)

end aux_sym_5167.V.aux_sym_280
