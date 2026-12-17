import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly2
import Foundations.MvPolynomial.MvpolyPolyAlgHomEq

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs140

section Weight
variable (p : ℕ)

def aux_sym_8158 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) : ℤ :=
  Finsupp.weight (fun v : aux_sym_384 dep => (p : ℤ) ^ v.1.2) a

theorem aux_eq_lem_3414 {ι : Type} {dep : ι → ℕ} (a b : aux_sym_87 dep) :
    aux_sym_8158 p (a + b) = aux_sym_8158 p a + aux_sym_8158 p b := map_add _ _ _

theorem aux_eq_zero_lem_186 {ι : Type} {dep : ι → ℕ} : aux_sym_8158 p (0 : aux_sym_87 dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem aux_eq_lem_10467 {ι : Type} (n : ℕ) (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a * (p : ℝ) ^ n = p * (aux_sym_8158 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, aux_sym_3308]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem aux_iff_lem_100 {ι : Type} {n : ℕ} (hn : 0 < n) (a : aux_sym_87 fun _ : ι => n) (k : ℝ) :
    aux_sym_377 p 1 a ≤ k ↔ (aux_sym_8158 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := aux_eq_lem_10467 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (aux_sym_8158 p a : ℝ) = aux_sym_377 p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem aux_mem_lem_746 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 := by
  classical
  rw [aux_sym_6919]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def coeffDef_30 (x : ℤ) : AddSubgroup (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J) ∧
    (x < aux_sym_8158 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem aux_mem_lem_1227 {h : AuxStruct4 K fun _ : Φ => n} (hh : h ∈ submoduleDef_45 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ coeffDef_30 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with aux_sym_5952
  · rw [coeff_C]
    split_ifs with ha
    · subst aux_sym_5952 ha
      refine ⟨by simpa [aux_sym_377] using hh, fun h => ?_⟩
      rw [aux_eq_zero_lem_186] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mvpoly_mem_of_coeff_lem {P : AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) :
    (MvPolynomial.map C P : AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ coeffDef_30 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [aux_eq_zero_lem_186]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem aux_mem_lem_401 (v : aux_sym_384 fun _ : ι => n) :
    (C (X v) : AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ coeffDef_30 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with aux_sym_5952
  · subst aux_sym_5952
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [aux_sym_377] using aux_mem_lem_746 p (1 : K),
        fun h => absurd h (by subst ha; simp [aux_sym_8158, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def finsetDef_270 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := coeffDef_30 p n N
  one := by simpa using aux_mem_lem_1227 (ι := ι) (κ := κ) (N := N) (aux_mem_lem_746 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have aux_sym_5952 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := aux_sym_3570 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← aux_lem_25787, aux_sym_5952] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, aux_eq_lem_3414] at h
      rcases lt_or_ge x (aux_sym_8158 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem aux_mono_lem_148 : Monotone (finsetDef_270 (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem alg_hom_mem_lem_36 (c : K) :
    algebraMap K (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (finsetDef_270 p n N).F 0 := by
  have : algebraMap K (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact aux_mem_lem_1227 (aux_mem_lem_746 p c) le_rfl

theorem aux_mem_lem_2316 {S : Type} [CommRing S] (Ψ : aux_sym_6310.aux_sym_6440 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

end AuxNs140
end aux_sym_4781.aux_sym_9190.AuxNs272
