import Proofs.WittVector.WittMvpolySubmodule26

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs6853

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def aux_sym_6405 (v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n)) : ℤ := ((aux_sym_6459 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def aux_sym_3532 : aux_sym_6310.aux_sym_6440 (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (aux_sym_6405 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : AuxStruct4 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem finsupp_eq_lem_76 (a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) :
    Finsupp.weight (aux_sym_6405 p n k τ) a = (aux_sym_6278 p n k τ a : ℤ) := by
  rw [aux_sym_6278, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [aux_sym_6405]

theorem aux_mem_lem_454 {F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} {N : ℕ}
    (h : F ∈ (aux_sym_3532 p K n k τ).F N) : F ∈ submoduleDef_14 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submoduleDef_14, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsupp_eq_lem_76] at h'
  exact_mod_cast h'

theorem aux_lem_10328 (l : auxDef_1121 ι φ s) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_3532 p K n k τ) (aux_sym_6459 n k τ l) m (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K l) := by
  intro j _
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (aux_sym_6405 p n k τ) (⟨(l, j), h⟩ : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n)) using 1
    simp [aux_sym_6405]
  · exact zero_mem _

theorem finsupp_eq_lem_48 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (aux_sym_10288 n k τ) a ≤ E) :
    Finsupp.weight (aux_sym_6459 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι φ s) (E - Finsupp.weight (aux_sym_10288 n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • aux_sym_10288 n k τ l) + (E - Finsupp.weight (aux_sym_10288 n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem finsupp_sum_eq_lem_9 (S : auxDef_1121 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (aux_sym_6459 n k τ v : ℤ) = (Finsupp.weight (aux_sym_6459 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}

theorem witt_lem_18 (c : ℤ) : aux_sym_6310.aux_sym_3264 Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact aux_sym_6310.aux_sym_3264.aux_sym_256
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add aux_sym_6310.aux_sym_3264.aux_sym_62)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add aux_sym_6310.aux_sym_3264.aux_sym_62.aux_sym_191

theorem prod_of_witt_lem_2 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, aux_sym_6310.aux_sym_3264 Φ (γ v) m (f v)) :
    aux_sym_6310.aux_sym_3264 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact aux_sym_6310.aux_sym_3264.aux_sym_62
  | insert v t aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end AuxNs6853

open AuxNs6853 in
theorem aux_lem_26609 : mvpolyPrimeCoeffDef_18 := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply aux_mem_lem_454
  have key : aux_sym_6310.aux_sym_3264 (aux_sym_3532 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ)
      (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i) : ℤ) j (mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [mvpolyAevalDef_29, mvpolyDef_326, hom]
    rw [map_sum]
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
    have hwt : Finsupp.weight (aux_sym_10288 n k τ) a ≤ aux_sym_1547 (aux_sym_10288 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (aux_sym_10288 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (witt_lem_18 _ |>.mul (prod_of_witt_lem_2 _ _ _ (fun v => (aux_sym_6459 n k τ v : ℤ))
      fun v _ => aux_lem_10328 p _ n k τ v j)).aux_lem_439 ?_
    rw [zero_add, finsupp_sum_eq_lem_9, finsupp_eq_lem_48 (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end aux_sym_5167.E.AuxNs5223
