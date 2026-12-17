import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace WittMvpolyNs20
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845
  (aux_mem_lem_966 aux_mem_lem_2684 aux_mem_lem_2005 aux_mem_lem_2193 finset_eq_lem_42 aux_le_lem_303)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem of_witt_lem_46 {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {g : ℤ} {a b : WittVector p S}
    (ha : aux_sym_6310.aux_sym_3264 Φ g m a) (hb : aux_sym_6310.aux_sym_3264 Φ g m b) : aux_sym_6310.aux_sym_3264 Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.aux_sym_191

theorem sum_mem_of_alg_hom_lem {S : Type} [CommRing S] [Algebra K S] {Φ : aux_sym_6310.aux_sym_6440 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : aux_sym_3628 p σ S} {g : ℤ} (hz : ∀ l, aux_sym_6310.aux_sym_3264 Φ g m (z l))
    (I : aux_sym_87 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (aux_sym_8248 p I l : ℤ)) :=
  mem_of_alg_hom_coeff_lem_2 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem sum_eq_lem_681 (g : ℤ) (I : aux_sym_87 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (aux_sym_8248 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * aux_sym_377 p 1 I := by
  rw [sum_eq_lem_677]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem mem_of_finset_lem_37 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : aux_sym_3628 p σ (AuxStruct4 K dep)} {g : ℤ}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) T) g m (z l)) (I : aux_sym_87 (fun _ : σ => m + 1))
    (c : K) :
    ev K _ z (monomial I c) ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (g * aux_sym_377 p 1 I) := by
  rw [← sum_eq_lem_681]
  exact aux_mem_lem_2684 hn (sum_mem_of_alg_hom_lem (Φ := auxDef_1737 p dep K (m + 1) T) (aux_sym_6310.aux_mono_lem_153 _)
    (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) hz I c)

theorem mem_of_finset_lem_38 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : aux_sym_3628 p σ (AuxStruct4 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) T) g m (z l)) {A : AuxStruct4 K (fun _ : σ => m + 1)}
    (hA : A ∈ submoduleDef_45 p _ K 1 γ) : ev K _ z A ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => aux_mem_lem_966 (fun _ => le_rfl) ?_ (mem_of_finset_lem_37 hn hz a _)
  exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (by exact_mod_cast hg)

theorem mem_of_finset_lem_19 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : aux_sym_3628 p ι K}
    {z : aux_sym_3628 p σ (AuxStruct4 K dep)}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef dep K (m + 1) T y) (-1) m (z l)) {I : aux_sym_87 (fun _ : σ => m + 1)}
    (hI : γ < aux_sym_377 p 1 I) : ev K _ z (monomial I 1) ∈ submoduleComapDef dep K y (aux_sym_5845 T) γ := by
  have h := sum_mem_of_alg_hom_lem (K := K) (Φ := ringHomFinsetComapDef dep K (m + 1) T y)
    (fun _ _ hxy _ hP => aux_sym_6310.aux_mono_lem_153 _ hxy hP)
    (fun c => by
      show aux_sym_79 dep K y (algebraMap K _ c) ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K _).F 0
      rw [AlgHom.commutes]
      exact aux_sym_6310.aux_mem_lem_2219 _ c) hz I 1
  rw [neg_mul] at h
  have h' := aux_mem_lem_2005 hn h
  rw [sum_eq_lem_681, Int.cast_one, one_mul] at h'
  exact aux_mem_lem_2193 hI h'
end gen

section aux_sym_8060
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def aux_sym_10735 (i : Fin s) : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) :=
  fun l => auxDef_9561 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def aux_sym_8863 : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) :=
  fun l => auxDef_9561 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem aux_lem_14149 (i : Fin s) : aux_sym_10735 (ι := ι) (κ := κ) (φ := φ) (m := m) p i + aux_decl_923 (κ := κ) (φ := φ)
    (n := m + 1) p i =
    aux_sym_8863 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, aux_sym_10735, aux_sym_8863, aux_decl_923]
  abel

theorem aux_lem_7081 (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1)) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_sym_8863 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1)
      (aux_sym_8863 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, aux_sym_240, rename_X]
    show (aux_sym_3790 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [aux_sym_3790, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < aux_sym_2524 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem aux_lem_4459 (i : Fin s) (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1)) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_sym_10735 (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      algHomDef_113 (κ := κ) (φ := φ) p i C := by
  have : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_sym_10735 (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      algHomDef_113 (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, algHomDef_113, rename_X]
    show (aux_sym_3790 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aux_sym_3790, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < aux_sym_2524 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

theorem aux_lem_25494 (T : Finset (aux_sym_6157 ι κ φ s)) (t : aux_sym_6157 ι κ φ s) (ht : aux_sym_2524 ι κ φ (m + 1) s t = m + 1) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (auxDef_9561 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (mem_of_finset_lem_39 T t m).aux_lem_439 (by rw [ht, Nat.sub_self, pow_zero])

theorem of_finset_lem_321 (T : Finset (aux_sym_6157 ι κ φ s)) (t : aux_sym_6157 ι κ φ s)
    (ht : aux_sym_2524 ι κ φ (m + 1) s t = m + 1) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) T) 1 m
      (auxDef_9561 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (aux_lem_25494 T t ht).mono (aux_sym_6310.aux_mono_lem_153 _) (by split_ifs <;> norm_num)

theorem of_finset_lem_185 (T : Finset (aux_sym_6157 ι κ φ s)) (i : Fin s) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) T) 1 m
      (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  of_witt_lem_46 (of_finset_lem_321 T _ rfl) (of_finset_lem_321 T _ rfl)

theorem finset_lem_16 (i : Fin s) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) 1 m
      (aux_sym_10735 (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (aux_lem_25494 Finset.univ _ rfl).aux_lem_439 (by simp)

theorem aux_lem_20654 {i i' : Fin s} (hi : i' < i) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_6772 κ i')) 0 m
      (aux_sym_10735 (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : aux_sym_6157 ι κ φ s) ∉ aux_sym_6772 κ i' := by
    simp [aux_sym_6772, not_le.2 hi]
  exact (aux_lem_25494 (aux_sym_6772 κ i') _ rfl).aux_lem_439 (by simp [h])

theorem aux_mem_lem_891 (i : Fin s) (l : ι) : (.inl l : aux_sym_6157 ι κ φ s) ∈ aux_sym_6772 κ i := by
  simp [aux_sym_6772]

theorem aux_mem_lem_636 (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : aux_sym_6157 ι κ φ s) ∈ aux_sym_6772 κ i := by
  simp [aux_sym_6772]

end aux_sym_8060

end WittMvpolyNs20

end aux_sym_5167.aux_sym_10514
