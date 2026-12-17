import Proofs.MvPolynomial.MvpolyAlgHomPrime3
import Proofs.WittVector.WittDerivationMvpolyEq9
import Proofs.WittVector.WittMvpolyFinrankLt2
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem14

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace WittMvpolyNs20
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (aux_mem_lem_966 aux_mem_lem_2684 aux_mem_lem_2005 aux_mem_lem_2193 finset_eq_lem_42 aux_le_lem_303)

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
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) T) g m (z l)) (I : aux_sym_87 (fun _ : σ => m + 1)) (c : K) :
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

theorem mem_of_finset_lem_19 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : aux_sym_3628 p ι K} {z : aux_sym_3628 p σ (AuxStruct4 K dep)}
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

private theorem mem_of_prime_list_lem_4 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (x₀ : aux_sym_7815 (AuxNs4792 ι V)) (l : List (aux_sym_7815 (AuxNs4792 ι V)))
    (h0 : q ∈ aux_sym_5434 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ aux_sym_5434 p dep N y w) : q ∈ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ aux_sym_5434 p dep N y a ⊓ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section aux_sym_8060
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def aux_sym_10735 (i : Fin s) : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) :=
  fun l => auxDef_9561 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def aux_sym_8863 : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) :=
  fun l => auxDef_9561 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem aux_lem_14149 (i : Fin s) : aux_sym_10735 (ι := ι) (κ := κ) (φ := φ) (m := m) p i + aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i =
    aux_sym_8863 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, aux_sym_10735, aux_sym_8863, aux_decl_923]
  abel

theorem aux_lem_7081 (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1)) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_sym_8863 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_sym_8863 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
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
    show (aux_sym_3790 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aux_sym_3790, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < aux_sym_2524 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem aux_le_lem_7780 : ∀ t, aux_sym_2524 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold aux_sym_2524
  split <;> omega

theorem aux_lem_25494 (T : Finset (aux_sym_6157 ι κ φ s)) (t : aux_sym_6157 ι κ φ s) (ht : aux_sym_2524 ι κ φ (m + 1) s t = m + 1) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (auxDef_9561 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (mem_of_finset_lem_39 T t m).aux_lem_439 (by rw [ht, Nat.sub_self, pow_zero])

theorem of_finset_lem_321 (T : Finset (aux_sym_6157 ι κ φ s)) (t : aux_sym_6157 ι κ φ s) (ht : aux_sym_2524 ι κ φ (m + 1) s t = m + 1) :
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

theorem aux_mem_lem_636 (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : aux_sym_6157 ι κ φ s) ∈ aux_sym_6772 κ i := by
  simp [aux_sym_6772]

theorem aux_lem_9305 (i : Fin s) (y : aux_sym_6157 ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_6772 κ i) (wittDef_21 p _ y)) (-1) m
      (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := ring_hom_mem_of_finset_lem (dep := aux_sym_2524 ι κ φ (m + 1) s) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1) (aux_sym_6772 κ i)
    (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) (.inl l : aux_sym_6157 ι κ φ s) (show m < aux_sym_2524 ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := ring_hom_mem_of_finset_lem (dep := aux_sym_2524 ι κ φ (m + 1) s) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1) (aux_sym_6772 κ i)
    (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) (.inr (.inr (.inr (.inl (i, l)))) : aux_sym_6157 ι κ φ s)
    (show m < aux_sym_2524 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (aux_mem_lem_891 i l)] at hm
  rw [if_pos (aux_mem_lem_636 i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - aux_sym_2524 ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - aux_sym_2524 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [aux_sym_3628.eq_of_ring_hom_lem_69] at hm hc
  have hE : aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_6772 κ i) (wittDef_21 p _ y)) (-1) m
      (wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inl l) -
        wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) (fun _ : aux_sym_6157 ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      witt_eq_lem_2 (hy l)
    have ht : WittVector.truncate (m + 1)
        (wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inl l) -
          wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((aux_sym_3790 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inl l) -
          wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inl l)) -
        (aux_sym_3790 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inl l) -
        wittDef_21 p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [aux_decl_923, auxDef_9561]
    abel
  rw [key]
  exact (of_witt_lem_46 hm hc).add hE
end aux_sym_8060

end WittMvpolyNs20

open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (aux_mem_lem_966 aux_le_lem_303) in
theorem aux_lem_18418 : mvpolyPrimeFinsetDef_5 := by
  intro h_step_45510 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A aux_sym_7604 aux_sym_2868 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_19844 : aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support,
        algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittMvpolyNs20.aux_lem_7081 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← WittMvpolyNs20.aux_lem_14149 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      aux_decl_174 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittMvpolyNs20.aux_lem_4459]
  have aux_sym_8921 : ∀ J : aux_sym_87 (fun _ : ι => m + 1),
      algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDef_45 p _ _ 1 aux_sym_7604 := by
    intro J
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (WittMvpolyNs20.aux_le_lem_7780 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (WittMvpolyNs20.finset_lem_16 (p := p) i) (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (WittMvpolyNs20.aux_le_lem_7780 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) Finset.univ i) J 1
    rw [WittMvpolyNs20.aux_lem_4459, aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hB
    rw [aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hH
    exact aux_mem_lem_966 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (aux_sym_3570 hB hH)
  have hoff : ∀ J : aux_sym_87 (fun _ : ι => m + 1), aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N → ∀ i' : Fin s, i' < i →
      algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i')) (2 * auxDef_12410 k s * N) := by
    intro J aux_sym_5952 i' hi'
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (WittMvpolyNs20.aux_le_lem_7780 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (WittMvpolyNs20.aux_lem_20654 (p := p) hi') (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (WittMvpolyNs20.aux_le_lem_7780 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) (aux_sym_6772 κ i') i) J 1
    rw [WittMvpolyNs20.aux_lem_4459] at hB
    exact aux_mem_lem_966 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact aux_sym_5952)
      (aux_sym_3570 hB hH)
  refine ⟨(aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
    fun J aux_sym_5952 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 aux_sym_5952).2
    exact ⟨hJ', aux_sym_8921 J, hoff J hJ'⟩
  ·
    have hsplit : aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_step_19844, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_step_50906 : ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        aux_sym_8139 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
      Submodule.sum_mem _ fun J _ => aux_iff_lem_1151.2 fun a ha => (aux_sym_6919.1 (aux_sym_3570 (aux_sym_8921 J) hA) a ha).trans_lt hN
    have aux_sym_2202 : ∀ g : ι → Fin (aux_sym_1120 ι (m + 1) s k + 1),
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p _ (y' (.inr (.inr (i, g))))) (aux_sym_5845 (aux_sym_6772 κ i))
          (2 * auxDef_12410 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : aux_sym_5721 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            aux_sym_5721 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [aux_sym_5721]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J aux_sym_5952 => ?_
      have hJ' : 2 * auxDef_12410 k s * N < aux_sym_377 p 1 J := not_le.1 (Finset.mem_filter.1 aux_sym_5952).2
      have hI := WittMvpolyNs20.mem_of_finset_lem_19 (WittMvpolyNs20.aux_le_lem_7780 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (WittMvpolyNs20.aux_lem_9305 (p := p) i _ hy) hJ'
      have := aux_mem_lem_796 (aux_le_lem_303 _) hI (algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_step_50906, ?_⟩
    unfold aux_decl_973
    refine WittMvpolyNs20.mem_of_prime_list_lem_4 _ _ (aux_sym_2202 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_2202 g

end aux_sym_5167.aux_sym_10514
