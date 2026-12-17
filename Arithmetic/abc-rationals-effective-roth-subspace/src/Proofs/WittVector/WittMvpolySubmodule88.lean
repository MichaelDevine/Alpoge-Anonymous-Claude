import Proofs.MvPolynomial.MvpolySubmoduleAlgHom14
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4
import Proofs.Finset.FinsetSumLe28

section

noncomputable section
namespace aux_sym_4781.aux_sym_319
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (aux_mem_lem_966 aux_mem_lem_2684 aux_mem_lem_2005 aux_mem_lem_2193
  finset_eq_lem_42 aux_le_lem_303)

section polyCoeffDef_37
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem of_witt_lem_14 {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {g : ℤ} {a b : WittVector p S}
    (ha : aux_sym_6310.aux_sym_3264 Φ g m a) (hb : aux_sym_6310.aux_sym_3264 Φ g m b) : aux_sym_6310.aux_sym_3264 Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.aux_sym_191

private theorem sum_mem_of_alg_hom_lem_2 [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : aux_sym_6310.aux_sym_6440 S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : aux_sym_3628 p σ S} {g : ℤ} (hz : ∀ l, aux_sym_6310.aux_sym_3264 Φ g m (z l)) (I : aux_sym_87 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (aux_sym_8248 p I l : ℤ)) :=
  mem_of_alg_hom_coeff_lem_2 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem sum_eq_lem_603 [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : aux_sym_87 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (aux_sym_8248 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * aux_sym_377 p 1 I := by
  rw [sum_eq_lem_677]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem aux_mem_lem_1381 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : aux_sym_3628 p σ (AuxStruct4 K dep)} {g : ℤ} (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) T) g m (z l))
    (I : aux_sym_87 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (g * aux_sym_377 p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← sum_eq_lem_603]
  exact aux_mem_lem_2684 hn (sum_mem_of_alg_hom_lem_2 (Φ := auxDef_1737 p dep K (m + 1) T)
    (aux_sym_6310.aux_mono_lem_153 _) (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) hz I c)

theorem mem_of_finset_lem_85 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : aux_sym_3628 p σ (AuxStruct4 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) T) g m (z l)) {A : AuxStruct4 K (fun _ : σ => m + 1)}
    (hA : A ∈ submoduleDef_45 p _ K 1 γ) :
    ev K _ z A ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => aux_mem_lem_966 (fun _ => le_rfl) ?_
    (aux_mem_lem_1381 hn hz a _)
  exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (by exact_mod_cast hg)

theorem mem_of_finset_lem_13 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : aux_sym_3628 p L K} {z : aux_sym_3628 p σ (AuxStruct4 K dep)}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef dep K (m + 1) T y) (-1) m (z l)) {I : aux_sym_87 (fun _ : σ => m + 1)}
    (hI : γ < aux_sym_377 p 1 I) :
    ev K _ z (monomial I 1) ∈ submoduleComapDef dep K y (aux_sym_5845 T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := sum_mem_of_alg_hom_lem_2 (K := K) (Φ := ringHomFinsetComapDef dep K (m + 1) T y)
    (fun _ _ hxy _ hP => aux_sym_6310.aux_mono_lem_153 _ hxy hP)
    (fun c => by
      change aux_sym_79 dep K y (algebraMap K _ c) ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K _).F 0
      rw [AlgHom.commutes]
      exact aux_sym_6310.aux_mem_lem_2219 _ c) hz I 1
  rw [neg_mul] at h
  have h' := aux_mem_lem_2005 hn h
  rw [sum_eq_lem_603, Int.cast_one, one_mul] at h'
  exact aux_mem_lem_2193 hI h'

end polyCoeffDef_37

private theorem mem_of_list_lem_5 {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N}
    (x₀ : aux_sym_7815 (aux_sym_5167.AuxNs4792 L V)) (l : List (aux_sym_7815 (aux_sym_5167.AuxNs4792 L V)))
    (h0 : q ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y w) :
    q ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def auxDef_1659 (i : Fin s) : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ (m + 1) s)) :=
  fun l => auxDef_7489 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def auxDef_6221 : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ (m + 1) s)) :=
  fun l => auxDef_7489 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem aux_lem_19309 (i : Fin s) :
    auxDef_1659 (κ := κ) (φ := φ) (m := m) p i + auxDef_3339 (κ := κ) (φ := φ) (n := m + 1) p i =
      auxDef_6221 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, auxDef_1659, auxDef_6221, auxDef_3339]
  abel

theorem aux_lem_12573 :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (auxDef_6221 (κ := κ) (φ := φ) (m := m) (s := s) p) =
      algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [aux_lem_23598, algHomPrimeDef_14, rename_X]
  change (aux_sym_3790 p (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [aux_sym_3790, WittVector.coeff_mk,
    show v.1.2 < aux_sym_7386 ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem aux_lem_11667 (i : Fin s) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (auxDef_1659 (κ := κ) (φ := φ) (m := m) p i) =
      algHomDef_14 (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [aux_lem_23598, algHomDef_14, rename_X]
  change (aux_sym_3790 p (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [aux_sym_3790, WittVector.coeff_mk,
    show v.1.2 < aux_sym_7386 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem mem_of_finset_lem_28 [Finite (AuxNs6835 ι κ φ s)] (T : Finset (AuxNs6835 ι κ φ s))
    (t : AuxNs6835 ι κ φ s) (ht : aux_sym_7386 ι κ φ (m + 1) s t = m + 1) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (auxDef_7489 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (AuxNs6835 ι κ φ s)
  (mem_of_finset_lem_39 T t m).aux_lem_439 (by rw [ht, Nat.sub_self, pow_zero])

theorem of_finset_lem_268 [Finite (AuxNs6835 ι κ φ s)] (T : Finset (AuxNs6835 ι κ φ s))
    (i : Fin s) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) T) 1 m
      (auxDef_3339 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : aux_sym_7386 ι κ φ (m + 1) s t = m + 1) :=
    (mem_of_finset_lem_28 (p := p) T t ht).mono (aux_sym_6310.aux_mono_lem_153 _) (by split_ifs <;> norm_num)
  of_witt_lem_14 (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem finset_lem_85 (i : Fin s) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) 1 m
      (auxDef_1659 (κ := κ) (φ := φ) (m := m) p i l) :=
  (mem_of_finset_lem_28 Finset.univ _ rfl).aux_lem_439 (by simp)

theorem aux_lem_11491 {i i' : Fin s} (hi : i' < i) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_7844 κ i'))
      0 m (auxDef_1659 (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : AuxNs6835 ι κ φ s) ∉ aux_sym_7844 κ i' := by
    simp [aux_sym_7844, not_le.2 hi]
  exact (mem_of_finset_lem_28 (aux_sym_7844 κ i') _ rfl).aux_lem_439 (by simp [h])

theorem aux_lem_26414 (i : Fin s) (y : AuxNs6835 ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_7844 κ i)
      (wittDef_21 p _ y)) (-1) m (auxDef_3339 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ (m + 1) s)
  set Φ := ringHomFinsetComapDef (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_7844 κ i)
    (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y)
  have hmem (t : AuxNs6835 ι κ φ s) (ht : t ∈ aux_sym_7844 κ i)
      (hd : aux_sym_7386 ι κ φ (m + 1) s t = m + 1) :
      aux_sym_6310.aux_sym_3264 Φ (-1) m (aux_sym_3790 p (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) t - wittDef_21 p R y t) := by
    have h := ring_hom_mem_of_finset_lem (dep := aux_sym_7386 ι κ φ (m + 1) s) (K := aux_sym_1256.aux_sym_7932 p)
      (n := m + 1) (aux_sym_7844 κ i) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, aux_sym_3628.eq_of_ring_hom_lem_69] at h
    exact h
  have hE :
      aux_sym_6310.aux_sym_3264 Φ (-1) m (wittDef_21 p R y (.inl l) - wittDef_21 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (wittDef_21 p R y (.inl l) - wittDef_21 p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, witt_eq_lem_2 (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have h_step_7688 := hmem (.inl l) (by simp [aux_sym_7844]) rfl
  have h_step_17527 := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [aux_sym_7844]) rfl
  have key : auxDef_3339 (κ := κ) (φ := φ) (n := m + 1) p i l =
      (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (.inl l) - wittDef_21 p R y (.inl l) -
        (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittDef_21 p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittDef_21 p R y (.inl l) - wittDef_21 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold auxDef_3339 auxDef_7489
    abel
  rw [key]
  exact (of_witt_lem_14 h_step_7688 h_step_17527).add hE

end points

theorem aux_lem_12684 : mvpolyPrimeFinsetDef_3 := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A aux_sym_7604 aux_sym_2868 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_32633 := aux_le_lem_10424 (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set h_step_31114 := 2 * auxDef_348 k s * N
  set term : aux_sym_87 (fun _ : ι => m + 1) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ (m + 1) s) := fun J =>
    algHomDef_14 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (auxDef_3339 (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with h_step_12338
  set S := (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support
  have h_step_19844 : algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← aux_lem_12573 (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← aux_lem_19309 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      aux_decl_174 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [aux_lem_11667]
  have aux_sym_8921 (J : aux_sym_87 (fun _ : ι => m + 1)) : term J ∈ submoduleDef_45 p _ _ 1 aux_sym_7604 := by
    have hB := mem_of_finset_lem_85 h_step_32633 zero_le_one (finset_lem_85 (p := p) i) (aux_mem_lem_2196 J hC)
    have hH := aux_mem_lem_1381 h_step_32633 (of_finset_lem_268 (p := p) Finset.univ i) J 1
    rw [aux_lem_11667, finset_eq_lem_42] at hB
    rw [finset_eq_lem_42] at hH
    exact aux_mem_lem_966 (fun _ => le_rfl) (by simp) (aux_sym_3570 hB hH)
  have hoff (J : aux_sym_87 (fun _ : ι => m + 1)) (aux_sym_5952 : aux_sym_377 p 1 J ≤ h_step_31114) (i' : Fin s) (hi' : i' < i) :
      term J ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_7844 κ i')) h_step_31114 := by
    have hB := mem_of_finset_lem_85 h_step_32633 le_rfl (aux_lem_11491 (p := p) hi') (aux_mem_lem_2196 J hC)
    have hH := aux_mem_lem_1381 h_step_32633 (of_finset_lem_268 (p := p) (aux_sym_7844 κ i') i) J 1
    rw [aux_lem_11667] at hB
    exact aux_mem_lem_966 (fun _ => le_rfl) (by simpa using aux_sym_5952) (aux_sym_3570 hB hH)
  refine ⟨S.filter (fun J => aux_sym_377 p 1 J ≤ h_step_31114), fun J aux_sym_5952 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 aux_sym_5952).2
    exact ⟨hJ', aux_sym_8921 J, hoff J hJ'⟩
  have hsplit : algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => aux_sym_377 p 1 J ≤ h_step_31114), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ aux_sym_377 p 1 J ≤ h_step_31114), term J * A := by
    rw [h_step_19844, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => aux_sym_377 p 1 J ≤ h_step_31114)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have aux_sym_2202 (g : ι → Fin (auxDef_4559 ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ aux_sym_377 p 1 J ≤ h_step_31114), term J * A ∈
        submoduleComapDef (aux_sym_7386 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p _ (y' (.inr (.inr (i, g)))))
          (aux_sym_5845 (aux_sym_7844 κ i)) h_step_31114 := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [aux_sym_2469, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J aux_sym_5952 => ?_
    have hI := mem_of_finset_lem_13 h_step_32633 (aux_lem_26414 (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 aux_sym_5952).2)
    have e : term J * A = ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1)
        (auxDef_3339 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (algHomDef_14 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) * A) := by
      simp only [h_step_12338]
      ring
    rw [e]
    exact aux_mem_lem_796 (aux_le_lem_303 _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => aux_iff_lem_1151.2 fun a ha =>
    (aux_sym_6919.1 (aux_sym_3570 (aux_sym_8921 J) hA) a ha).trans_lt hN, ?_⟩
  exact mem_of_list_lem_5 _ _ (aux_sym_2202 _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_2202 g

end aux_sym_4781.aux_sym_319
