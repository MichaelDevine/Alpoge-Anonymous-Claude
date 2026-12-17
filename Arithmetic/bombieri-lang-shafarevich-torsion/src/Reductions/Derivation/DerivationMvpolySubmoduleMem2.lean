import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Scheme.SchemeSheafDerivationEq

namespace AuxNs6572

namespace AuxNs1605

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem ideal_mem_lem_9 (h : ι) :
    aux_sym_271 k ι S h • derivationDef_29 k ι S h ∈
      derivationSubmoduleIdealDef_2 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) :=
  mem_of_derivation_ideal_lem k (Ideal.span ({aux_sym_271 k ι S h} : Set S))
    (Ideal.mem_span_singleton_self (aux_sym_271 k ι S h)) (derivationDef_29 k ι S h)

theorem ideal_mem_lem_38 {i h : ι} (h_step_38333 : i ≠ h) :
    derivationDef_29 k ι S i ∈ derivationSubmoduleIdealDef_2 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) := by
  rw [ideal_iff_of_derivation_lem, aux_eq_zero_lem_1106 k ι S i h h_step_38333]
  exact Submodule.zero_mem _

theorem ideal_mem_lem_42 (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    aux_sym_271 k ι S h * derivationDef_29 k ι S h g ∈
      idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J := by
  have hmem := mem_of_derivation_ideal_lem_5 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J
    (aux_sym_271 k ι S h • derivationDef_29 k ι S h)
    (ideal_mem_lem_9 k ι S h) hg
  simpa [smul_eq_mul] using hmem

theorem ideal_mem_lem_19 {i h : ι} (h_step_38333 : i ≠ h) (J : Ideal S) {g : S}
    (hg : g ∈ J) :
    derivationDef_29 k ι S i g ∈ idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J :=
  mem_of_derivation_ideal_lem_5 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J
    (derivationDef_29 k ι S i) (ideal_mem_lem_38 k ι S h_step_38333) hg

def idealDef_89 (h : ι) (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ g ∈ J, derivationDef_29 k ι S h g = x}

private theorem ideal_eq_lem_61 (h : ι) (J : Ideal S) :
    idealDef_89 k ι S h J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, derivationDef_29 k ι S h g = x} := rfl

theorem le_of_ideal_lem_30 (h : ι) (J : Ideal S) : J ≤ idealDef_89 k ι S h J := by
  rw [ideal_eq_lem_61]
  exact le_sup_left

theorem mem_of_ideal_lem_13 (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    derivationDef_29 k ι S h g ∈ idealDef_89 k ι S h J := by
  rw [ideal_eq_lem_61]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩)

theorem iff_of_ideal_lem_36 (h : ι) (J K : Ideal S) :
    idealDef_89 k ι S h J ≤ K ↔ J ≤ K ∧ ∀ g ∈ J, derivationDef_29 k ι S h g ∈ K := by
  rw [ideal_eq_lem_61, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 ⟨g, hg, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact h2 g hg

theorem le_of_ideal_lem_79 (h : ι) {J K : Ideal S} (hJK : J ≤ K)
    (hD : ∀ g ∈ J, derivationDef_29 k ι S h g ∈ K) : idealDef_89 k ι S h J ≤ K :=
  (iff_of_ideal_lem_36 k ι S h J K).mpr ⟨hJK, hD⟩

theorem aux_mono_lem_12 (h : ι) : Monotone (idealDef_89 k ι S h) := by
  intro I J hIJ
  rw [iff_of_ideal_lem_36]
  refine ⟨hIJ.trans (le_of_ideal_lem_30 k ι S h J), fun g hg => ?_⟩
  exact mem_of_ideal_lem_13 k ι S h J (hIJ hg)

theorem le_of_ideal_lem_41 (h : ι) {I J : Ideal S} (hIJ : I ≤ J) :
    idealDef_89 k ι S h I ≤ idealDef_89 k ι S h J :=
  aux_mono_lem_12 k ι S h hIJ

theorem le_of_ideal_lem_97 (h : ι) (J : Ideal S) :
    idealDef_89 k ι S h J ≤ idealDef_67 k J := by
  rw [iff_of_ideal_lem_36]
  refine ⟨le_of_ideal_lem_43 k J, fun g hg => ?_⟩
  exact mem_of_derivation_ideal_lem_9 k J (derivationDef_29 k ι S h) hg

theorem mem_of_ideal_lem_58 (h : ι) {G : Set S} {T : Ideal S}
    (h_step_13020 : Ideal.span G ≤ T) (hG : ∀ g ∈ G, derivationDef_29 k ι S h g ∈ T)
    {g : S} (hg : g ∈ Ideal.span G) : derivationDef_29 k ι S h g ∈ T :=
  mem_of_derivation_ideal_lem_21 (derivationDef_29 k ι S h) h_step_13020 hG hg

def idealDef_110 (h : ι) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | l + 1, J => idealDef_89 k ι S h (idealDef_110 h l J)

theorem eq_of_ideal_lem_2 (h : ι) (J : Ideal S) :
    idealDef_110 k ι S h 0 J = J := rfl

theorem of_ideal_lem_52 (h : ι) (l : ℕ) (J : Ideal S) :
    idealDef_110 k ι S h (l + 1) J =
      idealDef_89 k ι S h (idealDef_110 k ι S h l J) := rfl

theorem eq_of_ideal_lem_73 (h : ι) (J : Ideal S) :
    idealDef_110 k ι S h 1 J = idealDef_89 k ι S h J := rfl

theorem le_of_ideal_lem_63 (h : ι) (l : ℕ) (J : Ideal S) :
    J ≤ idealDef_110 k ι S h l J := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
      rw [of_ideal_lem_52]
      exact ih.trans (le_of_ideal_lem_30 k ι S h _)

theorem aux_mono_lem_133 (h : ι) (l : ℕ) :
    Monotone (idealDef_110 k ι S h l) := by
  induction l with
  | zero =>
      intro I J hIJ
      exact hIJ
  | succ l ih =>
      intro I J hIJ
      rw [of_ideal_lem_52, of_ideal_lem_52]
      exact aux_mono_lem_12 k ι S h (ih hIJ)

theorem le_of_ideal_lem_37 (h : ι) (l : ℕ) (J : Ideal S) :
    idealDef_110 k ι S h l J ≤ idealDef_110 k ι S h (l + 1) J := by
  rw [of_ideal_lem_52]
  exact le_of_ideal_lem_30 k ι S h _

theorem of_ideal_lem_85 (h : ι) (l m : ℕ) (J : Ideal S) :
    idealDef_110 k ι S h (l + m) J =
      idealDef_110 k ι S h l (idealDef_110 k ι S h m J) := by
  induction l with
  | zero => rw [Nat.zero_add, eq_of_ideal_lem_2]
  | succ l ih =>
      rw [Nat.succ_add, of_ideal_lem_52, of_ideal_lem_52, ih]

theorem le_of_ideal_lem_18 (h : ι) {l l' : ℕ} (hl : l ≤ l') (J : Ideal S) :
    idealDef_110 k ι S h l J ≤ idealDef_110 k ι S h l' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm l d, of_ideal_lem_85]
  exact le_of_ideal_lem_63 k ι S h d _

theorem le_of_ideal_lem_57 (h : ι) (l : ℕ) (J : Ideal S) :
    idealDef_110 k ι S h l J ≤ idealDef_43 k l J := by
  induction l with
  | zero => rw [eq_of_ideal_lem_2, eq_of_ideal_lem_76]
  | succ l ih =>
      rw [of_ideal_lem_52, eq_of_ideal_lem_29]
      exact (le_of_ideal_lem_97 k ι S h _).trans (aux_mono_lem_67 k ih)

private def derivationDef_64 (g : S) : Derivation k S S →+ S where
  toFun D := D g
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_eq_of_derivation_finset_lem_11 (s : Finset ι) (f : ι → Derivation k S S) (g : S) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (derivationDef_64 k S g) f s

theorem sum_eq_of_derivation_lem_21 [Fintype ι] (D : Derivation k S S) (g : S) :
    D g = ∑ i, D (aux_sym_271 k ι S i) * derivationDef_29 k ι S i g := by
  have h1 : D g = (∑ i, D (aux_sym_271 k ι S i) • derivationDef_29 k ι S i : Derivation k S S) g :=
    congrArg (fun E : Derivation k S S => E g) (sum_eq_of_derivation_lem_4 k ι S D)
  have h2 : (∑ i, D (aux_sym_271 k ι S i) • derivationDef_29 k ι S i : Derivation k S S) g
      = ∑ i, D (aux_sym_271 k ι S i) * derivationDef_29 k ι S i g :=
    sum_eq_of_derivation_finset_lem_11 k ι S Finset.univ (fun i => D (aux_sym_271 k ι S i) • derivationDef_29 k ι S i) g
  exact h1.trans h2

private theorem ideal_le_lem_41 [Fintype ι] (h : ι) (I : Ideal S) :
    idealDef_67 k I ≤
      idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) I ⊔ idealDef_89 k ι S h I := by
  rw [derivation_iff_of_ideal_lem]
  refine ⟨(le_of_ideal_lem_81 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) I).trans le_sup_left, ?_⟩
  intro D g hg
  rw [sum_eq_of_derivation_lem_21 k ι S D g]
  refine Ideal.sum_mem _ ?_
  intro i _
  by_cases hi : i = h
  · rw [hi]
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (mem_of_ideal_lem_13 k ι S h I hg))
  · exact Submodule.mem_sup_left
      (Ideal.mul_mem_left _ _ (ideal_mem_lem_19 k ι S hi I hg))

private def derivationSubmoduleIdealDef (h : ι) (K : Ideal S) : Ideal S where
  carrier := {g : S | g ∈ K ∧ derivationDef_29 k ι S h g ∈ K}
  add_mem' := by
    intro a b ha hb
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨Submodule.add_mem K aux_sym_4153 hb1, ?_⟩
    rw [map_add]
    exact Submodule.add_mem K aux_sym_2090 hb2
  zero_mem' := by
    refine ⟨Submodule.zero_mem K, ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem K
  smul_mem' := by
    intro c x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨Ideal.mul_mem_left K c hx1, ?_⟩
    have hl : derivationDef_29 k ι S h (c * x)
        = c * derivationDef_29 k ι S h x + x * derivationDef_29 k ι S h c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show derivationDef_29 k ι S h (c * x) ∈ K
    rw [hl]
    exact Submodule.add_mem K (Ideal.mul_mem_left K c hx2) (Ideal.mul_mem_right _ K hx1)

private theorem iff_of_ideal_lem_40 (h : ι) (K : Ideal S) (g : S) :
    g ∈ derivationSubmoduleIdealDef k ι S h K ↔ g ∈ K ∧ derivationDef_29 k ι S h g ∈ K := Iff.rfl

private theorem ideal_le_lem_13 [Fintype ι] [DecidableEq ι] (h : ι) (I : Ideal S) :
    idealDef_89 k ι S h
        (idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) I) ≤
      idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) (idealDef_89 k ι S h I) := by
  have key : idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) I ≤
      derivationSubmoduleIdealDef k ι S h
        (idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S))
          (idealDef_89 k ι S h I)) := by
    rw [iff_of_ideal_lem_33]
    constructor
    · intro g hg
      rw [iff_of_ideal_lem_40]
      refine ⟨?_, ?_⟩
      · exact le_of_ideal_lem_81 k _ _ (le_of_ideal_lem_30 k ι S h I hg)
      · exact le_of_ideal_lem_81 k _ _ (mem_of_ideal_lem_13 k ι S h I hg)
    · intro D hD y hy
      rw [iff_of_ideal_lem_40]
      have h_step_54662 : D (aux_sym_271 k ι S h) ∈ Ideal.span ({aux_sym_271 k ι S h} : Set S) :=
        (ideal_iff_of_derivation_lem k (aux_sym_271 k ι S h) D).mp hD
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h_step_54662
      refine ⟨?_, ?_⟩
      · exact ideal_mono_lem k _ (le_of_ideal_lem_30 k ι S h I)
          (mem_of_derivation_ideal_lem_5 k _ I D hD hy)
      · rw [sum_eq_of_derivation_lem_21 k ι S D y]
        rw [map_sum]
        refine Ideal.sum_mem _ ?_
        intro i _
        rw [Derivation.leibniz]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul, ← hc, mul_assoc]
            refine Ideal.mul_mem_left _ _ ?_
            exact ideal_mem_lem_42 k ι S h
              (idealDef_89 k ι S h I)
              (mem_of_ideal_lem_13 k ι S h I hy)
          · rw [smul_eq_mul, eq_of_mvpoly_lem_284 k ι S h i y]
            refine Ideal.mul_mem_left _ _ ?_
            exact ideal_mem_lem_19 k ι S hi
              (idealDef_89 k ι S h I)
              (mem_of_ideal_lem_13 k ι S h I hy)
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact le_of_ideal_lem_81 k _ _ (mem_of_ideal_lem_13 k ι S h I hy)
          · rw [smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact ideal_mono_lem k _ (le_of_ideal_lem_30 k ι S h I)
              (ideal_mem_lem_19 k ι S hi I hy)
  refine le_of_ideal_lem_79 k ι S h ?_ ?_
  · intro g hg
    exact ((iff_of_ideal_lem_40 k ι S h _ g).mp (key hg)).1
  · intro g hg
    exact ((iff_of_ideal_lem_40 k ι S h _ g).mp (key hg)).2

private theorem ideal_le_lem_15 [Fintype ι] [DecidableEq ι] (h : ι) (m : ℕ)
    (I : Ideal S) :
    idealDef_89 k ι S h
        (idealDef_24 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) m I) ≤
      idealDef_24 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) m
        (idealDef_89 k ι S h I) := by
  induction m with
  | zero => exact le_of_eq (by simp only [eq_of_ideal_lem_109])
  | succ m ih =>
      rw [eq_of_ideal_lem_15, eq_of_ideal_lem_15]
      exact (ideal_le_lem_13 k ι S h _).trans (ideal_mono_lem k _ ih)

theorem ideal_i_sup_le_lem_2 [Fintype ι] [DecidableEq ι]
    (h : ι) (n : ℕ) (J : Ideal S) :
    idealDef_43 k n J ≤
      ⨆ l, ⨆ _ : l ≤ n,
        idealDef_24 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) (n - l)
          (idealDef_110 k ι S h l J) := by
  induction n with
  | zero =>
      rw [eq_of_ideal_lem_76]
      exact le_iSup₂ (f := fun m (_ : m ≤ 0) =>
        idealDef_24 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) (0 - m)
          (idealDef_110 k ι S h m J)) 0 le_rfl
  | succ n ih =>
      rw [eq_of_ideal_lem_29]
      refine le_trans (aux_mono_lem_67 k ih) ?_
      refine le_trans (i_sup_le_of_ideal_lem_7 k _) ?_
      refine iSup_le fun l => ?_
      refine le_trans (i_sup_le_of_ideal_lem_7 k _) ?_
      refine iSup_le fun hl => ?_
      refine le_trans (ideal_le_lem_41 k ι S h _) ?_
      refine sup_le ?_ ?_
      · rw [← eq_of_ideal_lem_15, show n - l + 1 = n + 1 - l from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          idealDef_24 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) (n + 1 - m)
            (idealDef_110 k ι S h m J)) l (by omega)
      · refine le_trans (ideal_le_lem_15 k ι S h (n - l) _) ?_
        rw [← of_ideal_lem_52, show n - l = n + 1 - (l + 1) from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          idealDef_24 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) (n + 1 - m)
            (idealDef_110 k ι S h m J)) (l + 1) (by omega)

theorem submodule_ideal_ne_lem [Fintype ι] (h : ι) :
    derivationSubmoduleIdealDef_2 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) =
      Submodule.span S
        (insert (aux_sym_271 k ι S h • derivationDef_29 k ι S h)
          ((fun i => derivationDef_29 k ι S i) '' {i : ι | i ≠ h})) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [ideal_iff_of_derivation_lem] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [sum_eq_of_derivation_lem_4 k ι S D]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  · rw [Submodule.span_le]
    rintro D (rfl | ⟨i, hi, rfl⟩)
    · exact ideal_mem_lem_9 k ι S h
    · exact ideal_mem_lem_38 k ι S hi

theorem ideal_iff_lem_2 [Fintype ι] (h : ι) (J K : Ideal S) :
    idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J ≤ K ↔
      J ≤ K ∧ (∀ g ∈ J, aux_sym_271 k ι S h * derivationDef_29 k ι S h g ∈ K) ∧
        ∀ i : ι, i ≠ h → ∀ g ∈ J, derivationDef_29 k ι S i g ∈ K := by
  constructor
  · intro hle
    refine ⟨(le_of_ideal_lem_81 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J).trans hle, ?_, ?_⟩
    · intro g hg
      exact hle (ideal_mem_lem_42 k ι S h J hg)
    · intro i hi g hg
      exact hle (ideal_mem_lem_19 k ι S hi J hg)
  · rintro ⟨h1, h2, h3⟩
    rw [iff_of_ideal_lem_33]
    refine ⟨h1, ?_⟩
    intro D hD g hg
    rw [ideal_iff_of_derivation_lem] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [sum_eq_of_derivation_lem_21 k ι S D g]
    refine Ideal.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 g hg)
    · exact Ideal.mul_mem_left _ _ (h3 i hi g hg)

theorem ideal_i_sup_ne_lem [Fintype ι] (h : ι) (J : Ideal S) :
    idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, aux_sym_271 k ι S h * derivationDef_29 k ι S h g = x} ⊔
        ⨆ i : {i : ι // i ≠ h}, Ideal.span {x : S | ∃ g ∈ J, derivationDef_29 k ι S i.1 g = x} := by
  refine le_antisymm ?_ ?_
  · rw [ideal_iff_lem_2]
    refine ⟨?_, ?_, ?_⟩
    · exact le_sup_of_le_left le_sup_left
    · intro g hg
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))
    · intro i hi g hg
      refine Submodule.mem_sup_right ?_
      exact le_iSup (fun j : {j : ι // j ≠ h} =>
          Ideal.span {x : S | ∃ g ∈ J, derivationDef_29 k ι S j.1 g = x}) ⟨i, hi⟩
        (Ideal.subset_span ⟨g, hg, rfl⟩)
  · refine sup_le (sup_le (le_of_ideal_lem_81 k _ J) ?_) ?_
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact ideal_mem_lem_42 k ι S h J hg
    · refine iSup_le ?_
      rintro ⟨i, hi⟩
      rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact ideal_mem_lem_19 k ι S hi J hg

theorem ideal_ne_lem_10 [Fintype ι] (h : ι) (J : Ideal S) :
    idealDef_18 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J =
      Ideal.span ((J : Set S) ∪
        {x : S | ∃ g ∈ J, aux_sym_271 k ι S h * derivationDef_29 k ι S h g = x} ∪
        {x : S | ∃ i : ι, i ≠ h ∧ ∃ g ∈ J, derivationDef_29 k ι S i g = x}) := by
  refine le_antisymm ?_ ?_
  · rw [ideal_iff_lem_2]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inl hg))
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · intro i hi g hg
      exact Ideal.subset_span (Or.inr ⟨i, hi, g, hg, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ((hx | ⟨g, hg, rfl⟩) | ⟨i, hi, g, hg, rfl⟩)
    · exact le_of_ideal_lem_81 k (Ideal.span ({aux_sym_271 k ι S h} : Set S)) J hx
    · exact ideal_mem_lem_42 k ι S h J hg
    · exact ideal_mem_lem_19 k ι S hi J hg

end AuxNs1605

end AuxNs6572
