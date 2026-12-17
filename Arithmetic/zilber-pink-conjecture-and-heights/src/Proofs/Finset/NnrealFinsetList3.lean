module

public import Proofs.General.NnrealEqZero4
public import Proofs.Finset.SubgroupFinsetIff

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {A : aux_sym_279} {σ : Type}

theorem aux_lem_2049 {Γ : Type} (Z : aux_sym_1797 → Γ) (u : σ → A.M.F) (l : List σ) (hu : ∀ j ∈ l, aux_sym_34 Z (u j)) :
    aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (aux_lem_5172 Z).1.zero
  | cons j l ih =>
    exact (aux_lem_5172 Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem aux_lem_27331 (u : σ → A.M.F) (hu : ∀ j, (u j).aux_sym_181 = 0) (l : List σ) :
    ((l.map u).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
  induction l with
  | nil => exact aux_sym_6440.aux_sym_8397
  | cons j l ih => simp only [List.map_cons, List.foldr_cons]; rw [aux_sym_6440.aux_eq_lem_2289, hu j, ih, add_zero]

theorem of_finset_lem_384 {I K : Finset aux_sym_247} {x : A.M.F} (h : aux_sym_34 (aux_sym_9859 I) x) (hIK : I ⊆ K) : aux_sym_34 (aux_sym_9859 K) x :=
  h.mono (AuxNs811.aux_lem_31701 ((AuxNs811.of_finset_lem_354 I).mono (by exact_mod_cast hIK)))

theorem of_finset_lem_249 {K M : Finset aux_sym_247} (h : Disjoint K M) : Indep (aux_sym_9859 K) (aux_sym_9859 M) :=
  of_finset_lem_76 (AuxNs811.of_finset_lem_354 K) (AuxNs811.of_finset_lem_354 M) h

variable [DecidableEq σ]

theorem finset_list_lem (hI : distDef_18 A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.aux_sym_181 = 0) (u : σ → A.M.F)
    (I : σ → Finset aux_sym_247) (hu : ∀ j, AuxNs6591 A (u j)) (huf : ∀ j, aux_sym_34 (aux_sym_9859 (I j)) (u j))
    (hu0 : ∀ j, (u j).aux_sym_181 = 0) (S : Set σ) (h_step_241 : ∀ j ∈ S, aux_sym_6129 y (u j) = 0) :
    ∀ (l : List σ) (K : Finset aux_sym_247) (x : A.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → aux_sym_34 (aux_sym_9859 K) x → x.aux_sym_181 = 0 →
      (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 x) ≤ (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  induction l with
  | nil => intro K x _ _ _ _ _; simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hK k (by simp [List.mem_toFinset.mp hk])⟩
    have h_step_25811 : aux_sym_34 (aux_sym_9859 (I j ∪ l.toFinset.biUnion I)) (u j) := of_finset_lem_384 (huf j) Finset.subset_union_left
    have h_step_35481 : aux_sym_34 (aux_sym_9859 (I j ∪ l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      aux_lem_2049 _ u l fun k hk => of_finset_lem_384 (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right)
    have h_step_45794 := (dist_eq_lem_62 (of_finset_lem_249 hKM) (aux_lem_17726 hx0) hx h_step_25811 h_step_35481).2
    rw [h_step_45794]
    obtain ⟨p, hp1, hp2⟩ := hu j
    have h_step_39851 : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := aux_le_lem_9190 hI ℓ (of_finset_lem_249 h_step_39851) hp1 (by rw [hp2]; exact huf j) hx hx0 hy
    rw [hp2, h_step_241 j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((aux_lem_5172 _).1.box _ (of_finset_lem_384 hx Finset.subset_union_left) _
        (of_finset_lem_384 (huf j) Finset.subset_union_right)) (by rw [aux_sym_6440.aux_eq_lem_2289, hx0, hu0 j, add_zero]))

theorem list_le_of_finset_lem (hI : distDef_18 A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.aux_sym_181 = 0) (u : σ → A.M.F)
    (I : σ → Finset aux_sym_247) (hu : ∀ j, AuxNs6591 A (u j)) (huf : ∀ j, aux_sym_34 (aux_sym_9859 (I j)) (u j))
    (hu0 : ∀ j, (u j).aux_sym_181 = 0) (i : σ) (h_step_241 : ∀ j, j ≠ i → aux_sym_6129 y (u j) = 0) (J : Finset aux_sym_247) (ρ : A.M.F)
    (hρ : aux_sym_34 (aux_sym_9859 J) ρ) (h_step_22640 : ρ.aux_sym_181 = 0) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (u i ⊞₂ ρ)) ≤
        (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons j l ih =>
    intro hi hnd aux_sym_5952 hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have h_step_3082 : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => aux_sym_5952 k (by simp [List.mem_toFinset.mp hk])
    have hjl : Disjoint (I j) (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have h_step_54021 : Disjoint J (I j) := aux_sym_5952 j (by simp)
    have h_step_53365 : aux_sym_34 (aux_sym_9859 (l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      aux_lem_2049 _ u l fun k hk => of_finset_lem_384 (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := aux_lem_27331 u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM : Disjoint J (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr ⟨h_step_54021, h_step_3082⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := aux_sym_7494 _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (dist_eq_lem_62 (of_finset_lem_249 hM) (aux_lem_17726 h_step_22640) hρ (of_finset_lem_384 (huf j) Finset.subset_union_left)
              (of_finset_lem_384 h_step_53365 Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [aux_sym_7494 ρ (u j)]
      rw [he]
      exact finset_list_lem hI ℓ hy u I hu huf hu0 {k | k ≠ j} (fun k hk => h_step_241 k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, aux_sym_5952 k (by simp [hk])⟩) hp.2
        ((aux_lem_5172 _).1.box _ (of_finset_lem_384 (huf j) Finset.subset_union_left) _
          (of_finset_lem_384 hρ Finset.subset_union_right)) (by rw [aux_sym_6440.aux_eq_lem_2289, hu0 j, h_step_22640, add_zero])
    · have aux_sym_5033 : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hji
        · exact h
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨h_step_3082, h_step_54021⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [aux_sym_7494 _ ρ, aux_sym_7494 (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (dist_eq_lem_62 (of_finset_lem_249 hM) (aux_lem_17726 h_step_22640) hρ (of_finset_lem_384 h_step_53365 Finset.subset_union_left)
              (of_finset_lem_384 (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [aux_sym_7494 ρ]
      rw [he]
      obtain ⟨p, hp1, hp2⟩ := hu j
      have h_step_39851 : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, h_step_54021.symm⟩
      have hoff := aux_le_lem_9190 hI ℓ (of_finset_lem_249 h_step_39851) hp1 (by rw [hp2]; exact huf j)
        ((aux_lem_5172 _).1.box _ (of_finset_lem_384 h_step_53365 Finset.subset_union_left) _ (of_finset_lem_384 hρ Finset.subset_union_right))
        (by rw [aux_sym_6440.aux_eq_lem_2289, hF0, h_step_22640, add_zero]) hy
      rw [hp2, h_step_241 j hji, add_zero] at hoff
      exact (ih aux_sym_5033 hnd.2 (fun k hk => aux_sym_5952 k (by simp [hk])) hp.2).trans hoff

end aux_sym_9833
