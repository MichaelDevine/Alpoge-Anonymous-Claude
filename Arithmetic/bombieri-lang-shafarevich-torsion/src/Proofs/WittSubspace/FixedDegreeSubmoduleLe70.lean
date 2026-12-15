import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22
import Proofs.WittSubspace.LocWeightsWittCoeffLe

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace WittSubspaceNs1110

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem submodule_le_lem_70 {r r' : ℝ} (h : r ≤ r') : wittSubmoduleWittDef_2 p K n w r ≤ wittSubmoduleWittDef_2 p K n w r' :=
  Submodule.map_mono fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_490 : (1 : S) ∈ wittSubmoduleWittDef_2 p K n w 0 := by
  have h := abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem witt_subspace_mem_lem_228 {r r' : ℝ} {y z : S} (hy : y ∈ wittSubmoduleWittDef_2 p K n w r) (hz : z ∈ wittSubmoduleWittDef_2 p K n w r') :
    y * z ∈ wittSubmoduleWittDef_2 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, witt_subspace_mem_lem_190 hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def mvpolyPolySubmoduleDef_18 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ wittSubmoduleWittDef_2 p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem mvpoly_poly_le_lem_30 {r r' : ℝ} (h : r ≤ r') : mvpolyPolySubmoduleDef_18 p K n w σ r ≤ mvpolyPolySubmoduleDef_18 p K n w σ r' :=
  fun _ hg I => submodule_le_lem_70 h (hg I)

theorem mvpoly_poly_submodule_mem_lem_26 : (1 : MvPolynomial σ S) ∈ mvpolyPolySubmoduleDef_18 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact witt_subspace_mem_lem_490
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem mvpoly_poly_submodule_mem_lem_6 {r : ℝ} {s : S} (hs : s ∈ wittSubmoduleWittDef_2 p K n w r) : (C s : MvPolynomial σ S) ∈ mvpolyPolySubmoduleDef_18 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem mvpoly_poly_submodule_mem_lem_8 (v : σ) : (X v : MvPolynomial σ S) ∈ mvpolyPolySubmoduleDef_18 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact witt_subspace_mem_lem_490
  · exact Submodule.zero_mem _

theorem witt_subspace_mem_of_mvpoly_poly_lem_114 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ mvpolyPolySubmoduleDef_18 p K n w σ r)
    (hh : h ∈ mvpolyPolySubmoduleDef_18 p K n w σ r') : g * h ∈ mvpolyPolySubmoduleDef_18 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => witt_subspace_mem_lem_228 (hg x.1) (hh x.2)

theorem witt_subspace_mem_of_mvpoly_poly_lem_40 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ mvpolyPolySubmoduleDef_18 p K n w σ r) (k : ℕ) :
    g ^ k ∈ mvpolyPolySubmoduleDef_18 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using mvpoly_poly_submodule_mem_lem_26
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact witt_subspace_mem_of_mvpoly_poly_lem_114 ih hg

theorem sum_prod_mem_of_mvpoly_poly_lem_12 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ mvpolyPolySubmoduleDef_18 p K n w σ (r i)) : ∏ i ∈ s, g i ∈ mvpolyPolySubmoduleDef_18 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_submodule_mem_lem_26
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_of_mvpoly_poly_lem_114 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem witt_subspace_mem_of_mvpoly_poly_lem_28 {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S) (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D) (hf : ∀ v ∈ F.vars, f v ∈ mvpolyPolySubmoduleDef_18 p K n w σ (wt v * t)) :
    aeval f F ∈ mvpolyPolySubmoduleDef_18 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_of_mvpoly_poly_lem_12 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => witt_subspace_mem_of_mvpoly_poly_lem_40 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine mvpoly_poly_le_lem_30 (le_of_eq ?_) mvpoly_poly_tot_deg_le_lem_206
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def WittSubspaceNs138 (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ mvpolyPolySubmoduleDef_18 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem WittSubspaceNs138.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : WittSubspaceNs138 p K n w σ N c t A)
    (hB : WittSubspaceNs138 p K n w σ N c t B) : WittSubspaceNs138 p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine witt_subspace_mem_of_mvpoly_poly_lem_28 _ _ _ t (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem_4 p c j) ?_
  rintro ⟨b, i⟩ core_arithmetic_eq_lem_15176
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittAdd_vars p j core_arithmetic_eq_lem_15176)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204] using hA i hi
  · simpa [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204] using hB i hi

theorem WittSubspaceNs138.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : WittSubspaceNs138 p K n w σ N c t A)
    (hB : WittSubspaceNs138 p K n w σ N 0 t B) : WittSubspaceNs138 p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem p c 0 j
  rw [add_zero] at h
  refine witt_subspace_mem_of_mvpoly_poly_lem_28 _ _ _ t h ?_
  rintro ⟨b, i⟩ core_arithmetic_eq_lem_15176
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittMul_vars p j core_arithmetic_eq_lem_15176)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204] using hA i hi
  · simpa [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204] using hB i hi

theorem WittSubspaceNs138.core_arithmetic_prop_lem_8 {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι) (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, WittSubspaceNs138 p K n w σ N c t (A i)) : WittSubspaceNs138 p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end WittSubspaceNs1110

open WittSubspaceNs1110 in
theorem witt_subspace_exists_lem_72 : WittSubspaceNs1110 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (a : WittVector p S) (c' : ℕ), ArtinGaloisNs544 p K (m + 1) w c' a →
      WittSubspaceNs138 p K (m + 1) w (ConvexMeasureNs106 fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact mvpoly_poly_submodule_mem_lem_6 (ha j hj)
  have huni : ∀ k, WittSubspaceNs138 p K (m + 1) w (ConvexMeasureNs106 fun _ : κ => m + 1) (m + 1) 0 t (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using mvpoly_poly_submodule_mem_lem_8 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, WittSubspaceNs138 p K (m + 1) w (ConvexMeasureNs106 fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S k) := fun l =>
    (mvpoly_poly_coeff_eq_lem_106 _ _ (hx l)).add (WittSubspaceNs138.core_arithmetic_prop_lem_8 _ _ fun k _ => (mvpoly_poly_coeff_eq_lem_106 _ _ (hν l k)).mul (huni k))
  suffices h : mvpolyPolyDerivDef_50 p m x ν Q ∈ mvpolyPolySubmoduleDef_18 p K (m + 1) w (ConvexMeasureNs106 fun _ : κ => m + 1) ((c * d : ℕ) : ℝ) from h I
  unfold mvpolyPolyDerivDef_50 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_of_mvpoly_poly_lem_12 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => witt_subspace_mem_of_mvpoly_poly_lem_40 (hX v.1.1 v.1.2 v.2) (a v)
  refine mvpoly_poly_le_lem_30 ?_ mvpoly_poly_tot_deg_le_lem_206
  have IsPolyCoeffNatDegLePred6 := supp_iff_lem_50.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * deg_ne_lem p 1 a := by
        rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [val_iff_lem_160, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left IsPolyCoeffNatDegLePred6 (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end Arithmetic2.FixedDegree
