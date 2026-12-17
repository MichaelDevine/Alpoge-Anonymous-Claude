import Proofs.WittVector.WittMvpolyMatrix4
import Proofs.WittVector.WittMvpolyPolyLe3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs6299

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem aux_lem_8859 {r r' : ℝ} (h : r ≤ r') : submoduleDef_114 p K n w r ≤ submoduleDef_114 p K n w r' :=
  Submodule.map_mono fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_2056 : (1 : S) ∈ submoduleDef_114 p K n w 0 := by
  have h := aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem aux_mem_lem_1003 {r r' : ℝ} {y z : S} (hy : y ∈ submoduleDef_114 p K n w r) (hz : z ∈ submoduleDef_114 p K n w r') :
    y * z ∈ submoduleDef_114 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, aux_sym_3570 hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def mvpolySubmoduleCoeffDef_4 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ submoduleDef_114 p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem aux_le_lem_1007 {r r' : ℝ} (h : r ≤ r') : mvpolySubmoduleCoeffDef_4 p K n w σ r ≤ mvpolySubmoduleCoeffDef_4 p K n w σ r' :=
  fun _ hg I => aux_lem_8859 h (hg I)

theorem mvpoly_mem_lem_34 : (1 : MvPolynomial σ S) ∈ mvpolySubmoduleCoeffDef_4 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact aux_mem_lem_2056
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem mvpoly_mem_lem_16 {r : ℝ} {s : S} (hs : s ∈ submoduleDef_114 p K n w r) : (C s : MvPolynomial σ S) ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem mvpoly_mem_lem_17 (v : σ) : (X v : MvPolynomial σ S) ∈ mvpolySubmoduleCoeffDef_4 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact aux_mem_lem_2056
  · exact Submodule.zero_mem _

theorem mem_of_mvpoly_lem_89 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r)
    (hh : h ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r') : g * h ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => aux_mem_lem_1003 (hg x.1) (hh x.2)

theorem mem_of_mvpoly_lem_37 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r) (k : ℕ) :
    g ^ k ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using mvpoly_mem_lem_34
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mem_of_mvpoly_lem_89 ih hg

theorem sum_prod_mem_of_mvpoly_lem_5 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (r i)) : ∏ i ∈ s, g i ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_mem_lem_34
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mem_of_mvpoly_lem_89 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem aeval_mem_of_mvpoly_lem_17 {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S) (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D) (hf : ∀ v ∈ F.vars, f v ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (wt v * t)) :
    aeval f F ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have aux_sym_8200 := sum_prod_mem_of_mvpoly_lem_5 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => mem_of_mvpoly_lem_37 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine aux_le_lem_1007 (le_of_eq ?_) aux_sym_8200
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def AuxNs896 (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ mvpolySubmoduleCoeffDef_4 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem AuxNs896.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : AuxNs896 p K n w σ N c t A)
    (hB : AuxNs896 p K n w σ N c t B) : AuxNs896 p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine aeval_mem_of_mvpoly_lem_17 _ _ _ t (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_51 p c j) ?_
  rintro ⟨b, i⟩ aux_sym_6589
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittAdd_vars p j aux_sym_6589)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hA i hi
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hB i hi

theorem AuxNs896.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : AuxNs896 p K n w σ N c t A)
    (hB : AuxNs896 p K n w σ N 0 t B) : AuxNs896 p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_29 p c 0 j
  rw [add_zero] at h
  refine aeval_mem_of_mvpoly_lem_17 _ _ _ t h ?_
  rintro ⟨b, i⟩ aux_sym_6589
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittMul_vars p j aux_sym_6589)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hA i hi
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hB i hi

theorem AuxNs896.aux_sym_39 {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι) (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, AuxNs896 p K n w σ N c t (A i)) : AuxNs896 p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end AuxNs6299

open AuxNs6299 in
theorem aux_sym_3914 : AuxNs6299 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have aux_sym_5060 : ∀ (a : WittVector p S) (c' : ℕ), AuxNs1362 p K (m + 1) w c' a →
      AuxNs896 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact mvpoly_mem_lem_16 (ha j hj)
  have huni : ∀ k, AuxNs896 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1) (m + 1) 0 t (aux_sym_3790 p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using mvpoly_mem_lem_17 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, AuxNs896 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * aux_sym_3790 p (fun _ : κ => m + 1) S k) := fun l =>
    (aux_sym_5060 _ _ (hx l)).add (AuxNs896.aux_sym_39 _ _ fun k _ => (aux_sym_5060 _ _ (hν l k)).mul (huni k))
  suffices h : aux_sym_6637 p m x ν Q ∈ mvpolySubmoduleCoeffDef_4 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1) ((c * d : ℕ) : ℝ) from h I
  unfold aux_sym_6637 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have aux_sym_8200 := sum_prod_mem_of_mvpoly_lem_5 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => mem_of_mvpoly_lem_37 (hX v.1.1 v.1.2 v.2) (a v)
  refine aux_le_lem_1007 ?_ aux_sym_8200
  have aux_sym_8921 := aux_sym_6919.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * aux_sym_377 p 1 a := by
        rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [aux_sym_3308, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left aux_sym_8921 (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end aux_sym_5167.AuxNs1036
