module
public import Proofs.WittVector.WittMvpolyPrime12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section h_step_15172
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem aux_mem_lem_1404 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 :=
  aux_sym_6919.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [aux_sym_6310.MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 ha]
    simp [aux_sym_377]

theorem aux_mem_lem_761 (ω : ι → ℝ) (x : K) : (C x : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω 0 :=
  aux_iff_lem_956.2 fun a ha => by
    rw [aux_sym_6310.MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 ha]
    simp [aux_sym_377]

theorem aux_mem_lem_440 [Nontrivial K] (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 (aux_sym_3308 p v) :=
  aux_iff_lem_956.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [aux_sym_377, Finsupp.weight_single]

theorem mvpoly_coeff_mem_lem_2 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (AuxStruct4 K dep)).coeff a ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact aux_mem_lem_1404 ω
  · exact zero_mem _

variable (p K dep) in
def mvpolyCoeffDef_8 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (AuxStruct4 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ submoduleDef_45 p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (AuxStruct4 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem coeff_iff_of_mvpoly_lem_2 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (AuxStruct4 K dep)} :
    P ∈ mvpolyCoeffDef_8 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ submoduleDef_45 p dep K ω t := Iff.rfl

variable (p K dep) in
def mvpolyDef_273 (σ : Type) (ω : ι → ℝ) (c : ℝ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ (AuxStruct4 K dep)) where
  F k := mvpolyCoeffDef_8 p K dep σ ω (c * k)
  one := coeff_iff_of_mvpoly_lem_2.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using aux_mem_lem_1404 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coeff_iff_of_mvpoly_lem_2.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := aux_sym_3570 (coeff_iff_of_mvpoly_lem_2.1 hP b.1) (coeff_iff_of_mvpoly_lem_2.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def mvpolySubmoduleDef_4 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 R dep) where
  F k := (submoduleDef_85 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact aux_mem_lem_761 1 1
  mul := by
    intro x y P Q hP hQ
    have h := aux_mem_lem_745 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem aux_iff_lem_771 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : AuxStruct4 R dep} :
    P ∈ (mvpolySubmoduleDef_4 p R dep c).F k ↔ P ∈ submoduleDef_85 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end h_step_15172

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem aux_lem_26847 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_273 p K dep (aux_sym_384 fun _ : κ => N) ω c) 0 m (aux_sym_3790 p (fun _ : κ => N) (AuxStruct4 K dep) i) := by
  intro k _
  refine coeff_iff_of_mvpoly_lem_2.2 fun a => ?_
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · simpa using mvpoly_coeff_mem_lem_2 (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (aux_sym_384 fun _ : κ => N) (AuxStruct4 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem aux_lem_30316 [Nontrivial K] (N m : ℕ) (i : κ) :
    aux_sym_6310.aux_sym_3264 (mvpolySubmoduleDef_4 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (aux_sym_3790 p (fun _ : κ => N) K i) := by
  intro k _
  rw [aux_iff_lem_771]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · have e : aux_sym_3308 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [aux_sym_3308]; push_cast; ring
    rw [← e]
    exact aux_mem_lem_440 _
  · exact zero_mem _

theorem witt_ring_hom_lem_26 {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    aux_sym_6310.aux_sym_3264 (mvpolySubmoduleDef_4 p R dep c) 0 m (WittVector.map (C : R →+* AuxStruct4 R dep) Z) := by
  intro k _
  rw [aux_iff_lem_771, WittVector.map_coeff]
  simpa using aux_mem_lem_761 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem witt_mvpoly_of_coeff_lem_2 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (AuxNs536 K (m + 1) ι))
    (aux_sym_5944 : ∀ k < m + 1, Z.coeff k ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_273 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : AuxNs536 K (m + 1) ι →+* MvPolynomial σ (AuxNs536 K (m + 1) ι)) Z) := by
  intro k hk
  refine coeff_iff_of_mvpoly_lem_2.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact aux_sym_5944 k (by omega)
  · exact zero_mem _

theorem mvpoly_coeff_mem_lem_4 {n : ℕ} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : AuxStruct4 (AuxNs536 K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ submoduleDef_45 p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ submoduleDef_85 p (fun _ : κ => n) (AuxNs536 K n ι) 1 w) :
    MvPolynomial.eval (fun v : aux_sym_384 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      submoduleDef_112 p K n w r * submoduleDef_45 p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, aux_iff_lem_956.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact aux_iff_lem_956.1 h2 a ha
  · show MvPolynomial.aeval (fun v : aux_sym_384 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem witt_mvpoly_lem_15 {m : ℕ} (r : aux_sym_3628 p κ (AuxNs536 K (m + 1) ι)) (i : κ) (Z : WittVector p (AuxNs536 K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aux_sym_3790 p (fun _ : κ => m + 1) (AuxNs536 K (m + 1) ι) i *
        WittVector.map (C : AuxNs536 K (m + 1) ι →+* AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have aux_sym_5944 : WittVector.map (MvPolynomial.eval fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : AuxNs536 K (m + 1) ι →+* AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (aux_sym_3790 p (fun _ : κ => m + 1) (AuxNs536 K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : aux_sym_384 fun _ : κ => m + 1) : AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : aux_sym_384 fun _ : κ => m + 1)).symm
  rw [aux_sym_5944]
  refine aux_sym_6310.witt_coeff_iff_lem_4.1 ?_ j hj
  rw [map_mul, map_mul, aux_sym_6310.witt_coeff_iff_lem_4.2 hY]

end Evaluation

theorem aux_lem_32422 : wittPrimeCoeffDef_3 := by
  intro p _ K _ _ n ι κ r i Z ω γ aux_sym_5944 j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (aux_lem_26847 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_mvpoly_of_coeff_lem_2 m (aux_sym_384 fun _ : κ => m + 1) ω γ Z aux_sym_5944) j hj'
  have h2 := (aux_lem_30316 (p := p) (K := AuxNs536 K (m + 1) ι) (m + 1) m i).mul
    (witt_ring_hom_lem_26 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [witt_mvpoly_lem_15 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [aux_iff_lem_771, e2] at h2
  have h_step_48525 := coeff_iff_of_mvpoly_lem_2.1 h1
  rw [e1] at h_step_48525
  exact mvpoly_coeff_mem_lem_4 r ω _ _ _ h_step_48525 h2

end aux_sym_5167.aux_sym_10678.AuxNs2322
