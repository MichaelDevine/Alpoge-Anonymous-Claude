import Proofs.WittVector.WittMvpolyAlgHom9

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section h_step_15172

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem aux_mem_lem_761 (ω : ι → ℝ) (x : K) : (C x : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω 0 :=
  aux_iff_lem_956.2 fun a ha => by
    rw [aux_eq_zero_lem_345 ha]
    simp [aux_sym_377]

private theorem aux_mem_lem_2327 [Nontrivial K] (v : aux_sym_384 dep) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 (aux_sym_3308 p v) :=
  aux_iff_lem_956.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [aux_sym_377, Finsupp.weight_single]

private theorem mvpoly_coeff_mem_lem {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (AuxStruct4 K dep)).coeff a ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact aux_mem_lem_2416 le_rfl
  · exact zero_mem _

variable (p K dep) in
private def mvpolyCoeffDef_4 (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (AuxStruct4 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ submoduleDef_45 p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem coeff_iff_of_mvpoly_lem_5 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (AuxStruct4 K dep)} :
    P ∈ mvpolyCoeffDef_4 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ submoduleDef_45 p dep K ω t := Iff.rfl

variable (p K dep) in
private def mvpolyDef_117 (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    aux_sym_6310.aux_sym_6440 (MvPolynomial σ (AuxStruct4 K dep)) where
  F k := mvpolyCoeffDef_4 p K dep σ ω (c * k)
  one := coeff_iff_of_mvpoly_lem_5.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using aux_mem_lem_2416 (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coeff_iff_of_mvpoly_lem_5.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := aux_sym_3570 (coeff_iff_of_mvpoly_lem_5.1 hP b.1) (coeff_iff_of_mvpoly_lem_5.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def mvpolySubmoduleDef_8 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    aux_sym_6310.aux_sym_6440 (AuxStruct4 R dep) where
  F k := (submoduleDef_85 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact aux_mem_lem_761 1 1
  mul hP hQ := by
    have h := aux_mem_lem_745 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem aux_iff_lem_986 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : AuxStruct4 R dep} :
    P ∈ (mvpolySubmoduleDef_8 p R dep c).F k ↔ P ∈ submoduleDef_85 p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end h_step_15172

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem aux_lem_27769 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_117 p K dep (aux_sym_384 fun _ : κ => N) ω c) 0 m
      (aux_sym_3790 p (fun _ : κ => N) (AuxStruct4 K dep) i) := by
  classical
  intro k _
  refine coeff_iff_of_mvpoly_lem_5.2 fun a => ?_
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · simpa using mvpoly_coeff_mem_lem (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem aux_lem_21550 [Nontrivial K] (N m : ℕ) (i : κ) :
    aux_sym_6310.aux_sym_3264 (mvpolySubmoduleDef_8 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (aux_sym_3790 p (fun _ : κ => N) K i) := by
  intro k _
  rw [aux_iff_lem_986]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · have e : aux_sym_3308 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [aux_sym_3308]
      push_cast
      ring
    rw [← e]
    exact aux_mem_lem_2327 _
  · exact zero_mem _

private theorem witt_ring_hom_lem_23 {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    aux_sym_6310.aux_sym_3264 (mvpolySubmoduleDef_8 p R dep c) 0 m (WittVector.map (C : R →+* AuxStruct4 R dep) Z) := by
  intro k _
  rw [aux_iff_lem_986, WittVector.map_coeff]
  simpa using aux_mem_lem_761 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem witt_mvpoly_of_coeff_lem (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (aux_sym_8528.auxDef_4972 K (m + 1) ι))
    (aux_sym_5944 : ∀ k < m + 1, Z.coeff k ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    aux_sym_6310.aux_sym_3264
      (mvpolyDef_117 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : aux_sym_8528.auxDef_4972 K (m + 1) ι →+* MvPolynomial σ
          (aux_sym_8528.auxDef_4972 K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine coeff_iff_of_mvpoly_lem_5.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert aux_sym_5944 k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem mvpoly_coeff_mem_lem_5 {n : ℕ} (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ submoduleDef_45 p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ submoduleDef_85 p (fun _ : κ => n) (aux_sym_8528.auxDef_4972 K n ι) 1 w) :
    MvPolynomial.eval (fun v : aux_sym_384 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      aux_decl_745 p K n w r * submoduleDef_45 p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, aux_iff_lem_956.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact aux_iff_lem_956.1 h2 a ha
  · change MvPolynomial.aeval (fun v : aux_sym_384 (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem witt_mvpoly_lem_15 {m : ℕ} (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K (m + 1) ι)) (i : κ)
    (Z : WittVector p (aux_sym_8528.auxDef_4972 K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((aux_sym_3790 p (fun _ : κ => m + 1) (aux_sym_8528.auxDef_4972 K (m + 1) ι) i *
          WittVector.map (C : aux_sym_8528.auxDef_4972 K (m + 1) ι →+*
            AuxStruct4 (aux_sym_8528.auxDef_4972 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have aux_sym_5944 : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (aux_sym_3790 p (fun _ : κ => m + 1) (aux_sym_8528.auxDef_4972 K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : aux_sym_384 fun _ : κ => m + 1) :
        AuxStruct4 (aux_sym_8528.auxDef_4972 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : aux_sym_384 fun _ : κ => m + 1)).symm
  rw [aux_sym_5944]
  refine aux_sym_6310.witt_coeff_iff_lem_4.1 ?_ j hj
  rw [map_mul, map_mul, aux_sym_6310.witt_coeff_iff_lem_4.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem coeff_mem_of_witt_lem_7 {ι κ : Type}
    (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)) (i : κ)
    {Z : WittVector p (aux_sym_8528.auxDef_4972 K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (aux_sym_5944 : ∀ j < n, Z.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ aux_decl_745 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (aux_lem_27769 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_mvpoly_of_coeff_lem m (aux_sym_384 fun _ : κ => m + 1) ω γ Z aux_sym_5944) j hj'
  have h2 := (aux_lem_21550 (p := p) (K := aux_sym_8528.auxDef_4972 K (m + 1) ι)
      (m + 1) m i).mul
    (witt_ring_hom_lem_23 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [witt_mvpoly_lem_15 r i Z hj']
  refine mvpoly_coeff_mem_lem_5 r ω _ _ _ (fun a => ?_) ?_
  · convert coeff_iff_of_mvpoly_lem_5.1 h1 a using 2
    push_cast
    ring
  · convert aux_iff_lem_986.1 h2 using 2
    push_cast
    ring

theorem coeff_mem_of_witt_mvpoly_lem_3 {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (auxDef_224 p K n den num (.inr l)).coeff j ∈
      aux_decl_745 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (aux_sym_8528.auxDef_402 p K n den num)
          *
        submoduleDef_45 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (wittDef_5 p K n (β := β) den).coeff j ∈
      submoduleDef_45 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using coeff_mem_of_witt_mvpoly_lem_2 (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact coeff_mem_of_witt_lem_7 _ _
    (fun j hj => coeff_mem_of_witt_lem_17 hD hj) hj

end aux_sym_4781.AuxNs5543
