import Proofs.WittVector.WittMvpolySubmodule93

open scoped BigOperators Pointwise
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}

private theorem witt_lem_18 (c : ℤ) : aux_sym_6310.aux_sym_3264 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using aux_sym_6310.aux_sym_3264.aux_sym_256
  | succ i ih => simpa using ih.add aux_sym_6310.aux_sym_3264.aux_sym_62
  | pred i ih => simpa [sub_eq_add_neg] using ih.add aux_sym_6310.aux_sym_3264.aux_sym_62.aux_sym_191

private theorem prod_of_witt_lem_2 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, aux_sym_6310.aux_sym_3264 Φ (γ v) m (f v)) :
    aux_sym_6310.aux_sym_3264 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_sym_6310.aux_sym_3264.aux_sym_62
  | insert v t aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section matrixDetISupDef

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def auxDef_1949 (N : ℤ) : Set (aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) :=
  {a | (auxDef_3497 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = auxDef_3010 ∧ 0 < v.1.2}

private def submoduleDef_13 : aux_sym_6310.aux_sym_6440 (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) where
  F N := (restrictSupport K (auxDef_1949 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [auxDef_1949, auxDef_3497]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (auxDef_1949 (ι := ι) (φ := φ) (s := s) p n k τ x +
        auxDef_1949 p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [auxDef_3497] using add_le_add ha₁ hb₁, fun v aux_sym_6589 => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using aux_sym_6589)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem aux_iff_lem_616 {N : ℤ} {F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)} :
    F ∈ (submoduleDef_13 p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ auxDef_1949 (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem aux_mono_lem_140 :
    Monotone (submoduleDef_13 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [aux_iff_lem_616] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem aux_lem_4222 (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (submoduleDef_13 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (wittDef_9 p K n) := by
  classical
  intro j _
  rw [wittDef_9, WittVector.coeff_mk]
  split_ifs with h
  · rw [aux_iff_lem_616]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(auxDef_3010, j), h.2⟩ : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v aux_sym_6589 => ?_⟩
    · change (auxDef_3497 p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [auxDef_3497]
      erw [Finsupp.weight_single]
      simp [aux_sym_10334, auxDef_3010]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 aux_sym_6589
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem coeff_ne_zero_lem_9 (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (wittFinsetSumDef (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      auxDef_8765 p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = auxDef_3010 ∧ 0 < v.1.2} := by
  have hb : aux_sym_6310.aux_sym_3264 (submoduleDef_13 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (wittFinsetSumDef p K n m) := by
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((witt_lem_18 _).mul (((aux_lem_4222 j).pow i).mono aux_mono_lem_140
      (by simpa using hi'))).aux_lem_439 (zero_add _)
  have h := aux_iff_lem_616.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end matrixDetISupDef

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def aux_sym_6405 (v : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n)) : ℤ :=
  (aux_sym_10334 n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def auxDef_5699 : aux_sym_6310.aux_sym_6440 (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (aux_sym_6405 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem aux_mem_lem_1201 {F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)}
    {N : ℕ} (h : F ∈ (auxDef_5699 p K n k τ).F N) : F ∈ submoduleDef_22 p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, aux_sym_6405, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem aux_lem_25494 (l : auxDef_6520 ι φ s) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_5699 p K n k τ) (aux_sym_10334 n k τ l) m
      (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K l) := by
  intro j _
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (aux_sym_6405 p n k τ) _ _
    convert isWeightedHomogeneous_X K (aux_sym_6405 p n k τ)
      (⟨(l, j), h⟩ : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n)) using 1
    simp [aux_sym_6405]
  · exact zero_mem _

end Relation

theorem coeff_mem_of_mvpoly_lem_15 (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (mvpolyAevalDef_36 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      submoduleDef_22 p (aux_sym_1256.aux_sym_7932 p) n k τ (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i) * p ^ j) := by
  classical
  refine aux_mem_lem_1201 ?_
  have key : aux_sym_6310.aux_sym_3264 (auxDef_5699 p (aux_sym_1256.aux_sym_7932 p) n k τ)
      (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i) : ℤ) j
      (mvpolyAevalDef_36 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [mvpolyAevalDef_36, mvpolyDef_103, aux_sym_45, map_sum]
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
    have hwt : Finsupp.weight (aux_sym_5226 n k τ) a ≤ aux_sym_10427 (aux_sym_5226 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (aux_sym_5226 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((witt_lem_18 _).mul (prod_of_witt_lem_2 _ _ _ (fun v => (aux_sym_10334 n k τ v : ℤ))
      fun v _ => aux_lem_25494 v j)).aux_lem_439 ?_
    have hw : Finsupp.weight (aux_sym_10334 (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single auxDef_3010
          (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i) - Finsupp.weight (aux_sym_5226 n k τ) a)) =
        aux_sym_10427 (aux_sym_5226 n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (aux_sym_5226 n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : auxDef_6520 ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (aux_sym_10334 n k τ v : ℤ) =
          (Finsupp.weight (aux_sym_10334 n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end aux_sym_4781.AuxNs1107
