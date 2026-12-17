import Proofs.WittVector.WittMvpolySubmodule26

noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_6310

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def auxDef_9805 (N : ℤ) : Set (aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) :=
  {a | (aux_sym_6278 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = aux_sym_6521 ∧ 0 < v.1.2}

def submoduleFinsuppDef : aux_sym_6440 (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) where
  F N := (restrictSupport K (auxDef_9805 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [aux_sym_6278], fun v aux_sym_6589 => absurd rfl aux_sym_6589⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := aux_eq_lem_6317 hc
    obtain ⟨aux_sym_1538, aux_sym_5488⟩ := ha hd
    obtain ⟨he1, aux_sym_5187⟩ := hb he
    refine ⟨?_, fun v aux_sym_6589 => ?_⟩
    · have : aux_sym_6278 p n k τ (d + e) = aux_sym_6278 p n k τ d + aux_sym_6278 p n k τ e := by
        unfold aux_sym_6278; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add aux_sym_1538 he1
    · rw [Finsupp.add_apply] at aux_sym_6589
      by_cases h : d v = 0
      · exact aux_sym_5187 v (by rw [h, zero_add] at aux_sym_6589; exact aux_sym_6589)
      · exact aux_sym_5488 v h

variable {p K n k τ}

theorem aux_iff_lem_273 {N : ℤ} {x : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} :
    x ∈ (submoduleFinsuppDef p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ auxDef_9805 (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem aux_mono_lem_118 : Monotone (submoduleFinsuppDef (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [aux_iff_lem_273] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem witt_lem_65 (m : ℕ) (c : ℤ) :
    aux_sym_3264 (submoduleFinsuppDef (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))) := by
  have e : (c : WittVector p (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))) = aux_sym_2745 p ℤ _ (c : WittVector p ℤ) := by
    rw [aux_sym_6310.aux_sym_2745, map_intCast]
  classical
  rw [e]
  refine aux_sym_3264.aux_sym_2745 (fun d => ?_) _
  rw [aux_iff_lem_273]
  intro a ha
  have hC : algebraMap ℤ (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [aux_sym_6278], fun v aux_sym_6589 => absurd rfl aux_sym_6589⟩

theorem aux_lem_11417 (m : ℕ) : aux_sym_3264 (submoduleFinsuppDef (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (wittDef_24 p K n) := by
  classical
  intro j _
  rw [wittDef_24, WittVector.coeff_mk]
  split_ifs with h
  · rw [aux_iff_lem_273]
    intro a ha
    have ha' : Finsupp.single (⟨(aux_sym_6521, j), h.2⟩ : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n)) 1 = a := by
      by_contra aux_sym_8036
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg aux_sym_8036])
    subst ha'
    refine ⟨?_, fun v aux_sym_6589 => ?_⟩
    · unfold aux_sym_6278
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [aux_sym_6459, aux_sym_6521]
    · erw [Finsupp.single_apply] at aux_sym_6589
      split_ifs at aux_sym_6589 with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl aux_sym_6589
  · exact zero_mem _

theorem aux_lem_28789 (m aux_sym_2730 : ℕ) :
    aux_sym_3264 (submoduleFinsuppDef (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (aux_sym_9925 p K n aux_sym_2730) := by
  unfold aux_sym_9925
  refine aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have aux_sym_5406 := ((aux_lem_11417 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    aux_mono_lem_118 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((witt_lem_65 m _).mul aux_sym_5406).aux_lem_439 (zero_add _)

end

theorem aux_lem_3278 : primeCoeffDef_2 := by
  intro ι φ _ _ n s k τ p _ K _ aux_sym_2730 j hj
  have h := aux_lem_28789 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j aux_sym_2730 j le_rfl
  rw [aux_iff_lem_273] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold submoduleDef_113
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show aux_sym_6278 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end aux_sym_5167.E.AuxNs5223
