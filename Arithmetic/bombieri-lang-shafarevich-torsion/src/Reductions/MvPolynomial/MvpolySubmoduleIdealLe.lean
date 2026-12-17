import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Derivation.DerivationMvpolySubmoduleEq
import Reductions.Derivation.DerivationMvpolySubmoduleMem2
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationSubmoduleIdeal3

namespace AuxNs6572
namespace AuxNs1605

section Lattice

variable (k : Type*) [CommRing k] (ι : Type*)
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem i_sup_le_of_ideal_lem_5 {κ : Sort*} (h : ι) (F : κ → Ideal S) :
    idealDef_89 k ι S h (⨆ j, F j) ≤ ⨆ j, idealDef_89 k ι S h (F j) := by
  refine le_of_ideal_lem_79 k ι S h (iSup_mono fun j => le_of_ideal_lem_30 k ι S h (F j)) ?_
  intro g hg
  refine Submodule.iSup_induction (motive := fun x =>
      derivationDef_29 k ι S h x ∈ ⨆ j, idealDef_89 k ι S h (F j)) (fun j => F j) hg ?_ ?_ ?_
  · intro j x hx
    exact le_iSup (fun j => idealDef_89 k ι S h (F j)) j
      (mem_of_ideal_lem_13 k ι S h (F j) hx)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

theorem i_sup_le_of_ideal_lem_8 (h : ι) (n : ℕ) (F : ℕ → Ideal S) :
    idealDef_89 k ι S h (⨆ i, ⨆ _ : i ≤ n, F i) ≤
      ⨆ i, ⨆ _ : i ≤ n, idealDef_89 k ι S h (F i) :=
  (i_sup_le_of_ideal_lem_5 k ι S h (fun i => ⨆ _ : i ≤ n, F i)).trans
    (iSup_mono fun i => i_sup_le_of_ideal_lem_5 k ι S h (fun _ : i ≤ n => F i))

end Lattice

section AuxStruct121

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s h : ι)

theorem le_of_ideal_lem_90
    (h_step_32610 : s ∈ T)
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_step_36435 : h ∈ T) (h_step_7629 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {aux_sym_271 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (idealDef_43 k i J))
    (i : ℕ) (hi : i < m) :
    idealDef_89 k ι S₁ h (L i) ≤ L i ⊔ L (i + 1) := by
  refine le_of_ideal_lem_79 k ι S₁ h le_sup_left ?_
  intro g hg
  have hc : m - i = (m - i - 1) + 1 := by omega
  have aux_sym_5952 : Ideal.span {aux_sym_271 k ι S₁ s ^ ((m - i - 1) + 1)} * L i
      = Ideal.map φ (idealDef_43 k i J) := by
    rw [← hc]
    exact hL i (le_of_lt hi)
  have hD : Ideal.map φ (idealDef_67 k (idealDef_43 k i J)) ≤
      Ideal.span {aux_sym_271 k ι S₁ s ^ (m - i - 1)} * L (i + 1) := by
    have h2 := hL (i + 1) (by omega)
    have h3 : m - (i + 1) = m - i - 1 := by omega
    rw [h3] at h2
    rw [← eq_of_ideal_lem_29]
    exact le_of_eq h2.symm
  exact mem_of_ideal_lem_45 k ι S S₁ φ T s aux_sym_7472 hs hout hnzd h h_step_36435 h_step_7629
    (idealDef_43 k i J) (L i) (L (i + 1)) (m - i - 1) aux_sym_5952 hD g hg

theorem i_sup_le_of_ideal_lem_9
    (h_step_53037 : s ∈ T)
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_step_36435 : h ∈ T) (h_step_7629 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {aux_sym_271 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (idealDef_43 k i J))
    (l : ℕ) (hl : l ≤ m) :
    idealDef_110 k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i := by
  revert hl
  induction l with
  | zero =>
      intro _
      rw [eq_of_ideal_lem_2]
      exact le_iSup₂ (f := fun i (_ : i ≤ 0) => L i) 0 le_rfl
  | succ l ih =>
      intro hl
      rw [of_ideal_lem_52]
      have hlm : l ≤ m := Nat.le_of_succ_le hl
      have h1 := ih hlm
      refine le_trans (aux_mono_lem_12 k ι S₁ h h1) ?_
      refine le_trans (i_sup_le_of_ideal_lem_8 k ι S₁ h l L) ?_
      refine iSup_le fun i => iSup_le fun hi => ?_
      have aux_sym_6739 : i < m := lt_of_le_of_lt hi (by omega)
      have aux_sym_5024 := le_of_ideal_lem_90 k ι S S₁ φ T s h
        h_step_53037 aux_sym_7472 hs hout hnzd h_step_36435 h_step_7629 J L m hL i aux_sym_6739
      refine aux_sym_5024.trans (sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) i (by omega)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) (i + 1) (by omega)

theorem ideal_i_sup_le_lem [Fintype ι]
    (h_step_53037 : s ∈ T)
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_step_36435 : h ∈ T) (h_step_7629 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {aux_sym_271 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (idealDef_43 k i J))
    (n : ℕ) (hn : n ≤ m) :
    idealDef_43 k n (L 0) ≤
      ⨆ i, ⨆ _ : i ≤ n,
        idealDef_24 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁)) (n - i) (L i) := by
  refine (ideal_i_sup_le_lem_2 k ι S₁ h n (L 0)).trans ?_
  refine iSup_le fun l => iSup_le fun hln => ?_
  have hlm : l ≤ m := hln.trans hn
  have h1 : idealDef_110 k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i :=
    i_sup_le_of_ideal_lem_9 k ι S S₁ φ T s h
      h_step_53037 aux_sym_7472 hs hout hnzd h_step_36435 h_step_7629 J L m hL l hlm
  refine (ideal_mono_lem_3 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁)) (n - l) h1).trans ?_
  refine (i_sup_le_of_ideal_lem_4 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁)) (n - l)
    (fun i => ⨆ _ : i ≤ l, L i)).trans ?_
  refine iSup_le fun i => ?_
  refine (i_sup_le_of_ideal_lem_4 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁)) (n - l)
    (fun _ : i ≤ l => L i)).trans ?_
  refine iSup_le fun hi => ?_
  have h2 : idealDef_24 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁)) (n - l) (L i) ≤
      idealDef_24 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁)) (n - i) (L i) :=
    le_of_ideal_lem_45 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁))
      (by omega : n - l ≤ n - i) (L i)
  exact h2.trans (le_iSup₂
    (f := fun j (_ : j ≤ n) =>
      idealDef_24 k (Ideal.span ({aux_sym_271 k ι S₁ h} : Set S₁)) (n - j) (L j))
    i (hi.trans hln))

end AuxStruct121

end AuxNs1605
end AuxNs6572
