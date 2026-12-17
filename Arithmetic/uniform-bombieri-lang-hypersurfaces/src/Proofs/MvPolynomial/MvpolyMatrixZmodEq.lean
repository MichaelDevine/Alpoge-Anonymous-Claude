module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq31
public import Proofs.Matrix.MatrixZmodPrimeInjective
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq50
public import Proofs.Topology.ComplexEventuallyFilter3

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane

private lemma aux_eq_lem_8583 (p : ℕ) [NeZero p] (n : ℕ) :
    zmodComplexDef_20 p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma zmod_ne_zero_of_prime_lem_13 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm

private lemma ne_zero_of_zmod_prime_lem_5 {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : ![a 0, u * a 1] ≠ 0 := by
  intro h
  apply ha
  have h0 : a 0 = 0 := by simpa using congrFun h 0
  have h1 : a 1 = 0 := by simpa [hu] using congrFun h 1
  funext i
  fin_cases i <;> simp [h0, h1]

theorem mvpoly_matrix_ne_zero_of_prime_lem (hW : matrixZmodDef_19) (hE : zmodComplexDef_3)
    (hG : ringHomZmodComplexDef) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    AuxNs826 p (subringComplexDef_7 (aux_sym_540 p) l) fun τ =>
      ∏ b : Fin l, (MvPolynomial.X none -
        ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodComplexDef_15 k p
            (((aux_sym_9933 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a) (aux_sym_10341 l (some b) τ))) -
        (MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (zmodComplexDef_15 k p ((l : ZMod p) • a) τ)) := by
  classical
  have hu : (l : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_lem_13 hl aux_sym_2101
  obtain ⟨e, he⟩ := matrix_zmod_exists_of_prime_lem hW k p l hl aux_sym_2101
  obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_of_prime_lem p l
    ((Nat.coprime_primes hl Fact.out).mpr aux_sym_2101)
  have hσ' : σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ (l : ZMod p).val := by
    rw [hσ, aux_eq_lem_8583, aux_eq_lem_8583, ZMod.natCast_zmod_val]
  have hex : ∀ a : Fin 2 → ZMod p, ∃ β : ℕ → ℂ, a ≠ 0 → (∀ n, β n ∈ aux_sym_540 p) ∧
      AuxNs6266 p p (zmodComplexDef_15 k p ![a 0, (l : ZMod p) * a 1]) β := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨β, hβ, h_step_18296⟩ := hE k p _ (ne_zero_of_zmod_prime_lem_5 hu ha)
      exact ⟨β, fun _ => ⟨hβ, h_step_18296⟩⟩
  choose c hc using hex
  have aux_sym_2961 : 1 ≤ l := hl.one_lt.le
  have hA : p + (l - 1) * p = l * p := by
    have hl' : l = l - 1 + 1 := by omega
    conv_rhs => rw [hl']
    ring
  let c' : (Fin 2 → ZMod p) → ℕ → ℂ := fun a n =>
    if (l - 1) * p ≤ n then c a (n - (l - 1) * p) else 0
  have hc' : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      ∀ n, c' a n ∈ aux_sym_540 p := by
    intro a ha n
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [c']
    split_ifs
    · exact (hc a ha').1 _
    · exact (aux_sym_540 p).zero_mem
  have hF : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      AuxNs6266 p (l * p) (zmodComplexDef_15 k p ![a 0, (l : ZMod p) * a 1]) (c' a) := by
    intro a ha
    have h := ((hc a (Finset.mem_filter.mp ha).2).2).le_of_complex_lem_20 ((l - 1) * p)
    rwa [hA] at h
  have hH : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      AuxNs6266 p (l * p) (zmodComplexDef_15 k p ((l : ZMod p) • a))
      fun n => σ (c' a n) := by
    intro a ha
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    obtain ⟨β, -, h_step_18296⟩ := hE k p ((l : ZMod p) • a) (smul_ne_zero hu ha')
    have aux_sym_7047 : ![(l : ZMod p) * ![a 0, (l : ZMod p) * a 1] 0, ![a 0, (l : ZMod p) * a 1] 1] =
        (l : ZMod p) • a := by
      funext i
      fin_cases i <;> simp
    have h_step_43967 := hG k p ![a 0, (l : ZMod p) * a 1] (l : ZMod p) σ (c a) β
      (ne_zero_of_zmod_prime_lem_5 hu ha') hu hσ' (hc a ha').2 (by rw [aux_sym_7047]; exact h_step_18296)
    have h0 : AuxNs6266 p p (zmodComplexDef_15 k p ((l : ZMod p) • a)) fun n => σ (c a n) := by
      simp only [h_step_43967]
      exact h_step_18296
    have h := h0.le_of_complex_lem_20 ((l - 1) * p)
    rw [hA] at h
    convert h using 2 with n
    simp only [c']
    split_ifs <;> simp
  have key := mvpoly_complex_mem_of_ring_hom_lem p l hl hσ _ hc' hF hH
  convert key using 3 with τ
  refine Fintype.prod_equiv e _ _ fun b => ?_
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun a _ => ?_)
  simp only [zmodComplexDef_15, he]

end AuxNs3019
