module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.PowerSeries.PowerSeriesZmodComplex
public import Proofs.MvPolynomial.MvpolyMatrixDet166
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem aux_sym_7272 (L : PeriodPair) (z₁ z₂ : ℂ) (h₁ : z₁ ∉ L.lattice)
    (h₂ : z₂ ∉ L.lattice) (h : L.weierstrassP z₁ = L.weierstrassP z₂) :
    z₁ - z₂ ∈ L.lattice ∨ z₁ + z₂ ∈ L.lattice :=
  (aux_sym_6140 L).2 z₁ h₁ z₂ h₂ h

private lemma zmod_complex_iff_lem (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma complex_eq_of_zmod_lem (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) :
    aux_sym_728 p v τ = ((((v 0).val : ℤ) : ℂ) * (aux_sym_2315 τ).ω₁ +
      ((-((v 1).val : ℤ) : ℤ) : ℂ) * (aux_sym_2315 τ).ω₂) / p := by
  simp only [aux_sym_728, aux_sym_2315]
  push_cast
  ring

private lemma aux_lem_33162 {p : ℕ} [NeZero p] (x : ZMod p) : (((x.val : ℤ)) : ZMod p) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma eq_zero_of_zmod_lem_10 {p : ℕ} {v : Fin 2 → ZMod p} (h₀ : v 0 = 0) (h₁ : v 1 = 0) :
    v = 0 := by
  ext i
  fin_cases i <;> simp [h₀, h₁]

theorem ne_of_zmod_lem_11 (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hab' : a ≠ -b) (τ : ℍ) : weierstrassZmodComplexDef p a τ ≠ weierstrassZmodComplexDef p b τ := by
  have : NeZero p := ⟨(aux_lem_19523 p).ne_zero⟩
  set L := aux_sym_2315 τ
  have hnot : ∀ v : Fin 2 → ZMod p, v ≠ 0 → aux_sym_728 p v τ ∉ L.lattice := by
    intro v aux_sym_6589 hmem
    rw [complex_eq_of_zmod_lem, zmod_complex_iff_lem] at hmem
    simp only [Int.cast_neg, aux_lem_33162, neg_eq_zero] at hmem
    exact aux_sym_6589 (eq_zero_of_zmod_lem_10 hmem.1 hmem.2)
  intro h
  rcases aux_sym_7272 L _ _ (hnot a ha) (hnot b hb) h with hm | hm
  · have e : aux_sym_728 p a τ - aux_sym_728 p b τ =
        (((((a 0).val : ℤ) - (b 0).val : ℤ) : ℂ) * L.ω₁ +
          (((b 1).val - ((a 1).val : ℤ) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [complex_eq_of_zmod_lem, complex_eq_of_zmod_lem]; push_cast; ring
    rw [e, zmod_complex_iff_lem] at hm
    simp only [Int.cast_sub, aux_lem_33162, sub_eq_zero] at hm
    exact hab (funext fun i ↦ by fin_cases i; exacts [hm.1, hm.2.symm])
  · have e : aux_sym_728 p a τ + aux_sym_728 p b τ =
        (((((a 0).val : ℤ) + (b 0).val : ℤ) : ℂ) * L.ω₁ +
          ((-(((a 1).val : ℤ) + (b 1).val) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [complex_eq_of_zmod_lem, complex_eq_of_zmod_lem]; push_cast; ring
    rw [e, zmod_complex_iff_lem] at hm
    simp only [Int.cast_add, Int.cast_neg, aux_lem_33162, neg_eq_zero] at hm
    exact hab' (funext fun i ↦ by
      fin_cases i
      exacts [eq_neg_of_add_eq_zero_left hm.1, eq_neg_of_add_eq_zero_left hm.2])

end AuxNs3019.AuxNs345
