module
public import Proofs.Polynomial.PolyPowerSeriesSubmodule3
public import Proofs.MvPolynomial.MvpolySubringComplex
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq50

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane

theorem mvpoly_matrix_ne_zero_of_prime_lem_2 (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef) (k : Fin 3)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    AuxNs826 p (subringComplexDef_7 (aux_sym_540 p) l) fun τ =>
      (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodComplexDef_15 k p
            (((aux_sym_9933 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (aux_sym_10341 l none τ))) -
        (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodComplexDef_15 k p a τ ^ l)) := by
  have h_step_20016 : 0 < p := (Fact.out : p.Prime).pos
  have h_step_37881 : ((l : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm
  obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_of_prime_lem p l ((Nat.coprime_primes hl Fact.out).mpr aux_sym_2101)
  have hσ' : σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ ((l : ZMod p)).val := by
    rw [hσ, ZMod.val_natCast]
    refine pow_eq_pow_mod l ?_
    rw [zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmul : ∀ a : Fin 2 → ZMod p,
      ((aux_sym_9933 l none).map ((↑) : ℤ → ZMod p)).mulVec a = ![(l : ZMod p) * a 0, a 1] := by
    intro a
    funext i
    fin_cases i <;> simp [aux_sym_9933, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
      AuxNs3300 p (subringComplexDef_7 (aux_sym_540 p) l) fun τ =>
        zmodComplexDef_15 k p a τ ^ l -
          zmodComplexDef_15 k p ![(l : ZMod p) * a 0, a 1] (aux_sym_10341 l none τ) := by
    intro a ha
    have ha : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have ha' : ![(l : ZMod p) * a 0, a 1] ≠ 0 := by
      intro h
      apply ha
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left h_step_37881
      · exact h1
    obtain ⟨β, hβ, hf⟩ := hE k p a ha
    obtain ⟨β', -, hf'⟩ := hE k p _ ha'
    have hββ' : (fun n => σ (β n)) = β' :=
      funext (hG k p a (l : ZMod p) σ β β' ha h_step_37881 hσ' hf hf')
    exact AuxNs3300.of_ring_hom_prime_lem_4 p l hl hσ hβ hf (hββ' ▸ hf')
  have H : AuxNs826 p (subringComplexDef_7 (aux_sym_540 p) l) fun τ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
        MvPolynomial.X (some a) * MvPolynomial.C (zmodComplexDef_15 k p a τ ^ l -
          zmodComplexDef_15 k p ![(l : ZMod p) * a 0, a 1] (aux_sym_10341 l none τ)) :=
    AuxNs826.aux_sym_39 _ fun a ha => AuxNs826.mul h_step_20016
      (fun _ hx _ hy => mem_of_complex_lem_174 hx hy) (mvpoly_lem_126 _)
      (mvpoly_complex_lem_10 (key a ha))
  convert H using 1
  funext τ
  simp only [hmul, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

end AuxNs3019
