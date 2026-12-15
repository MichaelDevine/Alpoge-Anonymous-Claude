module
public import Proofs.PolynomialRings.CorollariesMvpolyPolyEqPart5
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart47
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart3
public import Proofs.CoreArithmetic.CorollariesNormEq120Part2

@[expose] public section
namespace Corollaries

open UpperHalfPlane

private lemma zmod_eq_lem_588 (p : ℕ) [NeZero p] (n : ℕ) :
    zmodDef_408 p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma zmod_ne_zero_of_prime_lem_28 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm

private lemma polynomial_rings_ne_zero_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : ![a 0, u * a 1] ≠ 0 := by
  intro h
  apply ha
  have h0 : a 0 = 0 := by simpa using congrFun h 0
  have h1 : a 1 = 0 := by simpa [hu] using congrFun h 1
  funext i
  fin_cases i <;> simp [h0, h1]

theorem mvpoly_poly_ne_zero_of_prime_prod_lem (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2)
    (hG : IsPrimeZmodNeZeroPred2) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    PolynomialRingsNs242 p (polynomialRingsDef_608 (matrixZmodPrimeDef p) l) fun τ =>
      ∏ b : Fin l, (MvPolynomial.X none -
        ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodDef_274 k p
            (((matrixAbsDef_12 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a) (mvpolyPolyAbsDef_84 l (some b) τ))) -
        (MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (zmodDef_274 k p ((l : ZMod p) • a) τ)) := by
  classical
  have hu : (l : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_lem_28 hl combinatorics_graph_ne_zero_lem_98
  obtain ⟨e, he⟩ := zmod_eq_of_prime_lem_32 hW k p l hl combinatorics_graph_ne_zero_lem_98
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_of_prime_coprime_lem p l
    ((Nat.coprime_primes hl Fact.out).mpr combinatorics_graph_ne_zero_lem_98)
  have hσ' : σ (zmodDef_408 p) = zmodDef_408 p ^ (l : ZMod p).val := by
    rw [hσ, zmod_eq_lem_588, zmod_eq_lem_588, ZMod.natCast_zmod_val]
  have hex : ∀ a : Fin 2 → ZMod p, ∃ β : ℕ → ℂ, a ≠ 0 → (∀ n, β n ∈ matrixZmodPrimeDef p) ∧
      PolynomialRingsNs2194 p p (zmodDef_274 k p ![a 0, (l : ZMod p) * a 1]) β := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨β, hβ, h_le_hyp_5088⟩ := hE k p _ (polynomial_rings_ne_zero_of_prime_zmod_lem hu ha)
      exact ⟨β, fun _ => ⟨hβ, h_le_hyp_5088⟩⟩
  choose c hc using hex
  have val_fld_1682 : 1 ≤ l := hl.one_lt.le
  have hA : p + (l - 1) * p = l * p := by
    have hl' : l = l - 1 + 1 := by omega
    conv_rhs => rw [hl']
    ring
  let c' : (Fin 2 → ZMod p) → ℕ → ℂ := fun a n =>
    if (l - 1) * p ≤ n then c a (n - (l - 1) * p) else 0
  have hc' : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      ∀ n, c' a n ∈ matrixZmodPrimeDef p := by
    intro a ha n
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [c']
    split_ifs
    · exact (hc a ha').1 _
    · exact (matrixZmodPrimeDef p).zero_mem
  have hF : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      PolynomialRingsNs2194 p (l * p) (zmodDef_274 k p ![a 0, (l : ZMod p) * a 1]) (c' a) := by
    intro a ha
    have h := ((hc a (Finset.mem_filter.mp ha).2).2).core_arithmetic_le_lem_1104 ((l - 1) * p)
    rwa [hA] at h
  have hH : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      PolynomialRingsNs2194 p (l * p) (zmodDef_274 k p ((l : ZMod p) • a))
      fun n => σ (c' a n) := by
    intro a ha
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    obtain ⟨β, -, h_le_hyp_5088⟩ := hE k p ((l : ZMod p) • a) (smul_ne_zero hu ha')
    have abelianHeightsDef_556 : ![(l : ZMod p) * ![a 0, (l : ZMod p) * a 1] 0, ![a 0, (l : ZMod p) * a 1] 1] =
        (l : ZMod p) • a := by
      funext i
      fin_cases i <;> simp
    have h_step_hyp_49662 := hG k p ![a 0, (l : ZMod p) * a 1] (l : ZMod p) σ (c a) β
      (polynomial_rings_ne_zero_of_prime_zmod_lem hu ha') hu hσ' (hc a ha').2 (by rw [abelianHeightsDef_556]; exact h_le_hyp_5088)
    have h0 : PolynomialRingsNs2194 p p (zmodDef_274 k p ((l : ZMod p) • a)) fun n => σ (c a n) := by
      simp only [h_step_hyp_49662]
      exact h_le_hyp_5088
    have h := h0.core_arithmetic_le_lem_1104 ((l - 1) * p)
    rw [hA] at h
    convert h using 2 with n
    simp only [c']
    split_ifs <;> simp
  have key := mvpoly_poly_mem_of_prime_prod_lem p l hl hσ _ hc' hF hH
  convert key using 3 with τ
  refine Fintype.prod_equiv e _ _ fun b => ?_
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun a _ => ?_)
  simp only [zmodDef_274, he]

end Corollaries
