module
public import Proofs.WittVector.WittMvpolyPrime12
public import Foundations.WittVector.WittMvpolyPoly2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

def submodulePrimeDef_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    aux_sym_6310.aux_sym_6440 (AuxNs536 K n ι) where
  F x := (submoduleDef_45 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : AuxNs536 K n ι) ∈ submoduleDef_45 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ submoduleDef_45 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact aux_sym_3570 ha hb

theorem of_witt_prime_lem_7 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : aux_sym_6310.aux_sym_3264 Φ 1 m D) : aux_sym_6310.aux_sym_3264 Φ ((n : ℤ) - 1) m (wittPrimeFinsetDef_7 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : aux_sym_6310.aux_sym_3264 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := aux_sym_6310.aux_sym_3264.aux_sym_8355 h0
  have hs : aux_sym_6310.aux_sym_3264 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.aux_sym_191
  have hneg : aux_sym_6310.aux_sym_3264 Φ 0 m (-1 : WittVector p S) := (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := Φ) (m := m)).aux_sym_191
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).aux_lem_439 (by omega)

theorem aux_lem_30621 : wittPrimeCoeffDef_9 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have h_step_26455 : aux_sym_6310.aux_sym_3264 (submodulePrimeDef_4 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ submoduleDef_45 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := of_witt_prime_lem_7 n h_step_26455
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittPrimeFinsetDef_7 n D).coeff j ∈
      submoduleDef_45 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.aux_sym_191 j (by omega)
    change (-wittPrimeFinsetDef_7 n D).coeff j ∈
      submoduleDef_45 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end aux_sym_5167.aux_sym_10678.AuxNs2322
