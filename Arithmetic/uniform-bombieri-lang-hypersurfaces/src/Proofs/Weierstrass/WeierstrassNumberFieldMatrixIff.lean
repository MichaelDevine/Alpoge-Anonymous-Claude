module
public import Proofs.NumberField.NumberFieldMatrixDet47
import Proofs.Weierstrass.WeierstrassComplex
import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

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

private lemma complex_iff_of_zmod_lem (p : ℕ) [NeZero p] (τ : ℍ) (v : Fin 2 → ZMod p)
    (m n : ℤ) : aux_sym_728 p v τ - ((m : ℂ) - n * τ) / p ∈ (aux_sym_2315 τ).lattice ↔
      v 0 = m ∧ v 1 = n := by
  have e : aux_sym_728 p v τ - ((m : ℂ) - n * τ) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * (aux_sym_2315 τ).ω₁ +
        (((n - ((v 1).val : ℤ)) : ℤ) : ℂ) * (aux_sym_2315 τ).ω₂) / p := by
    simp only [aux_sym_728, aux_sym_2315]
    push_cast
    ring
  rw [e, zmod_complex_iff_lem]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem zmod_eq_of_weierstrass_prime_lem {W' : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ} (τ : ℍ)
    (p : ℕ) [Fact p.Prime] (hΛ : weierstrassComplexDef_10 W' Λ) (hc : c ≠ 0)
    (h_step_27084 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (aux_sym_2315 τ).lattice, z = c * ω) :
    ∃ e : (Fin 2 → ZMod p) →+ W'.toAffine.Point, weierstrassZmodComplexDef_5 W' p e ∧
      ∀ v, e v = aux_sym_8733 W' Λ (c * aux_sym_728 p v τ) := by
  have hF := aux_sym_6140
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h_step_20161 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : ∀ ω, c * ω ∈ Λ.lattice ↔ ω ∈ (aux_sym_2315 τ).lattice := fun ω ↦
    ⟨fun h ↦ by
      obtain ⟨ω', h_step_22505, e⟩ := (h_step_27084 _).mp h
      rwa [mul_left_cancel₀ hc e],
    fun h ↦ (h_step_27084 _).mpr ⟨ω, h, rfl⟩⟩
  have heq : ∀ a b, a - b ∈ Λ.lattice → aux_sym_8733 W' Λ a = aux_sym_8733 W' Λ b := by
    intro a b h
    rw [← sub_add_cancel a b, add_comm, eq_of_complex_lem_104 hF hΛ,
      (iff_of_complex_lem_109 hF hΛ _).mpr h, add_zero]
  let e : (Fin 2 → ZMod p) →+ W'.toAffine.Point :=
    AddMonoidHom.mk' (fun v ↦ aux_sym_8733 W' Λ (c * aux_sym_728 p v τ)) fun v w ↦ by
      rw [← eq_of_complex_lem_104 hF hΛ]
      apply heq
      rw [← mul_add, ← mul_sub, hmul]
      have hsum : aux_sym_728 p v τ + aux_sym_728 p w τ =
          ((((v 0).val + (w 0).val : ℤ) : ℂ) - (((v 1).val + (w 1).val : ℤ) : ℂ) * τ) / p := by
        simp only [aux_sym_728]
        push_cast
        ring
      rw [hsum, complex_iff_of_zmod_lem]
      simp
  refine ⟨e, ⟨(injective_iff_map_eq_zero e).mpr fun v aux_sym_6589 ↦ ?_, fun T hT ↦ ?_⟩, fun v ↦ rfl⟩
  · have h := (hmul _).mp ((iff_of_complex_lem_109 hF hΛ _).mp aux_sym_6589)
    have h0 := (complex_iff_of_zmod_lem p τ v 0 0).mp (by simpa using h)
    funext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · obtain ⟨z, rfl⟩ := aux_surjective_lem_66 hF hΛ T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← iff_of_complex_lem_109 hF hΛ, ← nsmul_eq_mul]
      change complexDef_458 hF hΛ (p • z) = 0
      rw [map_nsmul]
      exact hT
    obtain ⟨ω, hω, h_step_26269⟩ := (h_step_27084 _).mp hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨![(m : ZMod p), ((-n : ℤ) : ZMod p)], heq _ _ ?_⟩
    have hz' : z = c * (((m : ℂ) - ((-n : ℤ) : ℂ) * τ) / p) := by
      rw [mul_div_assoc', eq_div_iff h_step_20161, mul_comm z, h_step_26269, ← hmn]
      simp only [aux_sym_2315]
      push_cast
      ring
    rw [hz', ← mul_sub, hmul, complex_iff_of_zmod_lem]
    simp

end AuxNs3019.AuxNs273
