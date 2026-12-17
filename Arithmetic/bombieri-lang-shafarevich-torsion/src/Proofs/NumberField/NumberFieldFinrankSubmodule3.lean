module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open AuxNs4886 AuxNs4104 NumberField
open scoped nonZeroDivisors

namespace NumberFieldFinrankNs3

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem aux_lem_26445 (O : Set K) : RegularOnInternal L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem aux_lem_3403 {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOnInternal L O ω₁)
    (h₂ : RegularOnInternal L O ω₂) : RegularOnInternal L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem aux_lem_4640 {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOnInternal L O ω) : RegularOnInternal L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

variable [NumberField L]

def submoduleDef_119 (ω : ⋀[K]^g Ω[K⁄L]) : Submodule (𝓞 L) L where
  carrier := smoothMultipliers_2 L (𝓞 L) ω
  zero_mem' := fun O _ _ => by
    rw [map_zero, zero_smul]
    exact aux_lem_26445 _
  add_mem' := fun {c₁ c₂} h₁ h₂ O hO hR => by
    rw [map_add, add_smul]
    exact aux_lem_3403 (h₁ O hO hR) (h₂ O hO hR)
  smul_mem' := fun r {c} h O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact aux_lem_4640 (fun x hx y hy => O.mul_mem hx hy) (hR r) (h O hO hR)

end NumberFieldFinrankNs3

open NumberFieldFinrankNs3 in
public theorem aux_lem_2923 : AuxStruct341 → logCoeffDef := by
  intro k L K F _ _ _ _ _ _ a ψ aux_sym_446 g m n H H' hn hcov hloc hstab hH
  have aux_sym_6924 : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set N := (submoduleDef_119 (L := L) (K := K) (m.kaehlerAlgHomCoeffDef L K)).map (LinearMap.mulLeft (𝓞 L) (n : L))
  have aux_sym_6788 : ∀ y, y ∈ N ↔ ∃ c ∈ smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L K), (n : L) * c = y := fun y =>
    Submodule.mem_map
  obtain ⟨c₀, hc₀, h_step_36896⟩ := k.aux_sym_10266 L K F a ψ aux_sym_446 g m hcov
  have aux_sym_6804 : N ≠ ⊥ := fun h => by
    have : (n : L) * c₀ ∈ N := (aux_sym_6788 _).mpr ⟨c₀, hc₀, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact mul_ne_zero aux_sym_6924 h_step_36896 this
  have hbounds : AuxNs377 a (N : Set L) (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rintro _ hy s
    obtain ⟨c, hc, rfl⟩ := (aux_sym_6788 _).mp hy
    simpa [map_mul, map_natCast] using hloc c hc s
  obtain ⟨I, hI0, hIN, aux_sym_8921⟩ := k.aux_sym_4346 L K F a ψ aux_sym_446 g m N H aux_sym_6804 hbounds hstab
  have hnorm : FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 L)⁰ (n : L)⁻¹ * I) =
      ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by
    rw [map_mul, FractionalIdeal.absNorm_span_singleton,
      show (n : L)⁻¹ = algebraMap ℚ L (n : ℚ)⁻¹ by simp, Algebra.norm_algebraMap, abs_of_nonneg (by positivity),
      inv_pow]
  have h_step_14311 : 0 < FractionalIdeal.absNorm I :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0))
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨FractionalIdeal.spanSingleton _ (n : L)⁻¹ * I, ?_, ?_, ?_⟩
  · intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    have : (0 : ℚ) < ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by positivity
    linarith
  · ext y
    rw [SetLike.mem_coe, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (aux_sym_6788 z).mp (hIN ▸ hz : z ∈ (N : Set L))
      rwa [inv_mul_cancel_left₀ aux_sym_6924]
    · intro hy
      refine ⟨(n : L) * y, ?_, (inv_mul_cancel_left₀ aux_sym_6924 y).symm⟩
      rw [← SetLike.mem_coe, hIN]
      exact (aux_sym_6788 _).mpr ⟨y, hy, rfl⟩
  · have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
    rw [hnorm, Rat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast h_step_14311.ne'), Rat.cast_inv, Rat.cast_pow,
      Real.log_inv, Real.log_pow, Rat.cast_natCast, add_div, neg_div, mul_div_cancel_left₀ _ hd.ne'] at *
    linarith

end aux_sym_5167.aux_sym_6953.AuxNs108
