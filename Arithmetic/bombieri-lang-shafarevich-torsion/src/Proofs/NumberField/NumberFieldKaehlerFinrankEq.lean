module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs108
open _root_.aux_sym_5167.aux_sym_6953.AuxNs4886 _root_.aux_sym_5167.aux_sym_6953.Dual _root_.aux_sym_5167.aux_sym_6953.AuxNs4104 NumberField Module

namespace NumberFieldKaehlerNs

theorem finrank_eq_lem_82 {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (hB : AuxNs1400) {T : Fin g → F} (hT : AuxNs146 L T) : finrank F Ω[F⁄L] = g := by
  obtain ⟨-, hind, aux_sym_2060⟩ := hB L F g T
  obtain ⟨-, -, D, hD⟩ := aux_sym_2060 hT
  have hli : LinearIndependent F fun j => KaehlerDifferential.D L F (T j) := by
    by_contra h
    apply hind.1 hT.1
    rw [aux_sym_198, (exteriorPower.ιMulti F g).map_linearDependent _ h, smul_zero]
  have aux_sym_2720 : ⊤ ≤ Submodule.span F (Set.range fun j => KaehlerDifferential.D L F (T j)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [hD f]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli aux_sym_2720), Fintype.card_fin]

end NumberFieldKaehlerNs

public theorem aux_lem_15864 :
    AuxStruct341 → AuxNs123 → AuxNs279 → ringHomAlgHomCoeffDef_3 → logCoeffDef → auxDef_1886 := by
  intro k hI hD aux_sym_5944 hL c hc K _ A S hS m hm H hH
  have aux_sym_4336 : m.kaehlerAlgHomCoeffDef K A.auxDef_212 =
      aux_sym_198 K (m.coeff : A.auxDef_212) fun j => (m.coord j : _) := rfl
  have hx := ((k.aux_sym_6498 K A.auxDef_212 A.dim).1 m).1
  have hrank : finrank A.auxDef_212 Ω[A.auxDef_212⁄K] = A.dim :=
    NumberFieldKaehlerNs.finrank_eq_lem_82 k.aux_sym_7109 hx
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  suffices h : auxDef_3860 m (smoothMultipliers_2 K (𝓞 K) (m.kaehlerAlgHomCoeffDef K A.auxDef_212)) (H +
      ((A.dim * ((c A.dim (finrank ℚ K) + 7) * c A.dim (finrank ℚ K)) : ℕ) : ℝ) *
        (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)) by
    refine ⟨h, fun 𝒩 hN => ?_⟩
    rwa [k.aux_sym_6453 K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim hrank]
  by_cases h0 : A.dim = 0
  · obtain ⟨ψ, aux_sym_446, hcov, hB⟩ := aux_sym_5944 K A m hm h0
    refine hL K A.auxDef_212 aux_sym_7787 (algebraMap K aux_sym_7787) ψ aux_sym_446 A.dim m 1 H _ one_ne_zero hcov
      (fun c hc s => by simpa using hB c hc s) hH (by simp [h0])
  obtain ⟨_, L, _, W, ι, _, _, G, δ, n, ⟨𝒞⟩, hcard, aux_sym_5417⟩ := hc K A S hS h0
  obtain ⟨F, _, _, ψ, aux_sym_446, hcov, aux_sym_6778⟩ := hI K A m hm h0
  have hdesc := fun s =>
    hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.auxDef_212) _ F ψ s aux_sym_446 hx aux_sym_6778
  have h_step_40507 : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine hL K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ aux_sym_446 A.dim m
    (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _
    (pow_ne_zero _ (mul_ne_zero h_step_40507 (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by simpa [aux_sym_4336, Function.comp_def] using hdesc s c (aux_sym_4336 ▸ hc)) hH ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 𝒞.ne
  have hd : ((discr L).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h_step_40507
  have ha := (le_max_left _ _).trans aux_sym_5417
  have hb := (le_max_right _ _).trans aux_sym_5417
  have hk : ((Fintype.card ι * δ + 6 : ℕ) : ℝ) ≤ c A.dim (finrank ℚ K) + 6 := by
    exact_mod_cast Nat.add_le_add_right hcard 6
  have h1 := mul_le_mul hk ha (Real.log_natCast_nonneg n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul hd (pow_ne_zero _ hn),
    Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  have key := mul_le_mul_of_nonneg_left (add_le_add hb h1) (Nat.cast_nonneg (α := ℝ) A.dim)
  push_cast at key ⊢
  linear_combination key

end aux_sym_5167.aux_sym_6953.AuxNs108
