import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe13
import Proofs.Valuation.ValuationDerivationRingHom
set_option autoImplicit false

namespace AuxNs2186.AuxNs2093.C
open Set aux_sym_9017.AuxNs572.AuxNs57
open aux_sym_9017 (ht aux_sym_81)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
theorem aux_sym_5709 (lim : aux_sym_9017.AuxNs5132) (hres : aux_sym_9017.AuxNs3175) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) : AuxNs2186.C.submoduleAlgHomDef_3 := by
  intro L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ aux_sym_6786 lo cs f aux_sym_3308 un hw f' 𝒱 I Θ y h F ι _ _ _ x aux_sym_6568 uy aux_sym_517 hF
  obtain ⟨t, aux_sym_4369⟩ : ∃ t : ∀ U : ValuationSubring L, U.ValueGroup, t = ht fun i => (x i : L) := ⟨_, rfl⟩
  have t0 : ∀ U, 0 < t U := fun U => aux_sym_4369 ▸ one_pos.trans_le (le_max_left _ _)
  have aux_sym_4382 : ∀ (U : ValuationSubring L) j, U.valuation (x j : L) ≤ t U ^ 1 := fun U j => by
    rw [pow_one, aux_sym_4369]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ j))
  rw [← aux_sym_4369]
  have aux_sym_2778 : 1 < I.valuation y := by
    have := uy.2.1
    rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (mt inv_eq_zero.2 uy.1))] at this
  have h_step_43669 : Θ ≠ 0 := fun e => aux_sym_517 ((congrArg φ (Subtype.ext ((congrArg (u i * ·) e).trans (mul_zero _)))).trans (map_zero φ))
  refine ⟨fun c d => ⟨⟨⟨aux_sym_81 φ {g | (∀ U ∈ 𝒱, U.valuation g ≤ t U ^ d) ∧ I.valuation g ≤ I.valuation y ^ c * t I ^ d}, ?_⟩, 0,
    ⟨fun U _ => (map_zero _).trans_le zero_le, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩,
    ⟨⟨⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, ((map_one _).trans (by rw [pow_zero, pow_zero, mul_one])).le⟩, map_one φ⟩,
      ⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, (map_one _).trans_le (aux_sym_2778.le.trans_eq (by rw [pow_one, pow_zero, mul_one]))⟩, map_one φ⟩,
      fun j => ⟨x j, ⟨fun U _ => aux_sym_4382 U j, (aux_sym_4382 I j).trans_eq (by rw [pow_zero, one_mul])⟩, rfl⟩⟩, fun c d c' d' => Submodule.mul_le.2 ?_, ?_⟩,
    fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, ⟨fun U m => U.valuation.map_add_le (p.1 U m) (q.1 U m), I.valuation.map_add_le p.2 q.2⟩, map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', o, e⟩ := hF ⟨a, rfl⟩
    have s : ∀ U ∈ insert I 𝒱, U.valuation ((a' : L) * b) ≤ U.valuation (b : L) := fun U m => by
      rw [map_mul]
      exact mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (o U m))
    exact ⟨a' * b, ⟨fun U m => (s U (.inr m)).trans (q.1 U m), (s I (.inl rfl)).trans q.2⟩, by rw [map_mul, e, Algebra.smul_def]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ⟨a * b, ⟨fun U m => (map_mul U.valuation (a : L) b).trans_le ((mul_le_mul' (p.1 U m) (q.1 U m)).trans_eq (pow_add _ _ _).symm),
      (map_mul I.valuation (a : L) b).trans_le ((mul_le_mul' p.2 q.2).trans_eq (by rw [pow_add, pow_add, mul_mul_mul_comm]))⟩, map_mul φ a b⟩
  rintro v P g n r c c' d aux_sym_3336 n0 aux_sym_1009 γ hγ ⟨a, p, aux_sym_10896⟩ ⟨b, q, aux_sym_8738⟩
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_sym_299 (v := v) (fun i e => aux_sym_3336 (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _)))
    γ g (MvPolynomial.aeval v P) (aux_sym_7980 Δ v) aux_sym_517 r
  have aux_sym_4096 : aux_sym_6687 φ (u i * Θ) (φ ⟨_, h⟩) := ⟨h, rfl⟩
  have aux_sym_8370 : aux_sym_6687 φ (b : L) _ := ⟨b.2, aux_sym_8738⟩
  obtain ⟨m, hm, am⟩ := le_of_derivation_mvpoly_lem_3 aux_sym_1466 aux_sym_9394 lim hres ε aux_sym_6786 lo cs f aux_sym_3308 un hw f' (A := g / ∏ i, v i) (g := a) (η := b * Θ) aux_sym_3336 n0 aux_sym_1009 hγ
    (by rw [e1]; exact ⟨a.2, aux_sym_10896⟩) (by rw [e1, ← e2, mul_left_comm]; exact aux_sym_8370.mul aux_sym_4096)
  have aux_sym_5985 := of_ring_hom_lem_132 lo hm aux_sym_4096 aux_sym_517
  rw [mul_div_mul_left _ _ un.1, aux_sym_7858] at aux_sym_5985
  have aux_sym_1400 := aux_sym_6568 I (.inl rfl)
  refine ⟨⟨_, aux_sym_5985.1⟩, ⟨fun U k => ?_, aux_sym_8407 aux_sym_9394 f aux_sym_1400.1 h_step_43669 aux_sym_1400.2 (am I aux_sym_1400.1) (mul_pos (pow_pos (one_pos.trans aux_sym_2778) _) (pow_pos (t0 I) _)).ne'
    (lt_of_le_of_lt p.2 ?_)⟩, aux_sym_5985.2⟩
  · have aux_sym_6170 := aux_sym_6568 U (.inr k)
    exact aux_sym_6691 aux_sym_9394 f aux_sym_6170.1 h_step_43669 aux_sym_6170.2 (am U aux_sym_6170.1) aux_sym_9242 n0 (pow_pos (t0 U) d).ne' ((p.1 U k).trans_eq (pow_mul' _ _ _)) ((q.1 U k).trans_eq (pow_mul' _ _ _))
  · rw [mul_pow, ← pow_mul', ← pow_mul']
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ aux_sym_2778 (Nat.mul_lt_mul_of_pos_left c.lt_succ_self n0)) (pow_pos (t0 I) _)
end AuxNs2186.AuxNs2093.C
