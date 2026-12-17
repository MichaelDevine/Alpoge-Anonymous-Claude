module
public import Proofs.General.AuxDefs20
public import Proofs.Scheme.SchemeRingHomAlgHom3
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open NumberField AuxNs4886

private theorem of_ring_hom_lem_113 (h : AuxNs2730) {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
    [Algebra aux_sym_7787 F] {a : L →+* aux_sym_7787} {ψ : K →+* F} (hψ : AuxNs3603 a ψ) {g : ℕ} {φ : K} {x : Fin g → K} {O : Set K}
    {O' : Set F} (le : ∀ y ∈ O, ψ y ∈ O') (r : RegularOnInternal L O (aux_sym_198 L φ x)) :
    RegularOnInternal aux_sym_7787 O' (aux_sym_198 aux_sym_7787 (ψ φ) (ψ ∘ x)) := by
  obtain ⟨n, b, f, hb, e⟩ := r
  refine ⟨n, ψ ∘ b, fun j => ψ ∘ f j, fun j => ⟨le _ (hb j).1, fun i => le _ ((hb j).2 i)⟩, ?_⟩
  have := (h L K aux_sym_7787 F a ψ g (n + 1) (Fin.cons (-φ) b) (Fin.cons x f) hψ.1).1 (by
    simpa [Fin.sum_univ_succ, aux_sym_198, neg_add_eq_zero] using e)
  simpa [Fin.sum_univ_succ, aux_sym_198, neg_add_eq_zero] using this

public theorem aux_lem_33450 : auxDef_12878 := by
  intro K₀ hP hQ hG hN hM K _ A m hm
  obtain ⟨F, _, _, ψ, G, hψ, aux_sym_5928, inv, comp⟩ := hG K A m hm
  refine ⟨F, _, _, ψ, hψ, aux_sym_5928, fun 𝒩 h c hc s => ?_⟩
  obtain ⟨w, hw⟩ := (K₀.aux_sym_9273 K (algebraMap K aux_sym_7787)).2.1 s
  have h_step_27512 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap aux_sym_7787 F (algebraMap K aux_sym_7787 d) := RingHom.congr_fun hψ.1
  have key : ∀ (v : Valuation F ℝ≥0) t z, valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 (ψ m.coeff) fun j => ψ (m.coord j)) t →
      (∀ y ∈ 𝒩.aux_sym_5398 z, v (ψ y) ≤ 1) → s.v (algebraMap K aux_sym_7787 c) * t ≤ 1 := by
    rintro v _ z ⟨aux_sym_6589, T, χ, hT, e, rfl⟩ le
    refine (hN F s _ (ψ (algebraMap K _ c * m.coeff)) (ψ ∘ fun j => m.coord j)).1 v _
      ⟨aux_sym_6589, T, ψ (algebraMap K _ c) * χ, hT, ?_, by rw [map_mul, h_step_27512, aux_sym_6589.const]⟩
      (of_ring_hom_lem_113 K₀.aux_sym_2426 hψ le (by simpa [aux_sym_198, AuxNs1953.kaehlerAlgHomCoeffDef, mul_smul] using hc z))
    simp only [aux_sym_198, map_mul, mul_smul, Function.comp] at e ⊢
    rw [e]
  obtain h | h := h
  · obtain ⟨z, O, k, φ, k₀, hz, hO, aux_sym_1303, mul, fix⟩ := hP K A 𝒩 w s.p s.prime.pos h
    obtain ⟨T, hT⟩ := AuxNs6285.aux_lem_26967 K _ _ w O _ m.isTranscendenceBasis hO aux_sym_1303
    obtain ⟨ν, v, j, hν, j₀, aux_sym_5201, aux_sym_6589, fr, cut⟩ := hQ K _ F _ ψ hψ _ s w O T φ hw hT
      (((K₀.aux_sym_7109 K _ _ _).2.2 ((K₀.aux_sym_6498 K _ _).1 m).1).2.1 T hT.indep) fix
    obtain ⟨χ, e, -⟩ := ((K₀.aux_sym_7109 aux_sym_7787 F _ _).2.2 fr.basis).1 (aux_sym_198 aux_sym_7787 (ψ m.coeff) fun j => ψ (m.coord j))
    have aux_sym_9569 : ∀ i : ℕ, G.pt (ν ^ i) = s.p ^ (k * i) • G.pt (AlgHom.id aux_sym_7787 F) := fun i => by
      induction i with
      | zero => exact (one_smul ℕ _).symm
      | succ i ih =>
        rw [pow_succ, show ν ^ i * ν = (ν ^ i).comp ν from rfl, ← G.map_pt, comp _ φ ν mul hν, map_nsmul, G.map_pt,
          AlgHom.comp_id, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm]
    obtain ⟨n, n₀, hn⟩ := (hN F s _ _ _).2 aux_sym_5928
    have fin : valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) < ⊤ := lt_top_iff_ne_top.2 fun q => by
      simpa [q, n₀.ne'] using hn s
    refine (mul_le_mul_right (hM F G s _ _ _ _ _ v _ inv fin (Nat.mul_pos k₀ j₀) (aux_sym_9569 j) aux_sym_5201 ⟨aux_sym_6589, _, χ, fr, e, rfl⟩) _).trans ?_
    exact_mod_cast key v _ z ⟨aux_sym_6589, _, χ, fr, e, rfl⟩ fun y hy => (cut y).1 (by rwa [hz] at hy)
  · simp only [valuationEnnrealNnrealDef, ENNReal.mul_iSup]
    refine iSup₂_le fun v t => iSup_le fun ht => ?_
    have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
    obtain ⟨z, hz⟩ := aux_lem_7454 K (𝓞 K) ⊥ A 𝒩 h (v.comap ψ).valuationSubring fun r => by
      rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, h_step_27512, ht.1.const, hw]
      exact w.valuation_le_one r
    exact_mod_cast key v t z ht fun y hy => hz hy

end aux_sym_5167.aux_sym_6953.AuxNs4104
