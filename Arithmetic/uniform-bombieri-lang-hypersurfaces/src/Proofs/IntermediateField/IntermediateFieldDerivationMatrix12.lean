import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.Galois.GaloisIntermediateFieldMvpoly
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleNeZero
import Proofs.IntermediateField.IntermediateFieldValuationDerivation51
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq35
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5082.C
open Set aux_sym_9017 AuxNs2186.C
theorem aux_sym_260 {k F M σ τ ι ι' κ κ' : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {E : σ → Derivation k M M}
    {E' : τ → Derivation F M M} {Θ aux_sym_2771 : M} {b : ι → M} {b' : ι' → M} {m : ℕ} {f : κ → M} (ε : κ' → κ) (h : aux_sym_4628 E' F aux_sym_2771 b' m f) (a : ∀ O, aux_sym_10287 F O → ∀ x, aux_sym_6738 E' O m (x * aux_sym_2771 ^ m) 1 → aux_sym_6738 E O m (x * Θ ^ m) 1)
    (c : ∀ O, aux_sym_10287 F O → (∀ i, b i ∈ O) → ∀ i, b' i ∈ O) : aux_sym_4628 E F Θ b m (f ∘ ε) := fun O d j l => ⟨fun π u => by
  have := (h O d (ε j) l).1 π u
  rw [mul_right_comm] at this ⊢
  exact a O d _ this, fun n => a O d _ ((h O d (ε j) l).2 (c O d n))⟩
theorem aux_sym_347 (flt : AuxNs2186.C.cardDef) (aux_sym_7077 : AuxNs2186.C.algHomDef_21) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) (aux_sym_9394 : aux_sym_9017.cardDef_144) : AuxNs2186.C.auxDef_11671 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E aux_sym_403 gen aux_sym_9634 _ μ l F _ _ _ _ aux_sym_8277 _ p _ ⟨aux_sym_7933, v, g, tb, aux_sym_6713, hg⟩ d B hp _ aux_sym_7125
  have aux_sym_6527 := AuxNs5002.C.aux_sym_6527 aux_sym_403 aux_sym_9634
  have tr := AuxNs5002.C.aux_sym_79 aux_sym_403 aux_sym_9634
  have aux_sym_3129 := AuxNs5002.C.aux_sym_3129 aux_sym_403 aux_sym_9634
  have h_step_27279 (w : M) (h : σ → K) : AuxNs5267.aux_sym_2504.J.aux_sym_7980 E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (AuxNs5267.aux_sym_2504.J.aux_sym_7980 D h) := by
    rw [AuxNs5267.aux_sym_2504.J.aux_sym_7980, AuxNs5002.C.det_eq_of_matrix_option_lem_2 _ fun b => (aux_sym_6527 none (h b)).trans (map_zero _), AuxNs5267.aux_sym_2504.J.aux_sym_7980, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun a b => aux_sym_6527 (some a) (h b))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨aux_sym_5389, _, aux_sym_3294⟩ := aux_lem_26887 (F := F) AuxNs5946.aux_sym_7787 aux_sym_8277 aux_sym_9634.fg (GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 le_top aux_sym_9634.fg)
  have aux_sym_6506 (o : Option σ) : g * o.elim 1 v ∈ aux_sym_6930 D μ l := hg _ (by cases o <;> simp)
  have kl (o : Option σ) : derivationDef_50 D l (g * o.elim 1 v) := ((aux_sym_10921 k K aux_sym_403.fg σ z D aux_sym_403).1 μ l).2.2.1 p _ (aux_sym_6506 o)
  suffices s : ∃ (f : Fin (d + 1) → M) (m : ℕ), 0 < m ∧ m ≤ (d + 4) * B ∧ IsTranscendenceBasis F f ∧ aux_sym_4628 E F (y ^ 2)⁻¹ (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) m f by
    obtain ⟨f, m, m0, le, aux_sym_3597, h⟩ := s
    refine ⟨l, _, (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) ∘ (Fintype.equivFin (Option σ)).symm, f, m, m0, le, fun i => Submodule.subset_span ⟨l, le_rfl, _, aux_sym_6506 _, rfl⟩, aux_sym_3597,
      fun O o j q => ⟨(h O o j q).1, fun n => (h O o j q).2 fun i => ?_⟩⟩
    simpa using n (Fintype.equivFin (Option σ) i)
  by_cases ins : ∀ a, algebraMap F M a ∈ range (algebraMap K M)
  · obtain ⟨_, _, _⟩ := aux_sym_10976 (k := k) ins
    obtain ⟨e, be⟩ := aux_sym_357 (aux_lem_2477 (F := F) tb.isAlgebraic (IntermediateField.subset_adjoin F (range v))) (eq_of_option_lem_58 aux_sym_403.tb aux_sym_9634.tb aux_sym_7125)
    obtain ⟨v', e', h_step_55982, q, h⟩ := AuxNs6587.C.ext aux_sym_403.tb be
    have t1 : Algebra.trdeg F M = Cardinal.mk (Option (Fin d)) := aux_sym_7125.trans (by simp)
    obtain ⟨J, D', E', aux_sym_9461, f', g', a, a'⟩ := aux_sym_105 aux_sym_403 aux_sym_9634 aux_sym_6527 tr h_step_27279 aux_sym_7649 rel h_step_55982 e' (q ▸ be) h t1
    have aux_sym_6704 : algebraMap K M J ≠ 0 := (map_ne_zero _).2 aux_sym_9461
    have c0 : g / J ^ l ≠ 0 := div_ne_zero aux_sym_6713 (pow_ne_zero _ aux_sym_9461)
    have h_step_47641 (o : Option (Fin d)) : derivationDef_50 D' l (g / J ^ l * (o.map e).elim 1 v) := fun O o' π u => (a O o' _ _).1 (by
      rw [mul_right_comm, mul_right_comm (g / J ^ l), div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_9461)]
      exact kl _ O (aux_lem_12737 o') π u)
    obtain ⟨aux_sym_4494, mb'⟩ := (aux_sym_10921 F K f'.fg _ _ D' f').2.1 _ (fun o : Option (Fin d) => g / J ^ l * (o.map e).elim 1 v) l aux_sym_7933
    obtain ⟨m, le, m0, u, c, bu, c1, hc⟩ := hp F K f'.fg _ _ D' f' _ l aux_sym_3294 False.elim (Fintype.card_fin d) (fun _ => lt_max_of_lt_left one_pos) aux_sym_4494 ⟨aux_sym_7933, v ∘ e, _, be, c0, by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [mb' h_step_47641 none, mb' h_step_47641 (some i)]⟩
    refine ⟨_, m, m0, le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), (aux_sym_2060 bu.1 c1 ((mul_comm y _ ▸ aux_decl_118 tr aux_sym_9461 : Transcendental K (y * algebraMap K M J)).pow m0) t1).comp_equiv (finSuccEquiv d),
      aux_sym_260 _ ((aux_sym_7077 F K M _ _ D' _ E' f' (aux_sym_6825 gen aux_sym_9461) g' l aux_sym_7933).2 _ _ _ (fun o : Option (Fin d) => c * o.elim 1 u) m m0 (Function.ne_iff.2 ⟨none, mul_ne_zero c0 one_ne_zero⟩) h_step_47641
        fun o => hc _ (by cases o <;> simp)) (fun O o x w => ?_) fun O _ n o => ?_⟩
    · have := (a' O o _ _).2 w
      rwa [mul_assoc, ← mul_pow, mul_pow y, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero 2 aux_sym_6704)] at this
    · refine mem_of_eq_of_mem ?_ (n (o.map e))
      simp only [map_mul, map_div₀, map_pow, mul_pow]
      field_simp
  obtain ⟨t, aux_sym_4826⟩ := not_forall.1 ins
  have tt := aux_sym_10015 gen tr aux_sym_4826
  obtain ⟨e, be⟩ := aux_sym_357 (Y := algebraMap K M ∘ v) (aux_lem_2477 (F := F) (alg_hom_option_lem_2 tb.1 tt aux_sym_9634.tb.cardinalMk_eq_trdeg.ge).isAlgebraic
    (range_subset_iff.2 (Option.forall.2 ⟨IntermediateField.algebraMap_mem _ t, fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)⟩))) aux_sym_7125
  obtain ⟨D', f', -⟩ := (aux_sym_7649 F M aux_sym_5389 _ _ be).1
  obtain ⟨c, c0, hc⟩ := (aux_sym_10921 k M aux_sym_9634.fg _ _ E aux_sym_9634).2.2 F _ _ D' f'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_7933.ne'
  obtain ⟨W, ψ, aux_sym_2052, hψ⟩ := aux_sym_4276 aux_sym_403 gen aux_sym_9634 tr h_step_27279 aux_sym_9394 tb tt aux_sym_6713 l fun o O d n π u => by
    have := (aux_sym_7077 k K M σ z D y E aux_sym_403 gen aux_sym_9634 _ aux_sym_7933).1 _ (kl o) O d n π u
    simpa only [aux_decl_368 aux_sym_7933, Nat.add_sub_cancel] using this
  have aux_sym_4746 : algebraMap K M g ≠ 0 := (map_ne_zero _).2 aux_sym_6713
  obtain ⟨m, m0, le, f, aux_sym_3597, h⟩ := flt d B hp F M aux_sym_5389 _ _ D' f' ((y ^ 2)⁻¹ * c) (fun o => algebraMap K M (g * (o.map e).elim 1 v) * y ^ (l + 1) * ψ) (W + 1) W.succ_pos aux_sym_3294 (Fintype.card_fin _)
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ aux_sym_3129)) c0) (fun o O d π u => by
      simp only [aux_decl_368 W.succ_pos, Nat.add_sub_cancel]
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact (hc O d _ _ _).2 ((hψ O d).2 _ π u)) (by
      convert be using 1
      funext i
      simp only [Option.map, Option.elim, map_mul, map_one, Function.comp]
      field_simp)
  exact ⟨f, m, m0, le, aux_sym_3597, aux_sym_260 id h (fun O o x w => (hc O o _ _ _).1 (by rwa [mul_pow, ← mul_assoc] at w)) fun O o n i => mul_mem (n _) ((hψ O o).1 n)⟩
end AuxNs2186.AuxNs5082.C
