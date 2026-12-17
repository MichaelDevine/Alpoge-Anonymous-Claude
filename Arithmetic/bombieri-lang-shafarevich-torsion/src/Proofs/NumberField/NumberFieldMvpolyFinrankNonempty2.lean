import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.NumberField.NumberFieldMvpolyPoly11
set_option autoImplicit false

namespace AuxNs5267.aux_sym_22
open MvPolynomial Filter aux_sym_10583 AuxNs

theorem aux_sym_10990 (σ : AuxStruct286) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, MvpolyEvalStruct aux_sym_7787 M δ e (n i)) :
    Nonempty (AuxStruct249 σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, b, c⟩ := AuxNs375.aux_sym_10990 (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.aux_eq_lem_15725, fun _ _ => Germ.coe_eq⟩ two n hn A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, aux_sym_6438, aux_sym_6135, aux_sym_1912, fun x h => a7 x fun P p => h p⟩, κ, aux_sym_10581, aux_sym_6807, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem aux_sym_27 : auxDef_12687 := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : AuxNs6818.AuxNs1847 K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | f.AuxStruct28 x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    exact ⟨(Finset.range (d + 1)).sup B, fun K _ _ f l => (hB _ K _ inferInstance f rfl).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))))⟩
  obtain ⟨M, hM⟩ := aux_decl_771 (k := aux_sym_7787) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    aux_sym_10990 _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      exact hM δ n K f.F f.hom f.aux_sym_5360 a b)⟩

end AuxNs5267.aux_sym_22
