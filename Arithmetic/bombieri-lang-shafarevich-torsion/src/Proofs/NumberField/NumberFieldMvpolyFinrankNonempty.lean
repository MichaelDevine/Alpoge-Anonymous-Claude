import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe5
import Proofs.NumberField.NumberFieldMvpolyFinrankDefs5
import Proofs.NumberField.NumberFieldMvpolyFinrankLe14
set_option autoImplicit false

namespace AuxNs4500.aux_sym_22
open AuxNs5267.aux_sym_22
open MvPolynomial Filter aux_sym_10583 AuxNs

theorem aux_sym_10990 (σ : AuxStruct286) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, MvpolyEvalStruct (M := M) aux_decl_372 δ e (n i)) :
    Nonempty (AuxStruct249 σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, b, c⟩ := aux_lem_16705 (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.aux_eq_lem_15725, fun _ _ => Germ.coe_eq⟩ two n hn aux_le_lem_7207 A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, aux_sym_6438, aux_sym_6135, aux_sym_1912, fun x h => a7 x fun P p => h p⟩, κ, aux_sym_10581, aux_sym_6807, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem aux_sym_27 : auxDef_12687 := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : AuxNs6818.AuxNs1847 K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) |
        aux_sym_10453 Height.logHeight (AuxNs283 f.F) δ (1 * (n + 1)) x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    refine ⟨(Finset.range (d + 1)).sup B + 1 + 1, fun K _ _ f l => ?_⟩
    have q : B (Module.finrank ℚ K) ≤ _ := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))
    generalize (Finset.range (d + 1)).sup B = b at q
    refine (Set.encard_le_encard fun x hx => ?_).trans ((hB _ K _ inferInstance f rfl).trans (Nat.cast_le.2 (by omega)))
    replace hx : ((b + 1 + 1 : ℕ) : ℝ) * f.aux_decl_273 x.rep ≤ 1 := hx
    obtain ⟨C, hC⟩ := aux_decl_336 two f x.rep
    refine aux_sym_10453.mono Height.logHeight_nonneg (l := b + 1) (by omega) ⟨((b + 1 : ℕ) + 1) * C, fun n =>
      (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
    rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl
  obtain ⟨M, hM⟩ := aux_decl_771 (k := aux_sym_7787) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    aux_sym_10990 _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      refine hM δ n K f.F f.hom f.aux_sym_5360 a _ _ Height.logHeight_nonneg (fun e L hL => ?_) b
      choose P aux_sym_918 aux_sym_3199 using hL
      refine (aux_decl_70 P aux_sym_918).imp fun C hC x => ?_
      rw [show L (AuxNs5267.aux_sym_22.aux_sym_4751 fun s j => e s (x j)) = _ from funext fun t => (aux_sym_3199 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((sum_le_lem_290 _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => finrank_eq_of_alg_hom_lem_3 (e s) x, Finset.sum_const, Finset.card_fin, ← a, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])⟩

end AuxNs4500.aux_sym_22
