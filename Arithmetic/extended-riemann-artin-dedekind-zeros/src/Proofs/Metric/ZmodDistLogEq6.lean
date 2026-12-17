module

public import Proofs.ZMod.ZmodNnrealCard
public import Proofs.General.LogNnreal
public import Proofs.ZMod.ZmodNnrealFinset7
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.ZmodDistNs8

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem sqrt_sum_lem (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sqrt_card_eq_lem_2 (τ : Type) [Fintype τ] {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _α : τ, a ^ 2) = a * Real.sqrt (Fintype.card τ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha, mul_comm]

theorem dist_sqrt_le_of_zmod_lem_3 {w : AuxNs1686} {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {P : τ → aux_sym_2427} {e : ℕ} {D R o ε : ℝ} (N : ℕ) (s : AuxStruct23 w sc h η P (fun _ => 2 ^ e) D R o ε) (hε0 : 0 ≤ ε)
    (hq : Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.AuxNs3805 sc Q ((P α).aux_sym_3831 h η)))
    (J : ∀ α, w.AuxNs3805 sc (2 ^ e) ((P α).aux_sym_3831 h η)) (X : aux_sym_1797 → ∀ _k : τ × Fin N, ZMod (2 ^ e)) (hX : AuxNs2909 X) :
    dist ((ZmodNnrealNs5.zmodDef_175 N s.y).Y X) (w.zmodNnrealDef_11 N J fun k ω => X ω k) ≤
      (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  have aux_sym_4786 : 0 ≤ 2 / sc.T := div_nonneg (by norm_num) (by linarith [sc.aux_sym_5686])
  have h_step_20624 : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)
      (2 / sc.T * Real.sqrt (Fintype.card τ)) := by
    have := aux_sym_7087.aux_decl_151 fun α => (AuxNs819.of_log_nnreal_lem_10 hT hq (hQ α) (s.ζ α) (J α)).2
    rwa [sqrt_card_eq_lem_2 τ aux_sym_4786] at this
  let V : aux_sym_1797 → Fin N → ∀ α : τ, ZMod (2 ^ e) := fun o i α => X o (α, i)
  have hV : AuxNs2909 V :=
    aux_lem_24513 (aux_lem_1225 N (q := fun _ : τ => 2 ^ e)) _
      (aux_lem_24513 (AuxNs207.aux_lem_18682 (ZmodNnrealNs5.zmodDef_237 N τ (2 ^ e))) X hX)
  have h1 : dist ((AuxStruct302.aux_decl_151 fun _ : Fin N => s.y).Y V)
      ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    aux_sym_7087.aux_decl_151 (fun _ : Fin N => s.aux_sym_3679) V hV
  have h2 : dist ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y V)
      ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (2 / sc.T * Real.sqrt (Fintype.card τ)) ^ 2) :=
    aux_sym_7087.aux_decl_151 (fun _ : Fin N => h_step_20624) V hV
  have h3 := AuxNs200.AuxNs1625.ZmodNnrealNs3.of_zmod_nnreal_lem_3 (q := fun _ : τ => 2 ^ e) N J X hX
  rw [sqrt_sum_lem N _ hε0] at h1
  rw [sqrt_sum_lem N _ aux_sym_4786] at h2
  change dist ((AuxStruct302.aux_decl_151 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((AuxStruct302.aux_decl_151 fun _ : Fin N => s.y).Y V)
    ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V)
    ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y V)
  rw [dist_comm ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V)] at ht
  have e' : (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + 2 / sc.T * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e']
  exact ht.trans (add_le_add h1 h2)

end aux_sym_10207.AuxNs259.AuxNs1388.ZmodDistNs8
