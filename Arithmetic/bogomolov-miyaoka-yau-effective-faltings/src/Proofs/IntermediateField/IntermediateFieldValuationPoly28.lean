import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_25944 : auxDef_10057 := by
  intro hC hP hG hA hK h_step_24630 aux_sym_5944 L Ω F _ _ _ _ _ _ b S V hb hV f β a hf hβ a0
  have k := hK L Ω F b S V hb hV
  have ch := h_step_24630 L Ω F b S V hb hV f hf
  let φ : F → ℤ := fun u => ∑ᶠ (x) (_ : V.aux_sym_995 b f β x), x.aux_sym_61 u - ∑ᶠ (β') (_ : V.AuxNs6868 Ω f β β'), V.aux_sym_120 Ω β' u
  have mul : ∀ u u', u ≠ 0 → u' ≠ 0 → φ (u * u') = φ u + φ u' := fun u u' h h' => by
    simp only [φ, aux_lem_11892 hC _ h h', k.aux_sym_7718 _ u u' h h']
    rw [sum_eq_lem_128 (V.AuxNs6868 Ω f β) ((ch.fin β).subset fun _ h => h.1) ((ch.fin β).subset fun _ h => h.1)]
    ring
  have int : ∀ u ∈ V.A Ω f, (∀ i, V.v i u = 1) → φ u = 0 := fun u hu h => by
    simp only [φ, aux_sym_5944 L Ω F b S V hb hV f β hf hβ u hu h, fun γ => k.aux_sym_7887 γ u 1 (by simp [h]), one_smul, sub_self]
  have ne : ∀ u, (∀ i, V.v i u = 1) → u ≠ 0 := fun u h h0 => by simpa [h0] using h β.1
  have unit : ∀ u, (∀ i, V.v i u = 1) → φ u = 0 := fun u h => by
    obtain ⟨p, p1, p2, -⟩ := ch.clear u
    have h1 : ∀ i, V.v i (aeval f p) = 1 := fun i => ((hG L Ω F b hb _ f (ch.aux_sym_3533 i)).1 p).trans p1
    have h2 : ∀ i, V.v i (aeval f p * u) = 1 := fun i => by rw [map_mul, h1, h, one_mul]
    have h3 := mul _ _ (ne _ h1) (ne _ h)
    rw [int _ ⟨p2, fun i => (h2 i).le⟩ h2, int _ ⟨fun x hx => ?_, fun i => (h1 i).le⟩ h1] at h3
    · omega
    · rw [aeval_eq_sum_range]
      exact x.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 _) (x.aux_lem_14900 hC hx n)
  have aux_sym_9569 : ∀ u, u ≠ 0 → ∀ n : ℕ, φ (u ^ n) = n * φ u := fun u h n => by
    induction n with
    | zero => simpa using unit 1 (by simp)
    | succ n ih => rw [pow_succ, mul _ _ (pow_ne_zero _ h) h, ih]; push_cast; ring
  have := hb.closed
  have aux_sym_3308 : ∀ m : ℕ, ((m + 1 : ℕ) : ℤ) ∣ φ a := fun m => by
    have : ∀ i, ∃ c : Ω, V.v i a = b c ^ (m + 1) := fun i => by
      obtain ⟨c, hc⟩ := (k.fld_1013 i).2 a
      obtain ⟨e, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c m.succ_pos
      exact ⟨e, by rw [hc, map_pow]⟩
    choose c hc using this
    have pos : ∀ i, 0 < b (c i) := fun i => pos_iff_ne_zero.2 fun h => a0 (by simpa [h] using hc i)
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => b (c i)) ⟨β.1, Finset.mem_univ _⟩
    obtain ⟨u, hu⟩ := hA L Ω F b hb S.ι V.v hV.inj k.fld_1013 (fun i => algebraMap Ω F (c i)) _ (pos j)
    have h1 : ∀ i, V.v i u = b (c i) := fun i =>
      (Valuation.map_eq_of_sub_lt _ (by
        rw [hV.ext]; exact (hu i).trans_le (hj i (Finset.mem_univ i)))).trans (hV.ext _ _)
    have u0 : u ≠ 0 := fun h => (pos j).ne (by simpa [h] using h1 j)
    have h2 := mul (a / u ^ (m + 1)) _ (div_ne_zero a0 (pow_ne_zero _ u0)) (pow_ne_zero (m + 1) u0)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ u0), unit (a / _) fun i => by
      rw [map_div₀, map_pow, h1, hc, div_self (pow_ne_zero _ (pos i).ne')], aux_sym_9569 u u0, zero_add] at h2
    exact ⟨_, h2⟩
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (aux_sym_3308 (φ a).natAbs) (Nat.lt_succ_self _))

end aux_sym_5167.AuxNs6291.AuxNs6813
