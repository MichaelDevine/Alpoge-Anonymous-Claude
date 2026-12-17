import Proofs.MvPolynomial.MvpolyDetLinearMap2

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private def auxDef_10587 (r m : ℕ) :
    ({v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}ᶜ : Set (aux_sym_384 (auxDef_2553 r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [auxDef_2553] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [auxDef_2553]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, aux_sym_6589⟩ := v
    have h₂ : j ≠ 0 := aux_sym_6589
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem aux_eq_zero_lem_154 (r m : ℕ) :
    ({v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}ᶜ : Set (aux_sym_384 (auxDef_2553 r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (auxDef_10587 r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem aux_eq_zero_lem_985 (r m : ℕ) : AuxNs311 {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0} := by
  intro v aux_sym_6589 u _ hu
  simp only [Set.mem_ofPred_eq] at aux_sym_6589 ⊢
  omega

private theorem aux_lem_32253 {r m : ℕ} {S : Set (aux_sym_384 (auxDef_2553 r (m + 1)))} (hS : AuxNs311 S) {y : aux_sym_384 (auxDef_2553 r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : AuxNs311 (S \ {y}) := by
  intro v aux_sym_6589 u hu₁ hu₂
  refine ⟨hS v aux_sym_6589.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨aux_sym_6589.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact aux_sym_6589.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem eq_zero_of_prime_lem_9 (h_step_31071 : primeDef_93) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : AuxStruct4 K (auxDef_2553 r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ submoduleDef_45 p _ K 1 γ) (hδ : 0 < δ)
    (h_step_36383 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (aux_sym_384 (auxDef_2553 r (m + 1)))) (c : ℝ), AuxNs311 S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → AuxNs3584 (aux_sym_7393 p c Q) S →
      AuxNs3584 (aux_sym_7393 p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_step_55214
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_step_55214
  | succ n ih =>
    intro S c hS hsub hn hc h_step_55214
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have aux_sym_8036 : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr aux_sym_8036)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_step_5434 : ∀ v ∈ S \ {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v aux_sym_6589 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr aux_sym_6589)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have aux_sym_5024 := h_step_31071 p K r m S y Q c γ δ e hS hy0 hγ hδ h_step_36383 he hpk h_step_55214
    have h_step_31628 := Set.ncard_add_ncard_compl S
    have h_step_24709 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_step_49122 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (aux_lem_32253 hS hy0 h_step_5434)
      (fun v aux_sym_6589 => ⟨hsub aux_sym_6589, by rintro rfl; exact hy0 aux_sym_6589⟩) hn' (by omega) aux_sym_5024
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem aux_lem_27652 : auxDef_2245 := by
  intro aux_sym_5406 h_step_31071 p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_step_36383 he hp
  have hstart : AuxNs3584 (aux_sym_7393 p 0 Q) (Set.univ : Set (aux_sym_384 (auxDef_2553 r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [aux_sym_377], by rw [aux_lem_13119]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_step_55214 := eq_zero_of_prime_lem_9 h_step_31071 p K r m Q γ δ e hγ hδ h_step_36383 he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, aux_eq_zero_lem_154]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, aux_sym_8921⟩ :=
    aux_sym_5406 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (aux_eq_zero_lem_985 r m) hγ hδ h_step_36383 he h_step_55214
  rw [aux_eq_zero_lem_154] at aux_sym_8921
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, aux_sym_8921⟩

end aux_sym_5167.aux_sym_9444
