module
public import Proofs.ZMod.ZmodDefs
public import Proofs.ZMod.ZmodCardInjective
public import Proofs.ZMod.ZmodEq4

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1641
variable (L : AuxNs1641)

theorem aux_le_lem_5034 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) (ω : aux_sym_1797) :
    |(((L.q₀ : ℤ) * L.small (L.aux_sym_6888 c) (k + 1) ω : ℤ) : ℝ)| ≤ (L.aux_sym_10933 k : ℝ) / L.u := by
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  obtain ⟨B, hB, h_step_17361⟩ : ∃ B : ℕ, (L.q₀ : ℕ) * B * L.u ≤ L.aux_sym_10933 k ∧
      0 ≤ L.small (L.aux_sym_6888 c) (k + 1) ω ∧ L.small (L.aux_sym_6888 c) (k + 1) ω < B := by
    rcases Nat.lt_or_ge (k + 1) L.n with h | h
    · refine ⟨L.aux_sym_10933 (k + 1), ?_, L.aux_le_lem_7787 _ h ω⟩
      simp only [aux_sym_10933, u]
      obtain ⟨t, aux_sym_799, aux_sym_4050⟩ : ∃ t, L.n - (k + 1) - 1 = t ∧ L.n - k - 1 = t + 1 := ⟨_, rfl, by omega⟩
      rw [aux_sym_799, aux_sym_4050]
      calc (L.q₀ : ℕ) * (L.q₀ : ℕ) ^ (L.b + 2 * L.b * t + L.b₀) * (L.q₀ : ℕ) ^ L.b =
            (L.q₀ : ℕ) ^ (1 + (L.b + 2 * L.b * t + L.b₀) + L.b) := by ring
        _ ≤ (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (t + 1) + L.b₀) :=
          Nat.pow_le_pow_right L.q₀.2.pos (by have := L.aux_sym_8662; nlinarith)
    · have aux_sym_11025 : k + 1 = L.n := by omega
      refine ⟨(L.q₀ : ℕ) ^ L.b₁, ?_,    ?_⟩
      · simp only [aux_sym_10933, u]
        have h0 : L.n - k - 1 = 0 :=    by omega
        rw [h0]
        calc (L.q₀ : ℕ) * (L.q₀ : ℕ)    ^ L.b₁ * (L.q₀ : ℕ) ^ L.b = (L.q₀ : ℕ) ^ (1 + L.b₁ + L.b) := by ring
          _ ≤ (L.q₀ : ℕ) ^ (L.b + 2     * L.b * 0 + L.b₀) :=
            Nat.pow_le_pow_right L.q₀.2.pos (by have := L.fld_2715; have := L.aux_sym_8662; nlinarith)
      · rw [aux_sym_11025, L.aux_eq_lem_4023]
        exact_mod_cast L.aux_le_lem_4391 hc     ω
  obtain ⟨hy0, h_step_38771⟩ := h_step_17361
  have hB' : ((L.q₀ : ℕ) : ℝ) * B ≤ (L.aux_sym_10933 k : ℝ) / L.u := by
    rw [le_div_iff₀ hu]; exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ (((L.q₀ : ℤ) * L.small (L.aux_sym_6888 c) (k + 1) ω : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by positivity) hy0
  rw [abs_of_nonneg hnn]
  calc (((L.q₀ : ℤ) * L.small (L.aux_sym_6888 c) (k + 1) ω : ℤ) : ℝ) =
        ((L.q₀ : ℕ) : ℝ) * (L.small (L.aux_sym_6888 c) (k + 1) ω : ℝ) := by push_cast; ring
    _ ≤ ((L.q₀ : ℕ) : ℝ) * B := by gcongr; exact_mod_cast h_step_38771.le
    _ ≤ _ := hB'

theorem aux_le_lem_815 : ∀ d k, L.n - k = d → k ≤ L.n → AuxNs2909 (aux_sym_4713 (L.M k) (L.aux_sym_7269 k)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = L.n := by omega
    subst hk'
    have hM : (L.q₀ : ℕ) ^ L.b₀ = L.M L.n := by simp [M]
    have h := aux_sym_1069.aux_lem_17925 L.aux_lem_3392 (ZMod.ringEquivCongr hM).toEquiv
    convert h using 1
    funext ω
    rw [L.aux_eq_lem_16287]
    apply ZMod.val_injective
    simp only [aux_sym_4713, aux_sym_1850, Int.cast_natCast, RingEquiv.coe_toEquiv, ZMod.ringEquivCongr_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact (ZMod.ringEquivCongr_val hM (L.Z ω)).symm
    · rw [← hM]; exact ZMod.val_lt _
  | succ d ih =>
    intro k hd hk
    have aux_sym_11025 : k < L.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := L.aux_eq_lem_11205 aux_sym_11025
    have h_step_45126 := Indep.aux_sym_4519 hY (L.aux_lem_15121 aux_sym_11025).symm
      (fun x => Equiv.addRight (((x.val / L.s : ℕ) : ZMod (L.M (k + 1)))))
    have hA : AuxNs2909 (fun ω => (((L.X k ω).val : ℕ) : ZMod L.s)) := by
      have h := AuxNs2909.comp (L.aux_lem_26675 aux_sym_11025) (f := ⇑(ZMod.castHom (L.aux_lem_958 k) (ZMod L.s)).toAddMonoidHom)
        (aux_lem_30302 _ (ZMod.ringHom_surjective (ZMod.castHom (L.aux_lem_958 k) (ZMod L.s))))
      convert h using 1
      funext ω
      exact (ZMod.cast_eq_val (L.X k ω)).symm
    have h_step_44914 := h_step_45126.2.symm.mono
      (aux_sym_1069.aux_lem_24822 (L.X k) fun x => ((x.val : ℕ) : ZMod L.s)) (aux_sym_1069.aux_lem_22342 _)
    have hP := aux_sym_3104.2 ⟨hA, h_step_45126.1, h_step_44914⟩
    have hR := aux_sym_1069.aux_lem_17925 (aux_sym_1069.aux_lem_17925 hP (zmodCardDef_2 L.s (L.M (k + 1))))
      (ZMod.ringEquivCongr hMk).symm.toEquiv
    convert hR using 1
    funext ω
    apply (ZMod.ringEquivCongr hMk).injective
    simp only [RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply, zmod_eq_lem_217]
    obtain ⟨B, hB⟩ : ∃ B : ℕ, L.aux_sym_7269 (k + 1) ω = B :=
      ⟨_, (Int.toNat_of_nonneg (L.aux_le_lem_624 (by omega) ω).1).symm⟩
    have e1 : ((L.aux_sym_7269 k ω : ℤ) : ZMod (L.M k)) =
        ((((L.X k ω).val + L.s * B : ℕ) : ℤ) : ZMod (L.M k)) := by
      rw [L.aux_eq_lem_11650 aux_sym_11025 ω, hB]
      simp [aux_sym_1850, ZMod.natCast_zmod_val]
    have hAv : ((((L.X k ω).val : ℕ) : ZMod L.s)).val = (L.X k ω).val % L.s := ZMod.val_natCast L.s _
    have h_step_4577 : (Equiv.addRight (((L.X k ω).val / L.s : ℕ) : ZMod (L.M (k + 1)))
        (aux_sym_4713 (L.M (k + 1)) (L.aux_sym_7269 (k + 1)) ω)).val = (B + (L.X k ω).val / L.s) % L.M (k + 1) := by
      simp only [Equiv.coe_addRight, aux_sym_4713, hB, Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast]
    rw [hAv, h_step_4577]
    erw [RingEquiv.apply_symm_apply]
    simp only [aux_sym_4713]
    rw [e1, map_intCast, Int.cast_natCast, zmod_eq_lem_192]

theorem aux_lem_26744 {k : ℕ} (hk : k ≤ L.n) : AuxNs2909 (aux_sym_4713 (L.M k) (L.aux_sym_7269 k)) := by
  exact L.aux_le_lem_815 _ k rfl hk

theorem aux_eq_lem_1288 {k : ℕ} (hk : k ≤ L.n) : aux_sym_1850 (aux_sym_4713 (L.M k) (L.aux_sym_7269 k)) = L.aux_sym_7269 k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.aux_le_lem_624 hk ω
  simp only [aux_sym_1850, aux_sym_4713]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem aux_le_lem_1702 {k : ℕ} (hk : k ≤ L.n) :
    auxDef_10189 (L.aux_sym_7269 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  exact L.aux_le_lem_654 hk

theorem aux_le_lem_6784 {k : ℕ} (hk : k < L.n) :
    aux_sym_297 (fun ω => L.aux_sym_7269 k ω ≠ aux_sym_1850 (L.X k) ω + (L.s : ℤ) * L.aux_sym_7269 (k + 1) ω) ≤ 1 / (L.u : ℝ) := by
  obtain hY := L.aux_lem_26744 (k := k + 1) (by omega)
  have hV : Indep (aux_sym_4713 (L.M (k + 1)) (L.aux_sym_7269 (k + 1))) (fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) :=
    (L.aux_lem_15121 hk).symm.mono (aux_sym_1069.aux_lem_22342 _)
      (aux_sym_1069.aux_lem_24822 (L.X k) fun x => ((x.val / L.s : ℕ) : ℤ))
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  have aux_sym_7333 : (0 : ℝ) < (L.M (k + 1) : ℕ) := by simp only [M]; exact_mod_cast pow_pos L.q₀.2.pos _
  have aux_sym_7917 : ∀ ω, |((((L.X k ω).val / L.s : ℕ) : ℤ) : ℝ)| ≤ (L.M (k + 1) : ℝ) / L.u := by
    intro ω
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hu]
    have hx : (L.X k ω).val < L.u * L.M (k + 1) := by rw [← L.aux_eq_lem_1090 k]; exact ZMod.val_lt (L.X k ω)
    have hs : L.s = L.u * L.u := by simp only [s, u]; ring
    have hu' : 0 < L.u := by simp only [u]; exact pow_pos L.q₀.2.pos _
    have : (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) := by
      have h1 : (L.X k ω).val / L.s < L.M (k + 1) / L.u + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by rw [hs]; positivity)]
        calc (L.X k ω).val < L.u * L.M (k + 1) := hx
          _ ≤ (L.M (k + 1) / L.u + 1) * L.s := by
            rw [hs]
            have := Nat.lt_div_mul_add (a := L.M (k + 1)) hu'
            nlinarith
      have hdvd : L.u ∣ L.M (k + 1) := by
        simp only [u, M]
        exact Nat.pow_dvd_pow _ (le_trans (le_trans (Nat.le_add_left _ _) L.fld_2715) (Nat.le_add_left _ _))
      have h2 : (L.X k ω).val / L.s ≤ L.M (k + 1) / L.u := by omega
      calc (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) / L.u * L.u := Nat.mul_le_mul_right _ h2
        _ = L.M (k + 1) := Nat.div_mul_cancel hdvd
    exact_mod_cast this
  have h := aux_le_lem_4354 hY hV aux_sym_7917
  rw [show ((L.M (k + 1) : ℝ) / L.u) / ((L.M (k + 1) : ℕ) : ℝ) = 1 / L.u by rw [div_right_comm, div_self aux_sym_7333.ne']] at h
  refine (aux_sym_1069.aux_eq_lem_4678 fun ω => ?_).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, L.aux_sym_7269 (k + 1) ω = B :=
    ⟨_, (Int.toNat_of_nonneg (L.aux_le_lem_624 (by omega) ω).1).symm⟩
  have h_step_2064 : B < L.M (k + 1) := by have := (L.aux_le_lem_624 (k := k + 1) (by omega) ω).2; omega
  have hs0 : 0 < L.s := by simp only [s]; exact pow_pos L.q₀.2.pos _
  have hM1 : 0 < L.M (k + 1) := by simp only [M]; exact pow_pos L.q₀.2.pos _
  have e1 : L.aux_sym_7269 k ω = ((((L.X k ω).val + L.s * B) % L.M k : ℕ) : ℤ) := by
    rw [L.aux_eq_lem_11650 hk ω, hB]
    have : aux_sym_1850 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [aux_sym_1850]; push_cast; ring
    rw [this, Int.cast_natCast, ZMod.val_natCast]
  have e2 : aux_sym_1850 (aux_sym_76 (aux_sym_4713 (L.M (k + 1)) (L.aux_sym_7269 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω =
      (((B + (L.X k ω).val / L.s) % L.M (k + 1) : ℕ) : ℤ) := by
    simp only [aux_sym_1850, aux_sym_76, aux_sym_4713, hB, Int.cast_natCast]
    rw [← Nat.cast_add, ZMod.val_natCast]
  have aux_sym_7858 : aux_sym_1850 (aux_sym_4713 (L.M (k + 1)) (L.aux_sym_7269 (k + 1))) ω = B := by
    rw [L.aux_eq_lem_1288 (by omega)]; exact hB
  have hl : L.aux_sym_7269 k ω ≠ aux_sym_1850 (L.X k) ω + (L.s : ℤ) * L.aux_sym_7269 (k + 1) ω ↔
      L.M k ≤ (L.X k ω).val + L.s * B := by
    rw [e1, hB]
    have h' : aux_sym_1850 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [aux_sym_1850]; push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact aux_iff_lem_646 _ _ (by rw [L.aux_eq_lem_11205 hk]; exact Nat.mul_pos hs0 hM1)
  have hr : aux_sym_1850 (aux_sym_76 (aux_sym_4713 (L.M (k + 1)) (L.aux_sym_7269 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω ≠
      aux_sym_1850 (aux_sym_4713 (L.M (k + 1)) (L.aux_sym_7269 (k + 1))) ω + (((L.X k ω).val / L.s : ℕ) : ℤ) ↔
      L.M (k + 1) ≤ B + (L.X k ω).val / L.s := by
    rw [e2, aux_sym_7858]
    have h' : (B : ℤ) + (((L.X k ω).val / L.s : ℕ) : ℤ) = ((B + (L.X k ω).val / L.s : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact aux_iff_lem_646 _ _ hM1
  refine hl.trans (Iff.trans ?_ hr.symm)
  rw [L.aux_eq_lem_11205 hk]
  exact aux_iff_lem_534 _ _ _ _ hs0

theorem aux_lem_4717 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    AuxNs2909 (aux_sym_4713 (L.aux_sym_10933 k) (L.small (L.aux_sym_6888 c) k)) := by
  have h := (Indep.aux_sym_4519 (L.aux_lem_26675 hk) (L.aux_lem_14304 c hk)
    fun y : ℤ => Equiv.addRight ((((L.q₀ : ℤ) * y : ℤ)) : ZMod (L.aux_sym_10933 k))).1
  convert h using 1
  funext ω
  simp only [aux_sym_4713, Equiv.coe_addRight]
  rw [L.aux_lem_434 _ hk ω]
  simp [aux_sym_1850, ZMod.natCast_zmod_val]

theorem aux_eq_lem_9434 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    aux_sym_1850 (aux_sym_4713 (L.aux_sym_10933 k) (L.small (L.aux_sym_6888 c) k)) = L.small (L.aux_sym_6888 c) k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.aux_le_lem_7787 (L.aux_sym_6888 c) hk ω
  simp only [aux_sym_1850, aux_sym_4713]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem aux_le_lem_1855 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    auxDef_10189 (L.small (L.aux_sym_6888 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  exact L.aux_le_lem_7384 c hk

theorem aux_le_lem_5651 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    aux_sym_297 (fun ω => L.small (L.aux_sym_6888 c) k ω ≠ aux_sym_1850 (L.X k) ω + (L.q₀ : ℤ) * L.small (L.aux_sym_6888 c) (k + 1) ω) ≤
      1 / (L.u : ℝ) := by
  have hind := (L.aux_lem_14304 c hk).mono (aux_sym_1069.aux_lem_22342 _)
    (aux_sym_1069.aux_lem_24822 (L.small (L.aux_sym_6888 c) (k + 1)) fun y : ℤ => (L.q₀ : ℤ) * y)
  have h := aux_le_lem_4354 (L.aux_lem_26675 hk) hind (L.aux_le_lem_5034 hc hk)
  have hN : ((L.aux_sym_10933 k : ℝ) / L.u) / (L.aux_sym_10933 k : ℕ) = 1 / L.u := by
    have : (0 : ℝ) < (L.aux_sym_10933 k : ℕ) := by simp only [aux_sym_10933]; exact_mod_cast pow_pos L.q₀.2.pos _
    field_simp
  rw [hN] at h
  have e : ∀ ω, L.small (L.aux_sym_6888 c) k ω =
      aux_sym_1850 (aux_sym_76 (L.X k) fun ω => (L.q₀ : ℤ) * L.small (L.aux_sym_6888 c) (k + 1) ω) ω := by
    intro ω
    rw [L.aux_lem_434 _ hk ω]
    simp [aux_sym_1850, aux_sym_76, ZMod.natCast_zmod_val]
  simp only [e]
  exact h

end AuxNs1641
end aux_sym_9833
