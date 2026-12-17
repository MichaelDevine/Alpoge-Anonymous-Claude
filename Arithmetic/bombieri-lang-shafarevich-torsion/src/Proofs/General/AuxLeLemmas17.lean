module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.MvPolynomial.MvpolyPolyComputable
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open aux_sym_5167.V.aux_sym_7037

theorem aux_le_lem_4096 (g : ℕ) : auxDef_4242 g ≤ (g + 2) ^ 2 := by
  unfold auxDef_4242
  have h := Nat.div_le_self (g * (g + 1)) 2
  nlinarith

theorem aux_le_lem_9136 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g M : ℕ) : auxDef_4242 g ≤ G (g + M) := by
  refine (aux_le_lem_4096 g).trans ((Nat.pow_le_pow_left (by omega : g + 2 ≤ g + M + 2) 2).trans ?_)
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

theorem aux_lem_29778 {𝒞 : Cone} {s s' : ℕ} (hs : s ≤ s') (h : 𝒞.AuxNs597 s) : 𝒞.AuxNs597 s' := by
  obtain ⟨aux_sym_1281, q, hI, hc, h_step_27057, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_step_32307⟩ := h
  have hz : ((s : ℤ)) ≤ s' := by exact_mod_cast hs
  refine ⟨aux_sym_1281, q, hI, hc.trans hs, fun G hG => ⟨(h_step_27057 G hG).1.trans hs, fun a => ((h_step_27057 G hG).2 a).trans hz⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hs, fun k => ⟨((hq y).2.2.2 k).1.trans hs,
      fun a => (((hq y).2.2.2 k).2 a).trans hz⟩⟩, hθ.trans hs, hη.trans hs, hΦ.trans hs, hA.trans hs,
    fun y => (hwt y).trans hs, hk.trans hs, fun f => ⟨(hW f).1.trans hs, fun a => ((hW f).2 a).trans hz⟩,
    fun α => ⟨(hΔ α).1.trans hs, fun a => ((hΔ α).2 a).trans hz⟩,
    fun α i => ⟨(h_step_32307 α i).1.trans hs, fun a => ((h_step_32307 α i).2 a).trans hz⟩⟩

theorem aux_lem_13202 : auxDef_4849 := by
  intro h_step_15399 M₁ M₂ G G' hGG' hL hR h_step_55675 hpres hcone h_step_6366 g hg
  have h_step_48755 : aux_sym_8606 G := hGG'.1
  refine ⟨Nat.mul_pos (hL g hg).1 (hR g).1, fun M hM hdvd => ?_⟩
  have h_step_21305 : auxDef_2144 g M := (hL g hg).2 M hM ((Dvd.intro _ rfl).trans hdvd)
  have hrel : matrixComplexDef_8 g M (G (g + M)) := (hR g).2 M hM ((Dvd.intro_left _ rfl).trans hdvd)
  have h0 : g + M ≤ G (g + M) := (aux_sym_8606.aux_sym_117 h_step_48755 _).le
  have h_step_39017 := h_step_55675 g M (G (g + M)) h_step_21305 h0 hrel
  obtain ⟨P, hP⟩ := hpres g M (G (G (g + M))) h_step_21305 (h0.trans (aux_sym_8606.aux_sym_117 h_step_48755 _).le) h_step_39017
  obtain ⟨T, hT⟩ := hcone g M _ P h_step_21305 hP
  obtain ⟨b, hb, hS⟩ := h_step_6366 g M _ T h_step_21305 hT
  obtain ⟨𝒞, hθ, hsize, hS'⟩ := h_step_15399 g M _ T _ b (G^[5] (g + M)) hT (aux_sym_8606.aux_sym_117 h_step_48755 _).le hS
  have h_step_25901 : 𝒞.AuxNs597 (2 ^ (G^[4] (g + M) + auxDef_4242 g)) := hsize
  have hB : ∀ {i x : ℕ}, x ≤ G^[i] (g + M) → i ≤ 99 → x ≤ G' (g + M) := fun hx hi => hGG'.le hx hi
  have hf : auxDef_4242 g ≤ G^[4] (g + M) := h_step_48755.up (i := 1) (aux_le_lem_9136 h_step_48755 g M) (by norm_num)
  have hsum : G^[4] (g + M) + auxDef_4242 g ≤ G^[5] (g + M) := h_step_48755.aux_sym_266 le_rfl hf
  have aux_sym_5406 : 2 ^ (G^[4] (g + M) + auxDef_4242 g) ≤ G^[6] (g + M) := h_step_48755.aux_sym_1341 hsum
  have hsq : 2 ^ (G^[4] (g + M) + auxDef_4242 g) * 2 ^ (G^[4] (g + M) + auxDef_4242 g) ≤ G^[7] (g + M) :=
    h_step_48755.aux_sym_351 aux_sym_5406 aux_sym_5406
  have hb' : b ≤ G' (g + M) := hB (i := 5) hb (by norm_num)
  have hp : G^[5] (g + M) ≤ G' (g + M) := hB le_rfl (by norm_num)
  have hc := hB hsq (by norm_num)
  refine ⟨𝒞, hθ, aux_lem_29778 (hB aux_sym_5406 (by norm_num)) h_step_25901, ?_⟩
  refine aux_sym_5167.aux_sym_6953.AuxNs3439.aux_lem_31401 (fun _ => ?_) (aux_sym_5167.aux_sym_6953.AuxNs3439.aux_lem_15093 𝒞 g _ b (G' (g + M)) _ _
    hS' (aux_sym_5167.aux_sym_6953.AuxNs3439.aux_lem_10310 h_step_25901) hb' (.inr (.inr (aux_sym_5167.aux_sym_6953.AuxNs3439.aux_lt_lem_1118 (by omega)))))
  unfold aux_sym_5167.aux_sym_6953.AuxNs3439.auxDef_7125
  omega

end aux_sym_5167.aux_sym_6953.AuxNs5683
