module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4688
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem of_ring_hom_lem_162 {τ τ' K F : Type} [CommRing K] [CommRing F] (φ : K →+* F) (e : τ → τ')
    (he : Function.Injective e) {y : τ' → F} {w : τ → K} (hw : ∀ t, φ (w t) = y (e t)) {x : K} {g : ℕ}
    (h : aux_sym_9536 g w x) : aux_sym_9536 g y (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective he) (by rw [h0, map_zero])
  · rw [aeval_rename]
    have hc : ((fun o : Option τ' => o.elim (φ x) y) ∘ Option.map e) = fun o : Option τ => φ.toIntAlgHom (o.elim x w) := by
      funext o; cases o <;> simp [hw]
    rw [hc, ← comp_aeval_apply, hz, map_zero]

theorem of_alg_hom_finset_lem_3 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {g : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ)
    (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1)))
    (aux_sym_5944 : S.AuxNs3565 g Z h_step_41578 ζ T₀) (δ : S.G.AuxStruct13 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hδ : S.AuxNs3565 g δ o b T) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω)
    (aux_sym_10735 : Fin (S.r + 1) → Ω) (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).AuxNs346 aux_sym_10735) (hxo : aux_sym_10735 h_step_41578 = 1)
    (hyi : AlgebraicIndependent ℚ (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    let y := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
    (∀ l, aux_sym_9536 (G^[4] g) y (i₀ (ζ l))) ∧ (∀ l, aux_sym_9536 (G^[4] g) y (i₁ (b l))) ∧
      (∀ l, aux_sym_9536 (G^[4] g) y (aux_sym_10735 l)) ∧
      ∀ p : MvPolynomial T₀ ℤ, aux_sym_388 g p → aeval (fun s : T₀ => i₀ (ζ s)) p ≠ 0 →
        aux_sym_9536 (G^[4] g) y (aeval (fun s : T₀ => i₀ (ζ s)) p)⁻¹ := by
  intro y
  have hR : AuxNs32.aux_sym_309 G := hT.1.2.1
  have hζ : ∀ l, aux_sym_9536 g y (i₀ (ζ l)) := fun l =>
    of_ring_hom_lem_162 i₀.toRingHom Sum.inl Sum.inl_injective (fun _ => rfl) (aux_sym_5944.2.2.2 l)
  have hb : ∀ l, aux_sym_9536 g y (i₁ (b l)) := fun l =>
    of_ring_hom_lem_162 i₁.toRingHom Sum.inr Sum.inr_injective (fun _ => rfl) (hδ.2.2.2 l)
  have h4 : g ≤ G^[4] g := hG.aux_sym_582 4 g
  refine ⟨fun l => (hζ l).mono h4, fun l => (hb l).mono h4, fun l => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨-, z, -, hPz, hzs⟩ := AuxNs1802.aux_exists_lem_369 S hR hG hS hyi
      (S.G.aux_lem_17408 S.homogeneous (i₀.restrictScalars S.k) aux_sym_5944.2.1)
      (S.G.aux_lem_17408 S.homogeneous (i₁.restrictScalars S.k) hδ.2.1) hζ hb
    obtain ⟨u, -, hu⟩ := hPz.aux_lem_11091 hxh
    have hxl : ∀ m, aux_sym_10735 m = u * z m := fun m => by simpa using congrFun hu m
    have h_step_18726 : z h_step_41578 ≠ 0 := fun h => by simpa [h] using (hxl h_step_41578).symm.trans hxo
    have hu' : u = (z h_step_41578)⁻¹ := eq_inv_of_mul_eq_one_left ((hxl h_step_41578).symm.trans hxo)
    have h1 : 1 ≤ G^[3] g := (Nat.le_add_left 1 g).trans (by have := hG.aux_le_lem_9459 3 g; omega)
    have hd := AuxNs1802.aux_lem_29283 hR hyi z hzs (a := X l) (b := X h_step_41578) ((mvpoly_lem_226 l).mono h1)
      ((mvpoly_lem_226 h_step_41578).mono h1) (by simpa using h_step_18726)
    rw [hxl, hu', inv_mul_eq_div]
    have e : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    rw [e]
    simpa using hd
  · have aux_sym_7803 : 2 ≤ G g := by have := hG.aux_le_lem_2123 g; omega
    have hy : ∀ i, aux_sym_9536 (G g) y (y i) := fun i =>
      ⟨X none - X (some i), sub_ne_zero.2 fun h => by simpa using X_injective h,
        ((mvpoly_lem_226 _).aux_sym_60 (mvpoly_lem_226 _)).mono aux_sym_7803, by simp⟩
    have h_step_47354 : g ≤ G g := (hG.aux_sym_117 g).le
    have aux_sym_8036 : aeval y (rename Sum.inl p) ≠ 0 := by
      rw [aeval_rename]; exact hp0
    have hd := AuxNs1802.aux_lem_29283 hR hyi y hy (a := 1) (b := rename Sum.inl p) (aux_sym_413 _)
      ((hp.rename _).mono h_step_47354) aux_sym_8036
    rw [aeval_rename, map_one, one_div] at hd
    exact hd.mono (hG.aux_sym_3857 (i := 2) (j := 4) (by norm_num) le_rfl)

end AuxNs3019.AuxNs3294.AuxNs4688
