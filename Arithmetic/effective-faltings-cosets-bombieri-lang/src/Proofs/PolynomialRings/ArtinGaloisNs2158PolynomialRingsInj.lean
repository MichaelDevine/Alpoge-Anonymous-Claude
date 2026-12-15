module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2158
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem polynomial_rings_prop_of_inj_lem_38 {τ τ' K F : Type} [CommRing K] [CommRing F] (φ : K →+* F) (e : τ → τ')
    (he : Function.Injective e) {y : τ' → F} {w : τ → K} (hw : ∀ t, φ (w t) = y (e t)) {x : K} {g : ℕ}
    (h : AlgOfSize g w x) : AlgOfSize g y (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective he) (by rw [h0, map_zero])
  · rw [aeval_rename]
    have hc : ((fun o : Option τ' => o.elim (φ x) y) ∘ Option.map e) = fun o : Option τ => φ.toIntAlgHom (o.elim x w) := by
      funext o; cases o <;> simp [hw]
    rw [hc, ← comp_aeval_apply, hz, map_zero]

theorem polynomial_rings_prop_lem_602 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) {g : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ)
    (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1)))
    (IsConvexMeasureExistsPred82 : S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀) (δ : S.G.CoreArithmeticNs62 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hδ : S.PolynomialRingsNs1212 g δ o b T) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω)
    (wittSubspaceDef_1026 : Fin (S.r + 1) → Ω) (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).ConvexMeasureNs74 wittSubspaceDef_1026) (hxo : wittSubspaceDef_1026 h_eq_hyp_7248 = 1)
    (hyi : AlgebraicIndependent ℚ (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    let y := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
    (∀ l, AlgOfSize (G^[4] g) y (i₀ (ζ l))) ∧ (∀ l, AlgOfSize (G^[4] g) y (i₁ (b l))) ∧
      (∀ l, AlgOfSize (G^[4] g) y (wittSubspaceDef_1026 l)) ∧
      ∀ p : MvPolynomial T₀ ℤ, Bounded2 g p → aeval (fun s : T₀ => i₀ (ζ s)) p ≠ 0 →
        AlgOfSize (G^[4] g) y (aeval (fun s : T₀ => i₀ (ζ s)) p)⁻¹ := by
  intro y
  have hR : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  have hζ : ∀ l, AlgOfSize g y (i₀ (ζ l)) := fun l =>
    polynomial_rings_prop_of_inj_lem_38 i₀.toRingHom Sum.inl Sum.inl_injective (fun _ => rfl) (IsConvexMeasureExistsPred82.2.2.2 l)
  have hb : ∀ l, AlgOfSize g y (i₁ (b l)) := fun l =>
    polynomial_rings_prop_of_inj_lem_38 i₁.toRingHom Sum.inr Sum.inr_injective (fun _ => rfl) (hδ.2.2.2 l)
  have h4 : g ≤ G^[4] g := hG.core_arithmetic_le_lem_262 4 g
  refine ⟨fun l => (hζ l).mono h4, fun l => (hb l).mono h4, fun l => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨-, z, -, hPz, hzs⟩ := MatrixLinearNs708.polynomial_rings_exists_lem_542 S hR hG hS hyi
      (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (i₀.restrictScalars S.k) IsConvexMeasureExistsPred82.2.1)
      (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (i₁.restrictScalars S.k) hδ.2.1) hζ hb
    obtain ⟨u, -, hu⟩ := hPz.artin_galois_ne_zero_lem_280 hxh
    have hxl : ∀ m, wittSubspaceDef_1026 m = u * z m := fun m => by simpa using congrFun hu m
    have h_step_hyp_21172 : z h_eq_hyp_7248 ≠ 0 := fun h => by simpa [h] using (hxl h_eq_hyp_7248).symm.trans hxo
    have hu' : u = (z h_eq_hyp_7248)⁻¹ := eq_inv_of_mul_eq_one_left ((hxl h_eq_hyp_7248).symm.trans hxo)
    have h1 : 1 ≤ G^[3] g := (Nat.le_add_left 1 g).trans (by have := hG.artin_galois_le_lem_3310 3 g; omega)
    have hd := MatrixLinearNs708.artin_galois_prop_lem_2760 hR hyi z hzs (a := X l) (b := X h_eq_hyp_7248) ((mvpoly_poly_inj_le_lem_8 l).mono h1)
      ((mvpoly_poly_inj_le_lem_8 h_eq_hyp_7248).mono h1) (by simpa using h_step_hyp_21172)
    rw [hxl, hu', inv_mul_eq_div]
    have e : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    rw [e]
    simpa using hd
  · have val_fld_4718 : 2 ≤ G g := by have := hG.witt_subspace_le_lem_236 g; omega
    have hy : ∀ i, AlgOfSize (G g) y (y i) := fun i =>
      ⟨X none - X (some i), sub_ne_zero.2 fun h => by simpa using X_injective h,
        ((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_inj_le_lem_8 _)).mono val_fld_4718, by simp⟩
    have h_le_hyp_13138 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
    have coeff_ne_zero_of_val_lem : aeval y (rename Sum.inl p) ≠ 0 := by
      rw [aeval_rename]; exact hp0
    have hd := MatrixLinearNs708.artin_galois_prop_lem_2760 hR hyi y hy (a := 1) (b := rename Sum.inl p) (mvpoly_poly_eq_lem_34 _)
      ((hp.rename _).mono h_le_hyp_13138) coeff_ne_zero_of_val_lem
    rw [aeval_rename, map_one, one_div] at hd
    exact hd.mono (hG.core_arithmetic_le_lem_2330 (i := 2) (j := 4) (by norm_num) le_rfl)

end Corollaries.LogCotangent.ArtinGaloisNs2158
