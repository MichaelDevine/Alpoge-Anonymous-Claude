import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1186Iff160

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 ProjectiveVarieties.E
attribute [local irreducible] mvpolyPolyMvpolyDef ArtinGaloisNs1088 CoreArithmeticNs1462 WittSubspaceNs282 PolynomialRingsNs1076 PolynomialRingsNs280 SchemesCurvesNs588 ArtinGaloisNs82

theorem polynomial_rings_eq_lem_2880 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred1604 := by
  intro o Γ J _ _ t N G hN hG n d m e hn hd hm he
  have K : ArtinGaloisNs206 := o.toPolynomialRingsStruct382.toArtinGaloisNs206
  have y := artinGaloisDef_1050 K hN
  obtain ⟨s, sg⟩ := o.val_fld_536.2 Γ J t N G hN hG
  constructor
  · have a1 := convexMeasureDef_152 K y (Φ := fun a x => x ∈ {x | ArtinGaloisNs1088 (G a) x}) fun Δ σ c x hx => convex_measure_mem_lem_12 K (polynomial_rings_eq_lem_6492 K c y) (S := fun b => {x | ArtinGaloisNs1088 (G (σ b)) x}) (pS K c s) hx
    have a2 := o.val_fld_2000.2.2 Γ (fun _ => Fin 2) (combinatorics_graph_eq_lem_50 K Γ) N e (fun a q => ¬ ((∀ x ∈ {x | ArtinGaloisNs1088 (G a) x}, eval x (q 0 * q 1) = 0) →
      (∀ x ∈ {x | ArtinGaloisNs1088 (G a) x}, eval x (q 0) = 0) ∨ ∀ x ∈ {x | ArtinGaloisNs1088 (G a) x}, eval x (q 1) = 0)) hN he fun Δ σ q c hq => by
        have q0 := PolynomialRingsNs692.polynomial_rings_eq_lem_2434 K (G := q) hq (supp_coeff_eq_lem_16 Δ (0 : Fin 2))
        have witt_subspace_eq_lem_336 := PolynomialRingsNs692.polynomial_rings_eq_lem_2434 K (G := q) hq (supp_coeff_eq_lem_16 Δ (1 : Fin 2))
        have v := fun f hf => PolynomialRingsNs692.matrix_det_eq_lem_252 K (polynomial_rings_eq_lem_6492 K c y) (S := fun b => {x | ArtinGaloisNs1088 (G (σ b)) x}) (pS K c s) (f := f) hf
        exact matrix_linear_not_lem K (IsSubmoduleAbsExistsPred2 K (v _ (polynomial_rings_eq_lem_1164 K q0 witt_subspace_eq_lem_336)) (polynomial_rings_iff_lem_110 K (v _ q0) (v _ witt_subspace_eq_lem_336)))
    exact polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K a1 (matrix_linear_not_lem K a2)) fun a => and_congr Iff.rfl ⟨fun H ⟨q, u, v⟩ => v (H (q 0) (q 1) (u 0) (u 1)),
      fun H p q u v => by_contra fun w => H ⟨![p, q], Fin.forall_fin_two.2 ⟨u, v⟩, w⟩⟩
  have n1 : PolynomialRingsNs1072 Γ fun a => n a + 1 := polynomial_rings_eq_lem_2428 K hn (IsAbelianHeightsLePred24 1)
  have hc : PolynomialRingsNs1072 Γ fun a => N a - (n a + 1) := polynomial_rings_eq_lem_4442 K hN n1
  have hb : PolynomialRingsNs1072 Γ fun a => e a + m a * ((N a - (n a + 1)) * (d a - 1)) := polynomial_rings_eq_lem_2428 K he (polynomial_rings_le_lem_1772 K hm (polynomial_rings_le_lem_1772 K hc (polynomial_rings_eq_lem_4442 K hd (IsAbelianHeightsLePred24 1))))
  have hE : PolynomialRingsNs1072 Γ fun a => e a + m a * (n a + 1) := polynomial_rings_eq_lem_2428 K he (polynomial_rings_le_lem_1772 K hm n1)
  have artinGaloisDef_970 := polynomial_rings_eq_lem_2716 K t hc
  have matrix_linear_le_lem_412 := polynomial_rings_eq_lem_2716 K y hc
  have h_mem_hyp_1832 := mvpolyPolyIdealDef_200 K y artinGaloisDef_970
  have core_arithmetic_eq_lem_5630 := artinGaloisDef_1050 K n1
  have hM := PolynomialRingsNs1754.core_arithmetic_ne_zero_lem_632 K (Γ := Γ) (G := fun a (u : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a))) => mvpolyPolyMvpolyDef (G a) u.1 u.2)
    fun _ σ c _ hu => (PolynomialRingsNs692.polynomialRingsDef_1072 K c (G := fun a => artinGaloisDef_1548 (N a - (n a + 1)) (G a)) (sg _ hc) (PolynomialRingsNs692.derivDef_48 K (J := fun b => J (σ b)) hu :) :)
  have a := o.val_fld_2000.2.2 Γ _ (mvpolyPolyIdealDef_200 K core_arithmetic_eq_lem_5630 h_mem_hyp_1832) N _ (fun a q => (∀ r, (q r).IsHomogeneous (e a + m a * ((N a - (n a + 1)) * (d a - 1))) ∧
      ∀ v : (Fin (N a) × (Fin (N a - (n a + 1)) → J a)) × (Fin (N a - (n a + 1)) → Fin (N a)), ∀ x ∈ {x | ArtinGaloisNs1088 (G a) x},
        x v.1.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, r.2)) * eval x (mvpolyPolyMvpolyDef (G a) v.1.2 v.2) ^ m a =
          x r.2.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, v.1)) * eval x (mvpolyPolyMvpolyDef (G a) r.2.2 v.2) ^ m a) ∧
      ∃ (x : Fin (N a) → ℂ) (u : _) (w : Fin (n a) → Fin (N a) → ℂ), x ∈ {x | ArtinGaloisNs1088 (G a) x} ∧ (∀ b j, ∑ i, eval x (pderiv i (G a j)) * w b i = 0) ∧
        ∀ c : Fin (n a + 1) → ℂ, ∑ i, c i * eval x (q (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (q (i, u))) * w b j = 0) → c = 0)
    hN hb fun Δ σ q c hq => by
      refine matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K c (mvpolyPolyIdealDef_200 K core_arithmetic_eq_lem_5630 h_mem_hyp_1832)) fun Θ τ c' r hr => ?_) (PolynomialRingsNs1186.ex K (polynomial_rings_eq_lem_6492 K c y) (polynomial_rings_eq_lem_6492 K c core_arithmetic_eq_lem_5630) (polynomial_rings_eq_lem_6492 K c (artinGaloisDef_1050 K hn)) (polynomial_rings_eq_lem_6492 K c t)
        (g := fun b => G (σ b)) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K c (G := G) hG) (S := fun b => {x | ArtinGaloisNs1088 (G (σ b)) x}) (pS K c s) (polynomial_rings_eq_lem_6492 K c h_mem_hyp_1832) (h := q) hq)
      have k := computable_eq_lem_48 K c c'
      have p := PolynomialRingsNs1754.core_arithmetic_ne_zero_lem_632 K (Γ := Θ) (G := fun z u => q (τ z) ((r z).1, u)) fun _ _ l _ hu =>
        (PolynomialRingsNs692.polynomialRingsDef_1072 K (computable_eq_lem_48 K c' l) (G := q) hq (coeffDef_30 K (coeffDef_22 K l (polynomial_rings_eq_lem_5398 K hr).1 :) hu :) :)
      exact matrix_linear_eq_lem_6810 K ((o.val_fld_2000.1 Θ _ (polynomial_rings_eq_lem_6492 K k y)).2 (fun _ => Set.univ) (fun z => q (τ z) (r z)) _ (PolynomialRingsNs692.mvpoly_poly_abs_mem_lem_22 K Θ) (PolynomialRingsNs692.polynomialRingsDef_1072 K c' (G := q) hq hr :) (mvpoly_poly_eq_lem_1152 K k hb :)).2.2.1
        (PolynomialRingsNs1186.convexMeasureDef_662 K (polynomial_rings_eq_lem_6492 K k y) (polynomial_rings_eq_lem_6492 K k artinGaloisDef_970) (polynomial_rings_eq_lem_6492 K k matrix_linear_le_lem_412) (S := fun b => {x | ArtinGaloisNs1088 (G (σ (τ b))) x}) (pS K k s) (h := fun z u => q (τ z) ((r z).1, u))
          (M := fun z u => mvpolyPolyMvpolyDef (G (σ (τ z))) u.1 u.2) p (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K k (G := fun a u => mvpolyPolyMvpolyDef (G a) (Prod.fst u) (Prod.snd u)) hM :) (mvpoly_poly_eq_lem_1152 K k hE :) (mvpoly_poly_eq_lem_1152 K k hm :)
          (polynomial_rings_eq_lem_5398 K hr).2)
  have g : ∀ a (h : Fin (N a) × (Fin (N a - (n a + 1)) → J a) → CombinatoricsGraphNs8 (N a) ℂ) u u' κ x, eval x (core_arithmetic_exists_of_log_surj_lem (n a) (m a) (e a) (G a) h u u' κ) = 0 ↔
      x u'.1 ^ (e a + m a * (n a + 1)) * eval x (h u) * eval x (mvpolyPolyMvpolyDef (G a) u'.2 κ) ^ m a =
        x u.1 ^ (e a + m a * (n a + 1)) * eval x (h u') * eval x (mvpolyPolyMvpolyDef (G a) u.2 κ) ^ m a := fun a h u u' κ x => by
    simp only [core_arithmetic_exists_of_log_surj_lem, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
  refine polynomial_rings_eq_lem_78 a fun a => ⟨?_, ?_⟩
  · rintro ⟨h, u, v⟩
    exact ⟨fun r => h r.1 r.2, fun r => (u r.1 r.2).1.totalDegree_le, fun r => ⟨(u r.1 r.2).1, fun w x p =>
      (g a (h r.1) r.2 w.1 w.2 x).1 ((u r.1 r.2).2 w.1 w.2 x p)⟩, v⟩
  · rintro ⟨q, -, u, v⟩
    exact ⟨fun i r => q (i, r), fun i r => ⟨(u (i, r)).1, fun r' κ x p => (g a (fun r => q (i, r)) r r' κ x).2 ((u (i, r)).2 (r', κ) x p)⟩, v⟩
end ProjectiveVarieties.C
