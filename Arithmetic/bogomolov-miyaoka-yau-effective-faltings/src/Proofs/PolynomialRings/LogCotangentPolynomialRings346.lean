module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolySum

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1938
variable {G : ℕ → ℕ}

theorem polynomial_rings_prop_lem_346 {τ K : Type} [CommRing K] (y : τ → K) (t : τ) : AlgOfSize 2 y (y t) := by
  have coeff_ne_zero_of_val_lem : (X none - X (some t) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Option.some_ne_none t (X_injective h).symm
  have hb : Bounded2 2 (X none - X (some t) : MvPolynomial (Option τ) ℤ) := (mvpoly_poly_inj_le_lem_8 none).core_arithmetic_prop_lem_12 (mvpoly_poly_inj_le_lem_8 (some t))
  have ha : aeval (fun o : Option τ => o.elim (y t) y) (X none - X (some t) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, aeval_X, aeval_X]
    exact sub_self _
  exact ⟨_, coeff_ne_zero_of_val_lem, hb, ha⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {σ K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (v : σ → K)
    (H : MvPolynomial σ ℤ) : f (aeval v H) = aeval (fun s => f (v s)) H := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ K')]
  rfl

theorem artin_galois_eq_lem_8608 {τ τ' K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {w : τ → K} {y : τ' → K'}
    (j : τ → τ') (hj : Function.Injective j) (hy : ∀ t, y (j t) = f (w t)) {g : ℕ} {x : K}
    (h : AlgOfSize g w x) : AlgOfSize g y (f x) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := h
  have h1 : rename (Option.map j) H ≠ 0 := fun h0 =>
    h_ne_zero_hyp_280 (rename_injective _ (Option.map_injective hj) (h0.trans (map_zero _).symm))
  have e : ((fun o : Option τ' => o.elim (f x) y) ∘ Option.map j) = fun o => f (o.elim x w) := by
    funext o
    cases o
    · rfl
    · exact hy _
  have h2 : aeval (fun o : Option τ' => o.elim (f x) y) (rename (Option.map j) H) = 0 := by
    rw [aeval_rename, e, ← polynomial_rings_eq_of_mvpoly_poly_lem_440, h_step_hyp_24646, map_zero]
  exact ⟨_, h1, h_step_hyp_60686.rename _, h2⟩

theorem polynomial_rings_prop_lem_688 {τ k K : Type} [Field k] [CommRing K] [Algebra k K] (y : τ → K) {θ : k} {g : ℕ}
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (h_step_hyp_38966 : Bounded2 g μ) (h_step_hyp_42264 : aeval (fun _ => θ) μ = 0) :
    AlgOfSize g y (algebraMap k K θ) := by
  have h1 : rename (fun _ : Unit => (none : Option τ)) μ ≠ 0 := fun h0 =>
    hμ0 (rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm))
  have h2 : aeval (fun o : Option τ => o.elim (algebraMap k K θ) y) (rename (fun _ : Unit => (none : Option τ)) μ) = 0 := by
    rw [aeval_rename]
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_440 (algebraMap k K) (fun _ => θ) μ).symm.trans (by rw [h_step_hyp_42264, map_zero])
  exact ⟨_, h1, h_step_hyp_38966.rename _, h2⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 {σ k K : Type} [Field k] [CommRing K] [Algebra k K] (θ : k) (v : σ → K)
    (q : MvPolynomial (Option σ) ℤ) :
    aeval v (aeval (fun o : Option σ => o.elim (C θ) X) q) = aeval (fun o => o.elim (algebraMap k K θ) v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem mono_eq_lem (hG : CoreArithmeticNs3170 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  ArtinGaloisBoundsNs4.combinatorics_graph_le_lem_1586 hG g h

theorem polynomial_rings_le_lem_640 (hG : CoreArithmeticNs3170 G) (c : ℕ) : 3 * c + 4 ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 c]

theorem matrix_linear_prop_of_poly_inj_lem (hG : CoreArithmeticNs3170 G) (g m : ℕ) (hm : m ≤ 2 * g + 1) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G^[3] g := by
  have hgg : g < G g := ArtinGaloisBoundsNs4.artin_galois_le_lem_1256 hG g
  have h_step_hyp_40434 : G g < G (G g) := ArtinGaloisBoundsNs4.artin_galois_le_lem_1256 hG _
  have h1 : 2 ^ (g + 1) + 1 ≤ G g := by
    have h2 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (g + 2) ^ (g + 1) < (g + 2) ^ (g + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h2 : (g + 1) ^ m ≤ G (G g) := by
    have h4 : 2 * g + 1 ≤ G g := by have := polynomial_rings_le_lem_640 hG g; omega
    calc (g + 1) ^ m ≤ (2 * g + 3) ^ (2 * g + 3) :=
          (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (2 * g + 1) := hG.2 _
      _ ≤ G (G g) := hG.1 h4
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G g ^ G (G g) :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
    _ ≤ (G (G g) + 2) ^ (G (G g) + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G g)) := hG.2 _

open Classical in
def mvpolyPolyDef_914 (S : MatrixLinearNs708) : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :=
  Finset.univ.image fun p : Fin S.G.n × Fin (S.r + 1) => S.G.law p.1 p.2

open Classical in
theorem card_le_lem_684 (S : MatrixLinearNs708) (j : Fin S.G.n) (l : Fin (S.r + 1)) : S.G.law j l ∈ mvpolyPolyDef_914 S :=
  Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩

theorem card_le_lem_234 (hG : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hL : S.G.IsMvpolyPolyPropPred236 g θ)
    (hr : S.r + 1 ≤ g) : (mvpolyPolyDef_914 S).card ≤ G^[3] g := by
  classical
  obtain ⟨s, hs, hcard⟩ := mvpoly_poly_card_le_lem_24 (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) g
  have hsub : mvpolyPolyDef_914 S ⊆ s.image fun q => aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    exact Finset.mem_image.2 ⟨q, hs q hq, e⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard.trans (matrix_linear_prop_of_poly_inj_lem hG g _ ?_)))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

theorem mvpoly_poly_card_le_lem (n g : ℕ) : G (G^[n] g) = G^[n + 1] g := (Function.iterate_succ_apply' G n g).symm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_884 (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hL : S.G.IsMvpolyPolyPropPred236 g θ)
    (hr : S.r + 1 ≤ g) (E : ArtinGaloisNs758) [Algebra S.k E.K] (hτ : Fintype.card E.τ ≤ G g) {X₀ Y₀ : Fin (S.r + 1) → E.K}
    (hθ : AlgOfSize g E.y (algebraMap S.k E.K θ)) (hX : ∀ l, AlgOfSize (G^[4] g) E.y (X₀ l))
    (hY : ∀ l, AlgOfSize (G^[4] g) E.y (Y₀ l)) (b b' : Fin (S.r + 1)) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ mvpolyPolyDef_914 S) :
    E.ConvexMeasureNs1988 (G^[8] g) (complex_analytic_eq_lem_98 S θ (mvpolyPolyDef_914 S) X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) ∧
      AlgOfSize (G^[8] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
  classical
  have hA := h_eq_hyp_9320.core_arithmetic_eq_lem_13166
  have h_le_hyp_13138 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => mono_eq_lem hG g h
  have h_le_hyp_7930 : g ≤ G^[4] g := le_trans (by omega) (ArtinGaloisBoundsNs4.artin_galois_le_lem_3310 hG g 4)
  have h_step_hyp_28838 : ∀ d ∈ mvpolyPolyDef_914 S, AlgOfSize (G^[5] g) E.y (aeval (Sum.elim X₀ Y₀) d) := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    rw [← e, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
    have hw : ∀ o, AlgOfSize (G^[4] g) E.y
        ((fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) o) := by
      rintro (_ | (l | l))
      · exact hθ.mono h_le_hyp_7930
      · exact hX l
      · exact hY l
    have := (h_eq_hyp_9320.nat_deg_ne_zero_of_coeff_lem E (G^[4] g) (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)))).1 _
      (aeval (fun o => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) q) hw
      ⟨q, 1, hq.mono h_le_hyp_7930, mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
    rwa [mvpoly_poly_card_le_lem (G := G)] at this
  have hinv : AlgOfSize (G^[6] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
    have := PolynomialRingsNs10.CoreArithmeticNs1630.core_arithmetic_eq_lem_90 hA (h_step_hyp_28838 d₀ hd₀)
    rwa [mvpoly_poly_card_le_lem (G := G)] at this
  have hcard : (mvpolyPolyDef_914 S).card ≤ G^[3] g := card_le_lem_234 hG S hL hr
  have complex_analytic_lt_lem_12 : 3 * G^[3] g + 4 ≤ G^[4] g := by
    have := polynomial_rings_le_lem_640 hG (G^[3] g)
    rwa [mvpoly_poly_card_le_lem (G := G)] at this
  have hg3 : g ≤ G^[3] g := le_trans (by omega) (ArtinGaloisBoundsNs4.artin_galois_le_lem_3310 hG g 3)
  refine ⟨⟨hτ.trans (h_le_hyp_13138 (i := 1) (by omega)), ?_, ?_⟩, hinv.mono (h_le_hyp_13138 (by omega))⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe]
    have := h_le_hyp_13138 (i := 4) (j := 8) (by omega)
    omega
  · rintro (_ | _ | l | (_ | _) | d)
    · exact (h_step_hyp_28838 d₀ hd₀).mono (h_le_hyp_13138 (by omega))
    · exact hθ.mono (h_le_hyp_7930.trans (h_le_hyp_13138 (by omega)))
    · rcases l with l | l
      · exact (hX l).mono (h_le_hyp_13138 (by omega))
      · exact (hY l).mono (h_le_hyp_13138 (by omega))
    · have := PolynomialRingsNs10.CoreArithmeticNs1630.core_arithmetic_eq_lem_90 hA (hY b')
      rw [mvpoly_poly_card_le_lem (G := G)] at this
      exact this.mono (h_le_hyp_13138 (by omega))
    · have := PolynomialRingsNs10.CoreArithmeticNs1630.core_arithmetic_eq_lem_90 hA (hX b)
      rw [mvpoly_poly_card_le_lem (G := G)] at this
      exact this.mono (h_le_hyp_13138 (by omega))
    · have := (hA E (G^[6] g) _ _ ((h_step_hyp_28838 d.1 d.2).mono (h_le_hyp_13138 (by omega))) hinv).2.1
      rw [mvpoly_poly_card_le_lem (G := G)] at this
      simp only [complex_analytic_eq_lem_98, div_eq_mul_inv]
      exact this.mono (h_le_hyp_13138 (by omega))

end PolynomialRingsNs1938
end Corollaries.LogCotangent
