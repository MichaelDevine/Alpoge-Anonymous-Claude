module
public import Proofs.ArtinGalois.ArtinGaloisNs594PolynomialRingsMvpoly
public import Proofs.PolynomialRings.ArtinGaloisNs594TotDegLe
public import Proofs.ArtinGalois.ArtinGaloisNs594ArtinGaloisEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace ArtinGaloisNs594
open MvPolynomial Arithmetic2.V.EffectiveForm

def fourCycleEndpoints (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g

theorem polynomial_rings_le_lem_368 {G G' : ℕ → ℕ} (h : CoreArithmeticNs78 1 G G') (g : ℕ) :
    (fourCycleEndpoints G g + 1) ^ g ≤ G' g ∧ G (fourCycleEndpoints G g) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_step_hyp_16020, h_eq_hyp_32, -⟩ := core_arithmetic_eq_lem_4820 G h.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : 1 ≤ G^[1] g := by have := hlt g; simp only [Function.iterate_one]; omega
  have a1 : g + 1 ≤ G^[2] g := (h_step_hyp_16020 1 g g 1 (up h0 (by omega)) h1).1
  have a2 : (g + 1) * (g + 1) ≤ G^[3] g := (h_step_hyp_16020 2 g _ _ a1 a1).2.1
  have a3 : g + (g + 1) * (g + 1) ≤ G^[4] g := (h_step_hyp_16020 3 g _ _ (up h0 (by omega)) a2).1
  have polynomial_rings_le_lem_1128 : g + (g + 1) * (g + 1) + 1 ≤ G^[5] g := (h_step_hyp_16020 4 g _ _ a3 (up h1 (by omega))).1
  have polynomial_rings_le_lem_1056 : G^[20] (g + (g + 1) * (g + 1) + 1) ≤ G^[25] g := by
    calc _ ≤ G^[20] (G^[5] g) := hmono 20 20 _ _ le_rfl polynomial_rings_le_lem_1128
      _ = G^[25] g := by rw [← Function.iterate_add_apply]
  have mvpoly_poly_eq_lem_1986 : g + g ≤ G^[1] g := (h_step_hyp_16020 0 g g g h0 h0).1
  have polynomial_rings_eq_lem_4406 : G (g + g) ≤ G^[2] g := (h_step_hyp_16020 1 g (g + g) (g + g) mvpoly_poly_eq_lem_1986 mvpoly_poly_eq_lem_1986).2.2.2.2.2
  have c1 : fourCycleEndpoints G g ≤ G^[28] g := by
    have s1 := (h_step_hyp_16020 25 g _ _ polynomial_rings_le_lem_1056 (up polynomial_rings_eq_lem_4406 (by omega))).1
    have s2 := (h_step_hyp_16020 26 g _ _ s1 (up h0 (by omega))).1
    exact (h_step_hyp_16020 27 g _ _ s2 (up h0 (by omega))).1
  have c2 : fourCycleEndpoints G g + 1 ≤ G^[29] g := (h_step_hyp_16020 28 g _ _ c1 (up h1 (by omega))).1
  have matrix_linear_eq_lem_12938 : (fourCycleEndpoints G g + 1) ^ g ≤ G^[30] g := (h_step_hyp_16020 29 g _ _ c2 (up h0 (by omega))).2.2.1
  have combinatoricsGraphDef_634 : G (fourCycleEndpoints G g) ≤ G^[29] g := (h_step_hyp_16020 28 g _ _ c1 c1).2.2.2.2.2
  have hj : G^[30] g ≤ G' g := by
    have h_le_hyp_10858 : 30 ≤ G^[99] g := le_trans (by norm_num) ((h_eq_hyp_32 g).trans (hmono 3 99 g g (by norm_num) le_rfl))
    have h_le_hyp_9586 := h.2 g
    simp only [Function.iterate_one, jump] at h_le_hyp_9586
    exact (hmono 30 (G^[99] g) g g h_le_hyp_10858 le_rfl).trans h_le_hyp_9586
  exact ⟨matrix_linear_eq_lem_12938.trans hj, combinatoricsGraphDef_634.trans ((hmono 29 30 g g (by omega) le_rfl).trans hj)⟩

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hs.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_52 {E T : Type} [Field E] [CharZero E] [Fintype T] {H : MvPolynomial T E} (hH : H ≠ 0)
    {D : ℕ} (hD : H.totalDegree ≤ D) : ∃ c : T → ℕ, (∀ i, c i ≤ D) ∧ eval (fun i => (c i : E)) H ≠ 0 := by
  classical
  by_contra! core_arithmetic_eq_lem_7230
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hD)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (c i : E) := funext fun i => (hcx i).symm
    rw [this]
    exact core_arithmetic_eq_lem_7230 c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem tot_deg_le_of_mvpoly_poly_lem_354 {R R' σ : Type} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_736 {E T : Type} [CommRing E] (c : T → ℕ) (a : MvPolynomial T ℤ) :
    eval (fun i => (c i : E)) (map (Int.castRingHom E) a) = ((eval (fun i => (c i : ℤ)) a : ℤ) : E) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem polynomial_rings_prop_lem_146 (S : MatrixLinearNs708) {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] [Field Ω] [Algebra K₀ Ω] [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]
    {h_eq_hyp_7248 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ) {T : Finset (Fin (S.r + 1))}
    {c : T → ℕ} {w : Fin (S.r + 1) → S.E}
    (h : PolynomialRingsNs808 S.E (Sum.elim (fun t : T => algebraMap K₀ Ω (ζ t)) fun l => algebraMap K₀ Ω (ζ l))
      (Sum.elim (fun i => (c i : S.E)) w)) :
    ∃ s : S.G.CoreArithmeticNs62 S.E, s.ConvexMeasureNs74 w ∧ w h_eq_hyp_7248 = 1 ∧ ∀ t : T, w t = c t := by
  have h1 : w h_eq_hyp_7248 = 1 := by
    have := h (X (Sum.inr h_eq_hyp_7248) - 1) (by simp [hζ.2.1])
    simpa [sub_eq_zero] using this
  have hT : ∀ t : T, w t = c t := fun t => by
    have := h (X (Sum.inr (t : Fin (S.r + 1))) - X (Sum.inl t)) (by simp)
    simpa [sub_eq_zero] using this
  have hρ : ∀ i, aeval w (S.ρ i) = 0 := fun i => by
    have := h (rename Sum.inr (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename]
      change aeval (algebraMap K₀ Ω ∘ ζ) _ = 0
      rw [aeval_algebraMap_apply, aeval_map_algebraMap, hζ.2.2 i, map_zero])
    rwa [aeval_rename, show (Sum.elim (fun i => (c i : S.E)) w ∘ Sum.inr) = w from rfl,
      aeval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hρ ⟨h_eq_hyp_7248, hζ.1, by rw [h1]; exact one_ne_zero⟩
  exact ⟨s, hs, h1, hT⟩

end ArtinGaloisNs594

open ArtinGaloisNs594 MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_eq_lem_5706 : ArtinGaloisNs594 := by
  intro G G' matrix_eq_zero_lem_168 hT h_eq_hyp_2758 S g θ hS K₀ _ _ _ _ Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 hloc q hq h_ne_zero_hyp_50
  classical
  obtain ⟨h_step_hyp_47580, h_step_hyp_9294, hind, hsize⟩ := IsConvexMeasureExistsPred82
  have hr : S.r + 1 ≤ g := by obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := hS; exact hr
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  obtain ⟨h_inj_hyp_40, h_mem_hyp_2968, hsz'⟩ := artin_galois_prop_lem_1616 S (Ω := Ω) hind hsize
  have hT₀ : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
  obtain ⟨a, ha0, h_tot_deg_le_hyp_24, h_step_hyp_34972⟩ := h_eq_hyp_2758 (g + g) Ω S.E Empty T₀ (Fin (S.r + 1)) (fun i => i.elim)
    (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (fun l => algebraMap K₀ Ω (ζ l)) (by simp; omega) h_inj_hyp_40 h_mem_hyp_2968
    (fun l => abelian_heights_prop_lem_178 (hsz' l) (by omega))
  set D := fourCycleEndpoints G g with h_step_hyp_8568
  have h_mem_hyp_16 : g + g ≤ D := by simp only [h_step_hyp_8568, fourCycleEndpoints]; omega
  have h_le_hyp_5934 : G (g + g) ≤ D := by simp only [h_step_hyp_8568, fourCycleEndpoints]; omega
  set abs_le_lem_1766 : MvPolynomial T₀ S.E := map (Int.castRingHom S.E) a with h_mem_hyp_4078
  have h_ne_zero_hyp_508 : abs_le_lem_1766 ≠ 0 := by
    rw [h_mem_hyp_4078, Ne, ← map_zero (map (Int.castRingHom S.E) : MvPolynomial T₀ ℤ →+* _)]
    exact fun h => ha0 (map_injective _ (Int.castRingHom S.E).injective_int h)
  have h_tot_deg_le_hyp_10 : abs_le_lem_1766.totalDegree ≤ D := ((tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans h_tot_deg_le_hyp_24).trans h_le_hyp_5934
  have h_step_hyp_21020 : ∀ c : T₀ → ℕ, eval (fun i => (c i : S.E)) abs_le_lem_1766 = ((eval (fun i => (c i : ℤ)) a : ℤ) : S.E) := by
    intro c
    rw [h_mem_hyp_4078]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_736 c a
  obtain ⟨c₀, h_step_hyp_19566, hc₀⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_52 h_ne_zero_hyp_508 h_tot_deg_le_hyp_10
  have h_step_hyp_42924 : eval (fun i => (c₀ i : ℤ)) a ≠ 0 := fun h => hc₀ (by rw [h_step_hyp_21020, h, Int.cast_zero])
  let cc : (T₀ → Fin (D + 1)) → T₀ → ℕ := fun c =>
    if eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0 then fun i => c i else c₀
  have hcc : ∀ c, (∀ i, cc c i ≤ D) ∧ eval (fun i => (cc c i : ℤ)) a ≠ 0 := by
    intro c
    by_cases h : eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0
    · simp only [cc, if_pos h]; exact ⟨fun i => Nat.lt_succ_iff.1 (c i).2, h⟩
    · simp only [cc, if_neg h]; exact ⟨h_step_hyp_19566, h_step_hyp_42924⟩
  choose w h_step_hyp_45446 h_submodule_hyp_54 using fun c => h_step_hyp_34972 D (cc c) h_mem_hyp_16 (hcc c).1 (hcc c).2
  choose s hs hw1 h_mem_hyp_3222 using fun c => polynomial_rings_prop_lem_146 S (Ω := Ω) h_step_hyp_47580 (h_submodule_hyp_54 c)
  let e := (Fintype.equivFin (T₀ → Fin (D + 1))).symm
  refine ⟨Fintype.card (T₀ → Fin (D + 1)), fun j => s (e j), fun j => w (e j), ?_, fun j => ⟨hs (e j), fun l =>
    abelian_heights_prop_lem_178 (artin_galois_eq_lem_9264 (h_step_hyp_45446 (e j) l)) (polynomial_rings_le_lem_368 matrix_eq_zero_lem_168 g).2⟩, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by omega) (hT₀.trans hr)).trans (polynomial_rings_le_lem_368 matrix_eq_zero_lem_168 g).1
  intro M _ _ _ _ X
  obtain ⟨P, hPdeg, h_step_hyp_51592, h_step_hyp_36428⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_856 S hS h_step_hyp_47580 h_step_hyp_9294 hloc hq h_ne_zero_hyp_50 X
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_step_hyp_14394⟩ := mvpoly_poly_tot_deg_ne_zero_lem_22 matrix_eq_zero_lem_168.1 hT.1 ζ T₀ (by simpa using hr) hind hsize P hPdeg h_step_hyp_51592
  have h_step_hyp_23864 : (H * abs_le_lem_1766).totalDegree ≤ D := by
    refine (totalDegree_mul _ _).trans ?_
    have hA : abs_le_lem_1766.totalDegree ≤ G (g + g) := (tot_deg_le_of_mvpoly_poly_lem_354 (Int.castRingHom S.E) a).trans h_tot_deg_le_hyp_24
    have h_step_hyp_47186 : D = G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g := rfl
    omega
  obtain ⟨c, h_step_hyp_41072, hc⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_52 (mul_ne_zero h_ne_zero_hyp_280 h_ne_zero_hyp_508) h_step_hyp_23864
  rw [eval_mul] at hc
  have hca : eval (fun i => (c i : ℤ)) a ≠ 0 := fun h => (right_ne_zero_of_mul hc) (by rw [h_step_hyp_21020, h, Int.cast_zero])
  refine ⟨e.symm fun i => ⟨c i, Nat.lt_succ_of_le (h_step_hyp_41072 i)⟩, fun τ => ?_⟩
  simp only [Equiv.apply_symm_apply]
  set c' : T₀ → Fin (D + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (h_step_hyp_41072 i)⟩ with hc'
  have h_step_hyp_39990 : cc c' = c := by simp only [cc, hc']; rw [if_pos hca]
  have h_mem_hyp_342 : (S.arithmeticAction τ (s c')).ConvexMeasureNs74 fun l => τ (w c' l) := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) (hs c')
  have hτ1 : τ (w c' h_eq_hyp_7248) = 1 := by rw [hw1, map_one]
  have mvpoly_poly_submodule_exists_lem_6 : Z.Specialises S.E (S.arithmeticAction τ (s c')) := by
    have : S.arithmeticAction τ (s c') ∈ S.abelianHeightsDef_224 Z := hloc ▸ Set.mem_univ _
    exact this
  have hspec : PolynomialRingsNs808 S.E ζ fun l => τ (w c' l) := (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_9294 h_mem_hyp_342 h_step_hyp_47580.2.1 hτ1).1 mvpoly_poly_submodule_exists_lem_6
  have h_step_hyp_55734 : aeval (fun t : T₀ => τ (w c' t)) H ≠ 0 := by
    have : (fun t : T₀ => τ (w c' t)) = fun i => (c i : S.E) := by
      funext t; rw [h_mem_hyp_3222, h_step_hyp_39990, map_natCast]
    rw [this]
    exact left_ne_zero_of_mul hc
  exact h_step_hyp_36428 _ _ h_mem_hyp_342 hτ1 (h_step_hyp_14394 S.E _ hspec h_step_hyp_55734)

end Corollaries.LogCotangent
