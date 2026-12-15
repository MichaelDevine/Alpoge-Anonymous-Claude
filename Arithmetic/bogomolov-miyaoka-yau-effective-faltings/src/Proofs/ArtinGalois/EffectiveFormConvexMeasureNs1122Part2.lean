import Proofs.ArtinGalois.ArtinGaloisNs2430ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGalois2746

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open Parshin.LinearRecurrenceNs8 (IsIntegralExistsPred)
open scoped Classical

namespace ArtinGaloisNs2430

structure ConvexMeasureNs1122 where
  S : WittSubspaceNs8
  (n J a n' : ℕ)
  (A₀ ε : ℝ)
  p : Fin n' → MvPolynomial (Fin S.s) ℤ
  hp : ∀ j, linear_recurrence_exists_of_abs_lem (p j) ≤ a
  le : S.s ≤ S.L ∧ S.r ≤ S.L ∧ n' ≤ S.L ∧ S.L' ≤ S.L * S.m * S.L + S.L
  le' : S.M ≤ S.L * S.L * (S.L + 1) * S.L ∧ S.M' ≤ S.L * S.L * (S.L' + 1) * S.L ∧ S.M₁ ≤ S.L * S.L * (S.L₁ + 1) * S.L

def ConvexMeasureNs1122.sum_eq_lem_20 (π : ConvexMeasureNs1122) : ℕ × ℝ × ArtinGaloisNs2132 :=
  (π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m + π.a, π.A₀, expDef_4 π.ε)

instance : PolynomialRingsNs10 ConvexMeasureNs1122 := ⟨fun π => sz π.sum_eq_lem_20⟩

def ConvexMeasureNs1122.tendstoDef (π : ConvexMeasureNs1122) : ℝ := π.ε / (Nat.card (WittSubspaceNs64 π.S π.n) * (π.A₀ + 1) + 1)

theorem artin_galois_eq_lem_4470 : ArtinGaloisNs2378 ConvexMeasureNs1122.S ∧ ArtinGaloisNs2378 ConvexMeasureNs1122.n ∧ ArtinGaloisNs2378 ConvexMeasureNs1122.J ∧ ArtinGaloisNs2378 ConvexMeasureNs1122.a ∧ ArtinGaloisNs2378 ConvexMeasureNs1122.n' ∧ ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.tendstoDef⁻¹ := by
  have k : ArtinGaloisNs2378 ConvexMeasureNs1122.sum_eq_lem_20 := ArtinGaloisNs2378.id' (α := ConvexMeasureNs1122)
  have t {f : ConvexMeasureNs1122 → ℕ} (h : ∀ π : ConvexMeasureNs1122, f π ≤ π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m +
    π.a) : ArtinGaloisNs2378 f := k.computable_eq_lem_10.core_arithmetic_le_lem_78 h
  have L : ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.S.L := t fun _ => by omega
  have L₁ : ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.S.L₁ := t fun _ => by omega
  have m : ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.S.m := t fun _ => by omega
  have L' : ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.S.L' := ArtinGaloisNs2378.core_arithmetic_le_lem_78 (by fun_prop) fun π => π.le.2.2.2
  have M : ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.S.M := ArtinGaloisNs2378.core_arithmetic_le_lem_78 (by fun_prop) fun π => π.le'.1
  have M' : ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.S.M' := ArtinGaloisNs2378.core_arithmetic_le_lem_78 (by fun_prop) fun π => π.le'.2.1
  have M₁ : ArtinGaloisNs2378 fun π : ConvexMeasureNs1122 => π.S.M₁ := ArtinGaloisNs2378.core_arithmetic_le_lem_78 (by fun_prop) fun π => π.le'.2.2
  have n : ArtinGaloisNs2378 ConvexMeasureNs1122.n := t fun _ => by omega
  have S : ArtinGaloisNs2378 ConvexMeasureNs1122.S := ((((((k.computable_eq_lem_10.add L).add L).add L').add M).add M').add M₁).polynomial_rings_eq_lem_4632 fun π => by
    have := π.le
    rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354, ConvexMeasureNs1122.sum_eq_lem_20]
    omega
  refine ⟨S, n, t fun _ => by omega, t fun _ => by omega, L.core_arithmetic_le_lem_78 fun π => π.le.2.2.1, ?_⟩
  simp only [ConvexMeasureNs1122.tendstoDef, inv_div]
  exact (((artin_galois_eq_lem_9380 S n).2.matrix_det_eq_lem_2.polynomial_rings_eq_lem_2186 (k.snd.computable_eq_lem_10.polynomial_rings_eq_lem_6698 (.const 1))).polynomial_rings_eq_lem_6698 (.const 1)).core_arithmetic_le_lem_2132 k.snd.snd

theorem submodule_iff_lem_4 {k : Type} [Field k] {S : WittSubspaceNs8} (z : CombinatoricsGraphNs k S) : z.IsSumExistsPred2 (⊤ : Subfield k) := by
  simp [CombinatoricsGraphNs.IsSumExistsPred2, PolynomialRingsNs50.IsSumExistsPred2]

theorem tot_deg_ne_zero_lem_2 (ol : CoreArithmeticNs14) (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (sum_le_lem_556 : ArtinGaloisNs68) (gt : ArtinGaloisStruct24) (matrix_deriv_coeff_eq_lem : CombinatoricsGraphNs26) (matrix_linear_le_lem_368 : ArtinGaloisNs1314.ArtinGaloisStruct578)
    (polynomial_rings_eq_lem_2166 : ArtinGaloisNs1314.CoreArithmeticNs1034) : ∃ B : ℕ → ℕ, ArtinGaloisNs2378 B ∧ ∀ π : ConvexMeasureNs1122, 0 < π.tendstoDef → ArtinGaloisNs1314.IsArtinGaloisLePred116 π.S.g π.S.n₀ π.S.n₁ π.S.A →
      ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (c : WittSubspaceNs64 π.S π.n → ArtinGaloisStruct462) (z : CombinatoricsGraphNs ArtinGaloisStruct462 π.S), MatrixLinearNs100 π.p (σ ∘ Sum.elim c (artinGaloisDef_50 z)) →
        WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ i, ArtinGaloisNs846 E (c i)) → z.IsSumExistsPred2 (algebraMap E ArtinGaloisStruct462).fieldRange →
          mvpolyPolyDef_48 T (fun v => z.artinGaloisDef_1260 π.J v) ∧
            -(finrank ℚ E * (π.tendstoDef * ht c + B (sz π.sum_eq_lem_20))) ≤ T.matrix_linear_eq_lem_60 fun v => z.artinGaloisDef_1260 π.J v := by
  obtain ⟨S, n, J, a, n', coreArithmeticDef_1504⟩ := artin_galois_eq_lem_4470
  obtain ⟨C, core_arithmetic_mem_lem_348, hC⟩ := normSumDef_16.transfer ConvexMeasureNs1122 (fun π => WittSubspaceNs64 π.S π.n ⊕ CoreArithmeticNs30 π.S) (fun π => WittSubspaceNs64 π.S π.n) (fun _ => .inl)
    (fun π => MatrixLinearNs100 π.p) (artin_galois_eq_lem_9380 S n) (artin_galois_eq_of_mvpoly_poly_lem_360 normSumDef_16 wl S n n' a ConvexMeasureNs1122.p ConvexMeasureNs1122.hp) (fun π => core_arithmetic_exists_lem_36 normSumDef_16 wl matrix_deriv_coeff_eq_lem sum_le_lem_556 π.p) _ ConvexMeasureNs1122.tendstoDef
    (gt ConvexMeasureNs1122 _ ConvexMeasureNs1122.S (fun π => (core_arithmetic_le_lem_6 π.S).map .inr) ConvexMeasureNs1122.J S J) coreArithmeticDef_1504
  obtain ⟨B, matrix_linear_le_lem_412, -, hB⟩ := core_arithmetic_mem_lem_348.bound
  refine ⟨B, matrix_linear_le_lem_412, fun π h0 hn σ c z hR E _ _ _ T hc hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC π h0 (fun L τ hL x ⟨ht, C, _, _, X, e, _, f, Q, o, hx⟩ => by
    simp only [artin_galois_eq_lem_5490 x _ hx]
    refine polynomial_rings_eq_lem_2166 _ ℂ C.K _ o L τ π.J π.n' π.p hL hn ht ?_
    obtain ⟨n, n0, h⟩ := (matrix_linear_le_lem_368 ℂ ⊤ _ (matrix_linear_eq_lem_14106 (x ∘ .inl) X e f Q).abelian_heights_le_lem_14 π.J (submodule_iff_lem_4 _)).1
    have := (ol.term.artin_galois_eq_lem_4804 ℂ L ℂ τ hL (.id ℂ)).1 ⊤ _ h
    have h2 := (ol.matrix_linear_eq_lem_7804.val_fld_1726.mean L ℂ τ hL).map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    simp only [ne_eq, Nat.cast_eq_zero, n0, not_false_eq_true, inv_mul_cancel_left₀] at h2
    exact h2) σ _ hR E T (by
      rintro (i | i)
      exacts [hc i, RingHom.mem_fieldRange.mp (matrix_linear_mem_lem_1166 hz i)])
  refine ⟨h1, le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) h2⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (hB π))

end ArtinGaloisNs2430

open ArtinGaloisNs2430 Parshin.Data2.ArtinGaloisNs1314 in
theorem artin_galois_eq_lem_8038 : IsArtinGaloisEqPred1612 := by
  intro ol normSumDef_16 wlo wf wl sum_le_lem_556 en li gt
  have ⟨k, mvpoly_poly_eq_lem_1152, v, hp, t, sp⟩ := ol
  have re := polynomial_rings_eq_lem_5158 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992
  have core_arithmetic_eq_lem_16174 := artin_galois_eq_lem_6378 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.val_fld_5240 re (artin_galois_eq_lem_1516 k.polynomial_rings_mem_of_has_deriv_deriv_lem v re) (artin_galois_eq_lem_7402 k.polynomial_rings_mem_of_has_deriv_deriv_lem v v.val_fld_5476 (artin_galois_lt_lem_44 v.poly) re)
  have no := convex_measure_eq_lem_5998 t.polynomial_rings_eq_lem_4394 core_arithmetic_eq_lem_16174
  have ce := artin_galois_eq_lem_5304 wlo.1 t core_arithmetic_eq_lem_16174 (matrix_linear_eq_lem_4740 k.polynomial_rings_mem_of_has_deriv_deriv_lem t re)
  have mvpolyPolyDef_720 := matrix_linear_eq_lem_1806 k.polynomial_rings_mem_of_has_deriv_deriv_lem re
  have ta := artin_galois_prop_lem_2020 t.polynomial_rings_eq_lem_4394
  have mvpoly_poly_ideal_mem_lem_34 := witt_subspace_eq_lem_3100 v.val_fld_5240 hp
  have mvpoly_poly_exists_lem_276 := IsAbsPropPred t.polynomial_rings_eq_lem_4394 core_arithmetic_eq_lem_16174 no ce mvpolyPolyDef_720 mvpoly_poly_ideal_mem_lem_34 (artin_galois_le_lem_1310 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992 t.polynomial_rings_eq_lem_4394)
  have matrix_deriv_coeff_eq_lem := artin_galois_eq_lem_6730 wlo.1 sp core_arithmetic_eq_lem_16174 (artin_galois_eq_lem_3558 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992) no
  obtain ⟨B, matrix_linear_le_lem_412, hB⟩ := ArtinGaloisNs2430.tot_deg_ne_zero_lem_2 ol normSumDef_16 wl sum_le_lem_556 gt matrix_deriv_coeff_eq_lem (artin_galois_eq_lem_3738 t (artin_galois_eq_lem_3088 t) (artin_galois_eq_lem_212 t (artin_galois_eq_lem_3088 t)))
    (polynomial_rings_eq_lem_2166 k mvpoly_poly_eq_lem_1152 wlo.1 wlo.2.2.1 wf ce mvpolyPolyDef_720 ta (artin_galois_eq_lem_8956 k.polynomial_rings_mem_of_has_deriv_deriv_lem) (artin_galois_eq_lem_5374 k.val_fld_1726 wlo.2.1 t core_arithmetic_eq_lem_16174))
  refine ⟨fun x => B (sz x), (matrix_linear_le_lem_412.comp (ArtinGaloisNs2378.size .id')).matrix_det_eq_lem_2, ?_⟩
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε a ha
  refine ⟨_, rfl, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf hL hV hb hs f h_mem_hyp_2074 => ?_⟩
  have h (c : ArtinGaloisNs1314.ArtinGaloisNs44 g n n₀ n₁ N L₁ J m s r n' A₀ p) (hE : ∀ t, ArtinGaloisNs846 c.E (c.a t)) :
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) +
        (B (sz (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, expDef_4 ε)) : ℝ) + ε * c.h) := by
    have hN := c.fixed.card
    have hr := c.artin_galois_eq_of_mvpoly_poly_lem_104.1
    obtain ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := artin_galois_exists_lem_20 sp en no ArtinGaloisStruct462 c.K g n₀ n₁ m s r N N _ L₁
      c.C.z c.X c.b c.e c.u c.fixed hm (artin_galois_le_lem_2206 hN m).1 ((artin_galois_le_lem_2206 hN m).2 _ hL) A c.q c.c
      fun ν => ⟨(c.hc ν).1, fun w hw => ((c.hc ν).2 w hw).1⟩
    obtain ⟨h1, h2⟩ := c.upper A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ _ rfl hD
    have le (L : ℕ) : s * s * (L + 1) * deg_ne_lem c.X ≤ N * N * (L + 1) * N := by gcongr <;> omega
    let π : ConvexMeasureNs1122 := ⟨⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩, n, J, a, n', A₀, ε, p, ha,
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩,
      hM.trans (le _), hM'.trans (le _), hM₁.trans (le _)⟩
    obtain ⟨h3, h4⟩ := SchemesCurvesNs262.swap _ (fun ν w i => ∑ j, polynomial_rings_prop_of_matrix_det_lem_6 (S := π.S) c.a ν w i j • c.e w j) (fun ν w hw => by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [polynomial_rings_prop_of_matrix_det_lem_6, dite_eq_left hw]
      rfl) hD
    obtain ⟨τ, hR⟩ := artin_galois_prop_of_mvpoly_poly_lem_172 li (artin_galois_eq_lem_9398 sp) (artin_galois_le_lem_1144 sp) ta (S := π.S) (c := c.a) (p := p) c.C.CombinatoricsGraphNs350.1 c.artin_galois_eq_of_mvpoly_poly_lem_104
      ⟨coeff_eq_of_mvpoly_poly_lem_326 c.C.CombinatoricsGraphNs350, c.X, c.e, c.fixed, Sum.elim f f₁, Sum.elim Q (Sum.elim Q' Q₁), h3,
        congrArg artinGaloisDef_50 h4.symm⟩
    obtain ⟨h5, core_arithmetic_eq_lem_23628, h7⟩ := c.card_le_lem_1042 hp (artin_galois_eq_lem_3102 hp mvpoly_poly_ideal_mem_lem_34) hA
    set κ : ℝ := Fintype.card (ArtinGaloisNs1314.WittSubspaceNs1054 g n n₀ n₁ s r) * (A₀ + 1) with hκ
    have h_le_hyp_5262 : 0 ≤ κ := by positivity
    have he : π.tendstoDef = ε / (κ + 1) := by rw [ConvexMeasureNs1122.tendstoDef, Nat.card_eq_fintype_card]
    obtain ⟨h_dvd_hyp_98, h_eq_hyp_32⟩ := hB π (he ▸ by positivity) hn τ c.a _ hR c.E c.T hE h1
    rw [← mul_assoc, ← hκ] at h7
    have h_step_hyp_48100 : π.tendstoDef * ht c.a ≤ ε * (c.C.H + 1 + c.h) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7.trans (by nlinarith)) hε.le
    have h_step_hyp_13094 := mul_le_mul_of_nonneg_left h_step_hyp_48100 (Nat.cast_nonneg (finrank ℚ c.E))
    have h12 := (add_le_add h_eq_hyp_32 le_rfl).trans (h2 h_dvd_hyp_98)
    change _ ≤ _ + _ * (_ + (B (sz π.sum_eq_lem_20) : ℝ) + _)
    linarith
  have artin_galois_eq_lem_1764 : LinearRecurrenceNs4 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim ArtinGaloisStruct462 K X m (hf.genus ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, h_mem_hyp_2074⟩
    rw [Set.finrank, h_mem_hyp_2074, h3 hm, hf.genus, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := matrix_deriv_coeff_eq_lem ArtinGaloisStruct462 K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (artin_galois_le_lem_2206 hf.card m).1
    ((artin_galois_le_lem_2206 hf.card m).2 _ hL) f f₁ artin_galois_eq_lem_1764 hV.1
  let a₀ : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) → ArtinGaloisStruct462 :=
    Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b fun t => u t.1 t.2)
  refine ⟨Z' ∪ Z ∪ Finset.univ.image a₀, fun E _ _ _ T c q h' y l IsConvexMeasureExistsPred82 hc hq hu hy hl hvol hinf hfin => ?_⟩
  have h₀ (i) : ArtinGaloisNs846 E (a₀ i) := IsConvexMeasureExistsPred82 _ (by simp)
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.matrix_linear_eq_lem_60 y, T.matrix_linear_eq_lem_60 l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩ ?_
  · have := (algebraMap E ArtinGaloisStruct462).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD h_eq_hyp_3968
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E ArtinGaloisStruct462).fieldRange (fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha])) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD h_eq_hyp_3968
    subst hD
    have h4 := mvpoly_poly_exists_lem_276 E T ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l h_eq_hyp_3968
      le_rfl artin_galois_eq_lem_1764 hV (fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha])) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩
  · rintro (t | t | t | t | t)
    exacts [h₀ (.inl t), h₀ (.inr (.inl t)), h₀ (.inr (.inr t)), ⟨_, rfl⟩, ⟨_, rfl⟩]

end Arithmetic2.EffectiveForm
