module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.WittSubspaceNs1084
open Fintype (card)

variable {G G' : ℕ → ℕ}

private theorem artin_galois_le_lem_1256 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') :=
      Function.id_le_iterate_of_id_le (f := G) (fun x => (artin_galois_le_lem_1256 hG x).le) k (G^[i] b')
    _ = G^[i + k] b' := by rw [add_comm i k, Function.iterate_add_apply]

private theorem polynomial_rings_le_lem_1278 (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_hyp_4510 := hG.2 (G^[i] b)
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, hH, hb, hz⟩ := ht
  ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x :=
  let ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, polynomial_rings_eq_lem_496, hab⟩

private theorem abelian_heights_prop_lem_648 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {g g' : ℕ} (h : g ≤ g')
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => abelian_heights_prop_lem_178 h (hP.2.2.1 b),
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2.2.2 j)⟩

private theorem artin_galois_mem_lem_22 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  simp only [CoreArithmeticNs62.val, ha, hb, add_mem ha hb, ↓reduceDIte]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  simp only [CoreArithmeticNs62.val, ha, hb, mul_mem ha hb, ↓reduceDIte]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem mvpoly_poly_mem_lem_304 {K F ι : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (x : ι → K)
    (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun l => z.val (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : (a : K) ∈ z.A := intCast_mem z.A a
    rw [show aeval x (C a) = (a : K) by simp,
      show aeval (fun l => z.val (x l)) (C a) = (a : F) by simp]
    refine ⟨ha, ?_⟩
    simp only [CoreArithmeticNs62.val, ha, ↓reduceDIte]
    rw [show (⟨(a : K), ha⟩ : z.A) = (a : z.A) by ext; simp, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add, artin_galois_mem_lem_22 z hp.1 hp'.1, hp.2, hp'.2]
    exact ⟨add_mem hp.1 hp'.1, rfl⟩
  | mul_X p l hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, artin_galois_mem_lem_24 z hp.1 (hx l), hp.2]
    exact ⟨mul_mem hp.1 (hx l), rfl⟩

private theorem abelian_heights_le_lem_6 (hGG' : Lift G G') {g d m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    m * G (G g + d) + (m + 2) * R ≤ G' (g + d) := by
  have hG := hGG'.1
  have h1 : G g ≤ G^[1] (g + d) := combinatorics_graph_le_lem_1586 hG (i := 1) (j := 1) le_rfl (by omega)
  have h0 : g + d ≤ G^[1] (g + d) := combinatorics_graph_le_lem_1586 hG (i := 0) (by omega) le_rfl
  have h3 := (polynomial_rings_le_lem_1278 hG h1 (show d ≤ G^[1] (g + d) by omega)).1
  have h4 : G (G g + d) ≤ G^[3] (g + d) := by
    rw [Function.iterate_succ_apply']; exact hG.1 h3
  have h5 : m ≤ G^[3] (g + d) :=
    (show m ≤ G^[0] (g + d) by simp; omega).trans (combinatorics_graph_le_lem_1586 hG (by omega) le_rfl)
  have core_arithmetic_eq_lem_23628 := (polynomial_rings_le_lem_1278 hG h5 h4).2
  have h7 : m + 2 ≤ G^[1] (g + d) := by
    have := hG.2 (g + d)
    have : g + d + 2 ≤ (g + d + 2) ^ (g + d + 2) := Nat.le_self_pow (by omega) _
    simp only [Function.iterate_one]; omega
  have h_dvd_hyp_98 := (polynomial_rings_le_lem_1278 hG h7 (hR.trans h1)).2
  have h_eq_hyp_32 := (polynomial_rings_le_lem_1278 hG core_arithmetic_eq_lem_23628
    (h_dvd_hyp_98.trans (combinatorics_graph_le_lem_1586 hG (show 1 + 1 ≤ 4 by omega) le_rfl))).1
  exact h_eq_hyp_32.trans ((combinatorics_graph_le_lem_1586 hG (show 4 + 1 ≤ 99 by omega) le_rfl).trans (hGG'.2 _))

private theorem schemes_curves_le_lem_58 (hG : CoreArithmeticNs3170 G) {g m : ℕ} (hm : m ≤ g) :
    (m : ℝ) * (1 / (G g + 1)) ≤ 1 / (g + 1) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : m * (g + 1) ≤ G g + 1 := by nlinarith [hG.2 g]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem abelian_heights_eq_lem_1202 : AbelianHeightsNs66 := by
  intro hsum h_card_hyp_132 G G' hGG' h_eq_hyp_9320 h_step_hyp_18460 hcover hframe g P T m k N f 𝒞 p q h_sum_hyp_218 h_le_hyp_15198 h𝒞 hp
    hpq F _ _ y hy
  classical
  have hG := hGG'.1
  obtain ⟨h_step_hyp_25158, h_eq_hyp_4808, -, -, -, -, -, -, h_step_hyp_58122, -⟩ := h_eq_hyp_9320
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hlift : ∀ i, i ≤ 99 → ∀ e, e ≤ G^[i] g → e ≤ G' g := fun i hi e he =>
    he.trans ((combinatorics_graph_le_lem_1586 hG hi le_rfl).trans (hGG'.2 g))
  obtain ⟨matrix_linear_mem_lem_1702, h_le_hyp_9902, hfin⟩ := h_card_hyp_132 P F y
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hh := logHeight_nonneg y
  have witt_subspace_eq_zero_lem_174 : (fun i => aeval y (p i)) = 0 → logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := fun h0 => by
    rw [h0, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) h_le_hyp_9902
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := by positivity
    have : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    linarith
  by_cases h0 : ∀ i, aeval P.x (p i) = 0
  · exact .inr (witt_subspace_eq_zero_lem_174 (funext fun i => hy _ (h0 i)))
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hf₀ : f i₀ ≠ 0 := fun h => hi₀ (by rw [← hpq, h, mul_zero])
  obtain ⟨n, R, u, h_step_hyp_5130, hnR, h_step_hyp_1136, h_step_hyp_62194, hR, hu, matrix_eq_zero_lem_168, hb⟩ :=
    hcover g P T m k N f 𝒞 (fun h => hf₀ (congrFun h i₀)) h_le_hyp_15198 h_sum_hyp_218 h𝒞
  have h_le_hyp_13138 : g ≤ G g := (artin_galois_le_lem_1256 hG g).le
  obtain ⟨h_step_hyp_4820, h_step_hyp_7526, hfr⟩ := hframe (G g) P T (Fin n) u (abelian_heights_prop_lem_648 h_le_hyp_13138 h_le_hyp_15198) h_sum_hyp_218
    (by simp only [Fintype.card_fin]; omega) (fun β i => artin_galois_prop_lem_1126 h_le_hyp_13138 (hu β i)) matrix_eq_zero_lem_168
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  have h_step_hyp_16180 : ∀ l, AlgOfSize g E.y (P.x l) := h_le_hyp_15198.2.2.1
  have hpx : AlgOfSize (G g) E.y (aeval P.x (p i₀)) :=
    (h_eq_hyp_4808 E g (Fin (P.M + 1))).1 P.x _ h_step_hyp_16180
      ⟨p i₀, 1, hp i₀, by simp [Bounded2, Nat.one_le_two_pow], by simp, by simp⟩
  have h_step_hyp_31584 : AlgOfSize (G^[2] g) E.y (f i₀)⁻¹ :=
    (h_step_hyp_25158 E (G g) _ _ (h_step_hyp_1136.2 _ (h_step_hyp_62194 i₀)) (h_step_hyp_1136.2 _ (h_step_hyp_62194 i₀))).2.2.2.1
  have hqs : AlgOfSize (G^[3] g) E.y q := by
    rw [(eq_div_iff hf₀).2 (hpq i₀), div_eq_mul_inv]
    exact (h_step_hyp_25158 E (G^[2] g) _ _
      (abelian_heights_prop_lem_178 (combinatorics_graph_le_lem_1586 hG (i := 1) (by omega) le_rfl) hpx) h_step_hyp_31584).2.1
  set 𝒢 := insert q (h_step_hyp_5130 ∪ h_step_hyp_4820) with h𝒢
  have h_step_hyp_39190 : FewOptimal (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have a1 : h_step_hyp_5130.card ≤ G^[2] g :=
        h_step_hyp_1136.1.trans (combinatorics_graph_le_lem_1586 hG (i := 1) (by omega) le_rfl)
      have a2 : h_step_hyp_4820.card ≤ G^[2] g := h_step_hyp_7526.1
      have a3 : 1 ≤ G^[3] g := (Nat.zero_le g).trans_lt (artin_galois_le_lem_1256 hG g) |>.trans_le
        (combinatorics_graph_le_lem_1586 hG (i := 1) (by omega) le_rfl)
      have polynomial_rings_le_lem_1128 : _ ≤ G^[3] g := (polynomial_rings_le_lem_1278 hG a1 a2).1
      have polynomial_rings_le_lem_1056 : _ ≤ G^[4] g := (polynomial_rings_le_lem_1278 hG polynomial_rings_le_lem_1128 a3).1
      calc 𝒢.card ≤ (h_step_hyp_5130 ∪ h_step_hyp_4820).card + 1 := Finset.card_insert_le _ _
        _ ≤ h_step_hyp_5130.card + h_step_hyp_4820.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ ≤ G^[4] g := polynomial_rings_le_lem_1056
        _ ≤ G^[5] g := combinatorics_graph_le_lem_1586 hG (by omega) le_rfl
    · intro x hx
      simp only [h𝒢, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact abelian_heights_prop_lem_178 (combinatorics_graph_le_lem_1586 hG (by omega) le_rfl) hqs
      · exact abelian_heights_prop_lem_178 (combinatorics_graph_le_lem_1586 hG (i := 1) (by omega) le_rfl) (h_step_hyp_1136.2 x hx)
      · exact abelian_heights_prop_lem_178 (combinatorics_graph_le_lem_1586 hG (i := 2) (by omega) le_rfl) (h_step_hyp_7526.2 x hx)
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G^[5] g) P.x := by
    have hT : P.n ≤ P.M + 1 := by
      simpa using Fintype.card_le_of_injective T (Function.Injective.of_comp h_le_hyp_15198.2.1.injective)
    have : P.M + 1 ≤ G^[5] g :=
      (show P.M + 1 ≤ G^[1] g by have := artin_galois_le_lem_1256 hG g; have := h_le_hyp_15198.1; simp; omega).trans
        (combinatorics_graph_le_lem_1586 hG (by omega) le_rfl)
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => abelian_heights_prop_lem_178 ((artin_galois_le_lem_1256 hG g).le.trans ?_) (h_step_hyp_16180 l)⟩
    exact combinatorics_graph_le_lem_1586 hG (i := 1) (by omega) le_rfl
  obtain ⟨h, h_step_hyp_32836, hxh, matrix_linear_exists_lem_288⟩ := h_step_hyp_18460 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢 matrix_linear_le_lem_2438 P.adjoin_x h_step_hyp_39190
  by_cases hyh : aeval y h = 0
  ·
    obtain ⟨H, hH, h_step_hyp_60686, h_matrix_mem_hyp_2⟩ := h_step_hyp_58122 E (G (G^[5] g)) (Fin (P.M + 1)) P.x T h rfl
      (fun l => abelian_heights_prop_lem_178 (h_le_hyp_13138.trans (combinatorics_graph_le_lem_1586 hG (i := 1) (by omega) le_rfl
        |>.trans (le_of_lt (artin_galois_le_lem_1256 hG _)))) (h_step_hyp_16180 l)) h_step_hyp_32836 hxh
    refine .inl ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 (hlift 7 (by omega) _ ?_) h_step_hyp_60686, h_matrix_mem_hyp_2 F y hy hyh⟩
    simp only [← Function.iterate_succ_apply' G]; exact le_rfl
  obtain ⟨z, h_step_hyp_56860, hzx⟩ := matrix_linear_exists_lem_288 F y hy hyh
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  have hz₁ : ∀ x ∈ h_step_hyp_5130, x ∈ z.A := fun x hx => h_step_hyp_56860 x (by simp [h𝒢, hx])
  have hz₂ : ∀ x ∈ h_step_hyp_4820, x ∈ z.A := fun x hx => h_step_hyp_56860 x (by simp [h𝒢, hx])
  rcases hfr F z hz₂ with hex | hfr
  · refine .inl (abelian_heights_prop_lem_178 (hlift 2 (by omega) _ le_rfl) ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, h_card_hyp_38, h_eq_hyp_7570, hg, IsArtinGaloisLePred110, h_fin_place_finite_hyp_6, hloc⟩ := hb F z hz₁
  rw [hzy] at hg hloc
  refine .inr ?_
  have zmodDef_48 : (fun i => aeval y (p i)) = z.val q • fun i => z.val (f i) := by
    funext i
    have := (mvpoly_poly_mem_lem_304 z P.x (fun l => (hzx l).1) (p i)).2
    rw [hzy] at this
    rw [← this, ← hpq, artin_galois_mem_lem_24 z (h_step_hyp_56860 q (by simp [h𝒢])) (hz₁ _ (h_step_hyp_62194 i))]
    rfl
  by_cases h_step_hyp_57614 : z.val q = 0
  · exact witt_subspace_eq_zero_lem_174 (by rw [zmodDef_48, h_step_hyp_57614, zero_smul])
  rw [zmodDef_48, logHeight_smul_eq_logHeight _ h_step_hyp_57614]
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hS := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.matrixDetDef_90 (u a))) (fun a i => z.val (u a i)) (IsInfPlaceFinPlaceFinPlaceExistsPred P y) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) h_card_hyp_38 h_eq_hyp_7570 (hfin hg) hloc
  have matrix_eq_lem_1888 : ∑ l : Fin m, infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β)))
      (fun β i => z.val (u β i)) (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (G g + 1) : ℝ) * logHeight y +
          G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε := mul_le_mul_of_nonneg_right (schemes_curves_le_lem_58 hG hm) hh
  have hC : ((m * G (G g + finrank ℚ F) + (m + 2) * R : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast abelian_heights_le_lem_6 hGG' hm (hnR.trans' (by omega))
  push_cast at hC
  have h_step_hyp_37910 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans
    (by linarith)
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_cont_hyp_150 : (0 : ℝ) ≤ m * G (G g + finrank ℚ F) := by positivity
  have ha : (m : ℝ) * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      m * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F :=
    le_mul_of_one_le_right (mul_nonneg h_cont_hyp_150 (by linarith)) hD1
  have hb : ((m : ℝ) + 2) * finrank ℚ F * Real.log R ≤
      ((m : ℝ) + 2) * R * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := by
    have : Real.log R ≤ R * (1 + Real.log |(discr F : ℝ)|) :=
      h_step_hyp_37910.trans (le_mul_of_one_le_right (by positivity) hL)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (m + 2) * finrank ℚ F)]
  have hc := mul_le_mul_of_nonneg_right hC
    (by positivity : (0 : ℝ) ≤ (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F)
  rw [matrix_linear_mem_lem_1702, div_le_iff₀ hD]
  have e : ∀ S : ℝ, (m * (S / finrank ℚ F) + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F = m * S +
      (k + 1 / (g + 1) : ℝ) * logHeight y +
        G' (g + finrank ℚ F) * ((1 + Real.log |(discr F : ℝ)|) * finrank ℚ F) := fun S => by
    field_simp
  rw [e]
  nlinarith

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
