module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceMem
public import Proofs.WittSubspace.CoreArithmeticNs174FinPlaceSupp

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement Height Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

private theorem abs_le_lem_2046 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem polynomial_rings_le_lem_804 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (abs_le_lem_2046 hG b))

private theorem witt_subspace_le_lem_590 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem mvpoly_poly_le_lem_240 {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => polynomial_rings_le_lem_804 h.1 x) hi b).trans (h.2 b)

private theorem mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_250 {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => mvpoly_poly_le_lem_296 h (hq.2 k)⟩

private theorem witt_subspace_prop_lem_252 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : ArtinGaloisNs80 γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : PolynomialRingsNs1628 g 𝓜) : PolynomialRingsNs1628 g' 𝓜 :=
  ⟨hM.1.trans h, mvpoly_poly_le_lem_296 h hM.2.1, polynomial_rings_prop_of_mvpoly_poly_lem_250 h hM.2.2.1,
    fun f => polynomial_rings_prop_of_mvpoly_poly_lem_250 h (hM.2.2.2.1 f), fun β => mvpoly_poly_le_lem_296 h (hM.2.2.2.2 β)⟩

private theorem witt_subspace_prop_lem_654 {γ ι ζ φ : Type} {𝒜 : CombinatoricsGraphNs30 γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : PolynomialRingsNs1084 g 𝒜) : PolynomialRingsNs1084 g' 𝒜 :=
  ⟨mvpoly_poly_le_lem_296 h hA.1, polynomial_rings_prop_of_mvpoly_poly_lem_250 h hA.2.1, fun f i => polynomial_rings_prop_of_mvpoly_poly_lem_250 h (hA.2.2.1 f i),
    fun f => polynomial_rings_prop_of_mvpoly_poly_lem_250 h (hA.2.2.2 f)⟩

private theorem witt_subspace_le_lem_1312 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (abs_le_lem_2046 hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem witt_subspace_eq_lem_536 : WittSubspaceNs438 := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C tensorLiouvilleDef_128 hcomp supp_coeff_le_of_mvpoly_poly_lem_80 hn hnk h_mem_hyp_1704
  have mvpolyPolyDef_250 := hG.1
  have mono := mvpolyPolyDef_250.1
  have ideal_mem_lem_130 := polynomial_rings_le_lem_804 mvpolyPolyDef_250
  have h_step_hyp_36490 := abs_le_lem_2046 mvpolyPolyDef_250
  have log_height_finrank_log_le_lem_8 := supp_coeff_le_of_mvpoly_poly_lem_80.1
  obtain ⟨D', h_irred_le_hyp, hD'⟩ := family γ Φ B s 𝓜 I g tensorLiouvilleDef_128 hcomp supp_coeff_le_of_mvpoly_poly_lem_80 n hn
  set tensorPower : ℕ := D' * card Φ * g + 1 with h_step_hyp_55388
  obtain ⟨e, h_le_hyp_10852, he⟩ := hD' k tensorPower
  have hgm : g ≤ G (G g) := (ideal_mem_lem_130 g).trans (ideal_mem_lem_130 _)
  have h_le_hyp_10604 : D' ≤ G (G g) := by
    refine h_irred_le_hyp.trans (mono ?_)
    have := witt_subspace_le_lem_1312 mvpolyPolyDef_250 g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have h_le_hyp_8688 : tensorPower ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := h_step_hyp_36490 (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have h_le_hyp_5278 : e ≤ G (G (G (G (G g)))) := by
    refine h_le_hyp_10852.trans (mono ?_)
    have h1 := witt_subspace_le_lem_1312 mvpolyPolyDef_250 (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (ideal_mem_lem_130 _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, h_le_hyp_5278.trans (mvpoly_poly_le_lem_240 hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize h_step_hyp_44314
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have h_le_hyp_10530 : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with h_step_hyp_47810
  have h_le_hyp_13158 : g' ≤ b := (ideal_mem_lem_130 g').trans ((ideal_mem_lem_130 _).trans (ideal_mem_lem_130 _))
  have h_le_hyp_9674 : tensorPower ≤ b := h_le_hyp_8688.trans (mono (mono (mono hgg')))
  have h_le_hyp_7738 : D' ≤ b := h_le_hyp_10604.trans ((mono (mono hgg')).trans (ideal_mem_lem_130 _))
  have hcb : card 𝒞 ≤ b := h_le_hyp_10530.trans (mono ((ideal_mem_lem_130 g').trans (ideal_mem_lem_130 _)))
  have hb1 := h_step_hyp_36490 b
  have h_sum_mem_hyp_36 : tensorPower * l + (tensorPower * D + D') + card 𝒞 ≤ G b := by
    have h1 : tensorPower * l ≤ b * b := Nat.mul_le_mul h_le_hyp_9674 (by omega)
    have h2 : tensorPower * D ≤ b * b := Nat.mul_le_mul h_le_hyp_9674 (by omega)
    nlinarith
  have h_mem_hyp_1784 : ∀ f : 𝒞, IsWittSubspaceLePred56 (G b) { f.1 with N := tensorPower * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (h_le_hyp_13158.trans (ideal_mem_lem_130 b)), ?_⟩
    have h3 : tensorPower * f.1.N ≤ b * b := Nat.mul_le_mul h_le_hyp_9674 (by omega)
    change f.1.ε + tensorPower * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, h_step_hyp_5384, h_step_hyp_35400, formHeight, h_step_hyp_29500⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := tensorPower * f.1.N })
    (tensorPower * l) (tensorPower * D + D') (G b) (witt_subspace_prop_lem_252 (hgg'.trans (h_le_hyp_13158.trans (ideal_mem_lem_130 b))) supp_coeff_le_of_mvpoly_poly_lem_80) h_sum_mem_hyp_36
    h_mem_hyp_1784
  have h_mem_hyp_342 : 𝒜.SchemesCurvesNs68 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_step_hyp_43780, h_step_hyp_37974, hR₀⟩ := h_step_hyp_44314 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_step_hyp_43780 h_step_hyp_37974
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧
        WittSubspaceNs76.PolynomialRingsNs232 𝓜 { f.1 with N := tensorPower * f.1.N } (tensorPower * l) (tensorPower * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_step_hyp_24014, h_step_hyp_47318⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_step_hyp_24014 h_step_hyp_47318
    choose R h_step_hyp_58844 h_poly_hyp_88 using hR
    refine ⟨m, Q, A, R, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, fun i => ⟨witt_subspace_mem_lem_182 (hA i).1 ?_,
      fun f => ⟨witt_subspace_mem_lem_182 (h_step_hyp_58844 i f) ?_, formHeight p n c f (Q i) (R i f) (h_poly_hyp_88 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with h_step_hyp_23046
  have h_le_hyp_5108 : b ≤ g₂ := (ideal_mem_lem_130 b).trans (ideal_mem_lem_130 _)
  have h_le_hyp_13440 : e ≤ g₂ := h_le_hyp_5278.trans (mono (mono (mono (mono (mono hgg')))))
  have h_le_hyp_430 : 4 ≤ g₂ := witt_subspace_le_lem_590 mvpolyPolyDef_250 _
  have h_lt_hyp_1934 : g₂ ≤ G g₂ := ideal_mem_lem_130 g₂
  have h_log_sum_mem_hyp_2 : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (TowerConstants Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [TowerConstants, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := witt_subspace_le_lem_1312 mvpolyPolyDef_250 g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ h_le_hyp_430
    omega
  have h_eq_hyp_9244 : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (h_le_hyp_13158.trans (h_le_hyp_5108.trans h_lt_hyp_1934))
  have h_step_hyp_26652 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast h_le_hyp_13158.trans (h_le_hyp_5108.trans h_lt_hyp_1934)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, h_eq_hyp_8450⟩ := product γ (Fin s) Bool (TowerConstants Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (h_step_hyp_35400 I tensorLiouvilleDef_128) h_mem_hyp_342 h_log_sum_mem_hyp_2 (witt_subspace_prop_lem_654 h_lt_hyp_1934 h_step_hyp_5384)
    (by rw [mul_one]; exact_mod_cast (h_le_hyp_430.trans h_lt_hyp_1934).trans' (by norm_num))
    (max_le (max_le (h_mem_hyp_1704.trans h_eq_hyp_9244) (hC'.trans h_step_hyp_26652)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right h_step_hyp_26652 hr0.le))
  have h_lt_hyp_184 : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have val_fld_4214 : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast mvpoly_poly_le_lem_240 hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right val_fld_4214 h_lt_hyp_184.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg val_fld_2606 core_arithmetic_eq_lem_15176 hu hdl hW h_le_hyp_4608 ha hb horder
  have matrix_eq_zero_lem_168 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) h_lt_hyp_184.le).le
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -⟩ := tensorLiouvilleDef_128 F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_le_hyp_4608
  have abs_sum_le_lem_246 : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_hyp_11244 : ∀ (κ : WittSubspaceNs76 Φ B s) (l₀ D₀ : ℕ), κ.wittSubspaceDef_534 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (abs_sum_le_lem_246 _)) (pow_ne_zero _ (abs_sum_le_lem_246 _))) (Units.ne_zero _)
  obtain ⟨hD0, h_prod_ne_zero_hyp_6, hz, hβ⟩ := h_step_hyp_29500 F c t ϑ v u hdl hW h_le_hyp_4608
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx matrix_eq_zero_lem_168
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have h_eq_hyp_9734 : (fun f : 𝒞 => mvpolyPolyDef_1352 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      abelianHeightsDef_36 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.wittSubspaceDef_534 𝓜 l D v u ^ tensorPower * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [WittSubspaceNs76.wittSubspaceDef_534, Units.val_pow_eq_pow_val]
    ring
  have hsum := witt_subspace_eq_of_inf_place_fin_place_lem_10 (fun f : 𝒞 => f.1.wittSubspaceDef_534 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_step_hyp_11244 _ _ _) (fun f => abs_sum_le_lem_246 _) tensorPower D' a' b'
  have hS : infPlaceFinPlaceDef_2 (fun f : 𝒞 => f.1.wittSubspaceDef_534 𝓜 l D v u) a' b' =
      infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ infPlaceFinPlaceDef_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := fin_place_log_height_le_of_inf_place_lem_4 fin_place_supp_eq_lem v abs_sum_le_lem_246 (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := core_arithmetic_eq_lem_15176 g
      rw [AbcStatement.ht, hd, div_le_iff₀ core_arithmetic_exists_lem_828] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) matrix_eq_zero_lem_168
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 core_arithmetic_exists_lem_828.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_6708 : (D' : ℝ) * card Φ * max C 0 + 1 ≤ tensorPower := by
    have prop_fld_2190 : max C 0 ≤ (g : ℝ) := max_le h_mem_hyp_1704 (Nat.cast_nonneg g)
    rw [h_step_hyp_55388]
    push_cast
    gcongr
  have h_step_hyp_30152 : 1 * J ≤ infPlaceFinPlaceDef_2 (fun f : 𝒞 => mvpolyPolyDef_1352 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      abelianHeightsDef_36 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_eq_hyp_9734, hsum, hS]
    have h_le_hyp_3272 : 0 ≤ (d : ℝ) * J := mul_nonneg core_arithmetic_exists_lem_828.le matrix_eq_zero_lem_168
    have h1 : (tensorPower : ℝ) * (d * J) ≤ tensorPower * infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * infPlaceFinPlaceDef_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ tensorPower * (d * J) :=
      mul_le_mul_of_nonneg_right h_eq_hyp_6708 h_le_hyp_3272
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast core_arithmetic_exists_lem_828
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left matrix_eq_zero_lem_168 core_arithmetic_eq_lem_3242
    linarith
  have h_step_hyp_22746 : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact h_eq_hyp_8450 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← witt_subspace_prop_of_mvpoly_poly_lem_138 i]
        exact (core_arithmetic_eq_lem_15176 _).trans (hle _ h_step_hyp_22746)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (val_fld_2606.trans (hle _ h_step_hyp_22746)) hD0 h_prod_ne_zero_hyp_6
    (fun f h0 => h_step_hyp_11244 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) h_step_hyp_30152

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
