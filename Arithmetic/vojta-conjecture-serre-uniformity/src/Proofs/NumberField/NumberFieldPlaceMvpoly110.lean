module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPlaceFinrankMem
public import Proofs.NumberField.NumberFieldPlaceFinset

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 Height aux_sym_5167.V.aux_sym_280 aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.AuxNs272
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

namespace AuxNs2647

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 g q)
    (hg : g ≤ g') : AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => aux_sym_6714 (h.2 k) hg⟩

theorem aux_lem_33018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : AuxNs400 γ s Φ B}
    {g g' : ℕ} (h : AuxNs4843 g 𝓜) (hg : g ≤ g') : AuxNs4843 g' 𝓜 :=
  ⟨h.1.trans hg, aux_sym_6714 h.2.1 hg, of_mvpoly_poly_lem_7 h.2.2.1 hg, fun f => of_mvpoly_poly_lem_7 (h.2.2.2.1 f) hg,
    fun β => aux_sym_6714 (h.2.2.2.2 β) hg⟩

theorem aux_lem_11972 {γ ι ζ φ : Type} {𝒜 : aux_sym_280 γ ι ζ φ} {g g' : ℕ} (h : AuxNs3237 g 𝒜) (hg : g ≤ g') :
    AuxNs3237 g' 𝒜 :=
  ⟨aux_sym_6714 h.1 hg, of_mvpoly_poly_lem_7 h.2.1 hg, fun f i => of_mvpoly_poly_lem_7 (h.2.2.1 f i) hg,
    fun f => of_mvpoly_poly_lem_7 (h.2.2.2 f) hg⟩

variable {G : ℕ → ℕ}

theorem aux_le_lem_10322 (hG : aux_sym_8606 G) {g n D' φ : ℕ} (hn : n ≤ g) (hD : D' ≤ G (g + n)) (hφ : φ ≤ g) :
    D' * φ * g + 1 ≤ G^[5] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.aux_sym_266 h0 (hn.trans h0)
  have h2 : D' ≤ G^[2] g := hD.trans (hG.aux_le_lem_6 h1)
  have h3 : D' * φ ≤ G^[3] g := hG.aux_sym_351 h2 (hG.up (hφ.trans h0) (by norm_num))
  have h4 : D' * φ * g ≤ G^[4] g := hG.aux_sym_351 h3 (hG.up h0 (by norm_num))
  exact hG.aux_sym_266 h4 (by have := hG.aux_le_lem_9459 4 g; omega)

theorem aux_le_lem_68 (hG : aux_sym_8606 G) {g n k a e : ℕ} (hnk : n + k ≤ g) (ha : a ≤ G^[5] g) (he : e ≤ G (g + n + k + a)) :
    e ≤ G^[7] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.aux_sym_266 h0 (by omega)
  have h2 : g + n + k ≤ G^[2] g := hG.aux_sym_266 h1 (hG.up (show k ≤ G^[0] g by omega) (by norm_num))
  have aux_sym_10106 : g + n + k + a ≤ G^[6] g := hG.aux_sym_266 (hG.up h2 (by norm_num)) ha
  exact he.trans (hG.aux_le_lem_6 aux_sym_10106)

theorem aux_le_lem_5206 (hG : aux_sym_8606 G) {g' a D' : ℕ} (ha : a ≤ G^[5] g') (hD : D' ≤ G^[2] g') :
    a * g' + D' + G g' ≤ G^[8] g' := by
  have aux_sym_10106 : a * g' ≤ G^[6] g' := hG.aux_sym_351 ha (hG.aux_sym_582 5 g')
  have h7 : a * g' + D' ≤ G^[7] g' := hG.aux_sym_266 (hG.up aux_sym_10106 (by norm_num)) (hG.up hD (by norm_num))
  exact hG.aux_sym_266 h7 (hG.up (hG.aux_le_lem_6 (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))

theorem aux_le_lem_6048 (hG : aux_sym_8606 G) {g' h e : ℕ} (hh : h ≤ G^[8] g') (he : e ≤ G^[7] g') :
    G h + 8 * (g' + e + G g' + 1) ≤ G^[12] g' := by
  have h_step_21241 : g' + e ≤ G^[8] g' := hG.aux_sym_266 (hG.aux_sym_582 7 g') he
  have h_step_256 : g' + e + G g' ≤ G^[9] g' :=
    hG.aux_sym_266 h_step_21241 (hG.up (hG.aux_le_lem_6 (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))
  have h_step_42554 : g' + e + G g' + 1 ≤ G^[10] g' := hG.aux_sym_266 h_step_256 (by have := hG.aux_le_lem_9459 9 g'; omega)
  have h_step_11541 : 8 * (g' + e + G g' + 1) ≤ G^[11] g' :=
    hG.aux_sym_351 (by have := hG.aux_le_lem_9459 10 g'; omega) h_step_42554
  exact hG.aux_sym_266 (hG.up (hG.aux_le_lem_6 hh) (by norm_num)) h_step_11541

end AuxNs2647

open AuxNs2647 in
theorem aux_lem_5246 : AuxNs2647 := by
  intro G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C aux_sym_6193 hcomp aux_sym_9596 hn hnk h_step_21196
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨D', h_step_52658, hD'⟩ := family γ Φ B s 𝓜 I g aux_sym_6193 hcomp aux_sym_9596 n hn
  set aux_sym_9569 : ℕ := D' * Fintype.card Φ * g + 1 with h_step_49048
  have h_step_51682 : aux_sym_9569 ≤ G^[5] g := aux_le_lem_10322 hG (by omega) h_step_52658 (by have := aux_sym_9596.1; omega)
  obtain ⟨e, h_step_38746, he⟩ := hD' k aux_sym_9569
  have heG : e ≤ G^[7] g := aux_le_lem_68 hG hnk h_step_51682 h_step_38746
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ d g' C' r hg' hC' hr aux_sym_2965 h_step_39156 => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hcard := aux_sym_9596.1
  obtain ⟨hfin, h_step_40890⟩ := count Φ B s g' (by omega)
  have h_step_14191 : 𝒞 ⊆ {κ : aux_sym_371 Φ B s | auxDef_3393 g' κ} := fun κ hκ => aux_sym_2965 κ hκ
  have h𝒞 : 𝒞.Finite := hfin.subset h_step_14191
  have : Fintype 𝒞 := h𝒞.fintype
  have h_step_24378 : Fintype.card 𝒞 ≤ G g' := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard h_step_14191 hfin).trans h_step_40890
  have h_step_36582 : 1 ≤ aux_sym_9569 := by omega
  set g'' : ℕ := aux_sym_9569 * g' + D' + G g' with h_step_45261
  have h_step_35873 : g' ≤ g'' := (Nat.le_mul_of_pos_left g' h_step_36582).trans (by omega)
  have h_step_52919 : g'' ≤ G^[8] g' :=
    aux_le_lem_5206 hG (h_step_51682.trans (hG.aux_sym_3857 le_rfl hgg')) (h_step_52658.trans ((hG.aux_le_lem_6
      (hG.aux_sym_266 (show g ≤ G^[0] g from le_rfl) ((show n ≤ g by omega).trans le_rfl))).trans (hG.aux_sym_3857 le_rfl hgg')))
  have h_step_54600 : aux_sym_9569 * l + (aux_sym_9569 * D + D') + Fintype.card 𝒞 ≤ g'' := by
    have : aux_sym_9569 * l + aux_sym_9569 * D ≤ aux_sym_9569 * g' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize : ∀ f : 𝒞, auxDef_3393 g'' { f.1 with N := aux_sym_9569 * f.1.N } := fun f =>
    ⟨fun i => ((aux_sym_2965 f.1 f.2).1 i).trans h_step_35873, by
      have h1 := (aux_sym_2965 f.1 f.2).2
      show f.1.ε + aux_sym_9569 * f.1.N ≤ g''
      have h2 : f.1.ε + aux_sym_9569 * f.1.N ≤ aux_sym_9569 * g' := by nlinarith
      omega⟩
  obtain ⟨𝒜, h_step_191, h_step_31211, aux_sym_9179, h_step_26073⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := aux_sym_9569 * f.1.N }) (aux_sym_9569 * l)
    (aux_sym_9569 * D + D') g'' (aux_lem_33018 aux_sym_9596 (hgg'.trans h_step_35873)) h_step_54600 hsize
  have h_step_3908 : 𝒜.AuxNs664 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_step_38679, h_step_33536, hR₀⟩ := h_step_39156 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, aux_sym_8921, h_step_36098, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_step_38679 h_step_33536
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧
        aux_sym_371.AuxNs781 𝓜 { f.1 with N := aux_sym_9569 * f.1.N } (aux_sym_9569 * l) (aux_sym_9569 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_step_21281, h_step_41829⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_step_21281 h_step_41829
    choose R h_step_52087 h_step_50592 using hR
    refine ⟨m, Q, A, R, h, hh, aux_sym_8921, h_step_36098, fun i => ⟨aux_sym_3449 (hA i).1 ?_, fun f => ⟨aux_sym_3449 (h_step_52087 i f) ?_,
      aux_sym_9179 p n c f (Q i) (R i f) (h_step_50592 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  set aux_sym_10767 : ℕ := G g'' + 8 * (g' + e + G g' + 1) with h_step_47951
  have h_step_14423 : aux_sym_10767 ≤ G^[12] g' := aux_le_lem_6048 hG h_step_52919 (heG.trans (hG.aux_sym_3857 le_rfl hgg'))
  have h_step_47262 : g' ≤ aux_sym_10767 := by omega
  have hsum : n + max e p₀ + e + d + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
      Fintype.card (AuxStruct14 Φ s) + Fintype.card 𝒞 ≤ aux_sym_10767 := by
    have hmax : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h0)
    linarith
  have h_step_5293 : max (max C C') 0 ≤ (aux_sym_10767 : ℝ) := by
    have h1 : (g : ℝ) ≤ aux_sym_10767 := Nat.cast_le.2 (hgg'.trans h_step_47262)
    have h2 : (g' : ℝ) ≤ aux_sym_10767 := Nat.cast_le.2 h_step_47262
    exact max_le (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have h_step_29253 : 1 ≤ (aux_sym_10767 : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_47262) hr0.le)
  obtain ⟨ρ, h_step_22850, h_step_48339⟩ := product γ (Fin s) Bool (AuxStruct14 Φ s) 𝒞 𝒜 I n (max e p₀) e d aux_sym_10767 1 (max (max C C') 0) r
    trivial hn (h_step_31211 I aux_sym_6193) h_step_3908 hsum (aux_lem_11972 h_step_191 (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ aux_sym_10767 by omega)) h_step_5293 h_step_29253
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G aux_sym_10767) : (0 : ℝ) ≤ G aux_sym_10767) (not_lt.1 h0)
    linarith
  have hGG' : (G aux_sym_10767 : ℝ) ≤ G' g' := Nat.cast_le.2 (hL.le (hG.aux_le_lem_6 h_step_14423) (by norm_num))
  refine ⟨ρ, h_step_22850.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg aux_sym_4395 aux_sym_6589 hu hdl hW h_step_16731 ha hb horder
  have aux_sym_5952 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have aux_sym_6653 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, aux_sym_5102, -, -⟩ := aux_sym_6193 F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_step_16731
  have aux_sym_10642 : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_9876 : ∀ (κ : aux_sym_371 Φ B s) (l₀ D₀ : ℕ), κ.aux_sym_5421 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (aux_sym_10642 _)) (pow_ne_zero _ (aux_sym_10642 _))) (Units.ne_zero _)
  obtain ⟨hD0, h_step_30850, hz, hβ⟩ := h_step_26073 F c t ϑ v u hdl hW h_step_16731
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx aux_sym_5952
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have h_step_55675 : (fun f : 𝒞 => mvpolyPolyEvalDef_14 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      aux_sym_636 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u ^ aux_sym_9569 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [aux_sym_371.aux_sym_5421, Units.val_pow_eq_pow_val]
    ring
  have h_step_35674 := eq_of_number_field_place_lem_15 (fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_step_9876 _ _ _) (fun f => aux_sym_10642 _) aux_sym_9569 D' a' b'
  have hS : numberFieldPlaceLogDef_2 (fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u) a' b' =
      numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := place_log_le_of_number_field_lem_6 aux_lem_3898 v aux_sym_10642 (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := aux_sym_6589 g
      rw [aux_sym_4157.ht, hd, div_le_iff₀ aux_sym_6653] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_5952
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 aux_sym_6653.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_38512 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ aux_sym_9569 := by
    have h1 : max C 0 ≤ (g : ℝ) := max_le h_step_21196 (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * Fintype.card Φ * max C 0 ≤ D' * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h_step_49048]
    push_cast
    linarith
  have h_step_26621 : 1 * J ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 => mvpolyPolyEvalDef_14 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      aux_sym_636 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_step_55675, h_step_35674, hS]
    have h_step_11957 : 0 ≤ (d : ℝ) * J := mul_nonneg aux_sym_6653.le aux_sym_5952
    have h1 : (aux_sym_9569 : ℝ) * (d * J) ≤ aux_sym_9569 * numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * numberFieldPlaceLogDef_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ aux_sym_9569 * (d * J) :=
      mul_le_mul_of_nonneg_right h_step_38512 h_step_11957
    have hdn : 0 < d := by exact_mod_cast aux_sym_6653
    have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left aux_sym_5952 aux_sym_1538
    linarith
  exact h_step_48339 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← aux_sym_5102 i]
        exact (aux_sym_6589 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (aux_sym_4395.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_step_30850
    (fun f h0 => h_step_9876 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) h_step_26621

end aux_sym_5167.V.aux_sym_7037.AuxNs207
