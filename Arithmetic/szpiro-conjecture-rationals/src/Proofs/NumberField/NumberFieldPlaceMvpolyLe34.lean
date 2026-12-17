module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.NumberField.NumberFieldPlaceFinrankMem
public import Proofs.NumberField.NumberFieldPlaceFinset

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 Height aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

private theorem aux_le_lem_8782 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_4312 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (aux_le_lem_8782 hG b))

private theorem aux_le_lem_4755 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_7166 {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => aux_le_lem_4312 h.1 x) hi b).trans (h.2 b)

private theorem aux_lem_27466 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_7283 {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_lem_27466 h (hq.2 k)⟩

private theorem aux_lem_8784 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : AuxNs400 γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : AuxNs4843 g 𝓜) : AuxNs4843 g' 𝓜 :=
  ⟨hM.1.trans h, aux_lem_27466 h hM.2.1, aux_lem_7283 h hM.2.2.1,
    fun f => aux_lem_7283 h (hM.2.2.2.1 f), fun β => aux_lem_27466 h (hM.2.2.2.2 β)⟩

private theorem aux_lem_21422 {γ ι ζ φ : Type} {𝒜 : aux_sym_280 γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : AuxNs3237 g 𝒜) : AuxNs3237 g' 𝒜 :=
  ⟨aux_lem_27466 h hA.1, aux_lem_7283 h hA.2.1, fun f i => aux_lem_7283 h (hA.2.2.1 f i),
    fun f => aux_lem_7283 h (hA.2.2.2 f)⟩

private theorem aux_le_lem_10396 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (aux_le_lem_8782 hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem aux_lem_5246 : AuxNs2647 := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C aux_sym_6193 hcomp aux_sym_7917 hn hnk h_step_21196
  have aux_sym_1876 := hG.1
  have mono := aux_sym_1876.1
  have aux_sym_6294 := aux_le_lem_4312 aux_sym_1876
  have h_step_32201 := aux_le_lem_8782 aux_sym_1876
  have aux_sym_2965 := aux_sym_7917.1
  obtain ⟨D', h_step_52658, hD'⟩ := family γ Φ B s 𝓜 I g aux_sym_6193 hcomp aux_sym_7917 n hn
  set aux_sym_9569 : ℕ := D' * card Φ * g + 1 with h_step_49048
  obtain ⟨e, h_step_38746, he⟩ := hD' k aux_sym_9569
  have hgm : g ≤ G (G g) := (aux_sym_6294 g).trans (aux_sym_6294 _)
  have h_step_37821 : D' ≤ G (G g) := by
    refine h_step_52658.trans (mono ?_)
    have := aux_le_lem_10396 aux_sym_1876 g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have h_step_31090 : aux_sym_9569 ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := h_step_32201 (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have h_step_18935 : e ≤ G (G (G (G (G g)))) := by
    refine h_step_38746.trans (mono ?_)
    have h1 := aux_le_lem_10396 aux_sym_1876 (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (aux_sym_6294 _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, h_step_18935.trans (aux_le_lem_7166 hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize h_step_39156
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have h_step_37510 : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with h_step_42297
  have h_step_47411 : g' ≤ b := (aux_sym_6294 g').trans ((aux_sym_6294 _).trans (aux_sym_6294 _))
  have h_step_34439 : aux_sym_9569 ≤ b := h_step_31090.trans (mono (mono (mono hgg')))
  have h_step_27686 : D' ≤ b := h_step_37821.trans ((mono (mono hgg')).trans (aux_sym_6294 _))
  have hcb : card 𝒞 ≤ b := h_step_37510.trans (mono ((aux_sym_6294 g').trans (aux_sym_6294 _)))
  have hb1 := h_step_32201 b
  have h_step_12448 : aux_sym_9569 * l + (aux_sym_9569 * D + D') + card 𝒞 ≤ G b := by
    have h1 : aux_sym_9569 * l ≤ b * b := Nat.mul_le_mul h_step_34439 (by omega)
    have h2 : aux_sym_9569 * D ≤ b * b := Nat.mul_le_mul h_step_34439 (by omega)
    nlinarith
  have h_step_22216 : ∀ f : 𝒞, auxDef_3393 (G b) { f.1 with N := aux_sym_9569 * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (h_step_47411.trans (aux_sym_6294 b)), ?_⟩
    have h3 : aux_sym_9569 * f.1.N ≤ b * b := Nat.mul_le_mul h_step_34439 (by omega)
    change f.1.ε + aux_sym_9569 * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, h_step_4732, h_step_31211, aux_sym_9179, h_step_26073⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := aux_sym_9569 * f.1.N })
    (aux_sym_9569 * l) (aux_sym_9569 * D + D') (G b) (aux_lem_8784 (hgg'.trans (h_step_47411.trans (aux_sym_6294 b))) aux_sym_7917) h_step_12448
    h_step_22216
  have h_step_3908 : 𝒜.AuxNs664 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_step_38679, h_step_33536, hR₀⟩ := h_step_39156 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, aux_sym_8921, h_step_36098, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_step_38679 h_step_33536
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧
        aux_sym_371.AuxNs781 𝓜 { f.1 with N := aux_sym_9569 * f.1.N } (aux_sym_9569 * l) (aux_sym_9569 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_step_21281, h_step_41829⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_step_21281 h_step_41829
    choose R h_step_52087 h_step_50592 using hR
    refine ⟨m, Q, A, R, h, hh, aux_sym_8921, h_step_36098, fun i => ⟨aux_sym_3449 (hA i).1 ?_,
      fun f => ⟨aux_sym_3449 (h_step_52087 i f) ?_, aux_sym_9179 p n c f (Q i) (R i f) (h_step_50592 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with h_step_20412
  have h_step_18351 : b ≤ g₂ := (aux_sym_6294 b).trans (aux_sym_6294 _)
  have h_step_48442 : e ≤ g₂ := h_step_18935.trans (mono (mono (mono (mono (mono hgg')))))
  have h_step_1521 : 4 ≤ g₂ := aux_le_lem_4755 aux_sym_1876 _
  have h_step_46606 : g₂ ≤ G g₂ := aux_sym_6294 g₂
  have h_step_11829 : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (AuxStruct14 Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [AuxStruct14, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := aux_le_lem_10396 aux_sym_1876 g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ h_step_1521
    omega
  have h_step_52882 : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (h_step_47411.trans (h_step_18351.trans h_step_46606))
  have h_step_23582 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast h_step_47411.trans (h_step_18351.trans h_step_46606)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, h_step_48339⟩ := product γ (Fin s) Bool (AuxStruct14 Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (h_step_31211 I aux_sym_6193) h_step_3908 h_step_11829 (aux_lem_21422 h_step_46606 h_step_4732)
    (by rw [mul_one]; exact_mod_cast (h_step_1521.trans h_step_46606).trans' (by norm_num))
    (max_le (max_le (h_step_21196.trans h_step_52882) (hC'.trans h_step_23582)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right h_step_23582 hr0.le))
  have h_step_4685 : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have aux_sym_7004 : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast aux_le_lem_7166 hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right aux_sym_7004 h_step_4685.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg aux_sym_4395 aux_sym_6589 hu hdl hW h_step_16731 ha hb horder
  have aux_sym_5952 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) h_step_4685.le).le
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
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have h_step_55675 : (fun f : 𝒞 => mvpolyPolyEvalDef_14 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      aux_sym_636 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u ^ aux_sym_9569 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [aux_sym_371.aux_sym_5421, Units.val_pow_eq_pow_val]
    ring
  have hsum := eq_of_number_field_place_lem_15 (fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_step_9876 _ _ _) (fun f => aux_sym_10642 _) aux_sym_9569 D' a' b'
  have hS : numberFieldPlaceLogDef_2 (fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u) a' b' =
      numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := place_log_le_of_number_field_lem_6 aux_lem_3898 v aux_sym_10642 (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := aux_sym_6589 g
      rw [aux_sym_4157.ht, hd, div_le_iff₀ aux_sym_6653] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_5952
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 aux_sym_6653.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_38512 : (D' : ℝ) * card Φ * max C 0 + 1 ≤ aux_sym_9569 := by
    have aux_sym_10051 : max C 0 ≤ (g : ℝ) := max_le h_step_21196 (Nat.cast_nonneg g)
    rw [h_step_49048]
    push_cast
    gcongr
  have h_step_26621 : 1 * J ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 => mvpolyPolyEvalDef_14 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      aux_sym_636 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_step_55675, hsum, hS]
    have h_step_11957 : 0 ≤ (d : ℝ) * J := mul_nonneg aux_sym_6653.le aux_sym_5952
    have h1 : (aux_sym_9569 : ℝ) * (d * J) ≤ aux_sym_9569 * numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * numberFieldPlaceLogDef_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ aux_sym_9569 * (d * J) :=
      mul_le_mul_of_nonneg_right h_step_38512 h_step_11957
    have aux_sym_1538 : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast aux_sym_6653
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left aux_sym_5952 aux_sym_1538
    linarith
  have h_step_20122 : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact h_step_48339 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← aux_sym_5102 i]
        exact (aux_sym_6589 _).trans (hle _ h_step_20122)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (aux_sym_4395.trans (hle _ h_step_20122)) hD0 h_step_30850
    (fun f h0 => h_step_9876 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) h_step_26621

end aux_sym_5167.V.aux_sym_7037.AuxNs207
