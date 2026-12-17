module
public import Proofs.WittVector.WittNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286

variable {G : ℕ → ℕ}

private theorem aux_sym_5016 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => aux_sym_5016 hG b) hij b).trans (hG.1.iterate j hb)

private theorem aux_le_lem_11 (hG : aux_sym_8606 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (aux_le_lem_5421 hG hij hb)

private theorem aux_le_lem_6001 (hG : aux_sym_8606 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem aux_le_lem_9459 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := aux_le_lem_11 hG hx (le_max_left i j) le_rfl
  have hy' := aux_le_lem_11 hG hy (le_max_right i j) le_rfl
  have := aux_le_lem_6001 hG (max i j) b
  nlinarith

private theorem aux_le_lem_5201 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := aux_le_lem_11 hG hx (le_max_left i j) le_rfl
  have hy' := aux_le_lem_11 hG hy (le_max_right i j) le_rfl
  have := aux_le_lem_6001 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem aux_le_lem_5100 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := aux_le_lem_11 hG hx (le_max_left i j) le_rfl
  have hy' := aux_le_lem_11 hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem aux_le_lem_9989 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (aux_le_lem_11 hG hx (le_max_left i j) le_rfl)
    (aux_le_lem_11 hG hy (le_max_right i j) le_rfl)

private theorem aux_le_lem_3842 (hG : aux_sym_8606 G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem aux_sym_3449 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDef_45 p dep K ω y := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem aux_lem_31203 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem aux_lem_7336 : primeDef_156 := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs h_step_55611
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, h_step_11552, hU⟩ := univ γ Φ B s 𝓜 g h_step_55611
  have hsg : s ≤ G^[0] g := by have := h_step_55611.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := h_step_55611.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans h_step_11552
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans h_step_11552
  have hE := aux_le_lem_5201 hG (aux_le_lem_5201 hG (aux_le_lem_5201 hG
    (aux_le_lem_3842 hG (k := 100) (by norm_num) g) hBg) (aux_le_lem_5201 hG (aux_le_lem_9459 hG hρ
      (aux_le_lem_3842 hG (k := 1) (by norm_num) g)) (aux_le_lem_5100 hG hg₁ hsg)))
    (aux_le_lem_5100 hG (aux_le_lem_5201 hG (aux_le_lem_5201 hG
      (aux_le_lem_3842 hG (k := 2000) (by norm_num) g) hg₁)
      (aux_le_lem_5100 hG hsg (aux_le_lem_3842 hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (aux_le_lem_11 hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize h_step_29206 : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := aux_le_lem_5201 hG (aux_le_lem_5201 hG (aux_le_lem_5201 hG
    (aux_le_lem_3842 hG (k := 27) (by norm_num) b) (aux_le_lem_11 hG hg₁ le_rfl hb))
    (aux_le_lem_5100 hG (aux_le_lem_11 hG hsg le_rfl hb) (aux_le_lem_3842 hG (k := 2)
      (by norm_num) b)))
    (aux_le_lem_5201 hG (aux_le_lem_3842 hG (k := 4) (by norm_num) b)
      (aux_le_lem_11 hG h_step_29206.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have h_step_3241 := aux_le_lem_9459 hG (hD le_rfl) (aux_le_lem_5201 hG
      (aux_le_lem_3842 hG (k := 4) (by norm_num) g) h_step_29206.ge)
    exact (aux_le_lem_11 hG h_step_3241 (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have aux_sym_8119 := aux_le_lem_11 hG hsg le_rfl hl
  have h_step_8071 := aux_le_lem_11 hG h_step_29206.ge le_rfl hl
  have h1 := aux_le_lem_3842 hG (k := 1) (by norm_num) (g + l)
  have h2 := aux_le_lem_3842 hG (k := 2) (by norm_num) (g + l)
  have h_step_49870 := aux_le_lem_5201 hG (aux_le_lem_3842 hG (k := 4) (by norm_num) (g + l)) h_step_8071
  have h_step_7046 := aux_le_lem_5100 hG h2 hll
  have hW := aux_le_lem_9459 hG (aux_le_lem_5201 hG (aux_le_lem_5201 hG h_step_7046 aux_sym_8119)
    (aux_le_lem_9459 hG hll h_step_49870)) h_step_49870
  have hK := aux_le_lem_9989 hG (aux_le_lem_5201 hG aux_sym_8119 (aux_le_lem_9459 hG (aux_le_lem_9459 hG hll h_step_49870)
    h1)) (aux_le_lem_9989 hG (aux_le_lem_9459 hG (hD hl) (aux_le_lem_5201 hG
      (aux_le_lem_3842 hG (k := 4) (by norm_num) (g + l)) hW)) (aux_le_lem_5201 hG h2 h_step_7046))
  have h_step_41918 := aux_le_lem_9459 hG (aux_le_lem_9459 hG (aux_le_lem_9459 hG h_step_7046 h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (aux_le_lem_11 hG h_step_41918 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have h_step_35244 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, h_step_49032, h_step_23999, M, hM⟩ := hU I hI (WittVector p (aux_sym_1256.aux_sym_7932 p)) c hc
  obtain ⟨Q, h_step_17208, h_step_17269, hQ⟩ :=
    loc p (WittVector p (aux_sym_1256.aux_sym_7932 p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_step_17208, aux_sym_3449 h_step_17269 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, h_step_29834, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, aux_sym_3449 h_step_29834 hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := aux_lem_31203 hi (lt_of_le_of_lt (hA i) h_step_35244)
    obtain ⟨R, h_step_29834, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, aux_sym_3449 h_step_29834 hR, hF⟩
  · obtain ⟨R, h_step_29834, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, aux_sym_3449 h_step_29834 hR, hF⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
