module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286
open Fintype (card)

private theorem aux_sym_3449 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDef_45 p dep K ω y := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem aux_lem_31203 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

private theorem aux_le_lem_6633 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans (hG.aux_le_lem_152 b)

private theorem aux_lem_33159 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b g ρ s m : ℕ} (hg : g ≤ G^[3] b) (hρ : ρ ≤ G^[3] b)
    (hs : s ≤ G^[3] b) (hm : m ≤ G^[3] b) :
    100 * m * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s ≤ G^[7] b := by
  have x₁ : 100 * m ≤ G^[4] b := hG.aux_sym_351 (aux_le_lem_6633 hG (by norm_num)) hm
  have x₂ : (ρ + 1) * g ^ s ≤ G^[5] b :=
    hG.aux_sym_351 (hG.aux_sym_266 hρ (aux_le_lem_6633 hG (by norm_num))) (hG.aux_sym_32 hg hs)
  have x₃ : 2000 * g * s ^ 3 ≤ G^[5] b :=
    hG.aux_sym_351 (hG.aux_sym_351 (aux_le_lem_6633 hG (by norm_num)) hg) (hG.aux_sym_32 hs (aux_le_lem_6633 hG (by norm_num)))
  exact hG.aux_sym_351 (hG.aux_sym_351 (hG.up x₁ (by norm_num)) x₂) (hG.aux_sym_32 x₃ (hG.up hs (by norm_num)))

private theorem aux_le_lem_68 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b g s c : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) : 27 * g * s ^ 2 * (4 * c) ≤ G^[10] b :=
  hG.aux_sym_351 (hG.aux_sym_351 (hG.aux_sym_351 (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num)) (hG.up hg (by norm_num)))
    (hG.aux_sym_32 (hG.up hs (by norm_num)) (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num))))
    (hG.up (hG.aux_sym_351 (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num)) hc) (by norm_num))

private theorem aux_sym_10940 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b g s c l : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) (hl : l ≤ G^[3] b) :
    2 ^ l + 1 + (2 ^ l * s * (l + 4 * c) + 4 * c) + max (s * (l + 4 * c + 1))
      (max (27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c)) (2 * 2 ^ l)) ≤ G^[14] b := by
  have e : 2 ^ l ≤ G^[4] b := hG.aux_sym_1341 hl
  have h_step_28687 : 4 * c ≤ G^[8] b := hG.aux_sym_351 (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num)) hc
  have n : 2 ^ l + 1 ≤ G^[5] b := hG.aux_sym_266 e (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num))
  have lc : l + 4 * c ≤ G^[9] b := hG.aux_sym_266 (hG.up hl (by norm_num)) h_step_28687
  have w : 2 ^ l * s * (l + 4 * c) + 4 * c ≤ G^[11] b :=
    hG.aux_sym_266 (hG.aux_sym_351 (hG.up (hG.aux_sym_351 e (hG.up hs (by norm_num))) (by norm_num)) lc) (hG.up h_step_28687 (by norm_num))
  have k₁ : s * (l + 4 * c + 1) ≤ G^[11] b :=
    hG.aux_sym_351 (hG.up hs (by norm_num)) (hG.aux_sym_266 lc (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num)))
  have k₂ : 27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c) ≤ G^[13] b :=
    hG.aux_sym_266 (hG.up (aux_le_lem_68 hG hg hs hc) (by norm_num))
      (hG.aux_sym_351 (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num)) w)
  have k₃ : 2 * 2 ^ l ≤ G^[5] b := hG.aux_sym_351 (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num)) e
  exact hG.aux_sym_266 (hG.up (hG.aux_sym_266 (hG.up n (by norm_num)) w) (by norm_num))
    (max_le (hG.up k₁ (by norm_num)) (max_le k₂ (hG.up k₃ (by norm_num))))

theorem aux_lem_7336 : primeDef_156 := by
  intro hom loc G G' hL univ γ Φ B _ _ _ s 𝓜 g₀ hs hB
  classical
  have hG := hL.1
  obtain ⟨g, ρ, h_step_11552, hU⟩ := univ γ Φ B s 𝓜 g₀ hB
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s := ⟨_, rfl⟩
  have aux_sym_514 : 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' := by
    rw [hc']; exact Nat.lt_two_pow_self
  have hsB : s + card B ≤ g₀ := by have := hB.1; omega
  have atoms : ∀ b, g₀ ≤ b → g ≤ G^[3] b ∧ s ≤ G^[3] b ∧ c' ≤ G^[7] b := by
    intro b hb
    have h_step_4260 : G^[1] g₀ ≤ G^[3] b := hG.aux_sym_3857 (by norm_num) hb
    have hg : g ≤ G^[3] b := (le_trans (Nat.le_add_right _ _) h_step_11552).trans h_step_4260
    have hs' : s ≤ G^[3] b := (by omega : s ≤ b).trans (hG.aux_sym_582 3 b)
    refine ⟨hg, hs', ?_⟩
    rw [hc']
    exact aux_lem_33159 hG hg ((le_trans (Nat.le_add_left _ _) h_step_11552).trans h_step_4260) hs'
      ((by omega : card B ≤ b).trans (hG.aux_sym_582 3 b))
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', ?_, fun l => ?_⟩
  · obtain ⟨hg, hs', hc⟩ := atoms g₀ le_rfl
    exact hL.le (hG.aux_sym_266 (aux_le_lem_68 hG hg hs' hc)
      (hG.up (hG.aux_sym_351 (hG.up (aux_le_lem_6633 hG (by norm_num)) (by norm_num)) hc) (by norm_num))) (by norm_num)
  obtain ⟨hg, hs', hc⟩ := atoms (g₀ + l) (Nat.le_add_right _ _)
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    hL.le (aux_sym_10940 hG hg hs' hc ((Nat.le_add_left _ _).trans (hG.aux_sym_582 3 _))) (by norm_num),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have h_step_35244 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, h_step_49032, h_step_23999, M, hM⟩ := hU I hI (WittVector p (aux_sym_1256.aux_sym_7932 p)) c hc
  obtain ⟨Q, h_step_17208, h_step_17269, hQ⟩ :=
    loc p (WittVector p (aux_sym_1256.aux_sym_7932 p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 aux_sym_514
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_step_17208, aux_sym_3449 h_step_17269 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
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
