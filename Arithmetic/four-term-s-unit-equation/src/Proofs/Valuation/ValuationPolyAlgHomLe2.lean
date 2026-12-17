import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs4498

theorem aux_le_lem_2730 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem aux_le_lem_1031 {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : x * y ≤ M := by
  refine aux_le_lem_2730 ?_
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem aux_le_lem_3751 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * x * y ≤ M := by
  refine aux_le_lem_2730 ?_
  calc (c * x * y) ^ 2 = (c * x ^ 2) * (c * y ^ 2) := by simp only [sq]; ac_rfl
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem aux_le_lem_5944 {c x M : Γ} (hc : c ≤ 1) (hx : x ≤ M) : c * x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

theorem aux_le_lem_5605 (hδ : aux_sym_49 2 w δ) (g h : F) :
    w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h

theorem aux_le_lem_9568 (hδ : aux_sym_49 2 w δ) (g h : F) :
    w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h

theorem aux_le_lem_5247 (hδ : aux_sym_49 2 w δ) (g : F) :
    w (δ (g ^ 2) - g * δ g - g * δ g) ≤ w 2 * w g ^ 2 := by
  simpa only [sq] using aux_le_lem_9568 hδ g g

theorem aux_le_lem_5317 (hδ : aux_sym_49 2 w δ) : w (δ 2 - 2) ≤ w 2 * w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime

def aux_decl_102 (δ : F → F) (t g a b r : F) : F :=
  δ g - 2 * a * δ a - 2 * t * b * δ b - b ^ 2 * δ t - 2 * δ r - 2 * r

def val (δ : F → F) (t g a b r : F) : F := a ^ 2 * t * b ^ 2 + (aux_decl_102 δ t g a b r / 2) ^ 2

theorem aux_le_lem_7077 (hδ : aux_sym_49 2 w δ) (h2 : w 2 < 1) {t g a b r : F} {M : Γ}
    (ha : w a ^ 2 ≤ M) (hb : w t * w b ^ 2 ≤ M) (hr : w r ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) : w (aux_decl_102 δ t g a b r) ≤ w 2 * M := by
  subst hg
  have h21 : w 2 ≤ 1 := h2.le
  have ha' : w (a ^ 2) ≤ M := by rwa [map_pow]
  have hb' : w (t * b ^ 2) ≤ M := by rwa [map_mul, map_pow]
  have hs : w (a ^ 2 + t * b ^ 2) ≤ M := Valuation.map_add_le w ha' hb'
  have h_step_27763 : w (2 * r) ≤ M := by rw [map_mul]; exact aux_le_lem_5944 h21 hr
  have e : aux_decl_102 δ t (a ^ 2 + t * b ^ 2 + 2 * r) a b r =
      (δ (a ^ 2 + t * b ^ 2 + 2 * r) - δ (a ^ 2 + t * b ^ 2) - δ (2 * r)) +
      (δ (a ^ 2 + t * b ^ 2) - δ (a ^ 2) - δ (t * b ^ 2)) +
      (δ (a ^ 2) - a * δ a - a * δ a) + (δ (t * b ^ 2) - t * δ (b ^ 2) - b ^ 2 * δ t) +
      t * (δ (b ^ 2) - b * δ b - b * δ b) + (δ (2 * r) - 2 * δ r - r * δ 2) +
      r * (δ 2 - 2) := by
    unfold aux_decl_102; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (aux_le_lem_5605 hδ _ _).trans (by gcongr; exact max_le hs h_step_27763)
  · exact (aux_le_lem_5605 hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (aux_le_lem_5247 hδ a).trans (by gcongr)
  · exact (aux_le_lem_9568 hδ t (b ^ 2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t * w (δ (b ^ 2) - b * δ b - b * δ b) ≤ w t * (w 2 * w b ^ 2) := by
          gcongr; exact aux_le_lem_5247 hδ b
      _ = w 2 * (w t * w b ^ 2) := mul_left_comm _ _ _
      _ ≤ w 2 * M := by gcongr
  · exact (aux_le_lem_9568 hδ 2 r).trans (by gcongr; exact aux_le_lem_5944 h21 hr)
  · rw [map_mul]
    calc w r * w (δ 2 - 2) ≤ M * (w 2 * w 2) := mul_le_mul' hr (aux_le_lem_5317 hδ)
      _ = w 2 * (w 2 * M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2 * M := by gcongr; exact aux_le_lem_5944 h21 le_rfl

theorem aux_lem_8759 (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) {t : F} (ht : auxDef_7003 w t) (g : F) :
    ∃ a b r : F, g = a ^ 2 + t * b ^ 2 + 2 * r ∧ w a ^ 2 ≤ w g ∧ w t * w b ^ 2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_step_41701
  have hab : w (a ^ 2 + t * b ^ 2) ≤ w g := by
    have : a ^ 2 + t * b ^ 2 = g - (g - a ^ 2 - t * b ^ 2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (aux_le_lem_5944 h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a ^ 2 - t * b ^ 2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h

theorem aux_le_lem_2726 {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem aux_le_lem_10438 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem aux_decl_138 {c E : F} {X M : Γ} (h : w E ≤ w 2 * X) (hc : w c * X ≤ M) :
    w (c * E) ≤ w 2 * M := by
  rw [map_mul]
  calc w c * w E ≤ w c * (w 2 * X) := by gcongr
    _ = w 2 * (w c * X) := mul_left_comm _ _ _
    _ ≤ w 2 * M := by gcongr

theorem aux_le_lem_8218 (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) {t : F} (ht : auxDef_7003 w t) {a' b' r x y s : F}
    {M : Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hr' : w (r + s + a' * x + t * b' * y) ≤ M) (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w x ^ 2 ≤ w 2 * M ∧ w t * w y ^ 2 ≤ w 2 * M ∧ w s ≤ M := by
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_step_41701
  have hN2 : max (w x ^ 2) (w t * w y ^ 2) = w 2 * w s := by
    rw [← ht.2.1, hxy, map_mul]
  have aux_sym_9897 : w s ≤ max M (max (w a' * w x) (w t * w b' * w y)) := by
    have : s = (r + s + a' * x + t * b' * y) - r - a' * x - t * b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have aux_sym_514 : max (w a' * w x) (w t * w b' * w y) ^ 2 ≤ M * (w 2 * w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t * w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t * w b' * w y) ^ 2 = (w t * w b' ^ 2) * (w t * w y ^ 2) := by
            simp only [sq]; ac_rfl
        _ ≤ M * _ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x) ^ 2 = w a' ^ 2 * w x ^ 2 := mul_pow _ _ _
        _ ≤ M * _ := mul_le_mul' ha' (le_max_left _ _)
  have hNM : w 2 * w s ≤ w 2 * M := by
    set c := max (w a' * w x) (w t * w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact aux_sym_9897.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := aux_sym_9897.trans (max_le h le_rfl)
      have key : c * c ≤ c * (w 2 * M) := by
        calc c * c = c ^ 2 := (sq c).symm
          _ ≤ M * (w 2 * w s) := aux_sym_514
          _ ≤ M * (w 2 * c) := by gcongr
          _ = c * (w 2 * M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2 * w s ≤ w 2 * c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc : c ≤ w 2 * M := le_of_mul_le_mul_left key h0
        calc w 2 * w s ≤ w 2 * c := by gcongr
          _ ≤ w 2 * (w 2 * M) := by gcongr
          _ ≤ w 2 * M := by gcongr; exact aux_le_lem_5944 h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩

theorem aux_sym_1904 (hδ : aux_sym_49 2 w δ) (h2 : w 2 < 1) {t g a' b' r x y s : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hx : w x ^ 2 ≤ w 2 * M) (hy : w t * w y ^ 2 ≤ w 2 * M) (hs : w s ≤ M)
    (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w (aux_decl_102 δ t g (a' + x) (b' + y) r - aux_decl_102 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hM : w 2 * M ≤ M := aux_le_lem_5944 h21 le_rfl
  have h_step_42628 : w x ^ 2 ≤ M := hx.trans hM
  have h_step_9341 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := aux_le_lem_1031 ha' h_step_42628
  have hby : w t * w b' * w y ≤ M := aux_le_lem_3751 hb' h_step_9341
  have hm : max (w a') (w x) ^ 2 ≤ M := aux_le_lem_2726 ha' h_step_42628
  have hm' : w t * max (w b') (w y) ^ 2 ≤ M := aux_le_lem_10438 hb' h_step_9341
  have h_step_9278 : δ (x ^ 2 + t * y ^ 2) = δ (2 * s) := congrArg δ hxy
  have e : aux_decl_102 δ t g (a' + x) (b' + y) r - aux_decl_102 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) =
      (δ (x ^ 2) - x * δ x - x * δ x) + t * (δ (y ^ 2) - y * δ y - y * δ y) +
      (δ (t * y ^ 2) - t * δ (y ^ 2) - y ^ 2 * δ t) +
      (δ (x ^ 2 + t * y ^ 2) - δ (x ^ 2) - δ (t * y ^ 2)) + (-s) * (δ 2 - 2) +
      (-1) * (δ (2 * s) - 2 * δ s - s * δ 2) +
      (-(2 * (a' + x))) * (δ (a' + x) - δ a' - δ x) +
      (-(2 * t * (b' + y))) * (δ (b' + y) - δ b' - δ y) +
      2 * (δ (r + s + a' * x + t * b' * y) - δ (r + s + a' * x) - δ (t * b' * y)) +
      2 * (δ (r + s + a' * x) - δ (r + s) - δ (a' * x)) + 2 * (δ (r + s) - δ r - δ s) +
      2 * (δ (a' * x) - a' * δ x - x * δ a') +
      2 * (δ (t * b' * y) - t * b' * δ y - y * δ (t * b')) +
      (2 * y) * (δ (t * b') - t * δ b' - b' * δ t) := by
    unfold aux_decl_102; linear_combination (-1 : F) * h_step_9278
  rw [e]
  have hrs : w (r + s) ≤ M := Valuation.map_add_le w hr hs
  have h_step_4818 : w (a' * x) ≤ M := by rwa [map_mul]
  have h_step_18618 : w (r + s + a' * x) ≤ M := Valuation.map_add_le w hrs h_step_4818
  have h_step_38545 : w (t * b' * y) ≤ M := by rwa [map_mul, map_mul]
  have aux_sym_5848 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (aux_le_lem_5247 hδ x).trans (by gcongr)
  · exact aux_decl_138 (aux_le_lem_5247 hδ y) hy
  · exact (aux_le_lem_9568 hδ t (y ^ 2)).trans (by rw [map_pow]; gcongr)
  · exact (aux_le_lem_5605 hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine aux_decl_138 (aux_le_lem_5317 hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine aux_decl_138 (aux_le_lem_9568 hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine aux_decl_138 (aux_le_lem_5605 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact aux_le_lem_1031 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine aux_decl_138 (aux_le_lem_5605 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine aux_le_lem_3751 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_5848 (max_le h_step_18618 h_step_38545))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_5848 (max_le hrs h_step_4818))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_5848 (max_le hr hs))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_5848 hax)
  · refine aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_5848 ?_)
    rwa [map_mul]
  · refine aux_decl_138 (aux_le_lem_9568 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y * (w t * w b') = w t * w b' * w y := mul_comm _ _
      _ ≤ M := hby

section sizes
variable {X Y M c : Γ}

theorem aux_sym_5336 (hX : X ≤ M) (hY : Y ≤ M) : c * X * Y ≤ c * M ^ 2 := by
  rw [sq, ← mul_assoc]; gcongr

theorem aux_sym_5555 (hX : X ≤ M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)

theorem aux_sym_3657 (hX : X ≤ c * M) (hY : Y ≤ M) : X * Y ≤ c * M ^ 2 := by
  rw [mul_comm]; exact aux_sym_5555 hY hX

theorem aux_sym_9236 (hc : c ≤ 1) (hX : X ≤ M) (hY : Y ≤ c * M) : c * X * Y ≤ c * M ^ 2 :=
  aux_sym_5336 hX (hY.trans (aux_le_lem_5944 hc le_rfl))

theorem aux_sym_4183 (hc : c ≤ 1) (hX : X ≤ c * M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  aux_sym_5555 (hX.trans (aux_le_lem_5944 hc le_rfl)) hY

end sizes

theorem aux_sym_6074 (h_step_41701 : (2 : F) ≠ 0) {z : F} {M : Γ} (h : w z ≤ w 2 * M) : w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h_step_41701), mul_comm]; exact h

theorem aux_lem_361 (hδ : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) {t : F} (ht : auxDef_7003 w t)
    {g a b r a' b' r' : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M) (hr' : w r' ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) (hg' : g = a' ^ 2 + t * b' ^ 2 + 2 * r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s + a' * x + t * b' * y := ⟨r' - r - a' * x - t * b' * y, by ring⟩
  have hxy : x ^ 2 + t * y ^ 2 = 2 * s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := aux_le_lem_8218 h2 h_step_41701 ht ha' hb' hr hr' hxy
  have hε0 := aux_sym_1904 hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := aux_le_lem_7077 hδ h2 ha' hb' hr' hg'
  have hM : w 2 * M ≤ M := aux_le_lem_5944 h21 le_rfl
  have h_step_42628 : w x ^ 2 ≤ M := hx.trans hM
  have h_step_9341 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := aux_le_lem_1031 ha' h_step_42628
  have hby : w t * w b' * w y ≤ M := aux_le_lem_3751 hb' h_step_9341
  have hu : w (a' * x + t * b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, h_step_20276⟩ : ∃ ε, aux_decl_102 δ t g (a' + x) (b' + y) r =
      aux_decl_102 δ t g a' b' (r + s + a' * x + t * b' * y) + 2 * (a' * x + t * b' * y) + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine aux_sym_6074 h_step_41701 ?_
    have : aux_decl_102 δ t g (a' + x) (b' + y) r - aux_decl_102 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) = ε := by rw [h_step_20276]; ring
    rwa [this] at hε0
  rw [h_step_20276]
  generalize aux_decl_102 δ t g a' b' (r + s + a' * x + t * b' * y) = D at hD0 ⊢
  have hD : w (D / 2) ≤ M := aux_sym_6074 h_step_41701 hD0
  have key : w (2 * (D / 2) * (a' * x + t * b' * y) + 2 * (D / 2) * (ε / 2) + a' ^ 2 * x ^ 2 +
      2 * (a' * x) * (t * b' * y) + (t * b' ^ 2) * (t * y ^ 2) +
      2 * (a' * x + t * b' * y) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a' ^ 2 * (t * b' * y) + 2 * (a' * x) * (t * b' ^ 2) + 2 * (a' * x) * (t * b' * y) +
      a' ^ 2 * (t * y ^ 2) + x ^ 2 * (t * b' ^ 2) + x ^ 2 * (t * y ^ 2) +
      2 * (a' * x) * (t * b' * y) + 2 * (a' * x) * (t * y ^ 2) + 2 * (t * b' * y) * x ^ 2)
      ≤ w 2 * M ^ 2 := by
    have hb2 : w t * w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact aux_sym_5336 hD hu
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 hD hε
    · simp only [map_mul, map_pow]; exact aux_sym_5555 ha' hx
    · simp only [map_mul]; exact aux_sym_5336 hax hby
    · simp only [map_mul, map_pow]; exact aux_sym_5555 hb2 hy
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 hu hε
    · rw [map_pow, sq]; exact aux_sym_4183 h21 hε hε
    · simp only [map_mul, map_pow]; exact aux_sym_5336 ha' hby
    · simp only [map_mul, map_pow]; exact aux_sym_5336 hax hb2
    · simp only [map_mul]; exact aux_sym_5336 hax hby
    · simp only [map_mul, map_pow]; exact aux_sym_5555 ha' hy
    · simp only [map_mul, map_pow]; exact aux_sym_3657 hx hb2
    · simp only [map_mul, map_pow]; exact aux_sym_4183 h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact aux_sym_5336 hax hby
    · simp only [map_mul, map_pow]; exact aux_sym_9236 h21 hax hy
    · simp only [map_mul, map_pow]; exact aux_sym_9236 h21 hby hx
  convert key using 2
  field_simp
  ring

theorem aux_le_lem_1621 (hδ : aux_sym_49 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have := aux_le_lem_9568 hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := aux_le_lem_5605 hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring

theorem ad (hδ : aux_sym_49 2 w δ) (h2 : w 2 < 1) {t g h a1 aux_sym_8407 r1 a2 aux_sym_6691 r2 : F} {M : Γ}
    (aux_sym_4153 : w a1 ^ 2 ≤ M) (hb1 : w t * w aux_sym_8407 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (aux_sym_2090 : w a2 ^ 2 ≤ M) (hb2 : w t * w aux_sym_6691 ^ 2 ≤ M) (aux_sym_4352 : w r2 ≤ M) :
    w (aux_decl_102 δ t (g + h) (a1 + a2) (aux_sym_8407 + aux_sym_6691) (r1 + r2 + -(a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) -
      (δ (g + h) - δ g - δ h) - aux_decl_102 δ t g a1 aux_sym_8407 r1 - aux_decl_102 δ t h a2 aux_sym_6691 r2 -
      2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hm : max (w a1) (w a2) ^ 2 ≤ M := aux_le_lem_2726 aux_sym_4153 aux_sym_2090
  have hm' : w t * max (w aux_sym_8407) (w aux_sym_6691) ^ 2 ≤ M := aux_le_lem_10438 hb1 hb2
  have aux_sym_9233 : w a1 * w a2 ≤ M := aux_le_lem_1031 aux_sym_4153 aux_sym_2090
  have h_step_51704 : w t * w aux_sym_8407 * w aux_sym_6691 ≤ M := aux_le_lem_3751 hb1 hb2
  have h_step_55599 : w (a1 * a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t * aux_sym_8407 * aux_sym_6691) ≤ M := by rwa [map_mul, map_mul]
  have hp : w (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) ≤ M := Valuation.map_add_le w h_step_55599 hbb'
  have h_step_12771 : w (r1 + r2) ≤ M := Valuation.map_add_le w hr1 aux_sym_4352
  have aux_sym_5848 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  have e : aux_decl_102 δ t (g + h) (a1 + a2) (aux_sym_8407 + aux_sym_6691) (r1 + r2 + -(a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) -
      (δ (g + h) - δ g - δ h) - aux_decl_102 δ t g a1 aux_sym_8407 r1 - aux_decl_102 δ t h a2 aux_sym_6691 r2 -
      2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) =
      (-(2 * (a1 + a2))) * (δ (a1 + a2) - δ a1 - δ a2) +
      (-(2 * t * (aux_sym_8407 + aux_sym_6691))) * (δ (aux_sym_8407 + aux_sym_6691) - δ aux_sym_8407 - δ aux_sym_6691) +
      (-2) * (δ (r1 + r2) - δ r1 - δ r2) + 2 * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (2 * aux_sym_6691) * (δ (t * aux_sym_8407) - t * δ aux_sym_8407 - aux_sym_8407 * δ t) +
      2 * (δ (t * aux_sym_8407 * aux_sym_6691) - t * aux_sym_8407 * δ aux_sym_6691 - aux_sym_6691 * δ (t * aux_sym_8407)) +
      2 * (δ (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) - δ (a1 * a2) - δ (t * aux_sym_8407 * aux_sym_6691)) +
      (-2) * (δ (-(a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) + δ (a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) +
      (-2) * (δ (r1 + r2 + -(a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) - δ (r1 + r2) -
        δ (-(a1 * a2 + t * aux_sym_8407 * aux_sym_6691))) := by
    unfold aux_decl_102; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine aux_decl_138 (aux_le_lem_5605 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact aux_le_lem_1031 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine aux_decl_138 (aux_le_lem_5605 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine aux_le_lem_3751 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine aux_decl_138 (aux_le_lem_5605 hδ _ _) ?_
    rw [Valuation.map_neg]; exact aux_sym_5848 (max_le hr1 aux_sym_4352)
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_5848 aux_sym_9233)
  · refine aux_decl_138 (aux_le_lem_9568 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w aux_sym_6691 * (w t * w aux_sym_8407) = w t * w aux_sym_8407 * w aux_sym_6691 := mul_comm _ _
      _ ≤ M := h_step_51704
  · refine aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_5848 ?_)
    rwa [map_mul]
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_5848 (max_le h_step_55599 hbb'))
  · refine aux_decl_138 (aux_le_lem_1621 hδ _) ?_
    rw [Valuation.map_neg]; exact aux_sym_5848 hp
  · refine aux_decl_138 (aux_le_lem_5605 hδ _ _) ?_
    rw [Valuation.map_neg]; exact aux_sym_5848 (max_le h_step_12771 (by rwa [Valuation.map_neg]))

theorem aux_decl_684 (hδ : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) {t g h a1 aux_sym_8407 r1 a2 aux_sym_6691 r2 : F}
    {M : Γ} (aux_sym_4153 : w a1 ^ 2 ≤ M) (hb1 : w t * w aux_sym_8407 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (aux_sym_2090 : w a2 ^ 2 ≤ M) (hb2 : w t * w aux_sym_6691 ^ 2 ≤ M) (aux_sym_4352 : w r2 ≤ M)
    (hg : g = a1 ^ 2 + t * aux_sym_8407 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * aux_sym_6691 ^ 2 + 2 * r2) :
    w (val δ t (g + h) (a1 + a2) (aux_sym_8407 + aux_sym_6691) (r1 + r2 + -(a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) -
      val δ t g a1 aux_sym_8407 r1 - val δ t h a2 aux_sym_6691 r2 - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
      w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 aux_sym_4153 hb1 hr1 aux_sym_2090 hb2 aux_sym_4352
  have hD1 := aux_le_lem_7077 hδ h2 aux_sym_4153 hb1 hr1 hg
  have aux_sym_8433 := aux_le_lem_7077 hδ h2 aux_sym_2090 hb2 aux_sym_4352 hh
  have h_step_31253 : ∀ {a b r : F}, w a ^ 2 ≤ M → w t * w b ^ 2 ≤ M → w r ≤ M →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact aux_le_lem_5944 h21 hr)
  have aux_sym_5944 : w (δ (g + h) - δ g - δ h) ≤ w 2 * M := (aux_le_lem_5605 hδ g h).trans (by
    gcongr; exact max_le (hg ▸ h_step_31253 aux_sym_4153 hb1 hr1) (hh ▸ h_step_31253 aux_sym_2090 hb2 aux_sym_4352))
  have aux_sym_9233 : w a1 * w a2 ≤ M := aux_le_lem_1031 aux_sym_4153 aux_sym_2090
  have h_step_51704 : w t * w aux_sym_8407 * w aux_sym_6691 ≤ M := aux_le_lem_3751 hb1 hb2
  have hp : w (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, h_step_20276⟩ : ∃ ε, aux_decl_102 δ t (g + h) (a1 + a2) (aux_sym_8407 + aux_sym_6691) (r1 + r2 + -(a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) =
      (δ (g + h) - δ g - δ h) + aux_decl_102 δ t g a1 aux_sym_8407 r1 + aux_decl_102 δ t h a2 aux_sym_6691 r2 +
      2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) + ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine aux_sym_6074 h_step_41701 ?_
    have : aux_decl_102 δ t (g + h) (a1 + a2) (aux_sym_8407 + aux_sym_6691) (r1 + r2 + -(a1 * a2 + t * aux_sym_8407 * aux_sym_6691)) -
      (δ (g + h) - δ g - δ h) - aux_decl_102 δ t g a1 aux_sym_8407 r1 - aux_decl_102 δ t h a2 aux_sym_6691 r2 -
      2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) = ε := by rw [h_step_20276]; ring
    rwa [this] at hE
  rw [h_step_20276]
  generalize aux_decl_102 δ t g a1 aux_sym_8407 r1 = D1 at hD1 ⊢
  generalize aux_decl_102 δ t h a2 aux_sym_6691 r2 = D2 at aux_sym_8433 ⊢
  generalize δ (g + h) - δ g - δ h = Z at aux_sym_5944 ⊢
  subst hg hh
  have hα := aux_sym_6074 h_step_41701 aux_sym_5944
  have he1 := aux_sym_6074 h_step_41701 hD1
  have aux_sym_5187 := aux_sym_6074 h_step_41701 aux_sym_8433
  have key : w (2 * (Z / 2) * (D1 / 2) + 2 * (Z / 2) * (D2 / 2) +
      2 * (Z / 2) * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) + 2 * (Z / 2) * (ε / 2) + 2 * (D1 / 2) * (D2 / 2) +
      2 * (D1 / 2) * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) + 2 * (D1 / 2) * (ε / 2) +
      2 * (D2 / 2) * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) + 2 * (D2 / 2) * (ε / 2) +
      2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a1 ^ 2 * (t * aux_sym_8407 * aux_sym_6691) + 2 * a2 ^ 2 * (t * aux_sym_8407 * aux_sym_6691) + 2 * (a1 * a2) * (t * aux_sym_8407 ^ 2) +
      2 * (a1 * a2) * (t * aux_sym_6691 ^ 2) + 2 * (a1 * a2) * (t * aux_sym_8407 * aux_sym_6691) +
      2 * (a1 * a2) * (t * aux_sym_8407 * aux_sym_6691) + 2 * (a1 * a2) * (t * aux_sym_8407 * aux_sym_6691) +
      2 * (-r2) * a1 ^ 2 + 2 * (-r2) * (t * aux_sym_8407 ^ 2) + 2 * (-r1) * a2 ^ 2 +
      2 * (-r1) * (t * aux_sym_6691 ^ 2) + 2 * (-(2 * r1)) * r2) ≤ w 2 * M ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact aux_sym_5336 hα he1
    · rw [map_mul, map_mul]; exact aux_sym_5336 hα aux_sym_5187
    · rw [map_mul, map_mul]; exact aux_sym_5336 hα hp
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 hα hε
    · rw [map_mul, map_mul]; exact aux_sym_5336 he1 aux_sym_5187
    · rw [map_mul, map_mul]; exact aux_sym_5336 he1 hp
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 he1 hε
    · rw [map_mul, map_mul]; exact aux_sym_5336 aux_sym_5187 hp
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 aux_sym_5187 hε
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 hp hε
    · rw [map_pow, sq]; exact aux_sym_4183 h21 hε hε
    · simp only [map_mul, map_pow]; exact aux_sym_5336 aux_sym_4153 h_step_51704
    · simp only [map_mul, map_pow]; exact aux_sym_5336 aux_sym_2090 h_step_51704
    · simp only [map_mul, map_pow]; exact aux_sym_5336 aux_sym_9233 hb1
    · simp only [map_mul, map_pow]; exact aux_sym_5336 aux_sym_9233 hb2
    · simp only [map_mul]; exact aux_sym_5336 aux_sym_9233 h_step_51704
    · simp only [map_mul]; exact aux_sym_5336 aux_sym_9233 h_step_51704
    · simp only [map_mul]; exact aux_sym_5336 aux_sym_9233 h_step_51704
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact aux_sym_5336 aux_sym_4352 aux_sym_4153
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact aux_sym_5336 aux_sym_4352 hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact aux_sym_5336 hr1 aux_sym_2090
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact aux_sym_5336 hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact aux_sym_5336 (aux_le_lem_5944 h21 hr1) aux_sym_4352
  convert key using 2
  field_simp
  ring

theorem aux_le_lem_6119 {t a1 aux_sym_8407 r1 a2 aux_sym_6691 r2 : F} {aux_sym_1090 M2 : Γ}
    (aux_sym_4153 : w a1 ^ 2 ≤ aux_sym_1090) (hb1 : w t * w aux_sym_8407 ^ 2 ≤ aux_sym_1090) (hr1 : w r1 ≤ aux_sym_1090)
    (aux_sym_2090 : w a2 ^ 2 ≤ M2) (hb2 : w t * w aux_sym_6691 ^ 2 ≤ M2) (aux_sym_4352 : w r2 ≤ M2) :
    w (a1 * a2) ^ 2 ≤ aux_sym_1090 * M2 ∧ w (t * aux_sym_8407 * aux_sym_6691) ^ 2 ≤ aux_sym_1090 * M2 ∧
    w (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) ^ 2 ≤ aux_sym_1090 * M2 ∧ w t * w (a1 * aux_sym_6691) ^ 2 ≤ aux_sym_1090 * M2 ∧
    w t * w (a2 * aux_sym_8407) ^ 2 ≤ aux_sym_1090 * M2 ∧ w t * w (a1 * aux_sym_6691 + a2 * aux_sym_8407) ^ 2 ≤ aux_sym_1090 * M2 ∧
    w (a1 ^ 2 + t * aux_sym_8407 ^ 2) ≤ aux_sym_1090 ∧ w (a2 ^ 2 + t * aux_sym_6691 ^ 2) ≤ M2 ∧
    w (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) ≤ aux_sym_1090 * M2 ∧
    w (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2) +
      -(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) ≤ aux_sym_1090 * M2 := by
  have hu2 : w (a1 * a2) ^ 2 ≤ aux_sym_1090 * M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' aux_sym_4153 aux_sym_2090
  have aux_sym_3543 : w (t * aux_sym_8407 * aux_sym_6691) ^ 2 ≤ aux_sym_1090 * M2 := by
    rw [map_mul, map_mul]
    calc (w t * w aux_sym_8407 * w aux_sym_6691) ^ 2 = (w t * w aux_sym_8407 ^ 2) * (w t * w aux_sym_6691 ^ 2) := by
          simp only [sq]; ac_rfl
      _ ≤ aux_sym_1090 * M2 := mul_le_mul' hb1 hb2
  have aux_sym_3668 : w t * w (a1 * aux_sym_6691) ^ 2 ≤ aux_sym_1090 * M2 := by
    rw [map_mul, mul_pow]
    calc w t * (w a1 ^ 2 * w aux_sym_6691 ^ 2) = w a1 ^ 2 * (w t * w aux_sym_6691 ^ 2) := mul_left_comm _ _ _
      _ ≤ aux_sym_1090 * M2 := mul_le_mul' aux_sym_4153 hb2
  have hn2 : w t * w (a2 * aux_sym_8407) ^ 2 ≤ aux_sym_1090 * M2 := by
    rw [map_mul, mul_pow, mul_comm aux_sym_1090]
    calc w t * (w a2 ^ 2 * w aux_sym_8407 ^ 2) = w a2 ^ 2 * (w t * w aux_sym_8407 ^ 2) := mul_left_comm _ _ _
      _ ≤ M2 * aux_sym_1090 := mul_le_mul' aux_sym_2090 hb1
  have hS : ∀ {a b : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w (a ^ 2 + t * b ^ 2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY : w (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) ≤ aux_sym_1090 * M2 := by rw [map_mul]; exact aux_le_lem_1031 hu2 aux_sym_3543
  have h_step_12771 : w (r1 * r2) ≤ aux_sym_1090 * M2 := by rw [map_mul]; exact mul_le_mul' hr1 aux_sym_4352
  refine ⟨hu2, aux_sym_3543, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (aux_le_lem_2726 hu2 aux_sym_3543), aux_sym_3668, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (aux_le_lem_10438 aux_sym_3668 hn2), hS aux_sym_4153 hb1, hS aux_sym_2090 hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w h_step_12771 h_step_12771)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS aux_sym_2090 hb2)
  · rw [map_mul, mul_comm aux_sym_1090]; exact mul_le_mul' aux_sym_4352 (hS aux_sym_4153 hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY

theorem aux_sym_3926 {A B M : Γ} (e : A = w 2 * B) (h : B ≤ M) : A ≤ w 2 * M := by
  rw [e]; gcongr

theorem aux_sym_5355 (hδ : aux_sym_49 2 w δ) (h2 : w 2 < 1) {t g h a1 aux_sym_8407 r1 a2 aux_sym_6691 r2 : F} {aux_sym_1090 M2 : Γ}
    (aux_sym_4153 : w a1 ^ 2 ≤ aux_sym_1090) (hb1 : w t * w aux_sym_8407 ^ 2 ≤ aux_sym_1090) (hr1 : w r1 ≤ aux_sym_1090)
    (aux_sym_2090 : w a2 ^ 2 ≤ M2) (hb2 : w t * w aux_sym_6691 ^ 2 ≤ M2) (aux_sym_4352 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * aux_sym_8407 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * aux_sym_6691 ^ 2 + 2 * r2) :
    w (aux_decl_102 δ t (g * h) (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) (a1 * aux_sym_6691 + a2 * aux_sym_8407)
      (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) -
      (δ (g * h) - g * δ h - h * δ g) - g * aux_decl_102 δ t h a2 aux_sym_6691 r2 - h * aux_decl_102 δ t g a1 aux_sym_8407 r1) ≤
      w 2 * (w 2 * (aux_sym_1090 * M2)) := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, aux_sym_3543, aux_sym_8664, aux_sym_3668, hn2, h_step_52102, hS1, hS2, hY, -⟩ := aux_le_lem_6119 aux_sym_4153 hb1 hr1 aux_sym_2090 hb2 aux_sym_4352
  have huv : w (a1 * a2) * w (t * aux_sym_8407 * aux_sym_6691) ≤ aux_sym_1090 * M2 := aux_le_lem_1031 hu2 aux_sym_3543
  have h_step_12771 : w (r1 * r2) ≤ aux_sym_1090 * M2 := by rw [map_mul]; exact mul_le_mul' hr1 aux_sym_4352
  have hX1 : w (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2)) ≤ aux_sym_1090 * M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2 : w (r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2)) ≤ aux_sym_1090 * M2 := by
    rw [map_mul, mul_comm aux_sym_1090]; exact mul_le_mul' aux_sym_4352 hS1
  have h_step_31342 : w (r1 * r2 + r1 * r2) ≤ aux_sym_1090 * M2 := Valuation.map_add_le w h_step_12771 h_step_12771
  have h_step_16517 : w (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) ≤ aux_sym_1090 * M2 :=
    Valuation.map_add_le w hY hY
  have h_step_37558 := Valuation.map_add_le w hX1 hX2
  have h_step_52996 := Valuation.map_add_le w h_step_37558 h_step_31342
  have h_step_15949 : w (-(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) ≤ aux_sym_1090 * M2 := by
    rwa [Valuation.map_neg]
  have aux_sym_5848 : ∀ {X : Γ}, X ≤ aux_sym_1090 * M2 → w 2 * X ≤ w 2 * (aux_sym_1090 * M2) := fun h => by gcongr
  have h_step_43134 : w (t * aux_sym_8407) * w aux_sym_6691 = w (t * aux_sym_8407 * aux_sym_6691) := (map_mul w _ _).symm
  have e : aux_decl_102 δ t (g * h) (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) (a1 * aux_sym_6691 + a2 * aux_sym_8407)
      (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) -
      (δ (g * h) - g * δ h - h * δ g) - g * aux_decl_102 δ t h a2 aux_sym_6691 r2 - h * aux_decl_102 δ t g a1 aux_sym_8407 r1 =
      2 * (2 * (r1 * r2)) + 2 * (2 * (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) +
      (-(2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691))) *
        (δ (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) - δ (a1 * a2) - δ (t * aux_sym_8407 * aux_sym_6691)) +
      (-(2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691))) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (-(2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691))) * (δ (t * aux_sym_8407 * aux_sym_6691) - t * aux_sym_8407 * δ aux_sym_6691 - aux_sym_6691 * δ (t * aux_sym_8407)) +
      (-(2 * (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) * aux_sym_6691)) * (δ (t * aux_sym_8407) - t * δ aux_sym_8407 - aux_sym_8407 * δ t) +
      (-(2 * t * (a1 * aux_sym_6691 + a2 * aux_sym_8407))) * (δ (a1 * aux_sym_6691 + a2 * aux_sym_8407) - δ (a1 * aux_sym_6691) - δ (a2 * aux_sym_8407)) +
      (-(2 * t * (a1 * aux_sym_6691 + a2 * aux_sym_8407))) * (δ (a1 * aux_sym_6691) - a1 * δ aux_sym_6691 - aux_sym_6691 * δ a1) +
      (-(2 * t * (a1 * aux_sym_6691 + a2 * aux_sym_8407))) * (δ (a2 * aux_sym_8407) - a2 * δ aux_sym_8407 - aux_sym_8407 * δ a2) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) -
        δ (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (-(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2)) - δ (r1 * r2 + r1 * r2)) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2)) -
        δ (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2)) - δ (r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2)) - r1 * δ (a2 ^ 2 + t * aux_sym_6691 ^ 2) -
        (a2 ^ 2 + t * aux_sym_6691 ^ 2) * δ r1) +
      (-(2 * r1)) * (δ (a2 ^ 2 + t * aux_sym_6691 ^ 2) - δ (a2 ^ 2) - δ (t * aux_sym_6691 ^ 2)) +
      (-(2 * r1)) * (δ (a2 ^ 2) - a2 * δ a2 - a2 * δ a2) +
      (-(2 * r1)) * (δ (t * aux_sym_6691 ^ 2) - t * δ (aux_sym_6691 ^ 2) - aux_sym_6691 ^ 2 * δ t) +
      (-(2 * r1 * t)) * (δ (aux_sym_6691 ^ 2) - aux_sym_6691 * δ aux_sym_6691 - aux_sym_6691 * δ aux_sym_6691) +
      (-2) * (δ (r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2)) - r2 * δ (a1 ^ 2 + t * aux_sym_8407 ^ 2) -
        (a1 ^ 2 + t * aux_sym_8407 ^ 2) * δ r2) +
      (-(2 * r2)) * (δ (a1 ^ 2 + t * aux_sym_8407 ^ 2) - δ (a1 ^ 2) - δ (t * aux_sym_8407 ^ 2)) +
      (-(2 * r2)) * (δ (a1 ^ 2) - a1 * δ a1 - a1 * δ a1) +
      (-(2 * r2)) * (δ (t * aux_sym_8407 ^ 2) - t * δ (aux_sym_8407 ^ 2) - aux_sym_8407 ^ 2 * δ t) +
      (-(2 * r2 * t)) * (δ (aux_sym_8407 ^ 2) - aux_sym_8407 * δ aux_sym_8407 - aux_sym_8407 * δ aux_sym_8407) +
      (-2) * (δ (r1 * r2 + r1 * r2) - δ (r1 * r2) - δ (r1 * r2)) +
      (-(2 * 2)) * (δ (r1 * r2) - r1 * δ r2 - r2 * δ r1) +
      (-2) * (δ (-(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) +
        δ (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) +
      2 * (δ (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) - δ (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) -
        δ (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) +
      (2 * 2) * (δ (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) - a1 * a2 * δ (t * aux_sym_8407 * aux_sym_6691) -
        t * aux_sym_8407 * aux_sym_6691 * δ (a1 * a2)) +
      (2 * 2 * (a1 * a2)) * (δ (t * aux_sym_8407 * aux_sym_6691) - t * aux_sym_8407 * δ aux_sym_6691 - aux_sym_6691 * δ (t * aux_sym_8407)) +
      (2 * 2 * (a1 * a2) * aux_sym_6691) * (δ (t * aux_sym_8407) - t * δ aux_sym_8407 - aux_sym_8407 * δ t) +
      (2 * 2 * (t * aux_sym_8407 * aux_sym_6691)) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) := by
    subst hg hh; unfold aux_decl_102; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_1031 aux_sym_8664 (aux_le_lem_2726 hu2 aux_sym_3543)))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_1031 aux_sym_8664 hu2))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_1031 aux_sym_8664 aux_sym_3543))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_1031 aux_sym_8664 aux_sym_3543))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_3751 h_step_52102 (aux_le_lem_10438 aux_sym_3668 hn2)))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_3751 h_step_52102 aux_sym_3668))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_3751 h_step_52102 hn2))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_step_52996 h_step_15949))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_step_37558 h_step_31342))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow] : w (a2 ^ 2) ≤ M2) (by rwa [map_mul,
    map_pow] : w (t * aux_sym_6691 ^ 2) ≤ M2))))
  · exact aux_decl_138 (aux_le_lem_5247 hδ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 aux_sym_2090))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact aux_decl_138 (aux_le_lem_5247 hδ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' aux_sym_4352 hS1).trans_eq (mul_comm _ _)))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' aux_sym_4352 (max_le (by rwa [map_pow] : w (a1 ^ 2) ≤ aux_sym_1090) (by rwa [map_mul,
    map_pow] : w (t * aux_sym_8407 ^ 2) ≤ aux_sym_1090))).trans_eq (mul_comm _ _)))
  · exact aux_decl_138 (aux_le_lem_5247 hδ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' aux_sym_4352 aux_sym_4153).trans_eq (mul_comm _ _)))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' aux_sym_4352 hb1).trans_eq (mul_comm _ _)))
  · exact aux_decl_138 (aux_le_lem_5247 hδ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' aux_sym_4352 hb1).trans_eq (mul_comm _ _)))
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_step_12771 h_step_12771))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_5944 h21 (mul_le_mul' hr1 aux_sym_4352)))
  · exact aux_decl_138 (aux_le_lem_1621 hδ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) h_step_16517)
  · exact aux_decl_138 (aux_le_lem_5605 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_5944 h21 huv))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_5944 h21 huv))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_5944 h21 huv))
  · exact aux_decl_138 (aux_le_lem_9568 hδ _ _) (aux_sym_3926 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (aux_le_lem_5944 h21 huv))

theorem aux_le_lem_7674 (hδ : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) {t g h a1 aux_sym_8407 r1 a2 aux_sym_6691 r2 : F}
    {aux_sym_1090 M2 : Γ} (aux_sym_4153 : w a1 ^ 2 ≤ aux_sym_1090) (hb1 : w t * w aux_sym_8407 ^ 2 ≤ aux_sym_1090) (hr1 : w r1 ≤ aux_sym_1090)
    (aux_sym_2090 : w a2 ^ 2 ≤ M2) (hb2 : w t * w aux_sym_6691 ^ 2 ≤ M2) (aux_sym_4352 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * aux_sym_8407 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * aux_sym_6691 ^ 2 + 2 * r2) :
    w (val δ t (g * h) (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) (a1 * aux_sym_6691 + a2 * aux_sym_8407)
      (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) -
      g ^ 2 * val δ t h a2 aux_sym_6691 r2 - h ^ 2 * val δ t g a1 aux_sym_8407 r1 -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w 2 * (aux_sym_1090 * M2) ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, aux_sym_3543, -, aux_sym_3668, hn2, -, hS1, hS2, hY, -⟩ := aux_le_lem_6119 aux_sym_4153 hb1 hr1 aux_sym_2090 hb2 aux_sym_4352
  have hE := aux_sym_5355 (g := g) (h := h) hδ h2 aux_sym_4153 hb1 hr1 aux_sym_2090 hb2 aux_sym_4352 hg hh
  have hD1 := aux_le_lem_7077 hδ h2 aux_sym_4153 hb1 hr1 hg
  have aux_sym_8433 := aux_le_lem_7077 hδ h2 aux_sym_2090 hb2 aux_sym_4352 hh
  have h_step_31253 : ∀ {a b r : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w r ≤ N →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact aux_le_lem_5944 h21 hr)
  have h_step_17737 : w g ≤ aux_sym_1090 := hg ▸ h_step_31253 aux_sym_4153 hb1 hr1
  have h_step_16362 : w h ≤ M2 := hh ▸ h_step_31253 aux_sym_2090 hb2 aux_sym_4352
  have aux_sym_5944 : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (aux_sym_1090 * M2) :=
    (aux_le_lem_9568 hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, h_step_20276⟩ : ∃ ε, aux_decl_102 δ t (g * h) (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) (a1 * aux_sym_6691 + a2 * aux_sym_8407)
      (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) =
      (δ (g * h) - g * δ h - h * δ g) + g * aux_decl_102 δ t h a2 aux_sym_6691 r2 + h * aux_decl_102 δ t g a1 aux_sym_8407 r1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * (aux_sym_1090 * M2) := by
    refine aux_sym_6074 h_step_41701 ?_
    have : aux_decl_102 δ t (g * h) (a1 * a2 + t * aux_sym_8407 * aux_sym_6691) (a1 * aux_sym_6691 + a2 * aux_sym_8407)
      (r1 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) + r2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * aux_sym_8407 * aux_sym_6691) + a1 * a2 * (t * aux_sym_8407 * aux_sym_6691))) -
      (δ (g * h) - g * δ h - h * δ g) - g * aux_decl_102 δ t h a2 aux_sym_6691 r2 - h * aux_decl_102 δ t g a1 aux_sym_8407 r1 = ε := by
      rw [h_step_20276]; ring
    rwa [this] at hE
  rw [h_step_20276]
  generalize aux_decl_102 δ t g a1 aux_sym_8407 r1 = D1 at hD1 ⊢
  generalize aux_decl_102 δ t h a2 aux_sym_6691 r2 = D2 at aux_sym_8433 ⊢
  generalize δ (g * h) - g * δ h - h * δ g = Z at aux_sym_5944 ⊢
  have hα := aux_sym_6074 h_step_41701 aux_sym_5944
  have he1 := aux_sym_6074 h_step_41701 hD1
  have aux_sym_5187 := aux_sym_6074 h_step_41701 aux_sym_8433
  have hg2 : w (g * (D2 / 2)) ≤ aux_sym_1090 * M2 := by rw [map_mul]; exact mul_le_mul' h_step_17737 aux_sym_5187
  have h_step_23650 : w (h * (D1 / 2)) ≤ aux_sym_1090 * M2 := by
    rw [map_mul, mul_comm aux_sym_1090]; exact mul_le_mul' h_step_16362 he1
  have h_step_30683 : w (t * (a1 * aux_sym_6691) ^ 2) ≤ aux_sym_1090 * M2 := by rwa [map_mul, map_pow]
  have h_step_22423 : w (t * (a2 * aux_sym_8407) ^ 2) ≤ aux_sym_1090 * M2 := by rwa [map_mul, map_pow]
  have hmn : w (t * (a1 * aux_sym_6691) * (a2 * aux_sym_8407)) ≤ aux_sym_1090 * M2 := by
    rw [map_mul, map_mul]; exact aux_le_lem_3751 aux_sym_3668 hn2
  have h_step_26506 : w ((a1 * a2) ^ 2) ≤ aux_sym_1090 * M2 := by rwa [map_pow]
  have h_step_10963 : w ((t * aux_sym_8407 * aux_sym_6691) ^ 2) ≤ aux_sym_1090 * M2 := by rwa [map_pow]
  have key : w (2 * (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) * (t * (a1 * aux_sym_6691) ^ 2) +
      2 * (a1 * a2 * (t * aux_sym_8407 * aux_sym_6691)) * (t * (a2 * aux_sym_8407) ^ 2) +
      2 * (a1 * a2) ^ 2 * (t * (a1 * aux_sym_6691) * (a2 * aux_sym_8407)) +
      2 * (t * aux_sym_8407 * aux_sym_6691) ^ 2 * (t * (a1 * aux_sym_6691) * (a2 * aux_sym_8407)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * (a1 ^ 2 + t * aux_sym_8407 ^ 2) * (t * aux_sym_6691 ^ 2)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * r1 * (t * aux_sym_6691 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * (a2 ^ 2 + t * aux_sym_6691 ^ 2) * (t * aux_sym_8407 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * r2 * (t * aux_sym_8407 ^ 2)) +
      2 * (Z / 2) * (g * (D2 / 2)) + 2 * (Z / 2) * (h * (D1 / 2)) + 2 * (Z / 2) * (ε / 2) +
      2 * (g * (D2 / 2)) * (h * (D1 / 2)) + 2 * (g * (D2 / 2)) * (ε / 2) +
      2 * (h * (D1 / 2)) * (ε / 2) + (ε / 2) ^ 2) ≤ w 2 * (aux_sym_1090 * M2) ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact aux_sym_5336 hY h_step_30683
    · rw [map_mul, map_mul]; exact aux_sym_5336 hY h_step_22423
    · rw [map_mul, map_mul]; exact aux_sym_5336 h_step_26506 hmn
    · rw [map_mul, map_mul]; exact aux_sym_5336 h_step_10963 hmn
    · rw [map_mul, map_mul]
      refine aux_sym_9236 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 aux_sym_2090) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine aux_sym_9236 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 aux_sym_2090) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine aux_sym_9236 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm aux_sym_1090]; exact mul_le_mul' aux_sym_4352 aux_sym_4153) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm aux_sym_1090]; gcongr
    · rw [map_mul, map_mul]
      refine aux_sym_9236 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm aux_sym_1090]; exact mul_le_mul' aux_sym_4352 aux_sym_4153) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm aux_sym_1090]; gcongr
    · rw [map_mul, map_mul]; exact aux_sym_5336 hα hg2
    · rw [map_mul, map_mul]; exact aux_sym_5336 hα h_step_23650
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 hα hε
    · rw [map_mul, map_mul]; exact aux_sym_5336 hg2 h_step_23650
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 hg2 hε
    · rw [map_mul, map_mul]; exact aux_sym_9236 h21 h_step_23650 hε
    · rw [map_pow, sq]; exact aux_sym_4183 h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring

theorem aux_decl_21 : valuationDef_18 := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have h_step_41701 : (2 : F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  choose A B R h_step_31253 hA hB hR using aux_lem_8759 h2 h_step_41701 ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (aux_sym_6074 h_step_41701 (aux_le_lem_7077 hδ h2 (hA g) (hB g) (hR g) (h_step_31253 g))) 2
  · intro g h
    set M := max (w g) (w h)
    have aux_sym_4870 := (hA g).trans (le_max_left (w g) (w h))
    have aux_sym_8675 := (hB g).trans (le_max_left (w g) (w h))
    have aux_sym_5923 := (hR g).trans (le_max_left (w g) (w h))
    have aux_sym_9766 := (hA h).trans (le_max_right (w g) (w h))
    have aux_sym_10597 := (hB h).trans (le_max_right (w g) (w h))
    have aux_sym_2058 := (hR h).trans (le_max_right (w g) (w h))
    have hs : g + h = (A g + A h) ^ 2 + t * (B g + B h) ^ 2 +
        2 * (R g + R h + -(A g * A h + t * B g * B h)) := by
      linear_combination h_step_31253 g + h_step_31253 h
    have h_step_19514 : w (R g + R h + -(A g * A h + t * B g * B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w aux_sym_5923 aux_sym_2058) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact aux_le_lem_1031 aux_sym_4870 aux_sym_9766)
        (by rw [map_mul, map_mul]; exact aux_le_lem_3751 aux_sym_8675 aux_sym_10597)
    have hu := aux_lem_361 hδ h2 h_step_41701 ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (aux_le_lem_2726 aux_sym_4870 aux_sym_9766))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (aux_le_lem_10438 aux_sym_8675 aux_sym_10597))
      ((hR (g + h)).trans (Valuation.map_add w g h)) h_step_19514 (h_step_31253 (g + h)) hs
    have aux_sym_6589 := aux_decl_684 hδ h2 h_step_41701 aux_sym_4870 aux_sym_8675 aux_sym_5923 aux_sym_9766 aux_sym_10597 aux_sym_2058 (h_step_31253 g) (h_step_31253 h)
    have := Valuation.map_add_le w hu aux_sym_6589
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, aux_sym_8664, -, -, h_step_52102, -, -, -, h_step_19514⟩ := aux_le_lem_6119 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs : g * h = (A g * A h + t * B g * B h) ^ 2 + t * (A g * B h + A h * B g) ^ 2 +
        2 * (R g * (A h ^ 2 + t * B h ^ 2) + R h * (A g ^ 2 + t * B g ^ 2) +
          (R g * R h + R g * R h) +
          -(A g * A h * (t * B g * B h) + A g * A h * (t * B g * B h))) := by
      linear_combination h * h_step_31253 g + (A g ^ 2 + t * B g ^ 2 + 2 * R g) * h_step_31253 h
    have hu := aux_lem_361 hδ h2 h_step_41701 ht aux_sym_8664 h_step_52102 ((hR (g * h)).trans_eq (map_mul w g h)) h_step_19514
      (h_step_31253 (g * h)) hs
    have aux_sym_6589 := aux_le_lem_7674 hδ h2 h_step_41701 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (h_step_31253 g) (h_step_31253 h)
    have := Valuation.map_add_le w hu aux_sym_6589
    convert this using 2
    ring

end AuxNs4498

theorem AuxNs4498 : valuationDef_18 := by
  exact aux_sym_5167.aux_sym_6426.AuxNs4498.aux_decl_21

end aux_sym_5167.aux_sym_6426
