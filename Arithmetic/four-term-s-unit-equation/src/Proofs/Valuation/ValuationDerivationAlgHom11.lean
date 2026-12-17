import Proofs.General.AlgHom22
import Proofs.Valuation.ValuationDerivationSum

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F}
  {u : Fin 4 → F}

theorem aux_lem_16157 (hu : ∀ i, u i ≠ 0) (σ : Equiv.Perm (Fin 4)) (h : aux_sym_6 D w (u ∘ σ) < aux_sym_2 D w u) : auxDef_5698 D w u := by
  rw [aux_sym_6, eq_of_valuation_lem_85, eq_of_valuation_lem_85, max_lt_iff] at h
  have p : ∀ a b, (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2 →
      pp D w u a b < aux_sym_2 D w u := by
    rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h.1, (eq_of_valuation_lem_284 w hu _ _).trans_lt h.1, h.2, (eq_of_valuation_lem_284 w hu _ _).trans_lt h.2]
  obtain ⟨i, c⟩ := (by decide : ∀ σ : Equiv.Perm (Fin 4), ∃ i : Fin 3, ∀ a b,
    a = Equiv.swap 1 i.succ 0 ∧ b = Equiv.swap 1 i.succ 1 ∨ a = Equiv.swap 1 i.succ 2 ∧ b = Equiv.swap 1 i.succ 3 →
      (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2) σ
  exact ⟨i, by
    rw [aux_sym_7863, aux_sym_6, eq_of_valuation_lem_85, eq_of_valuation_lem_85]; exact max_lt (p _ _ (c _ _ (.inl ⟨rfl, rfl⟩))) (p _ _ (c _ _ (.inr ⟨rfl, rfl⟩)))⟩

theorem aux_lt_lem_294 (s : aux_sym_9970 D u) (aux_sym_7933 : w (u 0) < aux_sym_4 w u) (l1 : w (u 1) < aux_sym_4 w u) : aux_sym_6 D w u < aux_sym_2 D w u := by
  obtain ⟨-, -, aux_sym_8753, aux_sym_10939⟩ := (aux_sym_10621 s (w.map_add_lt aux_sym_7933 l1)).resolve_left fun c => aux_sym_7933.ne c.1
  have v2 := s.ne 2; have v3 := s.ne 3
  obtain ⟨aux_sym_9003, aux_sym_6212⟩ := s.aux_eq_zero_lem_2035
  obtain ⟨i, j, n, -, e, n0⟩ := ne_zero_of_valuation_lem_28 s w
  have key : ∀ (c x y f : F) k, w x ≤ w y → c * y ^ 7 = f * aux_sym_241 D u k 3 3 → w f < 1 → w (c * x ^ 7) < aux_sym_2 D w u :=
    fun c x y f k h1 h2 h3 => calc
      _ ≤ w (c * y ^ 7) := by simp only [map_mul, map_pow]; gcongr
      _ ≤ w f * aux_sym_2 D w u := by rw [h2, map_mul, ← eq_of_valuation_lem_247 aux_sym_10939]; exact mul_le_mul_right (aux_le_lem_9175 _ _ _ _) _
      _ < _ := mul_lt_of_lt_one_left (zero_lt_iff.2 (by rw [e]; simpa using n0)) h3
  have aux_sym_10448 : ∀ {a b : F}, w a < aux_sym_4 w u → w b = aux_sym_4 w u → w (a / b) < 1 := fun h c => by
    rwa [map_div₀, c, div_lt_one₀ (zero_le'.trans_lt h)]
  have aux_sym_2697 : ∀ {a : F}, w a < aux_sym_4 w u → w ((a / u 2) ^ 6) < 1 := fun h => by
    rw [map_pow]; exact pow_lt_one₀ zero_le' (aux_sym_10448 h aux_sym_8753) (by norm_num)
  rw [aux_sym_6, eq_of_valuation_lem_247 aux_sym_10939, eq_of_valuation_lem_247 aux_sym_10939, aux_sym_241, aux_sym_241, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, aux_sym_9003,
    show aux_sym_165 D (u 2 / u 3) = -(u 0 * aux_sym_165 D (u 0 / u 3) / u 2 + u 1 * aux_sym_165 D (u 1 / u 3) / u 2) by
      rw [← add_div, ← neg_div, eq_div_iff v2]; linear_combination aux_sym_6212]
  refine max_lt ((le_max_iff.1 (w.map_sub _ _)).elim (fun h => key _ _ _ _ 0 h ?_ (aux_sym_10448 l1 aux_sym_10939))
    fun h => key _ _ _ _ 1 h ?_ (aux_sym_10448 aux_sym_7933 aux_sym_10939)) ((le_max_iff.1 ((w.map_neg _).trans_le (w.map_add _ _))).elim
      (fun h => key _ _ _ _ 0 h ?_ (aux_sym_2697 aux_sym_7933)) fun h => key _ _ _ _ 1 h ?_ (aux_sym_2697 l1)) <;>
    unfold aux_sym_241 <;> generalize aux_sym_165 D _ = x <;> field_simp

theorem aux_le_lem_7073 (ap : aux_sym_49 2 w δ) (aux_sym_6544 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ}
    (h2 : w (aux_sym_165 D g) ≤ L) (h3 : w (aux_sym_165 D h) ≤ L) : w (aux_sym_4775 D δ (-g) (-h) - aux_sym_4775 D δ g h) ≤ L := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : ∀ g, g ≠ 0 → w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := fun g hg => by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [aux_sym_6544, hg])), map_mul]; simpa using this
  rw [show aux_sym_4775 D δ (-g) (-h) - aux_sym_4775 D δ g h = (δ h + δ (-h)) / (2 * h) * aux_sym_165 D g - (δ g + δ (-g)) / (2 * g) * aux_sym_165 D h by
    simp only [aux_sym_4775, symbol, aux_sym_165, map_neg]; field_simp; ring]
  refine w.map_sub_le ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' (r h hh)).trans h2, (mul_le_of_le_one_left' (r g hg)).trans h3]

theorem aux_eq_lem_4919 (fr : AuxStruct248 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ} (h2 : w (aux_sym_165 D g) ≤ L)
    (h3 : w (aux_sym_165 D h) ≤ L) (lt : L < w (aux_sym_4775 D δ g h)) : w (aux_sym_198 D δ q g h) = w (aux_sym_4775 D δ g h) ^ 2 := by
  have b : ∀ a x, a ≠ 0 → w x ≤ L → w (q a / a ^ 2 * x ^ 2) ≤ L ^ 2 := fun a x ha hx => by
    rw [map_mul, map_pow w x]
    refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_left₀ zero_le' hx 2)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  rw [← map_pow, aux_sym_198, add_assoc, add_assoc]
  refine w.map_add_eq_of_lt_left (lt_of_le_of_lt (w.map_add_le (b _ _ hg h3) (w.map_add_le (b _ _ hh h2) ?_)) ?_)
  · rw [map_mul, sq]; exact mul_le_mul' h2 h3
  · rw [map_pow]; exact pow_lt_pow_left₀ lt zero_le' two_ne_zero

theorem peel {a b : F} {Y : Γ} (h : w a ≤ Y) (h' : w (a - b) ≤ Y) : w b ≤ Y := by
  simpa using w.map_sub_le h h'

theorem aux_ne_zero_lem_1020 [CharZero K] (s : aux_sym_9970 D u) (h2 : w 2 < 1) (ap : aux_sym_49 2 w δ)
    (fr : AuxStruct248 w δ q) (nz : ¬ auxDef_5698 D w u) (un : ∀ i, w (u i) = aux_sym_4 w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, auxDef_4460 D w δ q (u ∘ σ) E → aux_sym_344 w (u ∘ σ) E ≤ w 2 ^ 49 * aux_sym_5734 D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = aux_sym_5734 D w δ u ∧ (∀ i j, w (aux_sym_165 D (u i / u j)) ≤ w t) ∧ ∀ σ : Equiv.Perm (Fin 4),
      (w (aux_sym_165 D (u (σ 0) / u (σ 1))) = w t ∨ w (aux_sym_165 D (u (σ 2) / u (σ 3))) = w t) ∧
      w (aux_sym_260 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧ size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ≤ w t ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  have aux_sym_6544 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have aux_sym_3759 : aux_sym_4 w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have aux_sym_6612 := fun i j => div_ne_zero (s.ne i) (s.ne j)
  have P : w (∏ i, u i) = aux_sym_4 w u ^ 4 := by simp [un]
  have p : ∀ i j, pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := fun i j => by
    rw [pp, map_mul, map_mul, un, un, map_pow, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ aux_sym_3759)]
  obtain ⟨a, b, n, hn, e, n0⟩ := ne_zero_of_valuation_lem_28 s w
  rw [← eq_of_valuation_lem_247 hn, p] at e
  have t0 : aux_sym_165 D (u a / u b) ≠ 0 := fun z => n0 (by simp [aux_sym_241, z])
  generalize aux_sym_165 D (u a / u b) = t at e t0
  have h_step_43083 : 0 < w t := zero_lt_iff.2 (by simpa)
  have le : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ w t := fun i j =>
    le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le' (by rw [← p, ← e]; exact aux_le_lem_9175 _ _ _ _)
  have le' : ∀ i j, w (aux_sym_165 D (-(u i / u j))) ≤ w t := fun i j => by simpa [aux_sym_165, neg_div_neg_eq] using le i j
  have H : ∀ σ : Equiv.Perm (Fin 4), w (aux_sym_260 D δ q (u ∘ σ)) ^ 49 ≤ w 2 ^ 49 * aux_sym_5734 D w δ u := fun σ => by
    have := low σ _ (.inr ⟨fun i c => nz (aux_lem_16157 s.ne (σ * Equiv.swap 1 i.succ)
      (c.1.trans_eq (eq_of_valuation_lem_306 w u (σ * Equiv.swap 1 i.succ)))), .inl ⟨(un _).trans (aux_sym_9759 w u σ).symm, rfl⟩⟩)
    rw [prod_eq_of_valuation_lem_10, map_div₀, map_div₀, map_pow, P, Function.comp_apply, un] at this
    convert this using 1
    field_simp
  have J : ∀ σ : Equiv.Perm (Fin 4), w t < w (aux_sym_4775 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) →
      w (aux_sym_260 D δ q (u ∘ σ)) = w (aux_sym_4775 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 2 := fun σ c => by
    have k := w.map_eq_of_sub_lt ((aux_le_lem_7073 ap aux_sym_6544 (aux_sym_6612 _ _) (aux_sym_6612 _ _) (le _ _) (le _ _)).trans_lt c)
    rw [← k, ← aux_eq_lem_4919 fr (neg_ne_zero.2 (aux_sym_6612 _ _)) (neg_ne_zero.2 (aux_sym_6612 _ _)) (le' _ _) (le' _ _) (c.trans_eq k.symm)]
    simp only [aux_sym_260, neg_div, Function.comp_apply]
  have X : w t ^ 98 = aux_sym_5734 D w δ u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)
    have h := H (Equiv.swap 0 k)
    have j := J (Equiv.swap 0 k)
    rw [aux_sym_5734, dif_neg nz, hk, e, aux_sym_7353, aux_sym_9759, show ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i from Equiv.prod_comp _ u,
      map_mul, P, mul_div_cancel_left₀ _ (pow_ne_zero _ aux_sym_3759), map_pow] at h ⊢
    simp only [Function.comp_apply] at h ⊢
    generalize w (aux_sym_4775 D δ _ _) = y at h j ⊢
    rcases le_or_gt y (w t) with c | c
    · rw [max_eq_left (pow_le_pow_left₀ zero_le' c 7), ← pow_mul]
    · rw [j c, max_eq_right (pow_le_pow_left₀ zero_le' c.le 7), ← pow_mul, ← pow_mul] at h
      exact absurd h (not_le.2 (mul_lt_of_lt_one_left (pow_pos (h_step_43083.trans c) _) (pow_lt_one₀ zero_le' h2 (by norm_num))))
  have H2 : ∀ σ : Equiv.Perm (Fin 4), w (aux_sym_260 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 := fun σ =>
    le_of_pow_le_pow_left₀ (n := 49) (by norm_num) zero_le' (by rw [mul_pow, ← pow_mul, X]; exact H σ)
  have aux_sym_2033 : ∀ σ : Equiv.Perm (Fin 4), w (aux_sym_4775 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ≤ w t := fun σ =>
    not_lt.1 fun c => absurd ((J σ c).ge.trans (H2 σ)) (not_le.2 ((mul_le_of_le_one_left' h2.le).trans_lt
      (pow_lt_pow_left₀ c zero_le' two_ne_zero)))
  refine ⟨t, t0, X, le, fun σ => ⟨?_, H2 σ, max_le (aux_sym_2033 σ) (max_le (le _ _) (le _ _)), ?_⟩⟩
  · have := not_lt.1 fun c => nz (aux_lem_16157 s.ne σ c)
    rw [aux_sym_6, eq_of_valuation_lem_85, eq_of_valuation_lem_85, p, p, e, le_max_iff] at this
    exact this.imp (fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c))
      fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c)
  · have := w.map_add_le (aux_le_lem_7073 ap aux_sym_6544 (aux_sym_6612 (σ 1) (σ 3)) (aux_sym_6612 (σ 2) (σ 3)) (le _ _) (le _ _)) (aux_sym_2033 σ)
    rw [sub_add_cancel] at this
    rw [neg_div, neg_div]
    exact max_le this (max_le (le' _ _) (le' _ _))

theorem aux_lem_16297 [IsAlgClosed K] [CharZero K] (hK : AuxNs411) (s : aux_sym_9970 D u) (h2 : w 2 < 1) (ap : aux_sym_49 2 w δ)
    (fr : AuxStruct248 w δ q) (nz : ¬ auxDef_5698 D w u) (un : ∀ i, w (u i) = aux_sym_4 w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, auxDef_4460 D w δ q (u ∘ σ) E → aux_sym_344 w (u ∘ σ) E ≤ w 2 ^ 49 * aux_sym_5734 D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = aux_sym_5734 D w δ u ∧ ∀ σ : Equiv.Perm (Fin 4), w (aux_sym_165 D (u (σ 0) / u (σ 1))) = w t ∧
      w (aux_sym_9676 D (u ∘ σ)) ≤ w 2 * w t ∧ w (aux_sym_260 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  obtain ⟨t, t0, X, le, h⟩ := aux_ne_zero_lem_1020 s h2 ap fr nz un low
  have aux_sym_3759 : aux_sym_4 w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have h_step_43083 : 0 < w t := zero_lt_iff.2 (by simpa)
  have m : ∀ i (τ : Equiv.Perm (Fin 4)), w (u i ^ 2 * aux_sym_260 D δ q (u ∘ τ)) ≤ w 2 * (aux_sym_4 w u * w t) ^ 2 := fun i τ => by
    rw [map_mul, map_pow, un, mul_pow, mul_left_comm]; exact mul_le_mul_right (h τ).2.1 _
  have G : ∀ σ : Equiv.Perm (Fin 4), w (aux_sym_165 D (u (σ 2) / u (σ 3))) *
      w (aux_sym_165 D (u (σ 0) / u (σ 1)) + aux_sym_165 D (u (σ 2) / u (σ 3))) ≤ w t * (w 2 * w t) := fun σ => by
    have k := (hK K F D _ (s.aux_decl_290 σ) w δ q h2 ap fr ((un _).trans (aux_sym_9759 w u σ).symm)).2
    obtain ⟨τ, t1, t2, aux_sym_9222, aux_sym_8421⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 1 = σ 0 ∧ τ 2 = σ 2 ∧ τ 3 = σ 3 ∧
        (u ∘ σ) ∘ Equiv.swap 0 1 = u ∘ τ := ⟨σ * Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have a := (h τ).2.2.1
    rw [t1, t2, aux_sym_9222] at a
    rw [aux_sym_8421, aux_sym_9676] at k
    simp only [Function.comp_apply, map_mul, un] at k
    have b : max (max (aux_sym_4 w u * size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))
        (aux_sym_4 w u * size D w δ (u (σ 0) / u (σ 3)) (u (σ 2) / u (σ 3)))) (aux_sym_4 w u * w (aux_sym_165 D (u (σ 2) / u (σ 3)))) ≤
        aux_sym_4 w u * w t :=
      max_le (max_le (mul_le_mul_right (h σ).2.2.1 _) (mul_le_mul_right a _)) (mul_le_mul_right (le _ _) _)
    have aux_sym_5555 := peel (w.map_add_le (m (σ 1) σ) (m (σ 0) τ))
      (k.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' b 2) _))
    rw [map_mul, map_mul, map_mul, un, un, mul_assoc,
      show w 2 * (aux_sym_4 w u * w t) ^ 2 = aux_sym_4 w u * aux_sym_4 w u * (w t * (w 2 * w t)) by rw [sq]; ac_rfl] at aux_sym_5555
    exact le_of_mul_le_mul_left aux_sym_5555 (zero_lt_iff.2 (mul_ne_zero aux_sym_3759 aux_sym_3759))
  refine ⟨t, t0, X, fun σ => ?_⟩
  have g : w (aux_sym_165 D (u (σ 0) / u (σ 1)) + aux_sym_165 D (u (σ 2) / u (σ 3))) ≤ w 2 * w t := by
    refine le_of_mul_le_mul_left ?_ h_step_43083
    rcases (h σ).1 with c | c
    · obtain ⟨τ, t0, t1, t2, aux_sym_9222⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = σ 2 ∧ τ 1 = σ 3 ∧ τ 2 = σ 0 ∧ τ 3 = σ 1 :=
        ⟨σ * (Equiv.swap 0 2 * Equiv.swap 1 3), rfl, rfl, rfl, rfl⟩
      have := G τ
      rwa [t0, t1, t2, aux_sym_9222, c, add_comm] at this
    · have := G σ
      rwa [c] at this
  refine ⟨(h σ).1.elim id fun c => (aux_lem_28390 ?_).trans c, g, (h σ).2.1, (h σ).2.2.2⟩
  rw [add_comm, c]; exact g.trans_lt (mul_lt_of_lt_one_left h_step_43083 h2)

theorem aux_lem_30398 : AuxNs1603.auxDef_1482 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hQ K F _ _ _ _ _ D u s f B hB C ⟨x0, h0⟩
  obtain ⟨⟨⟨X, hX⟩, ty⟩, aux_sym_626⟩ := hQ K F D u s f B hB C
  have sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, AuxNs1828 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.fld_2792 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (aux_lt_lem_1300 _).1 (C.S x).aux_sym_1668 h.1
  choose q0 hq using hq
  have low := fun x => (aux_lem_12508 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.aux_decl_308 s hB x).some).1
  have dir : ∀ x, ¬ auxDef_5698 D (C.S x).aux_sym_6643 u → ∀ d, ¬ auxDef_5698 D ((C.S x).w d) u := fun x h => by
    by_cases o : auxDef_11970 (C.S x).aux_sym_6643 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1
  have out := C.aux_sym_10485 (fun x => ¬ auxDef_5698 D (C.S x).aux_sym_6643 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    exact dir _ h _ ⟨i, (iff_of_valuation_lem_41 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (aux_lt_lem_800 s.ne _ e'.2 _ hi)⟩) h0
  refine ⟨fun x d m i hm hi => ?_, ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ m i : Fin 4, i ≠ m → ∃ σ : Equiv.Perm (Fin 4), σ 0 = m ∧ σ 1 = i) m i hi
    refine (Finset.le_sup (f := fun i => (C.S x).w d (u i)) (Finset.mem_univ _)).antisymm (not_lt.1 fun c => ?_)
    exact dir x (out x) d (aux_lem_16157 s.ne σ ((aux_lt_lem_294 (s.aux_decl_290 σ) (hm.trans_eq (aux_sym_9759 _ u σ).symm)
      (c.trans_eq (aux_sym_9759 _ u σ).symm)).trans_eq (eq_of_valuation_lem_306 _ u σ)))
  obtain ⟨⟨-, -, hK, hU⟩, hS, hC, hN, hA, -⟩ := hL
  have all := fun x un => aux_lem_16297 hK s (aux_lt_lem_1300 (C.S x)).1 (C.S x).aux_sym_1668 (hq x) (out x) un fun σ E h_step_38355 => by
    obtain ⟨d⟩ := C.aux_decl_308 s hB x
    have aux_sym_4960 := hS K F D u s _ _ _ (aux_lt_lem_1300 (C.S x)).1 (C.S x).aux_sym_1668 (hq x)
    obtain ⟨τ, E', e⟩ := (hN K F D u s _ _ _ ((aux_lt_lem_1300 _).2 d) ((C.S x).ap d) (C.frob x d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      auxDef_4460 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(τ, E'), e⟩
    have y := aux_sym_626 x d (σ 0)
    rw [aux_sym_8261, dif_pos h', prod_eq_of_valuation_lem_10, h'.choose_spec.1, ← prod_eq_of_valuation_lem_10] at y
    refine (aux_lem_26485 _ u σ E h'.choose.2).trans (max_le (aux_sym_4960.2.1 σ ▸ hA K F D _ (s.aux_decl_290 σ) _ _ _ (bs x) (hq x) (C.frob x) d
      (σ⁻¹ * h'.choose.1) _ _ (by simp [h'.choose_spec.1]) h_step_38355 (by convert h'.choose_spec.2 using 1; ext; simp)) ?_)
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).aux_sym_6643 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    have aux_sym_6612 := (hS K F D u s _ _ _ ((aux_lt_lem_1300 _).2 d) ((C.S x).ap d) (C.frob x d)).1
    have aux_sym_8942 := hC K F D u s _ _ _ (bs x) (hq x) (C.frob x) d
    unfold aux_sym_344 at y ⊢
    rw [← map_pow] at y ⊢
    generalize (_ : F) ^ 7 = G at y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have aux_sym_6544 : (2 : F) ^ 49 ≠ 0 := fun z => n (by rw [← map_pow, z] at y; simpa using y)
    have l := aux_le_lem_1915 (by simpa) y
    rw [← map_pow, aux_lem_10854 (by simpa using aux_sym_6544) aux_sym_6612, aux_sym_8942, (C.S x).size, (C.S x).size,
      ← aux_lem_10854 (by simpa using aux_sym_6544) aux_sym_4960.1, g1, ← map_mul] at l
    rw [g1, ← map_pow, ← map_mul, aux_sym_2097 (by simpa) (by rw [map_mul, ← g1]; exact mul_ne_zero (by simpa using aux_sym_6544) aux_sym_4960.1),
      (C.S x).aux_sym_4058, (C.S x).aux_sym_4058]
    exact l.lt_or_eq.imp_right fun c => ⟨c, le_rfl⟩
  by_cases ex : ∃ x, ∀ i, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u
  swap
  · exact ⟨1, one_ne_zero, aux_lem_10182, fun x un => absurd ⟨x, un⟩ ex⟩
  obtain ⟨x1, aux_sym_3945⟩ := ex
  obtain ⟨t1, n1, e1, -⟩ := all x1 aux_sym_3945
  refine ⟨(C.S x1).aux_sym_6643 t1, by simpa, (C.S x1).aux_sym_4058 _, fun x un => ?_⟩
  obtain ⟨t, n, e, h⟩ := all x un
  rw [← (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (e.trans ((hX x).trans ((hX x1).symm.trans e1.symm)))]
  refine ⟨fun i j c => ?_, (h 1).2.1, fun d i j k c1 c2 aux_sym_10146 => ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j c
    exact (h σ).1
  · obtain ⟨σ, rfl, rfl, rfl⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 4), σ 1 = i ∧ σ 2 = j ∧ σ 3 = k) i j k c1 c2 aux_sym_10146
    have a := (hU K F D u s _ _ _ (bs x) (hq x) (C.frob x) d _ _ (div_ne_zero (neg_ne_zero.2 (s.ne (σ 1))) (s.ne (σ 3)))
      (div_ne_zero (neg_ne_zero.2 (s.ne (σ 2))) (s.ne (σ 3)))).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le' (h σ).2.2.2 2) _)
    rw [Valuation.map_sub_swap] at a
    exact (peel (h σ).2.2.1 a).trans_lt (mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.2 (by simpa)) 2) (aux_lt_lem_1300 _).1)

end aux_sym_5167.aux_sym_6426
