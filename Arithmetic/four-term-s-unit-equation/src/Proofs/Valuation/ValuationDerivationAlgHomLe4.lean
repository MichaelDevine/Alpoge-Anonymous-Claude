import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace ValuationDerivationNs19

theorem aux_le_lem_6427 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold aux_sym_6360
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem aux_le_lem_9705 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : aux_sym_9748 x = 0)
    (hy0 : aux_sym_9748 y = 0) (h : aux_sym_6360 x ≤ aux_sym_6360 y) : x ≤ y := by
  unfold aux_sym_6360 at h
  unfold aux_sym_9748 at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem iff_of_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.aux_sym_6643 g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem le_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.aux_sym_6643 g ≤ S.aux_sym_6643 h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply aux_le_lem_9705 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.aux_sym_4058 g) (S.aux_sym_4058 h)
  rw [← S.size d g, ← S.size d h]
  exact aux_le_lem_6427 hgd hgh

theorem eq_of_derivation_lem_440 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.aux_sym_6643 g = S.aux_sym_6643 h :=
  le_antisymm (le_of_derivation_lem S d hgh.le) (le_of_derivation_lem S d hgh.ge)

namespace AuxNs1941

theorem aux_eq_lem_5486 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : aux_sym_9748 x = 0)
    (hy0 : aux_sym_9748 y = 0) (h : aux_sym_6360 x = aux_sym_6360 y) : x = y :=
  le_antisymm (aux_le_lem_9705 hx hy hx0 hy0 h.le)
    (aux_le_lem_9705 hy hx hy0 hx0 h.ge)

theorem aux_ne_zero_lem_123 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u = aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u ∧
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≠ 0 := by
  intro G aux_sym_3604 K F _ _ _ _ _ D u h_step_2799 h_step_31185 B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have aux_sym_5060 : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← aux_sym_5060]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have aux_sym_4595 : (C.S y).aux_sym_6643 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have aux_sym_5848 : (C.S y).w d 2 = (C.S y).aux_sym_6643 2 := by
    refine aux_eq_lem_5486 ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).aux_sym_4058 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [aux_sym_5060] at this
  have h_step_6346 : (C.S y).w d 2 < 1 := aux_sym_5848 ▸ aux_sym_4595
  obtain ⟨t, hBt, -⟩ := C.fld_2792 y
  obtain ⟨q0, aux_sym_2439⟩ := G.1.1.1 K F D u h_step_2799 (C.S y).aux_sym_6643 (C.S y).δ0 t aux_sym_4595 (C.S y).aux_sym_1668 hBt.1
  have h_step_12408 := (G.1.2.1 K F D u h_step_2799 (C.S y).aux_sym_6643 (C.S y).δ0 q0 aux_sym_4595 (C.S y).aux_sym_1668 aux_sym_2439).1
  have h_step_29834 := (G.1.2.1 K F D u h_step_2799 ((C.S y).w d) ((C.S y).δ d) (C.q y d) h_step_6346 ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u h_step_2799 (C.S y) q0 (C.q y) ⟨t, hBt⟩ aux_sym_2439 (C.frob y) d
  have hodd : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (aux_sym_3604 K F D u h_step_2799 h_step_31185 B hB C).1.2 y |>.1 d
  have aux_sym_4616 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u h_step_2799 (C.S y).aux_sym_6643 (C.S y).aux_sym_6643 (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).aux_sym_4058 g
  exact ⟨aux_eq_lem_5486 h_step_29834 h_step_12408 hodd aux_sym_4616 hlg, h_step_12408⟩

theorem of_derivation_lem_124 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, hij⟩ := h.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem aux_eq_lem_9805 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b ∧ aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_6360 aux_sym_9748
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem nonempty_of_derivation_lem {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {t : F} (ht : auxDef_7003 S.aux_sym_6643 t) : Nonempty S.Dir := by
  by_contra aux_sym_8036
  rw [not_nonempty_iff] at aux_sym_8036
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => aux_sym_8036.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have h_step_19795 : S.aux_sym_6643 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.aux_sym_6643 (algebraMap K F c) * S.aux_sym_6643 (t / algebraMap K F c - algebraMap K F c') <
      S.aux_sym_6643 (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 h_step_19795) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem le_of_valuation_lem_440 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : aux_sym_344 w v (a + b) ≤ max (aux_sym_344 w v a) (aux_sym_344 w v b) := by
  have key : ∀ x y : F, w x ≤ w y → aux_sym_344 w v x ≤ aux_sym_344 w v y := by
    intro x y h
    unfold aux_sym_344
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem le_of_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {R : Γ} (hR : aux_sym_9748 R = 0) (h_step_12408 : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.aux_sym_6643 g ≤ S.aux_sym_6643 h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have h_step_3438 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := aux_eq_lem_9805 h_step_3438 h_step_12408
  obtain ⟨aux_sym_7933, aux_sym_543⟩ := aux_eq_lem_9805 aux_sym_8602 h_step_12408
  apply aux_le_lem_9705 ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero aux_sym_8602 h_step_12408) (S.aux_sym_4058 g)
    (by rw [aux_sym_543, S.aux_sym_4058 h, hR, add_zero])
  rw [aux_sym_7933, ← S.size d g, ← S.size d h, ← l1]
  exact aux_le_lem_6427 hgd hgh

theorem aux_le_lem_4507 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, AuxStruct248 (C.S y).aux_sym_6643 (C.S y).δ0 q0) ∧ ∀ q0 : F → F, AuxStruct248 (C.S y).aux_sym_6643 (C.S y).δ0 q0 →
      AuxNs1402 D (C.S y).aux_sym_6643 (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, auxDef_4460 D (C.S y).aux_sym_6643 (C.S y).δ0 q0 (u ∘ σ) E →
        aux_sym_344 (C.S y).aux_sym_6643 (u ∘ σ) E ≤ (C.S y).aux_sym_6643 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.fld_2792 y
  have h_step_41736 : (C.S y).aux_sym_6643 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u h_step_49137 (C.S y).aux_sym_6643 (C.S y).δ0 t h_step_41736 (C.S y).aux_sym_1668 ht.1, ?_⟩
  intro q0 aux_sym_2439
  have h_step_30315 : ∃ t, AuxNs1828 (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := nonempty_of_derivation_lem (C.S y) ht.1
  obtain ⟨h_step_29834, h_step_12408⟩ := aux_ne_zero_lem_123 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d
  obtain ⟨h_step_4636, h_step_17269⟩ := hQ K F D u h_step_49137 h_step_31185 B hB C
  have aux_sym_10493 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u) = 0 := by
    have h := (h_step_4636.2 y).1 d
    unfold aux_sym_5167.aux_sym_6426.AuxNs336 at h
    rwa [h_step_29834] at h
  have h_step_21213 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_3834 : aux_sym_9748 (1 : Γ) = 0 := by
    unfold aux_sym_9748
    rw [dif_neg one_ne_zero]
    rfl
  have h_step_38452 : (C.S y).w d 2 < 1 := by
    have aux_sym_1338 : aux_sym_9748 ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := aux_le_lem_6427 one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (aux_le_lem_9705 one_ne_zero ((Valuation.ne_zero_iff _).2 h_step_21213) h_step_3834
      ((C.S y).aux_sym_4058 2) h) (not_le.2 h_step_41736)
  have hsymm := hG.1.2.1 K F D u h_step_49137 (C.S y).aux_sym_6643 (C.S y).δ0 q0 h_step_41736 (C.S y).aux_sym_1668 aux_sym_2439
  have hbound : ∀ (σ : Perm (Fin 4)) E, auxDef_4460 D (C.S y).aux_sym_6643 (C.S y).δ0 q0 (u ∘ σ) E →
      aux_sym_344 (C.S y).aux_sym_6643 (u ∘ σ) E ≤ (C.S y).aux_sym_6643 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', h_step_42058⟩ := (hG.1.2.2.2.1 K F D u h_step_49137 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      h_step_38452 ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        auxDef_4460 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', h_step_42058⟩
    have h_step_48919 : aux_sym_8261 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        aux_sym_344 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold aux_sym_8261
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at h_step_48919 hc
    obtain ⟨hc0, aux_sym_514⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (of_derivation_lem_124 h_step_49137 σ) (C.S y) q0 (C.q y)
      h_step_30315 aux_sym_2439 (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact aux_sym_514)
    rw [hsymm.2.1 σ] at hA
    have h_step_13830 : aux_sym_344 (C.S y).aux_sym_6643 (u ∘ σ) c.2 = aux_sym_344 (C.S y).aux_sym_6643 (u ∘ c.1) c.2 := by
      unfold aux_sym_344
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : aux_sym_344 (C.S y).aux_sym_6643 (u ∘ c.1) c.2 ≤
        (C.S y).aux_sym_6643 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u := by
      have hq := h_step_17269 y d (σ 0)
      rw [h_step_48919, h_step_29834] at hq
      unfold aux_sym_344 at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact le_of_derivation_lem_48 (C.S y) d aux_sym_10493 h_step_12408 hq
    have hsum := le_of_valuation_lem_440 (C.S y).aux_sym_6643 (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, h_step_13830] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have aux_sym_5848 : (C.S y).aux_sym_6643 2 ^ 49 < 1 := pow_lt_one₀ zero_le h_step_41736 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 h_step_12408) aux_sym_5848)

theorem lt_of_derivation_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.aux_sym_6643 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have aux_sym_1338 : aux_sym_9748 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (aux_le_lem_9705 hd hw0 aux_sym_1338 (S.aux_sym_4058 2) (by rw [S.size d 2])) h0

theorem le_of_valuation_lem_382 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : aux_sym_344 w v E ≤ max (aux_sym_344 w v (E - E')) (aux_sym_344 w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold aux_sym_344
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem of_derivation_lem_153 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  aux_sym_8187 := by
    obtain ⟨i, j, hij⟩ := h.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem aux_le_lem_8877 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, AuxNs1402 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      auxDef_4460 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        aux_sym_344 ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C y d
  have hBA := aux_ne_zero_lem_123 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d
  have hQ' := hQ K F D u h_step_49137 h_step_31185 B hB C
  obtain ⟨⟨hAlg, h_step_34248, h_step_35790, h_step_37770, h_step_1628, h_step_37440⟩, -⟩ := hG
  have h2 := lt_of_derivation_lem_74 (C.S y) d
  have h_step_35244 := (C.S y).ap d
  have h_step_34781 := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      auxDef_4460 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → aux_sym_344 ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u)
        (aux_sym_8261 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        auxDef_4460 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have h_step_48919 : aux_sym_8261 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        aux_sym_344 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold aux_sym_8261; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((h_step_37770 K F D (u ∘ σ) (of_derivation_lem_153 h_step_49137 σ) _ _ _ h2 h_step_35244 h_step_34781).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(h_step_34248 K F D u h_step_49137 _ _ _ h2 h_step_35244 h_step_34781).2.1 σ] at hN
    have h_step_44515 : aux_sym_344 ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        aux_sym_344 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold aux_sym_344
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [h_step_48919, ← h_step_44515]
    exact le_trans (le_of_valuation_lem_382 _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, h_step_40752, h_step_33477⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt h_step_40752 h_step_33477

theorem eq_of_derivation_lem_327 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem eq_of_derivation_lem_398 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  have h1 : aux_sym_165 D (g / h * h) = aux_sym_165 D (g / h) + aux_sym_165 D h :=
    eq_of_derivation_lem_327 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem eq_of_derivation_lem_368 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    aux_sym_165 D (a / c) = aux_sym_165 D (a / b) + aux_sym_165 D (b / c) := by
  rw [eq_of_derivation_lem_398 D ha hc, eq_of_derivation_lem_398 D ha hb,
    eq_of_derivation_lem_398 D hb hc]; ring

theorem of_derivation_lem_176 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_lem_451 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem eq_of_valuation_derivation_lem_157 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [eq_of_valuation_lem_451]; rfl

theorem eq_of_valuation_derivation_lem_205 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : aux_sym_165 D (u j / u i) = -aux_sym_165 D (u i / u j) := by
    rw [eq_of_derivation_lem_398 D (hu j) (hu i), eq_of_derivation_lem_398 D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem eq_of_valuation_derivation_lem_352 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  simp only [eq_of_valuation_derivation_lem_157]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem of_valuation_derivation_lem_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u) (hL : AuxNs1402 D w δ q u)
    (τ : Perm (Fin 4)) : AuxNs1402 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem aux_eq_lem_16038 {F : Type} (u : Fin 4 → F) :
    aux_sym_648 u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem lt_of_valuation_lem_70 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem eq_of_valuation_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_648 u) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
  rw [aux_eq_lem_16038]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  rw [eq_of_valuation_derivation_lem_157, eq_of_valuation_derivation_lem_157]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem eq_of_valuation_derivation_lem_231 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_9590 w u) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
  rw [lt_of_valuation_lem_70]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  rw [eq_of_valuation_derivation_lem_157, eq_of_valuation_derivation_lem_157]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, eq_of_valuation_derivation_lem_205 D w hu 1 0,
    eq_of_valuation_derivation_lem_205 D w hu 3 2]

theorem le_of_valuation_lem_364 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem eq_zero_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp aux_sym_165
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem le_of_valuation_derivation_lem_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : aux_sym_165 D (u 2 / u 3) = -aux_sym_165 D (u 3 / u 2) := by
    rw [eq_of_derivation_lem_398 D (hu 2) (hu 3), eq_of_derivation_lem_398 D (hu 3) (hu 2)]; ring
  unfold pp
  rw [eq_of_derivation_lem_368 D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (aux_sym_165 D (u 3 / u 2))) (w (aux_sym_165 D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (aux_sym_165 D (u i * (u 3)⁻¹) + aux_sym_165 D (u 3 * (u 2)⁻¹)) ≤ w (aux_sym_165 D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (aux_sym_165 D (u i * (u 3)⁻¹) + aux_sym_165 D (u 3 * (u 2)⁻¹)) ≤ w (aux_sym_165 D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem aux_le_lem_841 {s Θ t : Γ} (ht : t < 1) (h_step_8675 : Θ ≤ t) (h_step_49391 : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have h_step_36657 : Θ ≤ 1 := h_step_8675.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le h_step_36657)
  have h_step_49251 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 h_step_49251), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) h_step_36657
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le h_step_49391 3

theorem le_of_valuation_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (aux_sym_3145 : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (aux_sym_10146 : w (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : aux_sym_165 D (b 0 / b 3) = lam D b * (aux_sym_6470 D b + 1) := by
    rw [eq_of_derivation_lem_368 D (hb 0) (hb 1) (hb 3)]
    have hl' : aux_sym_165 D (b 1 / b 3) ≠ 0 := hl
    unfold aux_sym_6470 lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (aux_sym_6470 D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (aux_sym_6470 D b)) 1 with h | h
    · have : w (aux_sym_6470 D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (aux_sym_6470 D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact aux_sym_3145
    · have e : w (aux_sym_6470 D b + 1) = w (aux_sym_6470 D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (aux_sym_6470 D b) ^ 7 = w (b 0 / b 1 * aux_sym_6470 D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * aux_sym_6470 D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have aux_sym_2961 : lam D b = aux_sym_165 D (b 1 / b 3) := rfl
  rw [hz, ← aux_sym_2961, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (aux_sym_6470 D b + 1) ^ 7)
      = (w (b 0) * w (aux_sym_6470 D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem eq_of_valuation_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = aux_sym_4 w b)
    (hs : w (b 0 + b 1) < aux_sym_4 w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem eq_of_valuation_derivation_lem_135 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (aux_sym_3145 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = aux_sym_4 w b) (hs : w (b 0 + b 1) < aux_sym_4 w b) (hL : w (lam D b) ≠ 0)
    (aux_sym_10146 : w (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ 1) (hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w b < aux_sym_5167.aux_sym_6426.aux_sym_2 D w b) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w b = pp D w b 1 3 := by
  have h_step_23490 := eq_of_valuation_sum_lem_2 w hsum h23 h3 hs
  have aux_sym_1061 := le_of_valuation_derivation_lem_79 D w hb aux_sym_3145 hL aux_sym_10146
  have h_step_12017 : w (b 0) ≤ w (b 3) := aux_sym_3145.trans (h3 ▸ le_of_valuation_lem_364 w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ le_of_valuation_lem_364 w b 1
  have h_step_17267 := le_of_valuation_derivation_lem_104 D w hb 0 h_step_12017 h_step_23490
  have aux_sym_10698 := le_of_valuation_derivation_lem_104 D w hb 1 h13 h_step_23490
  have aux_sym_4960 := eq_of_valuation_derivation_lem_205 D w hb
  have h_step_18781 : pp D w b 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w b := le_max_left _ _
  have h_step_51309 : pp D w b 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (aux_sym_5167.aux_sym_6426.aux_sym_6 D w b) := by
    intro i j
    have A := le_trans h_step_18781 (le_max_right X (aux_sym_5167.aux_sym_6426.aux_sym_6 D w b))
    have B := le_trans h_step_51309 (le_max_right X (aux_sym_5167.aux_sym_6426.aux_sym_6 D w b))
    have C := le_trans aux_sym_1061 (le_max_left X (aux_sym_5167.aux_sym_6426.aux_sym_6 D w b))
    have E := h_step_17267.trans (max_le_max aux_sym_1061 h_step_51309)
    have G := aux_sym_10698.trans (max_le_max (le_refl X) h_step_51309)
    have H := le_max_left X (aux_sym_5167.aux_sym_6426.aux_sym_6 D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, eq_zero_of_valuation_derivation_lem_7 D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [aux_sym_4960]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [aux_sym_4960]; exact E
    · rw [aux_sym_4960]; exact G
    · exact zero_le
    · exact B
    · rw [aux_sym_4960]; exact C
    · rw [aux_sym_4960]; exact H
    · rw [aux_sym_4960]; exact B
    · exact zero_le
  have hle : aux_sym_5167.aux_sym_6426.aux_sym_2 D w b ≤ max X (aux_sym_5167.aux_sym_6426.aux_sym_6 D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have aux_sym_1561 : X ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ aux_sym_1561
  rcases le_total X (aux_sym_5167.aux_sym_6426.aux_sym_6 D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem eq_of_valuation_lem_91 {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (aux_sym_3145 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = aux_sym_4 w b) :
    aux_sym_43 w b = w (b 1 / b 3) := by
  unfold aux_sym_43
  rw [max_eq_right aux_sym_3145, max_eq_right h23,
    min_eq_left (h3 ▸ le_of_valuation_lem_364 w b 1), ← h3, Valuation.map_div]

theorem eq_of_valuation_derivation_lem_277 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = aux_sym_4 w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem lt_of_valuation_derivation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (aux_sym_3145 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = aux_sym_4 w b) (hs : w (b 0 + b 1) < aux_sym_4 w b) (hL : w (lam D b) ≠ 0)
    (aux_sym_10146 : w (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ 1) (hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w b < aux_sym_5167.aux_sym_6426.aux_sym_2 D w b)
    (aux_sym_9572 : ¬ aux_sym_7087 D w b → aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b = (aux_sym_43 w b * aux_sym_5167.aux_sym_6426.aux_sym_2 D w b) ^ 14)
    (aux_sym_10464 : aux_sym_7087 D w b → aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b = (aux_sym_43 w b * aux_sym_5167.aux_sym_6426.aux_sym_2 D w b) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * aux_sym_8883 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [eq_of_valuation_derivation_lem_135 D w hb hsum aux_sym_3145 h23 h3 hs hL aux_sym_10146 hnn,
      eq_of_valuation_derivation_lem_277 D w hb h3]
  have aux_sym_9897 := eq_of_valuation_lem_91 w aux_sym_3145 h23 h3
  have h_step_55853 : aux_sym_7087 D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [aux_sym_10464 (h_step_55853.2 hc), aux_sym_9897, hep]
    have h_step_39727 : w (b 0) = w (b 1) := by
      refine le_antisymm aux_sym_3145 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_step_23490 := eq_of_valuation_sum_lem_2 w hsum h23 h3 hs
    have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ b = w (b 1 * b 1 * b 3 * b 3 * aux_sym_8883 D δ b ^ 7 * b 3 ^ 3) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
      rw [if_pos (h_step_55853.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_step_39727, h_step_23490]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ aux_sym_7087 D w b := fun h => hc (h_step_55853.1 h)
    rw [aux_sym_9572 hn, aux_sym_9897, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem le_of_valuation_lem_38 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (aux_sym_9590 w u 0) ≤ w (aux_sym_9590 w u 1) ∧ w (aux_sym_9590 w u 2) ≤ w (aux_sym_9590 w u 3) := by
  unfold aux_sym_9590
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem eq_of_valuation_lem_258 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u 0 + aux_sym_9590 w u 1 = u 0 + u 1 := by
  unfold aux_sym_9590
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem eq_of_derivation_lem_446 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (aux_sym_648 b) = -lam D b := by
  show aux_sym_165 D (b 3 / b 1) = -aux_sym_165 D (b 1 / b 3)
  rw [eq_of_derivation_lem_398 D (hb 3) (hb 1), eq_of_derivation_lem_398 D (hb 1) (hb 3)]; ring

theorem valuation_ne_zero_lem_2 : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → aux_sym_49 2 w δ → AuxStruct248 w δ q → AuxNs1402 D w δ q u → aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u →
    w (u 0 + u 1) < aux_sym_4 w u → w (lam D (aux_sym_9590 w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b →
      if w (b 0 + b 1) < w (b 1) then
        aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * aux_sym_8883 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap h_step_34589 aux_sym_8976 hnn hs h_step_14704 _ h_step_8675 aux_sym_446 b aux_sym_4348 h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap h_step_34589).2.1
  have aux_sym_8036 := hu.ne
  obtain ⟨c1, -, aux_sym_10146⟩ := aux_sym_446 b aux_sym_4348 h3
  have h_step_37067 : b = aux_sym_9590 w u ∨ b = aux_sym_648 (aux_sym_9590 w u) := by simpa using aux_sym_4348
  obtain ⟨σ, h_step_55411, aux_sym_3145, h23, aux_sym_8090, h_step_47151, h_step_55948⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < aux_sym_4 w u ∧ w (lam D b) ≠ 0 ∧
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w b = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    have aux_sym_8119 := le_of_valuation_lem_38 w u
    rcases h_step_37067 with h | h <;> rw [h]
    · exact ⟨_, lt_of_valuation_lem_70 w u, aux_sym_8119.1, aux_sym_8119.2, by rw [eq_of_valuation_lem_258]; exact hs,
        h_step_14704, eq_of_valuation_derivation_lem_231 D w aux_sym_8036⟩
    · have hsn : ∀ i, aux_sym_9590 w u i ≠ 0 := by
        rw [lt_of_valuation_lem_70]; exact fun i => aux_sym_8036 _
      have hss : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_9590 w u) := by
        rw [lt_of_valuation_lem_70]; exact of_derivation_lem_176 hu _
      have e : aux_sym_648 (aux_sym_9590 w u) 0 + aux_sym_648 (aux_sym_9590 w u) 1 = -(aux_sym_9590 w u 0 + aux_sym_9590 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show aux_sym_9590 w u 2 + aux_sym_9590 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), aux_sym_9590 w u = u ∘ π := ⟨_, lt_of_valuation_lem_70 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [aux_eq_lem_16038, hπ]; rfl, aux_sym_8119.2, aux_sym_8119.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, eq_of_valuation_lem_258]; exact hs
      · rw [eq_of_derivation_lem_446 D hsn, Valuation.map_neg]; exact h_step_14704
      · rw [eq_of_valuation_derivation_lem_10, eq_of_valuation_derivation_lem_231 D w aux_sym_8036]
  subst h_step_55411
  have hbs : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) := of_derivation_lem_176 hu σ
  have hb := hbs.ne
  have h_step_50715 : AuxNs1402 D w δ q (u ∘ σ) := of_valuation_derivation_lem_49 hsy aux_sym_8976 σ
  have hnn' : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) := by
    rw [h_step_55948, eq_of_valuation_derivation_lem_352]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_step_34589 h_step_50715 hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have h_step_38829 := aux_sym_10146.trans (aux_le_lem_841 h2 h_step_8675 c1 hs0)
  have := lt_of_valuation_derivation_lem_27 D w δ hb hbs.eq aux_sym_3145 h23 h3
    (by rw [eq_of_valuation_lem_451]; exact aux_sym_8090) h_step_47151 h_step_38829 hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def auxDef_7871 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem aux_eq_lem_11665 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    auxDef_7871 (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem aux_ne_zero_lem_379 (x : Γ) (hx : x ≠ 0) :
    auxDef_7871 x ≠ 0 ∧ aux_sym_6360 (auxDef_7871 x) = aux_sym_6360 x ∧
      aux_sym_9748 (auxDef_7871 x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [aux_eq_lem_11665]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold aux_sym_6360
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold aux_sym_9748
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem aux_eq_lem_13744 (x : Γ) (hx : aux_sym_9748 x = 0) : auxDef_7871 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold aux_sym_9748 at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [aux_eq_lem_11665]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem aux_mono_lem_98 : Monotone auxDef_7871 := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := aux_ne_zero_lem_379 x hx
  obtain ⟨hy1, hy2, h_step_40754⟩ := aux_ne_zero_lem_379 y hy
  exact aux_le_lem_9705 hx1 hy1 hx3 h_step_40754 (by rw [hx2, hy2]; exact aux_le_lem_6427 hx h)

theorem eq_of_derivation_lem_647 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) :
    auxDef_7871 (S.w d g) = S.aux_sym_6643 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, aux_sym_1338⟩ := aux_ne_zero_lem_379 _ h1
  apply le_antisymm
  · exact aux_le_lem_9705 hr h0 aux_sym_1338 (S.aux_sym_4058 g) (by rw [hlg, S.size])
  · exact aux_le_lem_9705 h0 hr (S.aux_sym_4058 g) aux_sym_1338 (by rw [hlg, S.size])

theorem eq_of_derivation_lem_274 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  by_cases hg : g = 0
  · simp [aux_sym_165, hg]
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_252 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * aux_sym_165 D (g / h) ^ 7) = v (h * g * aux_sym_165 D (h / g) ^ 7) := by
  rw [← inv_div g h, eq_of_derivation_lem_274, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem eq_of_valuation_lem_131 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (aux_sym_3145 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    aux_sym_4 w b = max (w (b 1)) (w (b 3)) := by
  unfold aux_sym_4
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left aux_sym_3145
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem valuation_le_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, aux_sym_9590 w u i = u j) ∧
    (aux_sym_9590 w u 0 + aux_sym_9590 w u 1 = u 0 + u 1 ∧ aux_sym_9590 w u 2 + aux_sym_9590 w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (aux_sym_9590 w u 0 * aux_sym_9590 w u 1 * aux_sym_165 D (aux_sym_9590 w u 0 / aux_sym_9590 w u 1) ^ 7) =
        v (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7) ∧
      v (aux_sym_9590 w u 2 * aux_sym_9590 w u 3 * aux_sym_165 D (aux_sym_9590 w u 2 / aux_sym_9590 w u 3) ^ 7) =
        v (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7)) ∧
    w (aux_sym_9590 w u 0) ≤ w (aux_sym_9590 w u 1) ∧ w (aux_sym_9590 w u 2) ≤ w (aux_sym_9590 w u 3) := by
  unfold aux_sym_9590
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using eq_of_valuation_derivation_lem_252 D v (u 1) (u 0),
      by simpa using eq_of_valuation_derivation_lem_252 D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using eq_of_valuation_derivation_lem_252 D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using eq_of_valuation_derivation_lem_252 D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem aux_lt_lem_1311 {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem lt_of_valuation_derivation_lem_55 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (aux_sym_3145 : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (h_step_8675 : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (aux_sym_10146 : v (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * aux_sym_165 D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * aux_sym_165 D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7) := by
  have aux_sym_7560 : aux_sym_165 D (b 1 / b 3) ≠ 0 := hl
  have h_step_38136 : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have h_step_28855 : 0 < Θ := zero_lt_iff.mpr hΘ
  have h_step_36657 : Θ < 1 := lt_of_le_of_lt h_step_8675 h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (aux_lt_lem_1311 h2 6)
        (Right.pow_le_one_of_le h_step_36657.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left h_step_28855 this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left h_step_28855 (aux_lt_lem_1311 h_step_36657 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans h_step_36657))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left h_step_38136 he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ h_step_38136).mpr h13
  have h_step_24650 : 0 < v (b 1 / b 3) := lt_of_lt_of_le h_step_28855 c1
  have hrX : v (b 0 / b 1 * aux_sym_6470 D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp aux_sym_10146 with hr | hr
    · have h_step_31342 : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ h_step_24650.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ h_step_24650.ne')
      have aux_sym_5336 : v (b 0 / b 1 * aux_sym_6470 D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ h_step_31342).mp hr
      have aux_sym_5555 : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (aux_lt_lem_1311 h2 6)
          (Right.pow_le_one_of_le h_step_36657.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have aux_sym_3657 : v (b 0 / b 1 * aux_sym_6470 D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt aux_sym_5336 aux_sym_5555
      exact lt_of_mul_lt_mul_right' aux_sym_3657
    · calc v (b 0 / b 1 * aux_sym_6470 D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact aux_lt_lem_1311 h_step_36657 6
  have h_step_35559 : 0 < v (b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ aux_sym_7560)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * aux_sym_165 D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * aux_sym_6470 D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7) := by
      unfold aux_sym_6470 lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * aux_sym_6470 D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left h_step_35559 hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have aux_sym_3543 : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have h_step_21213 : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at aux_sym_3543
    exact h3 ((Valuation.zero_iff v).1 aux_sym_3543.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * aux_sym_165 D (b 0 / b 1) + (b 0 + b 1) / b 3 * aux_sym_165 D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold aux_sym_165
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have h_step_33834 : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero h_step_24650.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have h_step_48656 : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * aux_sym_165 D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * aux_sym_165 D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * aux_sym_165 D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * aux_sym_6470 D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold aux_sym_6470
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr aux_sym_3145
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * aux_sym_6470 D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left h_step_33834
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * aux_sym_165 D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold aux_sym_165
    field_simp
  have aux_sym_7858 : b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, aux_sym_3543, div_self h_step_38136.ne']
  rw [e2, aux_sym_7858, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) h_step_48656

theorem le_of_valuation_lem_139 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem lt_of_valuation_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (i j : Fin 4)
    (aux_sym_3145 : w (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7) < w (u i * u j * aux_sym_165 D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7) < w (u i * u j * aux_sym_165 D (u i / u j) ^ 7)) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  have hA : 0 < aux_sym_4 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (aux_sym_8036 0)))
    (le_of_valuation_lem_139 w u 0)
  have hinv : 0 < (aux_sym_4 w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_5167.aux_sym_6426.aux_sym_2
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (aux_sym_4 w u ^ 2), div_eq_mul_inv _ (aux_sym_4 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv aux_sym_3145
  · simp only [pp]
    rw [div_eq_mul_inv _ (aux_sym_4 w u ^ 2), div_eq_mul_inv _ (aux_sym_4 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem lt_of_derivation_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (S : aux_sym_348 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (h_step_13920 : aux_sym_9748 Θ = 0) (h2 : Θ ≤ S.aux_sym_6643 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u ∧ aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u := by
  obtain ⟨aux_sym_6910, -, h_step_6656, h_step_43708⟩ := h1
  obtain ⟨aux_sym_7472, ⟨h_step_23173, h_step_13929⟩, hP, h_step_21668, h_step_37394⟩ := valuation_le_of_derivation_lem D (S.w d) u
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have aux_sym_2961 : lam D (aux_sym_9590 (S.w d) u) ≠ 0 := fun h => hL (by rw [← aux_sym_6910, h, Valuation.map_zero])
  have aux_sym_7560 : lam D (aux_sym_648 (aux_sym_9590 (S.w d) u)) ≠ 0 := by
    have e : lam D (aux_sym_648 (aux_sym_9590 (S.w d) u)) = -lam D (aux_sym_9590 (S.w d) u) := by
      unfold lam
      rw [← eq_of_derivation_lem_274, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr aux_sym_2961
  have hsum' : aux_sym_9590 (S.w d) u 0 + aux_sym_9590 (S.w d) u 1 + aux_sym_9590 (S.w d) u 2 + aux_sym_9590 (S.w d) u 3 = 0 := by
    rw [add_assoc (aux_sym_9590 (S.w d) u 0 + aux_sym_9590 (S.w d) u 1), h_step_23173, h_step_13929, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = aux_sym_4 (S.w d) b →
      AuxNs6656 D (S.w d) (S.δ d) b Θ →
      S.aux_sym_6643 (b 0 + b 1) < S.aux_sym_6643 (b 3) ∧
      S.aux_sym_6643 (b 0 * b 1 * aux_sym_165 D (b 0 / b 1) ^ 7) < S.aux_sym_6643 (b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7) ∧
      S.aux_sym_6643 (b 2 * b 3 * aux_sym_165 D (b 2 / b 3) ^ 7) < S.aux_sym_6643 (b 1 * b 3 * aux_sym_165 D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs aux_sym_3145 h3 hH
    obtain ⟨c1, c2, aux_sym_10146, -, -⟩ := hH h3
    have h_step_8747 : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact aux_sym_8036 j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ le_of_valuation_lem_139 (S.w d) b 1
    have h_step_17152 := aux_mono_lem_98 c1
    have h_step_50428 := aux_mono_lem_98 c2
    have h_step_38829 := aux_mono_lem_98 aux_sym_10146
    simp only [map_pow, map_mul, map_div₀, aux_mono_lem_98.map_max,
      aux_eq_lem_13744 Θ h_step_13920, eq_of_derivation_lem_647] at h_step_17152 h_step_50428 h_step_38829
    exact lt_of_valuation_derivation_lem_55 D S.aux_sym_6643 b Θ hbs (h_step_8747 0) (h_step_8747 1) (h_step_8747 3) hl
      (le_of_derivation_lem S d aux_sym_3145) (le_of_derivation_lem S d h13) aux_sym_5848 hΘ h2
      (by simpa only [map_div₀] using h_step_17152) (by simpa only [map_pow, map_mul, map_div₀] using h_step_50428)
      (by simpa only [map_pow, map_mul, map_div₀] using h_step_38829)
  rcases le_total (S.w d (aux_sym_9590 (S.w d) u 1)) (S.w d (aux_sym_9590 (S.w d) u 3)) with hc | hc
  · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := key (aux_sym_9590 (S.w d) u) aux_sym_7472 aux_sym_2961 hsum' h_step_21668
      (by rw [eq_of_valuation_lem_131 (S.w d) _ h_step_21668 h_step_37394, max_eq_right hc]) (h_step_6656)
    obtain ⟨i, hi⟩ := aux_sym_7472 1
    obtain ⟨j, hj⟩ := aux_sym_7472 3
    refine ⟨?_, ?_⟩
    · rw [← h_step_23173]
      exact lt_of_lt_of_le aux_sym_5336 (hj ▸ le_of_valuation_lem_139 S.aux_sym_6643 u j)
    · apply lt_of_valuation_derivation_lem_23 D S.aux_sym_6643 u aux_sym_8036 i j
      · rw [← (hP S.aux_sym_6643).1, ← hi, ← hj]
        exact aux_sym_5555
      · rw [← (hP S.aux_sym_6643).2, ← hi, ← hj]
        exact aux_sym_3657
  · have hnA : aux_sym_4 (S.w d) (aux_sym_648 (aux_sym_9590 (S.w d) u)) =
        max (S.w d (aux_sym_9590 (S.w d) u 3)) (S.w d (aux_sym_9590 (S.w d) u 1)) :=
      eq_of_valuation_lem_131 (S.w d) (aux_sym_648 (aux_sym_9590 (S.w d) u)) h_step_37394 h_step_21668
    have hbu : ∀ i, ∃ j, aux_sym_648 (aux_sym_9590 (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact aux_sym_7472 2
      · exact aux_sym_7472 3
      · exact aux_sym_7472 0
      · exact aux_sym_7472 1
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := key (aux_sym_648 (aux_sym_9590 (S.w d) u)) hbu aux_sym_7560
      (by
        change aux_sym_9590 (S.w d) u 2 + aux_sym_9590 (S.w d) u 3 + aux_sym_9590 (S.w d) u 0 + aux_sym_9590 (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      h_step_37394 (by rw [hnA, max_eq_right hc]; rfl) h_step_43708
    change S.aux_sym_6643 (aux_sym_9590 (S.w d) u 2 + aux_sym_9590 (S.w d) u 3) < S.aux_sym_6643 (aux_sym_9590 (S.w d) u 1) at aux_sym_5336
    change S.aux_sym_6643 (aux_sym_9590 (S.w d) u 2 * aux_sym_9590 (S.w d) u 3 * aux_sym_165 D (aux_sym_9590 (S.w d) u 2 / aux_sym_9590 (S.w d) u 3) ^ 7) <
      S.aux_sym_6643 (aux_sym_9590 (S.w d) u 3 * aux_sym_9590 (S.w d) u 1 * aux_sym_165 D (aux_sym_9590 (S.w d) u 3 / aux_sym_9590 (S.w d) u 1) ^ 7) at aux_sym_5555
    change S.aux_sym_6643 (aux_sym_9590 (S.w d) u 0 * aux_sym_9590 (S.w d) u 1 * aux_sym_165 D (aux_sym_9590 (S.w d) u 0 / aux_sym_9590 (S.w d) u 1) ^ 7) <
      S.aux_sym_6643 (aux_sym_9590 (S.w d) u 3 * aux_sym_9590 (S.w d) u 1 * aux_sym_165 D (aux_sym_9590 (S.w d) u 3 / aux_sym_9590 (S.w d) u 1) ^ 7) at aux_sym_3657
    obtain ⟨i, hi⟩ := aux_sym_7472 3
    obtain ⟨j, hj⟩ := aux_sym_7472 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(aux_sym_9590 (S.w d) u 2 + aux_sym_9590 (S.w d) u 3) := by
        rw [h_step_13929]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le aux_sym_5336 (hj ▸ le_of_valuation_lem_139 S.aux_sym_6643 u j)
    · apply lt_of_valuation_derivation_lem_23 D S.aux_sym_6643 u aux_sym_8036 i j
      · rw [← (hP S.aux_sym_6643).1, ← hi, ← hj]
        exact aux_sym_3657
      · rw [← (hP S.aux_sym_6643).2, ← hi, ← hj]
        exact aux_sym_5555

theorem aux_ne_zero_lem_970 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).aux_sym_6643 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).aux_sym_6643 (u 0 + u 1) < aux_sym_4 (C.S y).aux_sym_6643 u ∧ aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_step_49137.eq
    rwa [Fin.sum_univ_four] at this
  exact lt_of_derivation_lem_90 u hsum h_step_49137.ne (C.S y) d L Θ hL hΘ h_step_13920 h2 h1

theorem aux_eq_lem_3119 (c : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem aux_eq_zero_lem_45 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, aux_eq_lem_3119]
  rw [aux_eq_lem_3119] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem aux_eq_zero_lem_1231 {x : Γ} (hx : aux_sym_9748 x = 0) (n : ℕ) : aux_sym_9748 (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, aux_eq_lem_3119]; simp
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_45 ih hx

theorem aux_eq_zero_lem_1860 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem lt_of_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) : S.aux_sym_6643 2 < 1 := by
  have := S.small
  simpa using this

theorem le_of_derivation_lem_69 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : aux_sym_9748 M = 0)
    (h : S.w d g ≤ M) : S.aux_sym_6643 g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have aux_sym_7333 : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply aux_le_lem_9705 ((Valuation.ne_zero_iff _).2 hg) aux_sym_7333 (S.aux_sym_4058 g) hM
  rw [← S.size d g]
  exact aux_le_lem_6427 hgd h

theorem le_of_derivation_lem_63 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : aux_sym_9748 M = 0)
    (h : M ≤ S.w d g) : M ≤ S.aux_sym_6643 g := by
  by_cases aux_sym_7333 : M = 0
  · rw [aux_sym_7333]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    aux_sym_7333 (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply aux_le_lem_9705 aux_sym_7333 ((Valuation.ne_zero_iff _).2 hg) hM (S.aux_sym_4058 g)
  rw [← S.size d g]
  exact aux_le_lem_6427 aux_sym_7333 h

theorem eq_of_derivation_lem_602 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : aux_sym_9748 M = 0)
    (h : S.w d g = M) : S.aux_sym_6643 g = M :=
  le_antisymm (le_of_derivation_lem_69 S d hM h.le) (le_of_derivation_lem_63 S d hM h.ge)

theorem eq_of_derivation_lem_635 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (eq_of_derivation_lem_602 S d h rfl).symm

theorem eq_of_valuation_lem_414 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym_4 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [aux_sym_4, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem lt_of_valuation_lem_41 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    aux_sym_9590 w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    aux_sym_9590 w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    aux_sym_9590 w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold aux_sym_9590
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem aux_eq_lem_6629 {F : Type} (a : Fin 4 → F) :
    aux_sym_648 a 0 = a 2 ∧ aux_sym_648 a 1 = a 3 ∧ aux_sym_648 a 2 = a 0 ∧ aux_sym_648 a 3 = a 1 := by
  simp [aux_sym_648]

theorem eq_of_valuation_lem_16 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (aux_sym_9590 w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(lt_of_valuation_lem_41 w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem eq_of_valuation_lem_88 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (aux_sym_9590 w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(lt_of_valuation_lem_41 w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem le_of_valuation_lem_463 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (aux_sym_9590 w u 0) ≤ w (aux_sym_9590 w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := lt_of_valuation_lem_41 w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem le_of_valuation_lem_490 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (aux_sym_9590 w u 2) ≤ w (aux_sym_9590 w u 3) := by
  obtain ⟨-, -, e2, aux_sym_7858⟩ := lt_of_valuation_lem_41 w u
  rw [e2, aux_sym_7858]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem eq_of_valuation_lem_177 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u 0 + aux_sym_9590 w u 1 = u 0 + u 1 ∧ aux_sym_9590 w u 2 + aux_sym_9590 w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, aux_sym_7858⟩ := lt_of_valuation_lem_41 w u
  rw [e0, e1, e2, aux_sym_7858]
  constructor <;> split_ifs <;> ring

theorem ne_zero_of_valuation_lem_8 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (i : Fin 4) : aux_sym_9590 w u i ≠ 0 := by
  simp only [aux_sym_9590, Function.comp]
  exact aux_sym_8036 _

theorem eq_of_valuation_lem_50 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_4 w (aux_sym_9590 w u) = max (w (aux_sym_9590 w u 1)) (w (aux_sym_9590 w u 3)) ∧
    aux_sym_4 w (aux_sym_648 (aux_sym_9590 w u)) = max (w (aux_sym_9590 w u 3)) (w (aux_sym_9590 w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := aux_eq_lem_6629 (aux_sym_9590 w u)
  rw [eq_of_valuation_lem_414, eq_of_valuation_lem_414, a0, a1, a2, a3,
    max_eq_right (le_of_valuation_lem_463 w u), max_eq_right (le_of_valuation_lem_490 w u)]
  exact ⟨rfl, rfl⟩

theorem eq_of_derivation_lem_584 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.aux_sym_6643 (aux_sym_9590 (S.w d) u 1) = max (S.aux_sym_6643 (u 0)) (S.aux_sym_6643 (u 1)) ∧
    S.aux_sym_6643 (aux_sym_9590 (S.w d) u 3) = max (S.aux_sym_6643 (u 2)) (S.aux_sym_6643 (u 3)) := by
  obtain ⟨-, e1, -, aux_sym_7858⟩ := lt_of_valuation_lem_41 (S.w d) u
  rw [e1, aux_sym_7858]
  constructor
  · split_ifs with h
    · exact (max_eq_left (le_of_derivation_lem S d h.le)).symm
    · exact (max_eq_right (le_of_derivation_lem S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (le_of_derivation_lem S d h.le)).symm
    · exact (max_eq_right (le_of_derivation_lem S d (not_lt.1 h))).symm

theorem eq_of_derivation_lem_694 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem lt_of_derivation_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (aux_sym_8036 : ∀ i, a i ≠ 0) (hL : L ≠ 0) (h_step_15150 : aux_sym_9748 L = 0) (h2 : Θ ≤ S.aux_sym_6643 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < aux_sym_4 (S.w d) a)
    (hH : AuxNs6656 D (S.w d) (S.δ d) a Θ) (aux_sym_6910 : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (h_step_2177 : S.aux_sym_6643 (a 0) = S.aux_sym_6643 (a 1)) :
    S.aux_sym_6643 (aux_sym_165 D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have h_step_27684 : S.w d (a 3) = aux_sym_4 (S.w d) a := by
    rw [eq_of_valuation_lem_414] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, aux_sym_10146, -⟩ := hH h_step_27684
  have aux_sym_4595 := lt_of_derivation_lem_24 S
  have h_step_36657 : Θ ≤ 1 := h2.trans aux_sym_4595.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have hb : S.w d (a 0 / a 1 * aux_sym_6470 D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine aux_sym_10146.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right h_step_36657 _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, eq_of_derivation_lem_635]
      exact pow_le_pow_left' h2 7
  have h0 := le_of_derivation_lem S d hb
  have h_step_41741 : S.aux_sym_6643 (lam D a) = L := eq_of_derivation_lem_602 S d h_step_15150 aux_sym_6910
  have hq : S.aux_sym_6643 (a 0 / a 1) = 1 := by
    rw [map_div₀, h_step_2177, div_self ((Valuation.ne_zero_iff _).2 (aux_sym_8036 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, aux_sym_6470, map_div₀, h_step_41741] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.aux_sym_6643 (aux_sym_165 D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 aux_sym_4595)

theorem eq_of_derivation_lem_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = -aux_sym_165 D (h / g) := by
  rw [eq_of_derivation_lem_694 hg hh, eq_of_derivation_lem_694 hh hg]
  ring

theorem lt_of_derivation_lem_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_step_15150 : aux_sym_9748 L = 0)
    (h2 : Θ ≤ S.aux_sym_6643 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.aux_sym_6643 (aux_sym_165 D (aux_sym_9590 S.aux_sym_6643 u 1 / aux_sym_9590 (S.w d) u 1)) < L ∧
      S.aux_sym_6643 (aux_sym_165 D (aux_sym_9590 S.aux_sym_6643 u 3 / aux_sym_9590 (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, h_step_53716, h_step_35348⟩ := h1
  have h_step_8747 := ne_zero_of_valuation_lem_8 (S.w d) u aux_sym_8036
  obtain ⟨hb01, h_step_48799⟩ := eq_of_valuation_lem_177 (S.w d) u
  obtain ⟨hnb, hna⟩ := eq_of_valuation_lem_50 (S.w d) u
  have h_step_13830 : aux_sym_4 (S.w d) u = max (S.w d (aux_sym_9590 (S.w d) u 1)) (S.w d (aux_sym_9590 (S.w d) u 3)) := by
    rw [eq_of_valuation_lem_414, eq_of_valuation_lem_16, eq_of_valuation_lem_88]
  obtain ⟨c0, c1, c2, aux_sym_10146⟩ := lt_of_valuation_lem_41 S.aux_sym_6643 u
  obtain ⟨e0, e1, e2, aux_sym_7858⟩ := lt_of_valuation_lem_41 (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := aux_eq_lem_6629 (aux_sym_9590 (S.w d) u)
  have hom1 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (aux_sym_8036 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (le_of_derivation_lem S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := lt_of_derivation_lem_68 S d (aux_sym_9590 (S.w d) u) L Θ h_step_8747 hL h_step_15150 h2
        (le_of_valuation_lem_490 (S.w d) u) (by rw [hb01, hnb, ← h_step_13830]; exact hs) h_step_53716 hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (le_of_derivation_lem S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (aux_sym_8036 1), hom1, Valuation.map_zero]; exact hpos
  · rw [aux_sym_10146, aux_sym_7858]
    by_cases h0 : S.aux_sym_6643 (u 3) < S.aux_sym_6643 (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (aux_sym_8036 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (le_of_derivation_lem S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, aux_sym_648 (aux_sym_9590 (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ h_step_8747 2
        · exact a1 ▸ h_step_8747 3
        · exact a2 ▸ h_step_8747 0
        · exact a3 ▸ h_step_8747 1
      have aux_sym_6910 : S.w d (lam D (aux_sym_648 (aux_sym_9590 (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, eq_of_derivation_lem_106 (h_step_8747 3) (h_step_8747 1), Valuation.map_neg]
      have ht := lt_of_derivation_lem_68 S d (aux_sym_648 (aux_sym_9590 (S.w d) u)) L Θ hane hL h_step_15150 h2
        (by rw [a2, a3]; exact le_of_valuation_lem_463 (S.w d) u)
        (by rw [a0, a1, h_step_48799, hsum, Valuation.map_neg, hna, max_comm, ← h_step_13830]; exact hs) h_step_35348 aux_sym_6910
        (by rw [a0, a1, e2, aux_sym_7858, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, aux_sym_7858, if_pos hd, if_pos hd]
            exact le_antisymm (le_of_derivation_lem S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, aux_sym_7858, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (aux_sym_8036 3), hom1, Valuation.map_zero]; exact hpos

theorem eq_of_derivation_lem_592 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_step_15150 : aux_sym_9748 L = 0)
    (h2 : Θ ≤ S.aux_sym_6643 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.aux_sym_6643 (lam D (aux_sym_9590 S.aux_sym_6643 u)) = L := by
  obtain ⟨hx, hy⟩ := lt_of_derivation_lem_110 S d u L Θ aux_sym_8036 hsum hL h_step_15150 h2 h1
  have hlb : S.aux_sym_6643 (lam D (aux_sym_9590 (S.w d) u)) = L := eq_of_derivation_lem_602 S d h_step_15150 h1.1
  have h_step_8747 := ne_zero_of_valuation_lem_8 (S.w d) u aux_sym_8036
  have h_step_4310 := ne_zero_of_valuation_lem_8 S.aux_sym_6643 u aux_sym_8036
  have key : lam D (aux_sym_9590 S.aux_sym_6643 u) = lam D (aux_sym_9590 (S.w d) u) +
      (aux_sym_165 D (aux_sym_9590 S.aux_sym_6643 u 1 / aux_sym_9590 (S.w d) u 1) - aux_sym_165 D (aux_sym_9590 S.aux_sym_6643 u 3 / aux_sym_9590 (S.w d) u 3)) := by
    simp only [lam]
    rw [eq_of_derivation_lem_694 (h_step_4310 1) (h_step_4310 3), eq_of_derivation_lem_694 (h_step_8747 1) (h_step_8747 3),
      eq_of_derivation_lem_694 (h_step_4310 1) (h_step_8747 1), eq_of_derivation_lem_694 (h_step_4310 3) (h_step_8747 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem le_of_derivation_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (x1 aux_sym_9616 aux_sym_2778 h_step_28263 : F) (Θ : Γ)
    (h_step_13920 : aux_sym_9748 Θ = 0) (h2 : Θ ≤ S.aux_sym_6643 2) (hx3 : aux_sym_9616 ≠ 0) (e1 : S.aux_sym_6643 x1 = S.aux_sym_6643 aux_sym_2778)
    (aux_sym_7858 : S.aux_sym_6643 aux_sym_9616 = S.aux_sym_6643 h_step_28263) (hd : S.w d h_step_28263 = max (S.w d aux_sym_2778) (S.w d h_step_28263) → Θ ≤ S.w d (aux_sym_2778 / h_step_28263))
    (hc : S.aux_sym_6643 aux_sym_9616 = max (S.aux_sym_6643 x1) (S.aux_sym_6643 aux_sym_9616)) : Θ ≤ S.aux_sym_6643 (x1 / aux_sym_9616) := by
  rcases lt_or_ge (S.w d h_step_28263) (S.w d aux_sym_2778) with h | h
  · have h' := le_of_derivation_lem S d h.le
    have heq : S.aux_sym_6643 x1 = S.aux_sym_6643 aux_sym_9616 :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, aux_sym_7858]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (lt_of_derivation_lem_24 S).le
  · have := le_of_derivation_lem_63 S d h_step_13920 (hd (max_eq_right h).symm)
    rw [map_div₀, e1, aux_sym_7858, ← map_div₀]
    exact this

theorem le_of_derivation_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : aux_sym_9748 M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.aux_sym_6643 t = S.aux_sym_6643 s) (hr : S.aux_sym_6643 x = S.aux_sym_6643 r) :
    S.aux_sym_6643 (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact le_of_derivation_lem_69 S d hM (by rw [map_pow]; exact hd)

theorem le_of_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (h_step_13920 : aux_sym_9748 Θ = 0)
    (h2 : Θ ≤ S.aux_sym_6643 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [aux_sym_9590 S.aux_sym_6643 u, aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)], S.aux_sym_6643 (b 3) = aux_sym_4 S.aux_sym_6643 b →
      Θ ≤ S.aux_sym_6643 (b 1 / b 3) ∧ S.aux_sym_6643 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, h_step_53716, h_step_35348⟩ := h1
  have h_step_4310 := ne_zero_of_valuation_lem_8 S.aux_sym_6643 u aux_sym_8036
  obtain ⟨h_step_23286, h_step_32226⟩ := eq_of_valuation_lem_177 S.aux_sym_6643 u
  obtain ⟨hb01, h_step_48799⟩ := eq_of_valuation_lem_177 (S.w d) u
  obtain ⟨hnb, hna⟩ := eq_of_valuation_lem_50 (S.w d) u
  obtain ⟨hnc, hnca⟩ := eq_of_valuation_lem_50 S.aux_sym_6643 u
  obtain ⟨a0, a1, a2, a3⟩ := aux_eq_lem_6629 (aux_sym_9590 (S.w d) u)
  obtain ⟨aux_sym_1305, f1, f2, aux_sym_2616⟩ := aux_eq_lem_6629 (aux_sym_9590 S.aux_sym_6643 u)
  obtain ⟨g1, aux_sym_8244⟩ := eq_of_derivation_lem_584 S d u
  have aux_sym_5336 := eq_of_valuation_lem_16 S.aux_sym_6643 u
  have aux_sym_3657 := eq_of_valuation_lem_88 S.aux_sym_6643 u
  have hM : aux_sym_9748 (max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    aux_eq_zero_lem_1860 (aux_eq_zero_lem_45 (aux_eq_zero_lem_1231 (S.aux_sym_4058 2) 7)
      (aux_eq_zero_lem_1231 h_step_13920 4)) (aux_eq_zero_lem_1231 h_step_13920 7)
  have h23 : S.aux_sym_6643 (u 2 + u 3) = S.aux_sym_6643 (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have h_step_13830 : aux_sym_4 S.aux_sym_6643 u = max (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u 1)) (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u 3)) := by
    rw [eq_of_valuation_lem_414, aux_sym_5336, aux_sym_3657]
  have hD : ∃ s r : F, S.aux_sym_6643 s = S.aux_sym_6643 (u 0 + u 1) ∧ S.aux_sym_6643 r = aux_sym_4 S.aux_sym_6643 u ∧
      S.w d (s / r) ^ 7 ≤ max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← eq_of_derivation_lem_635 S d]
    rcases le_total (S.w d (aux_sym_9590 (S.w d) u 1)) (S.w d (aux_sym_9590 (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (h_step_53716 (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := le_of_derivation_lem S d h
      rw [h_step_13830, aux_sym_5336, aux_sym_3657, ← g1, ← aux_sym_8244, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, h_step_48799, h23], ?_, (h_step_35348 (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := le_of_derivation_lem S d h
      rw [a3, h_step_13830, aux_sym_5336, aux_sym_3657, ← g1, ← aux_sym_8244, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb h_step_52102
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, le_of_derivation_lem_74 S d s r _ _ _ hM hsr (by rw [h_step_23286, hs])
      (by rw [h_step_52102, hr, hnc, h_step_13830])⟩
    refine le_of_derivation_lem_90 S d _ _ (aux_sym_9590 (S.w d) u 1) (aux_sym_9590 (S.w d) u 3) Θ h_step_13920 h2 (h_step_4310 3)
      (by rw [aux_sym_5336, g1]) (by rw [aux_sym_3657, aux_sym_8244]) (fun h => (h_step_53716 (by rw [hnb]; exact h)).1) (h_step_52102.trans hnc)
  · refine ⟨?_, le_of_derivation_lem_74 S d s r _ _ _ hM hsr (by rw [aux_sym_1305, f1, h_step_32226, h23, hs])
      (by rw [h_step_52102, hr, hnca, h_step_13830]; exact max_comm _ _)⟩
    rw [f1, aux_sym_2616]
    refine le_of_derivation_lem_90 S d _ _ (aux_sym_9590 (S.w d) u 3) (aux_sym_9590 (S.w d) u 1) Θ h_step_13920 h2 (h_step_4310 1)
      (by rw [aux_sym_3657, aux_sym_8244]) (by rw [aux_sym_5336, g1])
      (fun h => by have := (h_step_35348 (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := h_step_52102.trans hnca; rwa [aux_sym_2616] at h)

theorem aux_ne_zero_lem_1019 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).aux_sym_6643 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).aux_sym_6643 (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) = L ∧
      ∀ b ∈ [aux_sym_9590 (C.S y).aux_sym_6643 u, aux_sym_648 (aux_sym_9590 (C.S y).aux_sym_6643 u)], (C.S y).aux_sym_6643 (b 3) = aux_sym_4 (C.S y).aux_sym_6643 b →
        Θ ≤ (C.S y).aux_sym_6643 (b 1 / b 3) ∧ (C.S y).aux_sym_6643 ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := h_step_49137.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨eq_of_derivation_lem_592 (C.S y) d u L Θ h_step_49137.ne hsum hL h_step_15150 h2 h1,
    le_of_derivation_lem_7 (C.S y) d u L Θ h_step_49137.ne hsum h_step_13920 h2 h1⟩

def auxDef_2111 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem aux_lem_16891 {γ : Γ} (h : γ ≠ 0) :
    auxDef_2111 γ =
      ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold auxDef_2111 aux_sym_6360
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem aux_mono_lem_50 : Monotone auxDef_2111 := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := aux_le_lem_6427 ha hab
  rw [aux_lem_16891 ha, aux_lem_16891 hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem aux_eq_lem_16041 {γ : Γ} (h : aux_sym_9748 γ = 0) : auxDef_2111 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [aux_lem_16891 h0]
  unfold aux_sym_6360
  unfold aux_sym_9748 at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem aux_eq_lem_8704 (a b : Γ) :
    auxDef_2111 (max a b) = max (auxDef_2111 a) (auxDef_2111 b) :=
  aux_mono_lem_50.map_max

theorem eq_of_derivation_lem_685 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) :
    auxDef_2111 (S.w d g) = S.aux_sym_6643 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← aux_eq_lem_16041 (S.aux_sym_4058 g), aux_lem_16891 h1,
    aux_lem_16891 h2, S.size]

theorem eq_of_derivation_lem_352 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_149 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_165 D (b / a) = -aux_sym_165 D (a / b) := by
  rw [eq_of_derivation_lem_352 D hb ha, eq_of_derivation_lem_352 D ha hb]
  field_simp
  ring

theorem eq_of_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (aux_sym_648 x) = -lam D x := by
  unfold lam
  exact eq_of_derivation_lem_149 D h1 h3

theorem aux_eq_lem_4730 {F : Type} (x : Fin 4 → F) : aux_sym_648 (aux_sym_648 x) = x := by
  funext i
  fin_cases i <;> rfl

theorem eq_of_valuation_lem_31 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 (aux_sym_9590 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [aux_sym_9590, aux_sym_648, h1, h2, swap_apply_def]

theorem eq_of_valuation_lem_328 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    aux_sym_4 w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem eq_of_valuation_lem_413 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (v ∘ σ) = aux_sym_4 w v := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_valuation_lem_287 {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    aux_sym_4 w (aux_sym_9590 w' v) = aux_sym_4 w v := by
  unfold aux_sym_9590
  rw [← Equiv.Perm.coe_mul]
  exact eq_of_valuation_lem_413 w v _

theorem eq_of_valuation_lem_381 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 v) = aux_sym_4 w v := by
  rw [eq_of_valuation_lem_328, eq_of_valuation_lem_328]
  exact max_comm _ _

theorem ne_zero_of_valuation_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : aux_sym_9590 w v i ≠ 0 := by
  unfold aux_sym_9590
  exact h _

theorem eq_of_valuation_lem_220 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem lt_of_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (le_of_derivation_lem S d (not_lt.1 hc)) (not_le.2 hgh)

theorem eq_of_derivation_lem_146 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = aux_sym_4 (S.w d) v) : S.aux_sym_6643 (v i) = aux_sym_4 S.aux_sym_6643 v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.aux_sym_6643 (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => le_of_derivation_lem S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem aux_lt_lem_505 {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (h_step_8675 : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have h_step_14812 : 0 < Θ := zero_lt_iff.2 hΘ
  have h_step_36657 : Θ < 1 := lt_of_le_of_lt h_step_8675 h2
  have h_step_55233 : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le h_step_14812 hX) 3
  apply max_lt
  · rw [div_lt_one₀ h_step_55233]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos h_step_14812 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) h_step_36657)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le h_step_36657 (by norm_num)

theorem le_of_derivation_lem_66 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (h_step_13920 : aux_sym_9748 Θ = 0) (hH : AuxNs6656 D (S.w d) (S.δ d) b Θ) (h_step_52102 : S.w d (b 3) = aux_sym_4 (S.w d) b) :
    Θ ≤ S.aux_sym_6643 (b 1 / b 3) ∧ S.aux_sym_6643 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.aux_sym_6643 (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4 / S.aux_sym_6643 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH h_step_52102
  have hw := eq_of_derivation_lem_685 S d
  have h_step_42604 := aux_eq_lem_16041 h_step_13920
  refine ⟨?_, ?_, ?_⟩
  · have := aux_mono_lem_50 h1
    rwa [h_step_42604, hw] at this
  · have := aux_mono_lem_50 h2
    simp only [aux_eq_lem_8704, map_div₀, map_mul, map_pow, hw, h_step_42604] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := aux_mono_lem_50 h3
    simp only [aux_eq_lem_8704, map_div₀, map_mul, map_pow, hw, h_step_42604] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem le_of_valuation_derivation_lem_191 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (h_step_2177 : w (b 0) = w (b 1))
    (aux_sym_6910 : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * aux_sym_6470 D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ M := by
  unfold aux_sym_6470 lam at *
  simp only [h0, h1, h3] at h aux_sym_6910
  have hx : aux_sym_165 D (b 1 / b 0) = -aux_sym_165 D (b 0 / b 1) := eq_of_derivation_lem_149 D (hb 0) (hb 1)
  have hxy : aux_sym_165 D (b 0 / b 3) = aux_sym_165 D (b 0 / b 1) + aux_sym_165 D (b 1 / b 3) := by
    rw [eq_of_derivation_lem_352 D (hb 0) (hb 3), eq_of_derivation_lem_352 D (hb 0) (hb 1),
      eq_of_derivation_lem_352 D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at aux_sym_6910
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_step_2177, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have h_step_6489 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_step_2177, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, h_step_6489, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize aux_sym_165 D (b 0 / b 1) = x at h aux_sym_6910 ⊢
  generalize aux_sym_165 D (b 1 / b 3) = y at h aux_sym_6910 ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_6910)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem of_derivation_lem_154 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (h_step_12366 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem le_of_valuation_derivation_lem_312 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (aux_sym_6589 : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * aux_sym_6470 D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (aux_sym_648 v 0 / aux_sym_648 v 1 * aux_sym_6470 D (aux_sym_648 v) ^ 7) ≤ M := by
  have e0 : aux_sym_648 v 0 = v 2 := rfl
  have e1 : aux_sym_648 v 1 = v 3 := rfl
  have aux_sym_7858 : aux_sym_648 v 3 = v 1 := rfl
  have h_step_26305 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (aux_sym_6589 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self h_step_26305]
  have h_step_10646 : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self h_step_26305]
  have h_step_45294 : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self h_step_26305]
  unfold aux_sym_6470 lam at hA ⊢
  rw [e0, e1, aux_sym_7858]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, h_step_45294, one_mul, map_pow]
  by_cases hl : aux_sym_165 D (v 1 / v 3) = 0
  · rw [eq_of_derivation_lem_149 D (aux_sym_6589 1) (aux_sym_6589 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : aux_sym_165 D (v 2 / v 3) / aux_sym_165 D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (aux_sym_165 D (v 0 / v 1) / aux_sym_165 D (v 1 / v 3)) := by
    have := aux_sym_6589 0
    have := aux_sym_6589 1
    have := aux_sym_6589 3
    have aux_sym_3543 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [aux_sym_3543]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have h_step_12017 : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (aux_sym_6589 2) (aux_sym_6589 3)
    have h_step_12366 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold aux_sym_165; rw [h, zero_div])
    rw [eq_of_derivation_lem_149 D (aux_sym_6589 1) (aux_sym_6589 3), he, h_step_12017]
    unfold aux_sym_165
    rw [hr]
    exact of_derivation_lem_154 D _ _ (div_ne_zero (aux_sym_6589 0) (aux_sym_6589 1)) (div_ne_zero (aux_sym_6589 1) (aux_sym_6589 3)) hr0 h_step_12366
  have hT : w (aux_sym_165 D (v 2 / v 3) / aux_sym_165 D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (aux_sym_165 D (v 0 / v 1) / aux_sym_165 D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, h_step_45294, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, h_step_10646, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (aux_sym_165 D (v 0 / v 1) / aux_sym_165 D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem le_of_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (h_step_13920 : aux_sym_9748 Θ = 0)
    (h_step_8675 : Θ ≤ S.aux_sym_6643 2) (hc : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u)
    (hd : S.w d (u 0 + u 1) < aux_sym_4 (S.w d) u) (aux_sym_6910 : lam D (aux_sym_9590 (S.w d) u) ≠ 0)
    (h_step_6656 : AuxNs6656 D (S.w d) (S.δ d) (aux_sym_9590 (S.w d) u) Θ)
    (h_step_43708 : AuxNs6656 D (S.w d) (S.δ d) (aux_sym_648 (aux_sym_9590 (S.w d) u)) Θ)
    (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u 3) = aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u)) :
    S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u 0 / aux_sym_9590 S.aux_sym_6643 u 1 * aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 u) ^ 7) ≤
      max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4 / S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u 1 / aux_sym_9590 S.aux_sym_6643 u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.aux_sym_6643 2 < 1 := S.small
  have h_step_12413 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_step_46026 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u := by rw [h_step_12413, Valuation.map_neg]; exact hc
  have h_step_41653 : S.w d (u 2 + u 3) < aux_sym_4 (S.w d) u := by rw [h_step_12413, Valuation.map_neg]; exact hd
  rw [eq_of_valuation_lem_287] at h3
  have hn3 : ¬ S.aux_sym_6643 (u 3) < S.aux_sym_6643 (u 2) := by
    intro hlt
    have hs : aux_sym_9590 S.aux_sym_6643 u 3 = u 2 := by
      unfold aux_sym_9590
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.aux_sym_6643 (u 2 + u 3) = S.aux_sym_6643 (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at h_step_46026
    exact lt_irrefl _ h_step_46026
  have h_step_37382 : aux_sym_9590 S.aux_sym_6643 u 3 = u 3 := by
    unfold aux_sym_9590
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [h_step_37382] at h3
  have h_step_27316 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) :=
    eq_of_valuation_lem_220 _ (by rw [add_comm, h3]; exact h_step_46026)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (aux_sym_8036 i)
  by_cases h_step_56180 : S.w d (u 3) = aux_sym_4 (S.w d) u
  · have h_step_10407 : S.w d (u 2) = S.w d (u 3) :=
      eq_of_valuation_lem_220 _ (by rw [add_comm, h_step_56180]; exact h_step_41653)
    have h_step_29891 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_step_10407]; exact lt_irrefl _
    rcases lt_trichotomy (S.aux_sym_6643 (u 0)) (S.aux_sym_6643 (u 1)) with aux_sym_3145 | aux_sym_3145 | aux_sym_3145
    · have hn : ¬ S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0) := not_lt.2 aux_sym_3145.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (lt_of_derivation_lem_4 S d aux_sym_3145).le
      have hsA : aux_sym_9590 S.aux_sym_6643 u = u := by unfold aux_sym_9590; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : aux_sym_9590 (S.w d) u = u := by unfold aux_sym_9590; rw [if_neg hnd, if_neg h_step_29891]; rfl
      rw [hsB] at h_step_6656
      rw [hsA]
      exact (le_of_derivation_lem_66 S d u Θ h_step_13920 h_step_6656 h_step_56180).2.2
    · have hn : ¬ S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0) := by rw [aux_sym_3145]; exact lt_irrefl _
      have hsA : aux_sym_9590 S.aux_sym_6643 u = u := by unfold aux_sym_9590; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : aux_sym_9590 (S.w d) u = u ∘ swap 0 1 :=     by unfold aux_sym_9590; rw [if_pos hb, if_neg h_step_29891]; rfl
        rw [hsB] at h_step_6656 aux_sym_6910
        have h_step_52102 : S.w d ((u ∘ swap 0 1) 3) = aux_sym_4  (S.w d) (u ∘ swap 0 1) := by
          rw [eq_of_valuation_lem_413]
          simpa [swap_apply_def] using h_step_56180
        obtain ⟨c1, -, aux_sym_10146⟩ := le_of_derivation_lem_66                 S d _ Θ h_step_13920 h_step_6656 h_step_52102
        have hX : S.aux_sym_6643 ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.aux_sym_6643 (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, aux_sym_3145]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 aux_sym_10146
        exact le_of_valuation_derivation_lem_191 D S.aux_sym_6643 u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) aux_sym_8036 aux_sym_3145 aux_sym_6910 (aux_lt_lem_505 hΘ h_step_8675 h2 c1) aux_sym_10146
      · have hsB : aux_sym_9590 (S.w d) u = u := by unfold      aux_sym_9590; rw [if_neg hb, if_neg h_step_29891]; rfl
        rw [hsB] at h_step_6656
        exact (le_of_derivation_lem_66 S d u Θ h_step_13920          h_step_6656             h_step_56180).2.2
    · have h_step_38473 : S.w d (u 1) < S.w d (u 0) := lt_of_derivation_lem_4 S d aux_sym_3145
      have hsA : aux_sym_9590 S.aux_sym_6643 u = u ∘ swap 0 1 := by unfold aux_sym_9590; rw [if_pos aux_sym_3145, if_neg hn3]; rfl
      have hsB : aux_sym_9590 (S.w d) u = u ∘ swap 0 1 := by unfold aux_sym_9590; rw [if_pos h_step_38473, if_neg h_step_29891]; rfl
      rw [hsB] at h_step_6656
      rw [hsA]
      have h_step_52102 : S.w d ((u ∘ swap 0 1) 3) = aux_sym_4 (S.w d) (u ∘ swap 0 1) := by
        rw [eq_of_valuation_lem_413]
        simpa [swap_apply_def] using h_step_56180
      exact (le_of_derivation_lem_66 S d _ Θ h_step_13920 h_step_6656 h_step_52102).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = aux_sym_4 (S.w d) u := hi.symm
    have h_step_49132 : S.w d (u 0) = aux_sym_4 (S.w d) u ∧ S.w d (u 1) = aux_sym_4 (S.w d) u := by
      fin_cases i
      · have h1 := eq_of_valuation_lem_220 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := eq_of_valuation_lem_220 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := eq_of_valuation_lem_220 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact h_step_41653)
        exact absurd (h1.trans hi') h_step_56180
      · exact absurd hi' h_step_56180
    have h_step_37854 : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u := eq_of_derivation_lem_146 S d u 0 h_step_49132.1
    have hA1 : S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u := eq_of_derivation_lem_146 S d u 1 h_step_49132.2
    have hn : ¬ S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0) := by rw [h_step_37854, hA1]; exact lt_irrefl _
    have hsA : aux_sym_9590 S.aux_sym_6643 u = u := by unfold aux_sym_9590; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have h_step_37318 : S.aux_sym_6643 (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have h_step_28637 : S.aux_sym_6643 (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have h_step_28833 : S.aux_sym_6643 (u 2 / u 1) = 1 := by rw [map_div₀, h_step_27316, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [h_step_49132.1, h_step_49132.2]; exact lt_irrefl _
    have key : S.aux_sym_6643 (aux_sym_648 u 0 / aux_sym_648 u 1 * aux_sym_6470 D (aux_sym_648 u) ^ 7) ≤
        max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.aux_sym_6643 ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : aux_sym_9590 (S.w d) u = u ∘ swap 2 3 := by unfold aux_sym_9590; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at h_step_43708 aux_sym_6910
        have h_step_52102 : S.w d (aux_sym_648 (u ∘ swap 2 3) 3) = aux_sym_4 (S.w d) (aux_sym_648 (u ∘ swap 2 3)) := by
          rw [eq_of_valuation_lem_381, eq_of_valuation_lem_413]
          simpa [aux_sym_648, swap_apply_def] using h_step_49132.2
        obtain ⟨c1, c2, aux_sym_10146⟩ := le_of_derivation_lem_66 S d            _ Θ h_step_13920 h_step_43708 h_step_52102
        have e0 : aux_sym_648 (u ∘ swap 2 3) 0 = u 3 := by simp [aux_sym_648, swap_apply_def]
        have e1 : aux_sym_648 (u ∘ swap 2 3) 1 = u 2 := by simp [aux_sym_648, swap_apply_def]
        have aux_sym_7858 : aux_sym_648 (u ∘ swap 2 3) 3 = u 1 := by simp [aux_sym_648, swap_apply_def]
        rw [e0, e1, aux_sym_7858, h_step_28833, one_pow, div_one] at aux_sym_10146
        rw [e0, e1, aux_sym_7858, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (aux_sym_648 (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [eq_of_derivation_lem_20 D _ (by simpa                        [swap_apply_def] using aux_sym_8036 1)
            (by simpa [swap_apply_def] using aux_sym_8036 2)]
          exact neg_ne_zero.2 aux_sym_6910
        have hM : max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := aux_lt_lem_505 (X := 1) hΘ h_step_8675              h2 (le_trans h_step_8675 h2.le)
          rwa [one_pow, div_one] at this
        exact le_of_valuation_derivation_lem_191 D S.aux_sym_6643 (aux_sym_648 u) (aux_sym_648     (u ∘ swap 2 3))
          (by simp [aux_sym_648, swap_apply_def]) (by simp [aux_sym_648, swap_apply_def])
          (by simp [aux_sym_648, swap_apply_def]) (fun j =>    by fin_cases j <;> exact aux_sym_8036 _)
          (by simpa [aux_sym_648] using h_step_27316) hl' hM aux_sym_10146
      · have hsB : aux_sym_9590 (S.w d) u = u := by unfold aux_sym_9590; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at h_step_43708
        have h_step_52102 : S.w d (aux_sym_648 u 3) = aux_sym_4 (S.w d) (aux_sym_648 u) := by
          rw [eq_of_valuation_lem_381]
          exact h_step_49132.2
        obtain ⟨-, c2, aux_sym_10146⟩ := le_of_derivation_lem_66      S d _ Θ h_step_13920 h_step_43708 h_step_52102
        have e1 : aux_sym_648 u 1 = u 3 := rfl
        have aux_sym_7858 : aux_sym_648 u 3 = u 1 := rfl
        have e0 : aux_sym_648 u 0 = u 2 := rfl
        rw [e1, aux_sym_7858, h_step_37318, one_pow, div_one] at aux_sym_10146
        rw [e0, e1, aux_sym_7858] at c2
        exact ⟨aux_sym_10146, c2⟩
    have aux_sym_6589 := le_of_valuation_derivation_lem_312 D S.aux_sym_6643 (aux_sym_648 u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact aux_sym_8036 _)
      (show S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 1) by rw [h_step_27316, h3, hA1])
      (show S.aux_sym_6643 (u 3) = S.aux_sym_6643 (u 1) by rw [h3, hA1])
      (show S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) by rw [h_step_37854, hA1]) key.1 key.2
    rw [aux_eq_lem_4730] at aux_sym_6589
    rw [h_step_28637, one_pow, div_one]
    exact aux_sym_6589

theorem aux_ne_zero_lem_201 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).aux_sym_6643 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [aux_sym_9590 (C.S y).aux_sym_6643 u, aux_sym_648 (aux_sym_9590 (C.S y).aux_sym_6643 u)], (C.S y).aux_sym_6643 (b 3) = aux_sym_4 (C.S y).aux_sym_6643 b →
        (C.S y).aux_sym_6643 (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ max ((C.S y).aux_sym_6643 2 ^ 7 * Θ ^ 4 / (C.S y).aux_sym_6643 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hE := aux_ne_zero_lem_970 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  obtain ⟨h_step_30822, h_step_12493, h_step_6656, h_step_43708⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_step_49137.eq
    rwa [Fin.sum_univ_four] at this
  have aux_sym_8036 := h_step_49137.ne
  have aux_sym_6910 : lam D (aux_sym_9590 ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← h_step_30822, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact le_of_derivation_lem_15 (C.S y) d u Θ hsum aux_sym_8036 hΘ h_step_13920 h2 hE.1 h_step_12493 aux_sym_6910 h_step_6656 h_step_43708 h3
  · have h_step_12413 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := le_of_derivation_lem_15 (C.S y) d                   (aux_sym_648 u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact aux_sym_8036 _) hΘ h_step_13920 h2
      (by
        show (C.S y).aux_sym_6643 (u 2 + u 3) < _
        rw [h_step_12413, Valuation.map_neg, eq_of_valuation_lem_381]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [h_step_12413, Valuation.map_neg, eq_of_valuation_lem_381]
        exact h_step_12493)
      (by
        rw [eq_of_valuation_lem_31, eq_of_derivation_lem_20                       D _
          (ne_zero_of_valuation_lem_2 _ u aux_sym_8036 1) (ne_zero_of_valuation_lem_2         _ u aux_sym_8036 3)]
        exact neg_ne_zero.2 aux_sym_6910)
      (by rw [eq_of_valuation_lem_31]; exact                      h_step_43708)
      (by rw [eq_of_valuation_lem_31, aux_eq_lem_4730];                   exact h_step_6656)
      (by rw [eq_of_valuation_lem_31]; exact                      h3)
    rw [eq_of_valuation_lem_31] at hm
    exact hm

theorem eq_zero_of_valuation_lem_39 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem le_of_valuation_lem_116 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem le_of_valuation_lem_182 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have aux_sym_7858 := h2 _ _ hx hy
  have aux_sym_755 := le_of_valuation_lem_116 h
  rw [hs, eq_zero_of_valuation_lem_39 h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) aux_sym_7858) aux_sym_755
  rw [Valuation.map_neg]; exact e1

theorem eq_of_derivation_lem_240 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_59 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (aux_sym_165 D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * aux_sym_165 D k := by
    unfold symbol aux_sym_165
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem le_of_valuation_derivation_lem_414 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (aux_sym_165 D k) := by
  have e : symbol D δ 1 k = δ 1 * aux_sym_165 D k := by
    unfold symbol aux_sym_165
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (le_of_valuation_lem_116 h) le_rfl

theorem eq_of_derivation_lem_766 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem eq_zero_of_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem le_of_valuation_derivation_lem_368 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (aux_sym_5848 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ' g k - aux_sym_4775 D δ g k) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => aux_sym_5848 (by rw [h, map_zero])
  have e : aux_sym_4775 D δ' g k - aux_sym_4775 D δ g k = ((δ' g - δ g - φ * D g) / g * aux_sym_165 D k -
      (δ' k - δ k - φ * D k) / k * aux_sym_165 D g) / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem le_of_valuation_derivation_lem_260 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (aux_sym_5848 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0) :
    w (aux_sym_8124 D δ' v - aux_sym_8124 D δ v) ≤ max 1 (w (aux_sym_6470 D v)) := by
  unfold aux_sym_8124 aux_sym_6470 lam
  by_cases hl : aux_sym_165 D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (aux_sym_165 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (le_of_valuation_derivation_lem_368 D φ aux_sym_5848 hc (div_ne_zero (aux_sym_6589 0) (aux_sym_6589 1))
    (div_ne_zero (aux_sym_6589 1) (aux_sym_6589 3))).trans (max_le ?_ ?_)
  · calc w (aux_sym_165 D (v 0 / v 1)) = w (aux_sym_165 D (v 0 / v 1)) / w (aux_sym_165 D (v 1 / v 3)) *
          w (aux_sym_165 D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (aux_sym_165 D (v 1 / v 3)) = 1 * w (aux_sym_165 D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem le_of_valuation_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    (v v' : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (aux_sym_6470 D v) < 1) : w (aux_sym_8124 D δ v) ≤ max 1 (w (aux_sym_8124 D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => aux_sym_5848 (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (aux_sym_6589 0) (aux_sym_6589 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_6589 1) (aux_sym_6589 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have aux_sym_6527 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (aux_sym_6589 1)]
  unfold aux_sym_8124 lam at ⊢
  unfold aux_sym_6470 lam at ht
  rw [eg, aux_sym_6527]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : aux_sym_165 D k = 0
  · simp [hl]
  have hp : 0 < w (aux_sym_165 D k) := (Valuation.pos_iff w).2 hl
  have hgk := eq_of_derivation_lem_240 D hg hk
  have aux_sym_1552 : w (aux_sym_165 D g) < w (aux_sym_165 D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have h_step_42079 : w (aux_sym_165 D (g * k)) = w (aux_sym_165 D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right aux_sym_1552
  have h_step_21699 : aux_sym_165 D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at h_step_42079; exact hl ((Valuation.zero_iff w).1 h_step_42079.symm)
  have A1 := le_of_valuation_derivation_lem_59 D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := le_of_valuation_derivation_lem_414 D h (g * k)
  have aux_sym_8971 := le_of_valuation_derivation_lem_59 D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [eq_zero_of_derivation_lem_16, eq_of_derivation_lem_766 D δ k g] at aux_sym_8971
  have aux_sym_801 : aux_sym_4775 D δ g k + aux_sym_4775 D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold aux_sym_4775
    rw [eq_of_derivation_lem_766 D δ g (g * k)]
    ring
  have hE : w (aux_sym_4775 D δ g k + aux_sym_4775 D δ g⁻¹ (g * k)) ≤ w (aux_sym_165 D k) := by
    rw [aux_sym_801, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (aux_sym_165 D (g * k)) ≤ w 2 * w (aux_sym_165 D k) := by rw [h_step_42079]
    have hc : w 2 * w (aux_sym_165 D g) ≤ w 2 * w (aux_sym_165 D k) := mul_le_mul' le_rfl aux_sym_1552.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (aux_sym_8971.trans hc)
  have eq : aux_sym_4775 D δ g k / aux_sym_165 D k = (aux_sym_4775 D δ g k + aux_sym_4775 D δ g⁻¹ (g * k)) / aux_sym_165 D k -
      aux_sym_4775 D δ g⁻¹ (g * k) / aux_sym_165 D (g * k) * (aux_sym_165 D (g * k) / aux_sym_165 D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (aux_sym_165 D (g * k)), h_step_42079, div_self hp.ne', mul_one]

theorem le_of_valuation_derivation_lem_300 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (aux_sym_6470 D v) ≤ 1) :
    w (aux_sym_8124 D δ v) ≤ max 1 (w (aux_sym_8124 D δ (aux_sym_648 v))) ∧
      w (aux_sym_8124 D δ (aux_sym_648 v)) ≤ max 1 (w (aux_sym_8124 D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => aux_sym_5848 (by rw [h, map_zero])
  have aux_sym_10896 : aux_sym_8124 D δ (aux_sym_648 v) = aux_sym_4775 D δ (v 2 / v 3) (v 3 / v 1) / aux_sym_165 D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (aux_sym_6589 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [aux_sym_6589 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (aux_sym_6589 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (aux_sym_6589 0) (aux_sym_6589 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_6589 1) (aux_sym_6589 3)
  have h_step_18726 : v 2 / v 3 ≠ 0 := div_ne_zero (aux_sym_6589 2) (aux_sym_6589 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have aux_sym_10234 := hw 2
  unfold aux_sym_6470 lam at ht
  rw [aux_sym_10896]
  unfold aux_sym_8124 lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at h_step_18726 aux_sym_10234 hs' ht ⊢
  have h_step_36207 : aux_sym_165 D y⁻¹ = -aux_sym_165 D y := by
    have := eq_of_derivation_lem_240 D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : aux_sym_165 D 1 = 0 := by unfold aux_sym_165; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [h_step_36207]
  by_cases hl : aux_sym_165 D y = 0
  · simp [hl]
  have hp : 0 < w (aux_sym_165 D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := eq_of_derivation_lem_240 D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (aux_sym_165 D x) ≤ w (aux_sym_165 D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (aux_sym_165 D z) ≤ w (aux_sym_165 D y) := by
    have aux_sym_3994 : aux_sym_165 D z = -(x * aux_sym_165 D x + y * aux_sym_165 D y) / z := by
      unfold aux_sym_165; field_simp; linear_combination hD
    rw [aux_sym_3994, map_div₀, aux_sym_10234, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have aux_sym_10729 := le_of_valuation_derivation_lem_59 D h hx0 (inv_ne_zero hy0) hy0
  have aux_sym_7296 := le_of_valuation_derivation_lem_59 D h hy0 (inv_ne_zero hy0) hy0
  have aux_sym_1455 := le_of_valuation_derivation_lem_59 D h hy0 (inv_ne_zero hy0) h_step_18726
  rw [mul_inv_cancel₀ hy0, eq_zero_of_derivation_lem_16] at aux_sym_7296
  rw [mul_inv_cancel₀ hy0] at aux_sym_1455
  have S1 := le_of_valuation_derivation_lem_414 D h y
  have aux_sym_7370 := le_of_valuation_derivation_lem_414 D h z
  have aux_sym_6115 : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * aux_sym_165 D y := by
    have h_step_14152 : D x = -D y - D z := by linear_combination hD
    unfold symbol aux_sym_165
    rw [h_step_14152]
    field_simp
    ring
  have aux_sym_5852 : w ((δ x + δ y + δ z) * aux_sym_165 D y) ≤ w 2 * w (aux_sym_165 D y) := by
    rw [map_mul]
    exact mul_le_mul' (le_of_valuation_lem_182 h hs' hx1.le hy1.le aux_sym_10234.le) le_rfl
  have aux_sym_3783 : x * (aux_sym_4775 D δ (x * y⁻¹) y / aux_sym_165 D y) + z * (aux_sym_4775 D δ z y⁻¹ / -aux_sym_165 D y) =
      ((δ x + δ y + δ z) * aux_sym_165 D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * aux_sym_165 D y) := by
    rw [← aux_sym_6115]
    unfold aux_sym_4775
    rw [eq_of_derivation_lem_766 D δ z y⁻¹, eq_of_derivation_lem_766 D δ y z]
    field_simp
    ring
  have hR : w (x * (aux_sym_4775 D δ (x * y⁻¹) y / aux_sym_165 D y) + z * (aux_sym_4775 D δ z y⁻¹ / -aux_sym_165 D y)) ≤ 1 := by
    rw [aux_sym_3783, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 aux_sym_5848) hp),
      map_mul]
    have hb : w 2 * w (aux_sym_165 D z) ≤ w 2 * w (aux_sym_165 D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (aux_sym_165 D y) → w (x * t) ≤ w 2 * w (aux_sym_165 D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have h_step_9658 : ∀ t, w t ≤ w 2 * w (aux_sym_165 D y) → w (z * t) ≤ w 2 * w (aux_sym_165 D y) := fun t ht' => by
      rw [map_mul, aux_sym_10234, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le aux_sym_5852
      (hxm _ aux_sym_10729)) (hxm _ S1)) (hxm _ aux_sym_7296)) (h_step_9658 _ (aux_sym_7370.trans hb))) (h_step_9658 _ (aux_sym_1455.trans hb))
  constructor
  · have ex : aux_sym_4775 D δ (x * y⁻¹) y / aux_sym_165 D y = x⁻¹ * ((x * (aux_sym_4775 D δ (x * y⁻¹) y / aux_sym_165 D y) +
        z * (aux_sym_4775 D δ z y⁻¹ / -aux_sym_165 D y)) - z * (aux_sym_4775 D δ z y⁻¹ / -aux_sym_165 D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, aux_sym_10234, one_mul]
  · have aux_sym_3994 : aux_sym_4775 D δ z y⁻¹ / -aux_sym_165 D y = z⁻¹ * ((x * (aux_sym_4775 D δ (x * y⁻¹) y / aux_sym_165 D y) +
        z * (aux_sym_4775 D δ z y⁻¹ / -aux_sym_165 D y)) - x * (aux_sym_4775 D δ (x * y⁻¹) y / aux_sym_165 D y)) := by
      field_simp; ring
    rw [aux_sym_3994, map_mul, map_inv₀, aux_sym_10234, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem eq_of_derivation_lem_443 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  have := eq_of_derivation_lem_240 D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : aux_sym_165 D 1 = 0 := by unfold aux_sym_165; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem le_of_valuation_derivation_lem_360 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (aux_sym_5848 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (ht : w (aux_sym_6470 D v) ≤ 1) (hd : w (aux_sym_8124 D δ' v) ≤ 1) : w (aux_sym_8124 D δ v) ≤ 1 := by
  have h1 := le_of_valuation_derivation_lem_260 D φ aux_sym_5848 hc v aux_sym_6589
  rw [max_eq_left ht] at h1
  have e : aux_sym_8124 D δ v = aux_sym_8124 D δ' v - (aux_sym_8124 D δ' v - aux_sym_8124 D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem le_of_valuation_derivation_lem_218 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : aux_sym_49 2 w δ) (φ : F)
    (aux_sym_5848 : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (aux_sym_6589 : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (aux_sym_6470 D v) < 1) (hd : w (aux_sym_8124 D δ' v') ≤ 1) : w (aux_sym_8124 D δ v) ≤ 1 := by
  by_cases hl : aux_sym_165 D (v 1 / v 3) = 0
  · unfold aux_sym_8124 lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (aux_sym_165 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (aux_sym_6589 0) (aux_sym_6589 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_6589 1) (aux_sym_6589 3)
  have aux_sym_1552 : w (aux_sym_165 D (v 0 / v 1)) < w (aux_sym_165 D (v 1 / v 3)) := by
    unfold aux_sym_6470 lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (aux_sym_6470 D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have aux_sym_6527 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (aux_sym_6589 1)]
    unfold aux_sym_6470 lam
    rw [eg, aux_sym_6527, eq_of_derivation_lem_443 D hg, eq_of_derivation_lem_240 D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right aux_sym_1552]
    exact (div_le_one₀ hp).2 aux_sym_1552.le
  have hj' := le_of_valuation_derivation_lem_360 D φ aux_sym_5848 hc v' hv' ht' hd
  exact (le_of_valuation_derivation_lem_18 D h aux_sym_5848 v v' aux_sym_6589 h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem aux_le_lem_454 {a j aux_sym_1282 t c : Γ} (hj : j ≤ max aux_sym_1282 (max 1 t))
    (hA : a ^ 2 * aux_sym_1282 ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem aux_le_lem_4491 {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have h_step_36657 : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) h_step_36657
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have h_step_30050 : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans h_step_30050)
    _ = two ^ 7 := mul_one _

theorem le_of_derivation_lem_54 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * aux_sym_8124 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.aux_sym_6643 ((v 0 / v 1) ^ 2 * aux_sym_8124 D δ v ^ 14) ≤ max (S.aux_sym_6643 2 ^ 7) (S.aux_sym_6643 (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact le_of_derivation_lem S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact le_of_derivation_lem S d h)

theorem le_of_derivation_lem_67 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.aux_sym_6643 (v 0) = S.aux_sym_6643 (v 1)) (h21 : S.aux_sym_6643 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * aux_sym_8124 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.aux_sym_6643 (aux_sym_8124 D δ v) ≤ 1 := by
  have h' := le_of_derivation_lem_54 S d δ v h
  have e1 : S.aux_sym_6643 (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem lt_of_valuation_derivation_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * aux_sym_6470 D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (aux_sym_6470 D v) < 1 := by
  have h := aux_le_lem_4491 hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (aux_sym_6470 D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem le_of_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    {Θ : Γ} (aux_sym_5848 : S.aux_sym_6643 2 ≠ 0) (h21 : S.aux_sym_6643 2 < 1) (h1 : Θ ≤ S.aux_sym_6643 (v 1 / v 3))
    (h2 : Θ ≤ S.aux_sym_6643 2) (h0 : Θ ≠ 0)
    (hG : S.aux_sym_6643 (v 0 / v 1 * aux_sym_6470 D v ^ 7) ≤
      max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4 / S.aux_sym_6643 (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * aux_sym_8124 D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.aux_sym_6643 ((v 0 / v 1) ^ 2 * aux_sym_8124 D S.δ0 v ^ 14) ≤ max (S.aux_sym_6643 2 ^ 7) (S.aux_sym_6643 (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := le_of_derivation_lem_54 S d (S.δ d) v hd
  have hT := aux_le_lem_4491 hG h1 h2 h0 h21
  have hj := le_of_valuation_derivation_lem_260 D φ aux_sym_5848 hc v aux_sym_6589
  have hj' : S.aux_sym_6643 (aux_sym_8124 D S.δ0 v) ≤ max (S.aux_sym_6643 (aux_sym_8124 D (S.δ d) v)) (max 1 (S.aux_sym_6643 (aux_sym_6470 D v))) := by
    have e : aux_sym_8124 D S.δ0 v = aux_sym_8124 D (S.δ d) v - (aux_sym_8124 D (S.δ d) v - aux_sym_8124 D S.δ0 v) := by ring
    rw [e]
    exact (S.aux_sym_6643.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact aux_le_lem_454 hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem le_of_valuation_derivation_lem_232 {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (aux_sym_8124 D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * aux_sym_8124 D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem eq_of_valuation_lem_339 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : aux_sym_4 w (v ∘ f) = aux_sym_4 w v := by
  unfold aux_sym_4
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem aux_eq_lem_10309 {F : Type} (v : Fin 4 → F) :
    aux_sym_648 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem eq_of_valuation_lem_295 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 v) = aux_sym_4 w v := by
  rw [aux_eq_lem_10309]
  exact eq_of_valuation_lem_339 w v _ (by decide)

theorem le_of_valuation_lem_308 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ aux_sym_4 w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem eq_of_valuation_lem_150 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem lt_of_derivation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (le_of_derivation_lem S d (not_lt.1 hc)) (not_le.2 hgh)

theorem eq_of_valuation_lem_292 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_3145 : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : aux_sym_9590 w u = u := by
  unfold aux_sym_9590; rw [if_neg aux_sym_3145, if_neg h23]; rfl

theorem eq_of_valuation_lem_360 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_3145 : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : aux_sym_9590 w u = u ∘ swap 0 1 := by
  unfold aux_sym_9590; rw [if_pos aux_sym_3145, if_neg h23]; rfl

theorem eq_of_valuation_lem_285 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_3145 : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : aux_sym_9590 w u = u ∘ swap 2 3 := by
  unfold aux_sym_9590; rw [if_neg aux_sym_3145, if_pos h23]; rfl

theorem eq_of_valuation_lem_129 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : aux_sym_9590 w u 3 = u 3 := by
  unfold aux_sym_9590; rw [if_neg h23]; split_ifs <;> rfl

theorem eq_of_valuation_lem_217 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : aux_sym_9590 w u 3 = u 2 := by
  unfold aux_sym_9590; rw [if_pos h23]; split_ifs <;> rfl

theorem eq_of_valuation_lem_147 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 (aux_sym_9590 w u) := by
  have e0 : aux_sym_648 u 0 = u 2 := rfl
  have e1 : aux_sym_648 u 1 = u 3 := rfl
  have e2 : aux_sym_648 u 2 = u 0 := rfl
  have aux_sym_7858 : aux_sym_648 u 3 = u 1 := rfl
  unfold aux_sym_9590
  rw [e0, e1, e2, aux_sym_7858]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem aux_eq_lem_14684 {F : Type} (v : Fin 4 → F) : aux_sym_648 (aux_sym_648 v) = v := by
  funext i; fin_cases i <;> rfl

theorem le_of_derivation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (aux_sym_5848 : S.aux_sym_6643 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (h_step_8675 : Θ ≤ S.aux_sym_6643 2) (hc0 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u)
    (h_step_38473 : S.w d (u 0 + u 1) < aux_sym_4 (S.w d) u) (h_step_17125 : S.w d (u 2 + u 3) < aux_sym_4 (S.w d) u)
    (h_step_46829 : AuxNs6656 D (S.w d) (S.δ d) (aux_sym_9590 (S.w d) u) Θ)
    (h_step_46631 : AuxNs6656 D (S.w d) (S.δ d) (aux_sym_648 (aux_sym_9590 (S.w d) u)) Θ)
    (hG : ∀ b ∈ [aux_sym_9590 S.aux_sym_6643 u, aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)], S.aux_sym_6643 (b 3) = aux_sym_4 S.aux_sym_6643 b →
      S.aux_sym_6643 (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ max (S.aux_sym_6643 2 ^ 7 * Θ ^ 4 / S.aux_sym_6643 (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [aux_sym_9590 S.aux_sym_6643 u, aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)], S.aux_sym_6643 (b 3) = aux_sym_4 S.aux_sym_6643 b →
      Θ ≤ S.aux_sym_6643 (b 1 / b 3))
    (h_step_27684 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u 3) = aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u)) :
    S.aux_sym_6643 ((aux_sym_9590 S.aux_sym_6643 u 0 / aux_sym_9590 S.aux_sym_6643 u 1) ^ 2 * aux_sym_8124 D S.δ0 (aux_sym_9590 S.aux_sym_6643 u) ^ 14) ≤
      max (S.aux_sym_6643 2 ^ 7) (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u 0 / aux_sym_9590 S.aux_sym_6643 u 1) ^ 2) := by
  have h21 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : aux_sym_49 2 S.aux_sym_6643 S.δ0 := S.aux_sym_1668
  have h_step_32086 := hG _ (by simp) h_step_27684
  have hFc := hF _ (by simp) h_step_27684
  have h_step_16401 := hG (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)) (by simp)
  have hFa := hF (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)) (by simp)
  have h_step_26991 : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have h_step_20535 : ¬ S.aux_sym_6643 (u 3) < S.aux_sym_6643 (u 2) := by
    intro hP
    rw [eq_of_valuation_lem_217 _ _ hP, aux_sym_9590, eq_of_valuation_lem_339 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at h_step_27684
    rw [S.aux_sym_6643.map_add_eq_of_lt_left hP, h_step_27684] at hc0
    exact lt_irrefl _ hc0
  have h_step_16821 : S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u := by
    have := h_step_27684
    rw [eq_of_valuation_lem_129 _ _ h_step_20535, aux_sym_9590, eq_of_valuation_lem_339 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have h_step_53852 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) := by
    apply eq_of_valuation_lem_150 S.aux_sym_6643 (a := u 3)
    rw [add_comm, h_step_16821]; exact hc0
  by_cases hfd : S.w d (u 3) = aux_sym_4 (S.w d) u
  ·
    have h_step_38452 : S.w d (u 2) = S.w d (u 3) := by
      apply eq_of_valuation_lem_150 (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact h_step_17125
    have h_step_31409 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_step_38452]; exact lt_irrefl _
    by_cases h_step_47847 : S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0)
    · have h_step_44558 := lt_of_derivation_lem_45 S d h_step_47847
      rw [eq_of_valuation_lem_360 _ _ h_step_47847 h_step_20535] at h_step_32086 hFc ⊢
      rw [eq_of_valuation_lem_360 _ _ h_step_44558 h_step_31409] at h_step_46829
      have hd := (h_step_46829 (by
        rw [eq_of_valuation_lem_339 _ _ _ (h_step_26991 0 1)]; exact hfd)).2.2.2.1
      exact le_of_derivation_lem_6 S d _ (fun i => hu _) aux_sym_5848 h21 hFc h_step_8675 hΘ h_step_32086 hd
    · rw [eq_of_valuation_lem_292 _ _ h_step_47847 h_step_20535] at h_step_32086 hFc ⊢
      by_cases h_step_44558 : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) := by
          rcases lt_trichotomy (S.aux_sym_6643 (u 0)) (S.aux_sym_6643 (u 1)) with hl | he | hg
          · exact absurd (lt_of_derivation_lem_45 S d hl) (not_lt.2 h_step_44558.le)
          · exact he
          · exact absurd hg h_step_47847
        rw [eq_of_valuation_lem_360 _ _ h_step_44558 h_step_31409] at h_step_46829
        have hd := (h_step_46829 (by
          rw [eq_of_valuation_lem_339 _ _ _ (h_step_26991 0 1)]; exact hfd)).2.2.2.1
        have hj := le_of_derivation_lem_67 S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 0) from he.symm) h21 hd
        have ht := lt_of_valuation_derivation_lem_80 u (hu 1) he h21 hFc h_step_8675 hΘ h_step_32086
        exact le_of_valuation_derivation_lem_232 u (le_of_valuation_derivation_lem_218 D hap φ aux_sym_5848 hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [eq_of_valuation_lem_292 _ _ h_step_44558 h_step_31409] at h_step_46829
        have hd := (h_step_46829 hfd).2.2.2.1
        exact le_of_derivation_lem_6 S d _ hu aux_sym_5848 h21 hFc h_step_8675 hΘ h_step_32086 hd
  ·
    have h_step_20470 : S.w d (u 0) = aux_sym_4 (S.w d) u ∧ S.w d (u 1) = aux_sym_4 (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : aux_sym_4 (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := eq_of_valuation_lem_150 (S.w d) (a := u 0) (b := u 1)
          (by rw [← show aux_sym_4 (S.w d) u = S.w d (u 0) from hi']; exact h_step_38473)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := eq_of_valuation_lem_150 (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show aux_sym_4 (S.w d) u = S.w d (u 1) from hi']; exact h_step_38473)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := eq_of_valuation_lem_150 (S.w d) (a := u 2) (b := u 3)
          (by rw [← show aux_sym_4 (S.w d) u = S.w d (u 2) from hi']; exact h_step_17125)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have aux_sym_4296 : ∀ i, S.aux_sym_6643 (u i) = S.aux_sym_6643 (u 3) := by
      have h_step_43518 : ∀ j, S.aux_sym_6643 (u j) ≤ S.aux_sym_6643 (u 3) := fun j => h_step_16821 ▸ le_of_valuation_lem_308 _ _ j
      have aux_sym_1561 : ∀ j, S.w d (u j) = aux_sym_4 (S.w d) u → S.aux_sym_6643 (u j) = S.aux_sym_6643 (u 3) := fun j hj =>
        le_antisymm (h_step_43518 j) (le_of_derivation_lem S d
          (hj ▸ le_of_valuation_lem_308 (S.w d) u 3))
      intro i; fin_cases i
      · exact aux_sym_1561 0 h_step_20470.1
      · exact aux_sym_1561 1 h_step_20470.2
      · exact h_step_53852
      · rfl
    have h_step_47847 : ¬ S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0) := by
      rw [aux_sym_4296 0, aux_sym_4296 1]; exact lt_irrefl _
    have h_step_44558 : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [h_step_20470.1, h_step_20470.2]; exact lt_irrefl _
    rw [eq_of_valuation_lem_292 _ _ h_step_47847 h_step_20535] at h_step_32086 hFc h_step_16401 hFa ⊢
    have aux_sym_8343 : S.aux_sym_6643 (aux_sym_648 u 3) = aux_sym_4 S.aux_sym_6643 (aux_sym_648 u) := by
      rw [eq_of_valuation_lem_295, ← h_step_16821]; exact aux_sym_4296 1
    have h_step_5638 := h_step_16401 aux_sym_8343
    have h_step_11534 := hFa aux_sym_8343
    have h_step_43004 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) := (aux_sym_4296 0).trans (aux_sym_4296 1).symm
    have aux_sym_7163 := lt_of_valuation_derivation_lem_80 (aux_sym_648 u) (hu 3) h_step_53852 h21 h_step_11534 h_step_8675 hΘ h_step_5638
    have htu := lt_of_valuation_derivation_lem_80 u (hu 1) h_step_43004 h21 hFc h_step_8675 hΘ h_step_32086
    suffices h_step_6138 : S.aux_sym_6643 (aux_sym_8124 D S.δ0 (aux_sym_648 u)) ≤ 1 by
      refine le_of_valuation_derivation_lem_232 u ?_
      exact ((le_of_valuation_derivation_lem_300 D hap aux_sym_5848 u hu hs aux_sym_4296 htu.le).1).trans (max_le le_rfl h_step_6138)
    by_cases h_step_31409 : S.w d (u 3) < S.w d (u 2)
    · rw [eq_of_valuation_lem_285 _ _ h_step_44558 h_step_31409] at h_step_46631
      have hd := (h_step_46631 (by
        rw [eq_of_valuation_lem_295, eq_of_valuation_lem_339 _ _ _ (h_step_26991 2 3)]
        exact h_step_20470.2)).2.2.2.1
      have hj := le_of_derivation_lem_67 S d (S.δ d) (aux_sym_648 (u ∘ swap 2 3)) (hu _)
        (show S.aux_sym_6643 (u 3) = S.aux_sym_6643 (u 2) from h_step_53852.symm) h21 hd
      exact le_of_valuation_derivation_lem_218 D hap φ aux_sym_5848 hc (aux_sym_648 u) (aux_sym_648 (u ∘ swap 2 3))
        (fun i => by
        rw [aux_eq_lem_10309]; exact hu _) (fun i => by
        rw [aux_eq_lem_10309]; exact hu _) rfl rfl rfl aux_sym_7163 hj
    · rw [eq_of_valuation_lem_292 _ _ h_step_44558 h_step_31409] at h_step_46631
      have hd := (h_step_46631 (by rw [eq_of_valuation_lem_295]; exact h_step_20470.2)).2.2.2.1
      have hj := le_of_derivation_lem_67 S d (S.δ d) (aux_sym_648 u) (hu _)
        (show S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) from h_step_53852) h21 hd
      exact le_of_valuation_derivation_lem_360 D φ aux_sym_5848 hc (aux_sym_648 u) (fun i => by
        rw [aux_eq_lem_10309]; exact hu _) aux_sym_7163.le hj

theorem aux_ne_zero_lem_119 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).aux_sym_6643 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [aux_sym_9590 (C.S y).aux_sym_6643 u, aux_sym_648 (aux_sym_9590 (C.S y).aux_sym_6643 u)], (C.S y).aux_sym_6643 (b 3) = aux_sym_4 (C.S y).aux_sym_6643 b →
        (C.S y).aux_sym_6643 ((b 0 / b 1) ^ 2 * aux_sym_8124 D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).aux_sym_6643 2 ^ 7) ((C.S y).aux_sym_6643 (b 0 / b 1) ^ 2) := by
  intro h_step_46039 hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1 b hb h3
  have hE := aux_ne_zero_lem_970 h_step_46039 hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have h_step_36822 := aux_ne_zero_lem_1019 h_step_46039 hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have h_step_35702 := aux_ne_zero_lem_201 h_step_46039 hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  obtain ⟨-, h_step_38473, h_step_6656, h_step_43708⟩ := h1
  have hu := h_step_49137.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := h_step_49137.eq; rwa [Fin.sum_univ_four] at this
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have aux_sym_5848 : (C.S y).aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_15702
  have h_step_23490 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).aux_sym_6643 (u 2 + u 3) < aux_sym_4 (C.S y).aux_sym_6643 u := by
    rw [h_step_23490, Valuation.map_neg]; exact hE.1
  have h_step_17125 : (C.S y).w d (u 2 + u 3) < aux_sym_4 ((C.S y).w d) u := by
    rw [h_step_23490, Valuation.map_neg]; exact h_step_38473
  have hF' := fun b hb h => (h_step_36822.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact le_of_derivation_lem_45 (C.S y) d u hu hsum aux_sym_5848 hΘ h2 hc0 h_step_38473 h_step_17125 h_step_6656 h_step_43708 h_step_35702 hF' h3
  · have hua : ∀ i, aux_sym_648 u i ≠ 0 := fun i => by rw [aux_eq_lem_10309]; exact hu _
    have hsa : aux_sym_648 u 0 + aux_sym_648 u 1 + aux_sym_648 u 2 + aux_sym_648 u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have h_step_21795 : (C.S y).aux_sym_6643 (aux_sym_648 u 2 + aux_sym_648 u 3) < aux_sym_4 (C.S y).aux_sym_6643 (aux_sym_648 u) := by
      rw [eq_of_valuation_lem_295]; exact hE.1
    have h_step_28387 : (C.S y).w d (aux_sym_648 u 0 + aux_sym_648 u 1) < aux_sym_4 ((C.S y).w d) (aux_sym_648 u) := by
      rw [eq_of_valuation_lem_295]; exact h_step_17125
    have h_step_14173 : (C.S y).w d (aux_sym_648 u 2 + aux_sym_648 u 3) < aux_sym_4 ((C.S y).w d) (aux_sym_648 u) := by
      rw [eq_of_valuation_lem_295]; exact h_step_38473
    have hmem : ∀ b, b ∈ [aux_sym_9590 (C.S y).aux_sym_6643 (aux_sym_648 u), aux_sym_648 (aux_sym_9590 (C.S y).aux_sym_6643 (aux_sym_648 u))] →
        b ∈ [aux_sym_9590 (C.S y).aux_sym_6643 u, aux_sym_648 (aux_sym_9590 (C.S y).aux_sym_6643 u)] := by
      intro b hb
      rw [eq_of_valuation_lem_147, aux_eq_lem_14684] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := le_of_derivation_lem_45 (C.S y) d (aux_sym_648 u) hua hsa aux_sym_5848 hΘ h2 h_step_21795 h_step_28387 h_step_14173
      (by rw [eq_of_valuation_lem_147]; exact h_step_43708)
      (by rw [eq_of_valuation_lem_147, aux_eq_lem_14684]; exact h_step_6656)
      (fun b hb => h_step_35702 b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [eq_of_valuation_lem_147]; exact h3)
    rwa [eq_of_valuation_lem_147] at this

theorem eq_of_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) (h : aux_sym_9748 (S.w d g) = 0) :
    S.w d g = S.aux_sym_6643 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.aux_sym_6643).2 hg
  exact le_antisymm (aux_le_lem_9705 h1 h0 h (S.aux_sym_4058 g) (S.size d g).le)
    (aux_le_lem_9705 h0 h1 (S.aux_sym_4058 g) h (S.size d g).ge)

theorem eq_of_derivation_lem_427 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  apply eq_of_derivation_lem_19
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem aux_lt_lem_686 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  by_contra hc
  exact absurd (aux_le_lem_6427 hy (not_lt.1 hc)) (not_le.2 h)

theorem lt_of_derivation_lem_72 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply aux_lt_lem_686 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (aux_le_lem_9705 ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.aux_sym_4058 h) (S.aux_sym_4058 g) (not_lt.1 hc)) (not_le.2 hgh)

theorem aux_le_lem_7579 {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem aux_le_lem_5994 {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem lt_of_derivation_lem_63 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D (S.w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : aux_sym_4 (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u i j < aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2 →
      aux_sym_5167.aux_sym_6426.pp D (S.w d) u i j < aux_sym_5167.aux_sym_6426.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold aux_sym_5167.aux_sym_6426.pp at hij ⊢
    have h1 : S.aux_sym_6643 (u i * u j * aux_sym_165 D (u i / u j) ^ 7) <
        S.aux_sym_6643 (u c.1 * u c.2 * aux_sym_165 D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (aux_le_lem_7579 (aux_sym_4 S.aux_sym_6643 u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := lt_of_derivation_lem_72 S d h1
    by_contra hle
    exact absurd (aux_le_lem_5994 hn (not_lt.1 hle)) (not_le.2 h2)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem eq_of_valuation_derivation_lem_296 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (aux_sym_648 b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : aux_sym_648 b 1 / aux_sym_648 b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [aux_sym_648]
  simp only [lam, aux_sym_165]
  rw [e, key, Valuation.map_neg]

theorem eq_of_valuation_lem_461 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem eq_of_valuation_lem_97 {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b := by
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have aux_sym_7858 : w (aux_sym_9590 w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold aux_sym_9590
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (aux_sym_9590 w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold aux_sym_9590
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (u i0) ≤ w (b 3) → w (b 3) = aux_sym_4 w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := eq_of_valuation_lem_461 w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← aux_sym_8999]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨aux_sym_648 (aux_sym_9590 w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (aux_sym_9590 w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨aux_sym_648 (aux_sym_9590 w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (aux_sym_9590 w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨aux_sym_9590 w u, by simp, full (aux_sym_9590 w u) (by simp) (by
      show w (u 2) ≤ w (aux_sym_9590 w u 3)
      rw [aux_sym_7858]; exact le_max_left _ _)⟩
  · exact ⟨aux_sym_9590 w u, by simp, full (aux_sym_9590 w u) (by simp) (by
      show w (u 3) ≤ w (aux_sym_9590 w u 3)
      rw [aux_sym_7858]; exact le_max_right _ _)⟩

theorem aux_ne_zero_lem_327 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).aux_sym_6643 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [aux_sym_9590 (C.S y).aux_sym_6643 u, aux_sym_648 (aux_sym_9590 (C.S y).aux_sym_6643 u)], (C.S y).aux_sym_6643 (b 3) = aux_sym_4 (C.S y).aux_sym_6643 b →
        if (C.S y).aux_sym_6643 (b 0 + b 1) < (C.S y).aux_sym_6643 (b 1) then
          (C.S y).aux_sym_6643 (b 1 * aux_sym_8883 D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).aux_sym_6643 (b 1 / b 3)
        else (C.S y).aux_sym_6643 (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1 b hb h3
  have hE := aux_ne_zero_lem_970 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hF := aux_ne_zero_lem_1019 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have aux_sym_7114 := aux_ne_zero_lem_201 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  obtain ⟨⟨q0, aux_sym_2439⟩, hB0⟩ := aux_le_lem_4507 hG hQ K F D u h_step_49137 h_step_31185 B hB C y
  have hC := (aux_le_lem_8877 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d).1
  have hA := aux_ne_zero_lem_123 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d
  have aux_sym_5848 := eq_of_derivation_lem_427 (C.S y) d
  obtain ⟨h_step_30822, h_step_36591, hHs, h_step_35348⟩ := h1
  have h_step_29834 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have h_step_51996 := lt_of_derivation_lem_63 (C.S y) d u (h_step_49137.ne 0) hE.2
    have h_step_54113 := valuation_ne_zero_lem_2 hG K F D u h_step_49137 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (aux_sym_5848 ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC h_step_51996 h_step_36591 (h_step_30822 ▸ hL) hΘ (aux_sym_5848 ▸ h2)
      (by
        intro b' hb' h_step_54981
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs h_step_54981).1, (hHs h_step_54981).2.1, (hHs h_step_54981).2.2.1⟩
        · exact ⟨(h_step_35348 h_step_54981).1, (h_step_35348 h_step_54981).2.1, (h_step_35348 h_step_54981).2.2.1⟩)
    obtain ⟨b', hb', h_step_54981⟩ := eq_of_valuation_lem_97 ((C.S y).w d) u
    have hH : AuxNs6656 D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, h_step_30822⟩
      · exact ⟨h_step_35348, (eq_of_valuation_derivation_lem_296 D _ _).trans h_step_30822⟩
    have hr := h_step_54113 b' hb' h_step_54981
    have h5 := (hH.1 h_step_54981).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 h_step_54981).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have h_step_54369 := valuation_ne_zero_lem_2 hG K F D u h_step_49137 (C.S y).aux_sym_6643 (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).aux_sym_1668 aux_sym_2439 (hB0 q0 aux_sym_2439).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, aux_sym_7114 b hb h3⟩)
  have aux_sym_6910 : (C.S y).aux_sym_6643 (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (eq_of_valuation_derivation_lem_296 D _ _).trans hF.1
  have hr := h_step_54369 b hb h3
  rw [← hA.1, h_step_29834, aux_sym_6910] at hr
  have h_step_25111 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_step_45654 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).aux_sym_6643 (b 0 + b 1) < (C.S y).aux_sym_6643 (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_step_45654).1 ?_
    apply mul_right_cancel₀ h_step_25111
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_step_45654).1 ?_
    apply mul_right_cancel₀ h_step_25111
    rw [← hr]

end AuxNs1941

theorem AuxNs1941 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).aux_sym_6643 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).aux_sym_6643 (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hE := AuxNs1941.aux_ne_zero_lem_970 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hF := AuxNs1941.aux_ne_zero_lem_1019 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have aux_sym_7114 := AuxNs1941.aux_ne_zero_lem_201 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hH := AuxNs1941.aux_ne_zero_lem_119 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have hI := AuxNs1941.aux_ne_zero_lem_327 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d h2 h1
  have aux_sym_3246 : ∀ b ∈ [aux_sym_9590 (C.S y).aux_sym_6643 u, aux_sym_648 (aux_sym_9590 (C.S y).aux_sym_6643 u)], AuxNs6656 D (C.S y).aux_sym_6643 (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, aux_sym_7114 b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, aux_sym_3246 _ (by simp), aux_sym_3246 _ (by simp)⟩
theorem aux_eq_lem_13868 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b)
    (ho : aux_sym_9748 a = aux_sym_9748 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def valuationDef_10 {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, aux_sym_9748 (w' g) = -aux_sym_9748 (w g) ∧ aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem eq_of_valuation_lem_335 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : valuationDef_10 w w' T len) {g : F} (hg : g ∈ T) (ho : aux_sym_9748 (w g) = 0) :
    w' g = w g := by
  by_cases aux_sym_6713 : g = 0
  · simp [aux_sym_6713]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact aux_eq_lem_13868 (by simpa using aux_sym_6713) (by simpa using aux_sym_6713) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem iff_of_valuation_lem_30 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : valuationDef_10 w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem le_of_valuation_lem_348 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : valuationDef_10 w w' T len) {A aux_sym_10729 aux_sym_7296 : F} (h1 : aux_sym_10729 ≠ 0) (h2 : aux_sym_7296 ≠ 0)
    (hm : A ≠ 0 → A / aux_sym_10729 ∈ T ∧ A / aux_sym_7296 ∈ T) (h : w A ≤ max (w aux_sym_10729) (w aux_sym_7296)) :
    w' A ≤ max (w' aux_sym_10729) (w' aux_sym_7296) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, aux_sym_1112⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((iff_of_valuation_lem_30 hT h1 m1).mp h)
  · exact le_max_of_le_right ((iff_of_valuation_lem_30 hT h2 aux_sym_1112).mp h)

theorem eq_zero_of_list_lem_18 {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ auxDef_1897 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem eq_zero_of_list_lem_12 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ auxDef_1897 N L) : a = 0 ∨ a ∈ auxDef_1897 M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem eq_zero_of_list_lem_9 {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ auxDef_1897 N L) (hb : b = 0 ∨ b ∈ auxDef_1897 M L) :
    a * b = 0 ∨ a * b ∈ auxDef_1897 (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases aux_sym_3389 : b = 0
  · simp [aux_sym_3389]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left aux_sym_3389
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have aux_sym_1305 : f i = 0 := by
      by_contra hc
      exact aux_sym_3389 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, aux_sym_1305]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem eq_zero_of_list_lem_4 {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ auxDef_1897 N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ auxDef_1897 N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem eq_zero_of_list_lem_24 {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ auxDef_1897 N L) (hb : b = 0 ∨ b ∈ auxDef_1897 M L) :
    a / b = 0 ∨ a / b ∈ auxDef_1897 (N + M) L := by
  rw [div_eq_mul_inv]; exact eq_zero_of_list_lem_9 ha (eq_zero_of_list_lem_4 hb)

theorem eq_zero_of_list_lem_21 {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ auxDef_1897 N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ auxDef_1897 (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact eq_zero_of_list_lem_9 ih ha

theorem mem_of_derivation_finset_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ auxDef_1897 N (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ finsetDef_285 D δ q u :=
  ((eq_zero_of_list_lem_12 hN hx).resolve_left x0)

theorem finset_eq_zero_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u) :
    x = 0 ∨ x ∈ auxDef_1897 1 (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ)) :=
  eq_zero_of_list_lem_18 _ (List.mem_append_left _ hx)

theorem mem_of_derivation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ∧ u i ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ∧ u i + u j ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ∧
    aux_sym_165 D (u i / u j) ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ∧ aux_sym_4775 D δ (u i / u k) (u j / u k) ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ∧
    aux_sym_8883 D δ u ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => aux_sym_165 D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => aux_sym_4775 D δ (u i / u k) (u j / u k)) → x ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [aux_sym_7863]

def derivationFinsetListDef {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ)

theorem eq_of_derivation_lem_217 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (aux_sym_6713 : g ≠ 0) (aux_sym_5270 : k ≠ 0) :
    aux_sym_4775 D δ (g * k) k - aux_sym_4775 D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [aux_sym_4775, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (aux_sym_7138 : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (aux_sym_8124 D δ b - aux_sym_4775 D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have aux_sym_6713 : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have aux_sym_5270 : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [aux_sym_8124, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, eq_of_derivation_lem_217 D δ aux_sym_6713 aux_sym_5270, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have aux_sym_2416 : w 2 ≠ 0 := by simpa using h2
  have aux_sym_9138 : w g ≠ 0 := by simpa using aux_sym_6713
  have aux_sym_8840 : w k ≠ 0 := by simpa using aux_sym_5270
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero aux_sym_2416 (mul_ne_zero aux_sym_9138 aux_sym_8840)))]
  exact aux_sym_7138.mul g k

theorem le_of_valuation_lem_479 {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem iff_of_valuation_lem_24 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = aux_sym_4 v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem eq_of_valuation_derivation_lem_329 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuationDef_10 w w' (finsetDef_285 D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    aux_sym_9590 w' u = aux_sym_9590 w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, iff_of_valuation_lem_30 hT (hu i) (mem_of_derivation_finset_lem
      (eq_zero_of_list_lem_24 (finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u j 0 0).2.1)
        (finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [aux_sym_9590, key]

theorem of_valuation_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : valuationDef_10 w w' (finsetDef_285 D δ q u) len) (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (h_step_41701 : (2 : F) ≠ 0)
    (aux_sym_7138 : aux_sym_49 2 w δ) (aux_sym_9567 : aux_sym_49 2 w' δ) (h_step_13920 : aux_sym_9748 Θ = 0)
    (hX : w (u (π 3)) = aux_sym_4 w (u ∘ π) → AuxNs6656 D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ auxDef_1897 8 (derivationFinsetListDef D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * aux_sym_8883 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : AuxNs6656 D w δ (u ∘ π) Θ) : AuxNs6656 D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => h_step_49137.ne _
  have aux_sym_7681 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) := fun i =>
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u (π i) 0 0).2.1
  have aux_sym_8426 : (2 : F) = 0 ∨ (2 : F) ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u 0 0 0).1
  have aux_sym_4529 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u (π 0) (π 1) 0).2.2.1
  have h_step_37371 : ∀ i j, aux_sym_165 D (u (π i) / u (π j)) = 0 ∨
      aux_sym_165 D (u (π i) / u (π j)) ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) := fun i j =>
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u (π i) (π j) 0).2.2.2.1
  have h_step_14584 : aux_sym_4775 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      aux_sym_4775 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [AuxNs6656, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = aux_sym_4 w (u ∘ π) := by
    have e := (iff_of_valuation_lem_24 w' (u ∘ π) 3).mp hP'
    refine (iff_of_valuation_lem_24 w (u ∘ π) 3).mpr fun i => ?_
    exact (iff_of_valuation_lem_30 hT (hb 3) (mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 (aux_sym_7681 i) (aux_sym_7681 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, aux_sym_2679, h_step_13688, h_step_50073⟩ := hX hP (by simpa only [AuxNs6656, Function.comp_apply] using h)
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := h hP
  have aux_sym_4547 : X ∈ finsetDef_285 D δ q u := mem_of_derivation_finset_lem hXm (by norm_num) aux_sym_2679
  have h_step_36089 : w' X = Θ := (eq_of_valuation_lem_335 hT aux_sym_4547 (h_step_13688 ▸ h_step_13920)).trans h_step_13688
  have aux_sym_6889 : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have aux_sym_4603 := eq_zero_of_list_lem_24 (aux_sym_7681 1) (aux_sym_7681 3)
  refine ⟨?_, ?_, ?_, ?_, h_step_50073 h_step_36089⟩
  · rw [← h_step_36089]
    refine (iff_of_valuation_lem_30 hT aux_sym_6889 (mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 hXm aux_sym_4603) (by norm_num)
      (div_ne_zero aux_sym_2679 aux_sym_6889))).mp ?_
    rw [h_step_13688]; exact c1
  · have aux_sym_10729 : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_41701) (pow_ne_zero _ aux_sym_2679)
    have aux_sym_7296 : X ^ 7 ≠ 0 := pow_ne_zero _ aux_sym_2679
    have aux_sym_3974 := eq_zero_of_list_lem_21 (eq_zero_of_list_lem_24 aux_sym_4529 (aux_sym_7681 3)) 7
    have := le_of_valuation_lem_348 hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) aux_sym_10729 aux_sym_7296
      (fun hA => ⟨mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 aux_sym_3974 (eq_zero_of_list_lem_9
        (eq_zero_of_list_lem_21 aux_sym_8426 7) (eq_zero_of_list_lem_21 hXm 4))) (by norm_num) (div_ne_zero hA aux_sym_10729),
        mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 aux_sym_3974 (eq_zero_of_list_lem_21 hXm 7)) (by norm_num)
          (div_ne_zero hA aux_sym_7296)⟩)
      (by simpa only [map_pow, map_mul, h_step_13688] using c2)
    simpa only [map_pow, map_mul, h_step_36089] using this
  · have aux_sym_10729 : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_41701) (pow_ne_zero _ aux_sym_2679)) (pow_ne_zero _ aux_sym_6889)
    have aux_sym_7296 : X ^ 7 ≠ 0 := pow_ne_zero _ aux_sym_2679
    have h_step_53687 : aux_sym_6470 D (u ∘ π) = 0 ∨ aux_sym_6470 D (u ∘ π) ∈ auxDef_1897 2 (derivationFinsetListDef D δ q u) :=
      eq_zero_of_list_lem_24 (h_step_37371 0 1) (h_step_37371 1 3)
    have aux_sym_3974 := eq_zero_of_list_lem_9 (eq_zero_of_list_lem_24 (aux_sym_7681 0) (aux_sym_7681 1)) (eq_zero_of_list_lem_21 h_step_53687 7)
    have := le_of_valuation_lem_348 hT (A := u (π 0) / u (π 1) * aux_sym_6470 D (u ∘ π) ^ 7) aux_sym_10729 aux_sym_7296
      (fun hA => ⟨mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 aux_sym_3974 (eq_zero_of_list_lem_24 (eq_zero_of_list_lem_9
        (eq_zero_of_list_lem_21 aux_sym_8426 7) (eq_zero_of_list_lem_21 hXm 4)) (eq_zero_of_list_lem_21 aux_sym_4603 3)))
          (by norm_num) (div_ne_zero hA aux_sym_10729),
        mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 aux_sym_3974 (eq_zero_of_list_lem_21 hXm 7)) (by norm_num)
          (div_ne_zero hA aux_sym_7296)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, h_step_13688] using aux_sym_10146)
    simpa only [map_pow, map_mul, map_div₀, h_step_36089] using this
  · have e1 := le_of_valuation_derivation_lem_126 D aux_sym_7138 h_step_41701 (u ∘ π) hb
    have h_step_44587 := le_of_valuation_derivation_lem_126 D aux_sym_9567 h_step_41701 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 h_step_44587
    set M := aux_sym_4775 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have aux_sym_10380 : M = 0 ∨ M ∈ auxDef_1897 2 (derivationFinsetListDef D δ q u) := eq_zero_of_list_lem_24 h_step_14584 (h_step_37371 1 3)
    have h_step_451 := le_of_valuation_lem_479 e1 aux_sym_10046
    have aux_sym_10729 : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ h_step_41701
    have aux_sym_7296 : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have h_step_23273 := eq_zero_of_list_lem_21 (eq_zero_of_list_lem_24 (aux_sym_7681 0) (aux_sym_7681 1)) 2
    have aux_sym_3974 := eq_zero_of_list_lem_9 h_step_23273 (eq_zero_of_list_lem_21 aux_sym_10380 14)
    have := le_of_valuation_lem_348 hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) aux_sym_10729 aux_sym_7296
      (fun hA => ⟨mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 aux_sym_3974 (eq_zero_of_list_lem_21 aux_sym_8426 7)) (by norm_num)
          (div_ne_zero hA aux_sym_10729),
        mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 aux_sym_3974 h_step_23273) (by norm_num) (div_ne_zero hA aux_sym_7296)⟩)
      (by simpa only [map_pow] using h_step_451)
    refine le_of_valuation_lem_479 (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact h_step_44587

theorem eq_of_valuation_lem_322 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra aux_sym_8036
  rw [w.map_add_of_distinct_val aux_sym_8036] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem eq_of_valuation_derivation_lem_93 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (hc : w (aux_sym_9590 w u 0 + aux_sym_9590 w u 1) < w (aux_sym_9590 w u 1)) (hP : ∀ i, w (aux_sym_9590 w u i) ≤ w (aux_sym_9590 w u 3)) :
    aux_sym_9590 w u = u := by
  have h_step_23490 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_step_49137.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases aux_sym_3145 : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [aux_sym_9590, aux_sym_3145, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (eq_of_valuation_lem_322 w hc') (ne_of_lt aux_sym_3145)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [aux_sym_9590, aux_sym_3145, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [aux_sym_9590, aux_sym_3145, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [h_step_23490, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [aux_sym_9590, aux_sym_3145, h23]

theorem eq_of_valuation_derivation_lem_256 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (hc : w (aux_sym_9590 w u 2 + aux_sym_9590 w u 3) < w (aux_sym_9590 w u 3)) (hP : ∀ i, w (aux_sym_9590 w u i) ≤ w (aux_sym_9590 w u 1)) :
    aux_sym_9590 w u = u := by
  have h_step_23490 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_step_49137.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases aux_sym_3145 : w (u 1) < w (u 0) <;> simpa [aux_sym_9590, aux_sym_3145, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (eq_of_valuation_lem_322 w hc') (ne_of_lt h23)
  by_cases aux_sym_3145 : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [aux_sym_9590, aux_sym_3145, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [aux_sym_9590, aux_sym_3145, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left aux_sym_3145
    rw [← neg_neg (u 0 + u 1), ← h_step_23490, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [aux_sym_9590, aux_sym_3145, h23]

theorem ne_zero_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : valuationDef_10 w w' (finsetDef_285 D δ q u) len) (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ auxDef_1897 8 (derivationFinsetListDef D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * aux_sym_8883 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => h_step_49137.ne _
  have aux_sym_7681 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) := fun i =>
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u (π i) 0 0).2.1
  have aux_sym_4529 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), eq_zero_of_list_lem_12 (by norm_num) (eq_zero_of_list_lem_24 (aux_sym_7681 1) (aux_sym_7681 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := h_step_49137.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (iff_of_valuation_lem_30 hT s0 (mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 (aux_sym_7681 1) aux_sym_4529) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem ne_zero_of_valuation_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : valuationDef_10 w w' (finsetDef_285 D δ q u) len) (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * aux_sym_8883 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ auxDef_1897 8 (derivationFinsetListDef D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * aux_sym_8883 D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := h_step_49137.ne
  have aux_sym_7681 : ∀ i, u i = 0 ∨ u i ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) := fun i =>
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u i 0 0).2.1
  have aux_sym_4529 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u 0 1 0).2.2.1
  have h_step_21660 : aux_sym_8883 D δ u = 0 ∨ aux_sym_8883 D δ u ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u 0 0 0).2.2.2.2.2
  have aux_sym_5249 : lam D u = 0 ∨ lam D u ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u 1 3 0).2.2.2.1
  have aux_sym_6889 : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have h_step_51546 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have h_step_9326 : w ((u 1 * aux_sym_8883 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self aux_sym_6889, mul_one]
  refine ⟨(u 1 * aux_sym_8883 D δ u / lam D u) ^ 2 / (u 1 / u 3), eq_zero_of_list_lem_24 (eq_zero_of_list_lem_21
    (eq_zero_of_list_lem_24 (eq_zero_of_list_lem_9 (aux_sym_7681 1) h_step_21660) aux_sym_5249) 2) (eq_zero_of_list_lem_24 (aux_sym_7681 1) (aux_sym_7681 3)),
    fun h0 => hΘ (by rw [← h_step_9326, h0, map_zero]), h_step_9326, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := h_step_49137.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← iff_of_valuation_lem_30 hT s0 (mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 (aux_sym_7681 1) aux_sym_4529) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ h_step_51546]

theorem of_valuation_derivation_lem_43 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : valuationDef_10 w w' (finsetDef_285 D δ q u) len) (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (h_step_41701 : (2 : F) ≠ 0)
    (aux_sym_7138 : aux_sym_49 2 w δ) (aux_sym_9567 : aux_sym_49 2 w' δ) (hL : L ≠ 0) (h_step_15150 : aux_sym_9748 L = 0) (hΘ : Θ ≠ 0)
    (h_step_13920 : aux_sym_9748 Θ = 0)
    (hopen : aux_sym_9590 w u = u → w (u 1) = aux_sym_4 w u → w (u 2 + u 3) < w (u 3) →
      AuxNs6656 D w' δ (aux_sym_648 u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := h_step_49137.ne
  unfold aux_sym_5167.aux_sym_6426.One at h ⊢
  obtain ⟨aux_sym_9303, hs, h_step_6656, h_step_43708⟩ := h
  have h_step_3689 := eq_of_valuation_derivation_lem_329 hT hu
  rw [h_step_3689]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with h_step_19126
  have hπ : aux_sym_9590 w u = u ∘ π := by simp only [aux_sym_9590, h_step_19126, Perm.coe_mul]
  have aux_sym_7681 : ∀ i, u i = 0 ∨ u i ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) := fun i =>
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at aux_sym_9303 ⊢
    have aux_sym_7933 : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← aux_sym_9303, h0, map_zero])
    have h_step_38391 : lam D (u ∘ π) ∈ finsetDef_285 D δ q u := mem_of_derivation_finset_lem (x := lam D (u ∘ π))
      (finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) aux_sym_7933
    exact (eq_of_valuation_lem_335 hT h_step_38391 (by rw [aux_sym_9303]; exact h_step_15150)).trans aux_sym_9303
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold aux_sym_4 at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := h_step_49137.off 0 1 (by decide)
    have aux_sym_4529 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ auxDef_1897 1 (derivationFinsetListDef D δ q u) :=
      finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← iff_of_valuation_lem_30 hT s0 (mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 (aux_sym_7681 k) aux_sym_4529)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at h_step_6656 ⊢
    refine of_valuation_derivation_lem_32 π hT h_step_49137 h_step_41701 aux_sym_7138 aux_sym_9567 h_step_13920 (fun hP hh => ?_) h_step_6656
    obtain ⟨-, -, -, -, aux_sym_4544⟩ := hh hP
    simp only [Function.comp_apply] at aux_sym_4544
    by_cases h_step_28198 : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos h_step_28198] at aux_sym_4544
      have e : aux_sym_9590 w u = u := eq_of_valuation_derivation_lem_93 h_step_49137 w (by rw [hπ]; exact h_step_28198)
        (by rw [hπ]; exact (iff_of_valuation_lem_24 w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have aux_sym_1143 : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [aux_sym_1143, hu'] at h_step_28198 aux_sym_4544 ⊢
      exact ne_zero_of_valuation_derivation_lem_38 hT h_step_49137 hΘ h_step_28198 aux_sym_4544
    · rw [if_neg h_step_28198] at aux_sym_4544
      exact ne_zero_of_valuation_derivation_lem_5 π hT h_step_49137 h_step_28198 aux_sym_4544
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_step_47321
    have hc0 : (π * c) 0 = π 2 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have aux_sym_514 : (π * c) 2 = π 0 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : aux_sym_648 (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [aux_sym_648, h_step_47321, swap_apply_of_ne_of_ne]
    by_cases hO : w (aux_sym_9590 w u 2 + aux_sym_9590 w u 3) < w (aux_sym_9590 w u 3) ∧
        ∀ i, w (aux_sym_9590 w u i) ≤ w (aux_sym_9590 w u 1)
    · have e := eq_of_valuation_derivation_lem_256 h_step_49137 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((iff_of_valuation_lem_24 w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at h_step_43708 ⊢
      refine of_valuation_derivation_lem_32 (π * c) hT h_step_49137 h_step_41701 aux_sym_7138 aux_sym_9567 h_step_13920 (fun hP hh => ?_) h_step_43708
      obtain ⟨-, -, -, -, aux_sym_4544⟩ := hh hP
      simp only [Function.comp_apply] at aux_sym_4544
      have hP' := (iff_of_valuation_lem_24 w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' aux_sym_4544 ⊢
      have h_step_28198 : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro h_step_28198
        apply hO
        rw [hπ]
        refine ⟨h_step_28198, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg h_step_28198] at aux_sym_4544
      have := ne_zero_of_valuation_derivation_lem_5 (Θ := Θ) (w' := w') (π * c) hT h_step_49137
        (by simpa only [hc0, hc1] using h_step_28198) (by simpa only [hc1, hc3] using aux_sym_4544)
      simpa only [hc0, hc1, hc3] using this

namespace AuxNs6000

theorem lt_of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (h_step_8675 : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = aux_sym_4 w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : AuxNs6656 D w δ (aux_sym_648 u) Θ) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  have hu : ∀ i, u i ≠ 0 := h_step_49137.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_step_49137.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (iff_of_valuation_lem_24 w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := eq_of_valuation_lem_322 w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    apply eq_of_valuation_lem_322 w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (aux_sym_648 u 3) = aux_sym_4 w (aux_sym_648 u) := by
    refine (iff_of_valuation_lem_24 w (aux_sym_648 u) 3).mpr fun i => ?_
    fin_cases i <;> simp [aux_sym_648, hle]
  obtain ⟨c1, -, aux_sym_10146, -, -⟩ := h hPa
  have h_step_17152 : Θ ≤ w (u 3 / u 1) := c1
  have h_step_38829 : w (u 2 / u 3 * (aux_sym_165 D (u 2 / u 3) / aux_sym_165 D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := aux_sym_10146
  set aux_sym_6077 := aux_sym_165 D (u 2 / u 3) / aux_sym_165 D (u 3 / u 1) with htc
  have aux_sym_6910 : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have h_step_25391 : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply aux_sym_6910; simp [lam, aux_sym_165, h0]
  have h_step_35159 : aux_sym_165 D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, aux_sym_165]
    field_simp
    field_simp at e2
    linear_combination e2
  have h_step_6511 : aux_sym_165 D (u 2 / u 3) = -(aux_sym_6077 * lam D u) := by
    rw [htc, h_step_35159]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have h_step_5815 : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * aux_sym_165 D (u 3 / u 1) := by simp only [aux_sym_165]; field_simp
    rw [h_step_35159] at e
    linear_combination e
  have h_step_39816 : D (u 2 / u 3) = -(u 2 / u 3 * (aux_sym_6077 * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * aux_sym_165 D (u 2 / u 3) := by simp only [aux_sym_165]; field_simp
    rw [h_step_6511] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * aux_sym_6077 with aux_sym_5944
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have h_step_13687 : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, h_step_5815, h_step_39816, aux_sym_5944]
    field_simp; ring
  have h_step_5601 : aux_sym_165 D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [aux_sym_165]; rw [h_step_13687]; field_simp
  have h_step_22640 : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have h_step_36804 : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have h_step_40059 : w aux_sym_6077 ^ 7 < 1 := by
    have e : w (u 2 / u 3 * aux_sym_6077 ^ 7) = w aux_sym_6077 ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at h_step_38829
    refine lt_of_le_of_lt h_step_38829 (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos h_step_22640 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le h_step_17152 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left h_step_36804 zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le h_step_8675 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_step_8346 : w aux_sym_6077 < 1 := by
    by_contra hh
    exact absurd h_step_40059 (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have h_step_5230 : 0 < w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7) / aux_sym_4 w u ^ 2 := by
    have hn : aux_sym_4 w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : aux_sym_165 D (u 1 / u 3) ≠ 0 := aux_sym_6910
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have h_step_23490 : u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * aux_sym_6077 ^ 7) := by
    rw [h_step_6511]; simp only [lam]; field_simp
  have h_step_52906 : w (-(u 2 / u 1) * aux_sym_6077 ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w aux_sym_6077 ^ 7 ≤ 1 * w aux_sym_6077 ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact h_step_36804) zero_le
      _ = w aux_sym_6077 ^ 7 := one_mul _
      _ < 1 := h_step_40059
  have h_step_53994 : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [h_step_23490, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right h_step_5230 h_step_52906
  have h_step_39727 : u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [h_step_5601]; simp only [lam]; field_simp
  have aux_sym_6227 : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * aux_sym_6077)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact h_step_8346
  have h_step_6199 : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, aux_sym_3145, ← map_div₀]; exact h_step_36804
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le aux_sym_6227 (by norm_num)
  have aux_sym_3078 : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [h_step_39727, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right h_step_5230 h_step_6199
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_5167.aux_sym_6426.aux_sym_2
  exact lt_of_lt_of_le (max_lt aux_sym_3078 h_step_53994)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem lt_of_derivation_lem_84 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h_step_41701 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.aux_sym_6643 2 := by
    apply aux_eq_lem_13868 ((Valuation.ne_zero_iff _).mpr h_step_41701)
      ((Valuation.ne_zero_iff _).mpr h_step_41701) (S.size d 2)
    rw [S.aux_sym_4058]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem of_derivation_lem_186 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (π : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, hij⟩ := h.aux_sym_8187
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem le_of_valuation_lem_330 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    aux_sym_5167.aux_sym_6426.aux_sym_344 w v E ≤ max (aux_sym_5167.aux_sym_6426.aux_sym_344 w v E') (aux_sym_5167.aux_sym_6426.aux_sym_344 w v (E - E')) := by
  have key : ∀ X, aux_sym_5167.aux_sym_6426.aux_sym_344 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold aux_sym_5167.aux_sym_6426.aux_sym_344
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem aux_lem_14651 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      AuxNs1402 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C y d σ τ E hE
  have h2 := lt_of_derivation_lem_84 (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u h_step_49137 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      aux_sym_5167.aux_sym_6426.auxDef_4460 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have h_step_48919 := (hQ K F D u h_step_49137 h_step_31185 B hB C).2 y d ((σ * τ) 0)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_8261 at h_step_48919
  rw [dif_pos hex] at h_step_48919
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (of_derivation_lem_186 h_step_49137 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : aux_sym_5167.aux_sym_6426.aux_sym_344 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      aux_sym_5167.aux_sym_6426.aux_sym_344 ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_344, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (aux_sym_5167.aux_sym_6426.aux_sym_344 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (aux_sym_5167.aux_sym_6426.aux_sym_344 ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        le_of_valuation_lem_330 _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ h_step_48919) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem of_derivation_lem_219 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) := by
  obtain ⟨heq, aux_sym_8036, hoff, i, j, hij⟩ := h_step_49137
  refine ⟨?_, fun k => aux_sym_8036 (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem finset_eq_lem_36 (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem finset_lem_26 (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem eq_of_valuation_lem_419 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u :=
  finset_eq_lem_36 (fun i => w (u i)) σ

theorem eq_of_valuation_derivation_lem_186 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w (u ∘ σ) i j = aux_sym_5167.aux_sym_6426.pp D w u (σ i) (σ j) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_valuation_lem_419]
  rfl

theorem eq_of_valuation_derivation_lem_334 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  simp only [eq_of_valuation_derivation_lem_186]
  exact finset_lem_26 (fun i j => aux_sym_5167.aux_sym_6426.pp D w u i j) σ

theorem valuation_lt_lem_2 : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → aux_sym_49 2 w δ → AuxStruct248 w δ q → AuxNs1402 D w δ q u → AuxNs1402 D w δ q (aux_sym_648 u) →
    aux_sym_5167.aux_sym_6426.aux_sym_7087 D w u → w (aux_sym_8883 D δ (aux_sym_648 u)) = w (aux_sym_8883 D δ u) := by
  intro hG K F _ _ _ _ _ D u h_step_49137 w δ q h2 hA hF h_step_15150 h_step_40139 hN
  have h_step_37440 := hG.1.2.2.2.2.2
  have h_step_34248 := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_step_47321
  have hac : aux_sym_648 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [aux_sym_648, h_step_47321, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have aux_sym_514 : c 2 = 0 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at h_step_40139 ⊢
  have h_step_54195 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ c) := of_derivation_lem_219 h_step_49137 c
  have h_step_23490 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_step_49137.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : aux_sym_4 w (u ∘ c) = aux_sym_4 w u := eq_of_valuation_lem_419 w u c
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ c) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := eq_of_valuation_derivation_lem_334 D w u c
  have hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ c) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [eq_of_valuation_derivation_lem_186, eq_of_valuation_derivation_lem_186, hc0, hc1, aux_sym_514, hc3]
    exact max_comm _ _
  have aux_sym_9897 : aux_sym_43 w (u ∘ c) = aux_sym_43 w u := by
    unfold aux_sym_43
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, aux_sym_514, hc3]
    rw [min_comm]
  have h_step_35558 : aux_sym_5167.aux_sym_6426.aux_sym_7087 D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [h_step_23490, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [h_step_23490, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (h_step_37440 K F D u h_step_49137 w δ q h2 hA hF h_step_15150 hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (h_step_37440 K F D (u ∘ c) h_step_54195 w δ q h2 hA hF h_step_40139
    (by rw [hnn, hep]; exact hN.1)).2.2 h_step_35558
  obtain ⟨h_step_12408, h_step_16608, -⟩ := h_step_34248 K F D u h_step_49137 w δ q h2 hA hF
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (u ∘ c) := by
    have e : (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 8 =
        (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← h_step_16608 c, hRA, aux_sym_9897, hep]
    have h0 : (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 6 ≠ 0 := by
      intro h0; apply h_step_12408; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6248 at hjs
  rw [if_pos hN, if_pos h_step_35558, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have h_step_24993 : aux_sym_4 w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (h_step_49137.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => h_step_49137.ne i)
  have h_step_33036 := mul_left_cancel₀ hpr (mul_right_cancel₀ h_step_24993 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_step_33036).symm

theorem mem_of_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * aux_sym_165 D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * aux_sym_165 D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * aux_sym_165 D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * aux_sym_165 D (u a.1 / u a.2) ^ 7) ∈
      finsetDef_285 D δ q u := by
  have aux_sym_7681 := fun i => finset_eq_zero_of_derivation_lem (q := q) (mem_of_derivation_lem_27 D δ u i 0 0).2.1
  have h_step_10929 := fun i j => finset_eq_zero_of_derivation_lem (q := q) (mem_of_derivation_lem_27 D δ u i j 0).2.2.2.1
  have aux_sym_4942 := fun i j => eq_zero_of_list_lem_9 (eq_zero_of_list_lem_9 (aux_sym_7681 i) (aux_sym_7681 j))
    (eq_zero_of_list_lem_21 (h_step_10929 i j) 7)
  exact mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 (aux_sym_4942 b.1 b.2) (aux_sym_4942 a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem lt_of_valuation_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuationDef_10 w w' (finsetDef_285 D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : aux_sym_5167.aux_sym_6426.pp D w u a.1 a.2 < aux_sym_5167.aux_sym_6426.pp D w u b.1 b.2) :
    aux_sym_5167.aux_sym_6426.pp D w' u a.1 a.2 < aux_sym_5167.aux_sym_6426.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, aux_sym_5167.aux_sym_6426.pp D v u a.1 a.2 < aux_sym_5167.aux_sym_6426.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * aux_sym_165 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * aux_sym_165 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold aux_sym_5167.aux_sym_6426.pp
    have h0 : 0 < aux_sym_4 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * aux_sym_165 D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * aux_sym_165 D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← iff_of_valuation_lem_30 hT ha (mem_of_derivation_lem_23 D δ q u a b ha hb)]

theorem of_valuation_derivation_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuationDef_10 w w' (finsetDef_285 D δ q u) len) (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (h : aux_sym_5167.aux_sym_6426.aux_sym_7087 D w u) : aux_sym_5167.aux_sym_6426.aux_sym_7087 D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := h_step_49137.ne
  have aux_sym_3346 : u 0 + u 1 ≠ 0 := h_step_49137.off 0 1 (by decide)
  have aux_sym_4529 := finset_eq_zero_of_derivation_lem (q := q) (mem_of_derivation_lem_27 D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← iff_of_valuation_lem_30 hT aux_sym_3346 (mem_of_derivation_finset_lem (eq_zero_of_list_lem_24
      (finset_eq_zero_of_derivation_lem (q := q) (mem_of_derivation_lem_27 D δ u i 0 0).2.1) aux_sym_4529) (by norm_num)
      (div_ne_zero (hu i) aux_sym_3346))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_5167.aux_sym_6426.aux_sym_2 at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (lt_of_valuation_derivation_lem_13 hT hu (0, 1) c hc.1)
    (lt_of_valuation_derivation_lem_13 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem lt_of_derivation_lem_83 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 ∧ S.aux_sym_6643 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : aux_sym_9748 (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact aux_eq_lem_13868 (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.aux_sym_4058])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem eq_of_derivation_lem_491 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem aux_iff_lem_2103 (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem iff_of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (aux_sym_8883 D δ (aux_sym_648 u)) = w (aux_sym_8883 D δ u)) :
    w (u 3 * aux_sym_8883 D δ (aux_sym_648 u) / lam D (aux_sym_648 u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * aux_sym_8883 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (aux_sym_648 u) = -lam D u := by
    show aux_sym_165 D (u 3 / u 1) = -aux_sym_165 D (u 1 / u 3)
    rw [← inv_div]
    exact eq_of_derivation_lem_491 D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact aux_iff_lem_2103 _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end AuxNs6000

theorem aux_ne_zero_lem_929 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).aux_sym_6643 2 → Θ ≤ (C.S y').aux_sym_6643 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → aux_sym_9590 ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = aux_sym_4 ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      AuxNs6656 D ((C.S y').w d') ((C.S y').δ d') (aux_sym_648 u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, h_step_39840⟩ := C.edge _ _ hE
  have hT : valuationDef_10 ((C.S y).w d) ((C.S y').w d')
      (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) len := h_step_39840
  have aux_sym_5513 : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have h_step_41701 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨h_step_20878, h_step_45194⟩ := AuxNs6000.lt_of_derivation_lem_83 (C.S y) d
  obtain ⟨h_step_37772, h_step_49970⟩ := AuxNs6000.lt_of_derivation_lem_83 (C.S y') d'
  have aux_sym_5848 : (C.S y).w d 2 < 1 := h_step_20878 ▸ h_step_45194
  have h_step_13367 : (C.S y').w d' 2 < 1 := h_step_37772 ▸ h_step_49970
  have h_step_32191 : Θ ≤ (C.S y).w d 2 := h_step_20878 ▸ h2
  have h_step_48525 := h1
  unfold aux_sym_5167.aux_sym_6426.One at h_step_48525
  rw [e] at h_step_48525
  obtain ⟨aux_sym_9303, -, -, h_step_35348⟩ := h_step_48525
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← aux_sym_9303, h0])
  have hnn := AuxNs6000.lt_of_valuation_derivation_lem_8 h_step_49137 ((C.S y).w d) ((C.S y).δ d) Θ aux_sym_5848 h_step_32191 hl hP hc h_step_35348
  have h_step_39727 : u 0 + u 1 = -(u 2 + u 3) := by
    have := h_step_49137.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (iff_of_valuation_lem_24 _ u 1).mp hP 3
  have hN : aux_sym_5167.aux_sym_6426.aux_sym_7087 D ((C.S y).w d) u :=
    ⟨hnn, by rw [h_step_39727, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [h_step_39727, Valuation.map_neg]; exact hc⟩
  have hN' : aux_sym_5167.aux_sym_6426.aux_sym_7087 D ((C.S y').w d') u := AuxNs6000.of_valuation_derivation_lem_50 hT h_step_49137 hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_step_47321
  have hac : aux_sym_648 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [aux_sym_648, h_step_47321, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_step_47321, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have h_step_44066 := AuxNs6000.aux_lem_14651 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d 1
  have h_step_15379 := AuxNs6000.aux_lem_14651 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d c
  have h_step_20311 := AuxNs6000.aux_lem_14651 hG hQ K F D u h_step_49137 h_step_31185 B hB C y' d' 1
  have h_step_46375 := AuxNs6000.aux_lem_14651 hG hQ K F D u h_step_49137 h_step_31185 B hB C y' d' c
  rw [← hac] at h_step_15379 h_step_46375
  simp only [Perm.coe_one, Function.comp_id] at h_step_44066 h_step_20311
  have aux_sym_5952 := AuxNs6000.valuation_lt_lem_2 hG K F D u h_step_49137 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    aux_sym_5848 ((C.S y).ap d) (C.frob y d) h_step_44066 h_step_15379 hN
  have hJ' := AuxNs6000.valuation_lt_lem_2 hG K F D u h_step_49137 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') h_step_13367 ((C.S y').ap d') (C.frob y' d') h_step_20311 h_step_46375 hN'
  rw [← aux_sym_5513] at hJ'
  have aux_sym_9567 : aux_sym_49 2 ((C.S y').w d') ((C.S y).δ d) := by rw [aux_sym_5513]; exact (C.S y').ap d'
  rw [← aux_sym_5513, hac]
  refine of_valuation_derivation_lem_32 c hT h_step_49137 h_step_41701 ((C.S y).ap d) aux_sym_9567 h_step_13920 (fun hPc hh => ?_)
    (by rw [← hac]; exact h_step_35348)
  obtain ⟨-, -, -, -, aux_sym_4544⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at aux_sym_4544 ⊢
  rw [if_pos hc] at aux_sym_4544
  have hb : ∀ i, u i ≠ 0 := h_step_49137.ne
  have aux_sym_7681 : ∀ i, u i = 0 ∨ u i ∈ auxDef_1897 1 (derivationFinsetListDef D ((C.S y).δ d) (C.q y d) u) := fun i =>
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D _ u i 0 0).2.1
  have h_step_21660 : aux_sym_8883 D ((C.S y).δ d) u = 0 ∨
      aux_sym_8883 D ((C.S y).δ d) u ∈ auxDef_1897 1 (derivationFinsetListDef D ((C.S y).δ d) (C.q y d) u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D _ u 0 0 0).2.2.2.2.2
  have aux_sym_5249 : lam D u = 0 ∨ lam D u ∈ auxDef_1897 1 (derivationFinsetListDef D ((C.S y).δ d) (C.q y d) u) :=
    finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D _ u 1 3 0).2.2.2.1
  have h_step_9326 := (AuxNs6000.iff_of_valuation_derivation_lem_8 D _ _ hb Θ aux_sym_5952).mp aux_sym_4544
  refine ⟨(u 1 * aux_sym_8883 D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), eq_zero_of_list_lem_24
    (eq_zero_of_list_lem_21 (eq_zero_of_list_lem_24 (eq_zero_of_list_lem_9 (aux_sym_7681 1) h_step_21660) aux_sym_5249) 2)
    (eq_zero_of_list_lem_24 (aux_sym_7681 1) (aux_sym_7681 3)), fun h0 => hΘ (by rw [← h_step_9326, h0, map_zero]), h_step_9326,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [h_step_39727, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (AuxNs6000.iff_of_valuation_derivation_lem_8 D _ _ hb Θ hJ').mpr hX'

theorem AuxNs6000 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → aux_sym_9748 L = 0 → Θ ≠ 0 → aux_sym_9748 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).aux_sym_6643 2 → Θ ≤ (C.S y').aux_sym_6643 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, h_step_39840⟩ := C.edge _ _ hE
  have hT : valuationDef_10 ((C.S y).w d) ((C.S y').w d')
      (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) len := h_step_39840
  have aux_sym_5513 : (C.S y).δ d = (C.S y').δ d' := hδ
  have h_step_41701 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have aux_sym_9567 : aux_sym_49 2 ((C.S y').w d') ((C.S y).δ d) := by rw [aux_sym_5513]; exact (C.S y').ap d'
  rw [← aux_sym_5513]
  refine of_valuation_derivation_lem_43 hT h_step_49137 h_step_41701 ((C.S y).ap d) aux_sym_9567 hL h_step_15150 hΘ h_step_13920 (fun e hP hc => ?_) h1
  rw [aux_sym_5513]
  exact aux_ne_zero_lem_929 hG hQ K F D u h_step_49137 h_step_31185 B hB C hx L Θ hL h_step_15150 hΘ h_step_13920 y d y' d' hE
    h2 h2' h1 e hP hc

theorem mem_of_list_lem_12 {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ auxDef_1897 N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem mem_of_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ finsetDef_285 D δ q u := by
  unfold finsetDef_285 aux_sym_5167.aux_sym_6426.aux_sym_1281
  rw [List.cons_append]
  exact mem_of_list_lem_12 400 (by norm_num) 2 _

theorem aux_eq_lem_7864 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b)
    (ho : aux_sym_9748 a = aux_sym_9748 b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [aux_sym_6360] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [aux_sym_9748] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem eq_of_derivation_lem_75 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (x y : C.V) :
    (C.S x).aux_sym_6643 2 = (C.S y).aux_sym_6643 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have aux_sym_1338 : ∀ (z : C.V) d, aux_sym_9748 ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, aux_sym_6360 ((C.S z).aux_sym_6643 2) = aux_sym_6360 ((C.S C.root).aux_sym_6643 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (mem_of_derivation_lem_4 D _ _ u)).2.1
      simp only [aux_sym_1338, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply aux_eq_lem_7864 _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).aux_sym_4058 2, (C.S y).aux_sym_4058 2]


theorem eq_of_derivation_lem_258 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem aux_le_lem_2508 {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have h_step_46974 : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left h_step_46974 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left h_step_46974 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem lt_of_valuation_derivation_lem_66 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * aux_sym_4 w u) : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  have ha0 := hu.ne 0
  have aux_sym_4153 := hu.ne 1
  have aux_sym_2090 := hu.ne 2
  have aux_sym_8664 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < aux_sym_4 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * aux_sym_4 w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * aux_sym_4 w u := le_trans (le_max_right _ _) hs
  have aux_sym_7077 : w 2 * aux_sym_4 w u < aux_sym_4 w u := mul_lt_of_lt_one_left hpos h2
  have aux_sym_3145 : w (u 0 + u 1) < aux_sym_4 w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) aux_sym_7077
  have h23 : w (u 2 + u 3) < aux_sym_4 w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact aux_sym_3145
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : aux_sym_4 w u = w (u i) := hi
  have h_step_15836 : w (u 2) = aux_sym_4 w u ∧ w (u 3) = aux_sym_4 w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) aux_sym_7077) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) aux_sym_7077) (lt_irrefl _)
    · have a : w (u 2) = aux_sym_4 w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = aux_sym_4 w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨aux_sym_5848, h_step_26305⟩ := h_step_15836
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, h_step_26305, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, h_step_26305, div_le_iff₀ hpos]
    exact h1
  have h_step_45294 : w (u 2 / u 3) = 1 := by rw [map_div₀, aux_sym_5848, h_step_26305, div_self hpos.ne']
  have h_step_12490 : w (u 3 / u 2) = 1 := by rw [map_div₀, aux_sym_5848, h_step_26305, div_self hpos.ne']
  have h_step_5601 : aux_sym_165 D (u 0 / u 1) = aux_sym_165 D (u 0 / u 3) - aux_sym_165 D (u 1 / u 3) := by
    rw [eq_of_derivation_lem_258 D ha0 aux_sym_4153, eq_of_derivation_lem_258 D ha0 aux_sym_8664,
      eq_of_derivation_lem_258 D aux_sym_4153 aux_sym_8664]
    ring
  have h_step_6511 : aux_sym_165 D (u 2 / u 3) =
      -((u 0 / u 3) * aux_sym_165 D (u 0 / u 3) + (u 1 / u 3) * aux_sym_165 D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [eq_of_derivation_lem_258 D aux_sym_2090 aux_sym_8664, eq_of_derivation_lem_258 D ha0 aux_sym_8664,
      eq_of_derivation_lem_258 D aux_sym_4153 aux_sym_8664]
    unfold aux_sym_165
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (aux_sym_165 D (u 0 / u 1)) ≤ max (w (aux_sym_165 D (u 0 / u 3))) (w (aux_sym_165 D (u 1 / u 3))) := by
    rw [h_step_5601]
    exact w.map_sub _ _
  have hz : w (aux_sym_165 D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (aux_sym_165 D (u 0 / u 3)))
      (w (u 1 / u 3) * w (aux_sym_165 D (u 1 / u 3))) := by
    rw [h_step_6511, map_mul, h_step_12490, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * aux_sym_165 D (u 0 / u 3)) (u 1 / u 3 * aux_sym_165 D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := aux_le_lem_2508 h2 hα hβ ht hz
  have h_step_39727 : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← h_step_26305, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have h_step_23490 : pp D w u 2 3 = w (u 2 / u 3 * aux_sym_165 D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← h_step_26305, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have h_step_54770 : pp D w u 0 3 = w (u 0 / u 3 * aux_sym_165 D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← h_step_26305, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have h_step_28134 : pp D w u 1 3 = w (u 1 / u 3 * aux_sym_165 D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← h_step_26305, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at h_step_39727
  rw [map_mul, map_pow, h_step_45294, one_mul] at h_step_23490
  rw [map_mul, map_pow] at h_step_54770 h_step_28134
  have hM : 0 < max (w (u 0 / u 3) * w (aux_sym_165 D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7) := by
    rcases hu.aux_sym_8187 with ⟨j, k, hjk⟩
    by_contra h_step_35814
    push Not at h_step_35814
    have hg0 : aux_sym_165 D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans h_step_35814) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left aux_sym_8664)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : aux_sym_165 D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans h_step_35814) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left aux_sym_8664)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left aux_sym_4153
    have hg2 : aux_sym_165 D (u 2 / u 3) = 0 := by rw [h_step_6511, hg0, hg1]; ring
    have he : ∀ m, aux_sym_165 D (u m) = aux_sym_165 D (u 3) := by
      intro m
      fin_cases m
      · rw [eq_of_derivation_lem_258 D ha0 aux_sym_8664, sub_eq_zero] at hg0; exact hg0
      · rw [eq_of_derivation_lem_258 D aux_sym_4153 aux_sym_8664, sub_eq_zero] at hg1; exact hg1
      · rw [eq_of_derivation_lem_258 D aux_sym_2090 aux_sym_8664, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = aux_sym_165 D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [eq_of_derivation_lem_258 D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [h_step_54770, h_step_28134] at hep
  rw [h_step_39727, h_step_23490]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def valuationDerivationDef_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ aux_sym_49 2 w δ ∧ AuxStruct248 w δ q ∧ AuxNs1402 D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, auxDef_4460 D w δ q (u ∘ σ) E → aux_sym_344 w (u ∘ σ) E ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u) ∧
  aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ∧ w (lam D (aux_sym_9590 w u)) = L ∧ L ≠ 0 ∧ aux_sym_9748 L = 0 ∧
  aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ aux_sym_9748 Θ = 0 ∧ Θ < 1

theorem of_valuation_derivation_lem_95 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < aux_sym_4 w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : aux_sym_4 w u = w (u m) := hm
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < aux_sym_4 w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w aux_sym_6804 fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases h_step_23904 : m = d
  · subst h_step_23904
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m h_step_23904
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem lt_of_valuation_lem_87 {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (aux_sym_6589 : v 0 ≠ 0) (h : aux_sym_43 w v < 1) :
    (w (v 0) < aux_sym_4 w v ∧ w (v 1) < aux_sym_4 w v) ∨ (w (v 2) < aux_sym_4 w v ∧ w (v 3) < aux_sym_4 w v) := by
  have hN : 0 < aux_sym_4 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 aux_sym_6589)
    (AuxNs1941.le_of_valuation_lem_364 w v 0)
  unfold aux_sym_43 at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem aux_sym_9747 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (w : Valuation F Γ)
    (hT : ¬ aux_sym_7087 D w v → aux_sym_43 w v < 1) :
    aux_sym_43 w v < 1 ∨ ∀ a, w (v a) = aux_sym_4 w v := by
  by_cases hn : aux_sym_7087 D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have h_step_39727 : w (v 0) = w (v 1) := by
      by_contra aux_sym_8036
      rw [Valuation.map_add_of_distinct_val w aux_sym_8036] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := aux_sym_6589.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have h_step_54981 : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have h_step_23490 : w (v 2) = w (v 3) := by
      by_contra aux_sym_8036
      rw [Valuation.map_add_of_distinct_val w aux_sym_8036] at h_step_54981
      exact absurd h_step_54981 (not_lt.2 (le_max_right _ _))
    have hN : 0 < aux_sym_4 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (aux_sym_6589.ne 0))
      (AuxNs1941.le_of_valuation_lem_364 w v 0)
    by_cases hb : w (v 1) = aux_sym_4 w v ∧ w (v 3) = aux_sym_4 w v
    · right
      intro a
      fin_cases a
      · exact h_step_39727.trans hb.1
      · exact hb.1
      · exact h_step_23490.trans hb.2
      · exact hb.2
    · left
      unfold aux_sym_43
      rw [div_lt_one₀ hN, h_step_39727, h_step_23490, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (AuxNs1941.le_of_valuation_lem_364 w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (AuxNs1941.le_of_valuation_lem_364 w v 3) h)
  · exact Or.inl (hT hn)

theorem le_of_valuation_derivation_lem_383 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = aux_sym_4 w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [AuxNs1941.eq_of_derivation_lem_368 D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (aux_sym_165 D (u a / u b))) (w (aux_sym_165 D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (aux_sym_165 D (u a / u b) + aux_sym_165 D (u b / u c)) ≤ w (aux_sym_165 D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (aux_sym_165 D (u a / u b) + aux_sym_165 D (u b / u c)) ≤ w (aux_sym_165 D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem of_valuation_derivation_lem_51 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = aux_sym_4 w u)
    (h1 : pp D w u 0 1 < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) (h2 : pp D w u 0 2 < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u)
    (h3 : pp D w u 0 3 < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
    have h_step_44196 : pp D w u 0 0 < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
      rw [AuxNs1941.eq_zero_of_valuation_derivation_lem_7 D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [h_step_44196, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := fun a b =>
    lt_of_le_of_lt (le_of_valuation_derivation_lem_383 D w hu hN a 0 b)
      (max_lt (by rw [AuxNs1941.eq_of_valuation_derivation_lem_205 D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := lt_of_le_of_lt bot_le h1
  have hs : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem of_valuation_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = aux_sym_4 w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u)
    (hj : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u → pp D w u b c < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u →
      pp D w u a c < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := fun a b c h h' =>
    lt_of_le_of_lt (le_of_valuation_derivation_lem_383 D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u → pp D w u b a < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u :=
    fun a b h => by rw [AuxNs1941.eq_of_valuation_derivation_lem_205 D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [aux_sym_5167.aux_sym_6426.aux_sym_6, aux_sym_7863, AuxNs1941.eq_of_valuation_derivation_lem_157, swap_apply_def] at hi hj hij
  · exact of_valuation_derivation_lem_51 D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact of_valuation_derivation_lem_51 D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact of_valuation_derivation_lem_51 D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact of_valuation_derivation_lem_51 D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact of_valuation_derivation_lem_51 D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact of_valuation_derivation_lem_51 D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem of_valuation_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : aux_sym_43 w (aux_sym_7863 i u) < 1) (hj : aux_sym_43 w (aux_sym_7863 j u) < 1) : False := by
  have hi' := lt_of_valuation_lem_87 w ((AuxNs1941.of_derivation_lem_176 hu (swap 1 i.succ)).ne 0) hi
  have hj' := lt_of_valuation_lem_87 w ((AuxNs1941.of_derivation_lem_176 hu (swap 1 j.succ)).ne 0) hj
  have key := of_valuation_derivation_lem_95 hu w
  rw [AuxNs1941.eq_of_valuation_lem_451] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem valuation_lt_lem : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → aux_sym_49 2 w δ → AuxStruct248 w δ q → AuxNs1402 D w δ q u → ∀ i j : Fin 3,
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u →
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 k u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u →
      aux_sym_43 w (aux_sym_7863 k u) < 1 ∨ ∀ a, w (u a) = aux_sym_4 w u := by
    intro k hk
    have hs : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_7863 k u) := AuxNs1941.of_derivation_lem_176 hu (swap 1 k.succ)
    have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 k u) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u :=
      AuxNs1941.eq_of_valuation_derivation_lem_352 D w u _
    have ht := hG.1.2.2.2.2.2 K F D (aux_sym_7863 k u) hs w δ q h2 hA hF
      (AuxNs1941.of_valuation_derivation_lem_49 hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases aux_sym_9747 hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show aux_sym_4 w (aux_sym_7863 k u) = aux_sym_4 w u from AuxNs1941.eq_of_valuation_lem_451 w u _] at e
      simpa only [aux_sym_7863, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | h_step_25440
  · rcases key j hj with hsj | h_step_19525
    · exact of_valuation_derivation_lem_47 hu w hij hsi hsj
    · exact of_valuation_derivation_lem_19 D w hu.ne h_step_19525 hij hi hj
  · exact of_valuation_derivation_lem_19 D w hu.ne h_step_25440 hij hi hj

theorem aux_eq_lem_12181 {F : Type} (u : Fin 4 → F) : aux_sym_7863 0 u = u := by
  funext i
  simp [aux_sym_7863]

theorem lt_of_derivation_lem_97 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u a.1 a.2 < aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u b.1 b.2) :
    aux_sym_5167.aux_sym_6426.pp D (S.w d) u a.1 a.2 < aux_sym_5167.aux_sym_6426.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, aux_sym_5167.aux_sym_6426.pp D v u a.1 a.2 < aux_sym_5167.aux_sym_6426.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * aux_sym_165 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * aux_sym_165 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold aux_sym_5167.aux_sym_6426.pp
    have h0 : 0 < aux_sym_4 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact AuxNs1941.lt_of_derivation_lem_4 S d h

theorem lt_of_derivation_lem_66 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D (S.w d) (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_5167.aux_sym_6426.aux_sym_2 at h ⊢
  rw [AuxNs6000.eq_of_valuation_derivation_lem_186, AuxNs6000.eq_of_valuation_derivation_lem_186] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (lt_of_derivation_lem_97 S d hu (σ 0, σ 1) c hc.1)
    (lt_of_derivation_lem_97 S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem lt_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : aux_sym_43 w u ≤ w 2) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  have h0 : 0 < aux_sym_4 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold aux_sym_43 at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact lt_of_valuation_derivation_lem_66 hu w h2 h
  · have hA : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_648 u) := by
      rw [AuxNs1941.aux_eq_lem_16038]
      exact AuxNs1941.of_derivation_lem_153 hu _
    have hm : max (w (aux_sym_648 u 0)) (w (aux_sym_648 u 1)) ≤ w 2 * aux_sym_4 w (aux_sym_648 u) := by
      rw [AuxNs1941.eq_of_valuation_lem_381]
      exact h
    have := lt_of_valuation_derivation_lem_66 hA w h2 hm
    rwa [AuxNs1941.eq_of_valuation_derivation_lem_10, AuxNs1941.aux_eq_lem_16038,
      AuxNs1941.eq_of_valuation_derivation_lem_352] at this

theorem lt_of_derivation_lem_28 (hG : AuxNs1678) (hQ : auxDef_3171) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (h_step_31185 : auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d0) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d0) u) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u := by
  obtain ⟨q0, aux_sym_2439⟩ := (AuxNs1941.aux_le_lem_4507 hG hQ K F D u hu h_step_31185 B hB C y).1
  have aux_sym_8976 := ((AuxNs1941.aux_le_lem_4507 hG hQ K F D u hu h_step_31185 B hB C y).2 q0 aux_sym_2439).1
  obtain ⟨t, ht, -⟩ := C.fld_2792 y
  have aux_sym_10493 : Flat u (C.S y) := ((hQ K F D u hu h_step_31185 B hB C).1.2 y).1
  have hz : auxDef_5698 D (C.S y).aux_sym_6643 u := by
    by_contra hn
    have aux_sym_3246 : ∀ d, ¬ auxDef_5698 D ((C.S y).w d) u := by
      by_cases hO : auxDef_11970 (C.S y).aux_sym_6643 u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ aux_sym_2439 (C.frob y) aux_sym_8976 hn
          hO).2 aux_sym_10493
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ aux_sym_2439 (C.frob y) aux_sym_8976 hn
          hO).2 aux_sym_10493).1
    exact aux_sym_3246 d0 ⟨0, by rw [aux_eq_lem_12181]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have h_step_4516 := lt_of_derivation_lem_66 (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have aux_sym_4595 := AuxNs1941.lt_of_derivation_lem_74 (C.S y) d0
  have h_step_23410 := (AuxNs1941.aux_le_lem_8877 hG hQ K F D u hu h_step_31185 B hB C y d0).1
  have hj0 : j = 0 := valuation_lt_lem hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) aux_sym_4595
    ((C.S y).ap d0) (C.frob y d0) h_step_23410 j 0 h_step_4516 (by rw [aux_eq_lem_12181]; exact h0)
  subst hj0
  rw [aux_eq_lem_12181] at hj
  refine ⟨hj, fun d => ?_⟩
  have := lt_of_derivation_lem_66 (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem lt_of_derivation_lem_52 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y').w d') u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, h_step_39840⟩ := C.edge _ _ hE
  have hT : valuationDef_10 ((C.S y).w d) ((C.S y').w d')
      (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) len := h_step_39840
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_5167.aux_sym_6426.aux_sym_2 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (AuxNs6000.lt_of_valuation_derivation_lem_13 hT hu (0, 1) c hc.1)
    (AuxNs6000.lt_of_valuation_derivation_lem_13 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem aux_le_lem_6688 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have aux_sym_5024 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S a).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S a).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S a).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S a).w e) u) →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S b).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S b).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S b).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact lt_of_derivation_lem_28 hG hQ h_step_49137 h_step_31185 hB C b e' (lt_of_derivation_lem_52 h_step_49137.ne C hE (ha.2 e))
  have h_step_38872 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S a).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S a).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S a).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S a).w e) u) →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S b).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S b).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S b).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact aux_sym_5024 _ _ hbc ih
  have h_step_14939 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := lt_of_derivation_lem_28 hG hQ h_step_49137 h_step_31185 hB C x d
    (lt_of_valuation_derivation_lem_11 h_step_49137 _ (AuxNs1941.lt_of_derivation_lem_74 (C.S x) d) hxd)
  have h_step_50477 := h_step_38872 x C.root (h_step_14939 x (C.conn x)) hPx
  exact h_step_38872 C.root y (C.conn y) h_step_50477

theorem eq_of_derivation_lem_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem eq_of_derivation_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  have h1 : aux_sym_165 D (g / h * h) = aux_sym_165 D (g / h) + aux_sym_165 D h :=
    eq_of_derivation_lem_136 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem eq_of_valuation_derivation_lem_175 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_165 D (g / h)) = w (aux_sym_165 D (h / g)) := by
  rw [eq_of_derivation_lem_36 D hg hh, eq_of_derivation_lem_36 D hh hg, ← Valuation.map_neg, neg_sub]

theorem le_of_valuation_derivation_lem_145 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (aux_sym_165 D (a / c)) ≤ max (w (aux_sym_165 D (a / b))) (w (aux_sym_165 D (b / c))) := by
  have e : aux_sym_165 D (a / c) = aux_sym_165 D (a / b) + aux_sym_165 D (b / c) := by
    rw [eq_of_derivation_lem_36 D ha hc, eq_of_derivation_lem_36 D ha hb, eq_of_derivation_lem_36 D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem aux_le_lem_3860 {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem aux_lt_lem_1341 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (aux_le_lem_3860 hc e.le |>.antisymm (aux_le_lem_3860 hc e.ge))

theorem aux_lt_lem_634 {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := aux_lt_lem_1341 (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem aux_le_lem_1864 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (aux_lt_lem_634 hc 6) h

theorem eq_of_valuation_derivation_lem_298 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : aux_sym_5167.aux_sym_6426.pp D w u i j = aux_sym_5167.aux_sym_6426.pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  simp only [Valuation.map_mul, Valuation.map_pow, eq_of_valuation_derivation_lem_175 D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem eq_zero_of_valuation_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : aux_sym_5167.aux_sym_6426.pp D w u i i = 0 := by
  unfold aux_sym_5167.aux_sym_6426.pp aux_sym_165
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem le_of_valuation_derivation_lem_380 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    aux_sym_5167.aux_sym_6426.pp D w u i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [eq_zero_of_valuation_derivation_lem_12 D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [eq_of_valuation_derivation_lem_298 D w hu]; exact le_max_left _ _)
    | (rw [eq_of_valuation_derivation_lem_298 D w hu]; exact le_max_right _ _)

theorem le_of_valuation_derivation_lem_154 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (aux_sym_165 D (u i / u k)) ≤ w (aux_sym_165 D (u i' / u k'))) :
    aux_sym_5167.aux_sym_6426.pp D w u i k ≤ aux_sym_5167.aux_sym_6426.pp D w u i' k' := by
  unfold aux_sym_5167.aux_sym_6426.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem le_of_valuation_derivation_lem_187 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (aux_sym_165 D (u i / u k)) ≤ w (aux_sym_165 D (u i / u j))) :
    aux_sym_5167.aux_sym_6426.pp D w u i k * w (u j) ≤ aux_sym_4 w u * aux_sym_5167.aux_sym_6426.pp D w u i j := by
  unfold aux_sym_5167.aux_sym_6426.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (aux_sym_165 D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (aux_sym_165 D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ aux_sym_4 w u * (w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7) := by gcongr

theorem aux_lt_lem_985 {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (aux_le_lem_3860 hM key)

theorem le_of_valuation_derivation_lem_142 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k aux_sym_5270 : Fin 4} {s : Γ}
    (hpi : aux_sym_5167.aux_sym_6426.pp D w u i i0 < s ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u)
    (hpk : aux_sym_5167.aux_sym_6426.pp D w u k aux_sym_5270 < s ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u)
    (hia : w (u i) ≤ w (u i0)) (aux_sym_8713 : w (u k) ≤ w (u aux_sym_5270))
    (hsa : s * aux_sym_4 w u ≤ w (u i0)) (aux_sym_8090 : s * aux_sym_4 w u ≤ w (u aux_sym_5270)) (hs1 : s ≤ 1) :
    aux_sym_5167.aux_sym_6426.pp D w u i k < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ∨
      aux_sym_5167.aux_sym_6426.pp D w u i k ≤ aux_sym_5167.aux_sym_6426.pp D w u i0 aux_sym_5270 := by
  have t1 := le_of_valuation_derivation_lem_145 D w (hu i) (hu i0) (hu k)
  have t2 := le_of_valuation_derivation_lem_145 D w (hu i0) (hu aux_sym_5270) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (aux_lt_lem_985 (le_of_valuation_derivation_lem_187 D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (le_of_valuation_derivation_lem_154 D w u hia aux_sym_8713 h2)
    · left
      rw [eq_of_valuation_derivation_lem_298 D w hu i k]
      have h3 : w (aux_sym_165 D (u k / u i)) ≤ w (aux_sym_165 D (u k / u aux_sym_5270)) := by
        rw [eq_of_valuation_derivation_lem_175 D w (hu k) (hu i), eq_of_valuation_derivation_lem_175 D w (hu k) (hu aux_sym_5270)]
        exact h2
      exact aux_lt_lem_985 (le_of_valuation_derivation_lem_187 D w u h3) hpk aux_sym_8090 hs1
        ((Valuation.ne_zero_iff w).2 (hu aux_sym_5270))

theorem lt_of_valuation_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j aux_sym_3336 : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u aux_sym_3336)) (hc : w (u aux_sym_3336) ≠ 0) (hs : s * aux_sym_4 w u ≤ w (u aux_sym_3336)) (hs1 : s ≤ 1)
    (hlt : aux_sym_5167.aux_sym_6426.pp D w u aux_sym_3336 j < s ^ 2 * (s * L ^ 7)) : w (aux_sym_165 D (u aux_sym_3336 / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : aux_sym_4 w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ aux_sym_3336)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (aux_sym_165 D (u aux_sym_3336 / u j)) ^ 7 ≤ aux_sym_5167.aux_sym_6426.pp D w u aux_sym_3336 j := by
    unfold aux_sym_5167.aux_sym_6426.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (aux_sym_165 D (u aux_sym_3336 / u j)) ^ 7 * aux_sym_4 w u ^ 2
        = (s * aux_sym_4 w u) * (s * aux_sym_4 w u) * w (aux_sym_165 D (u aux_sym_3336 / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u aux_sym_3336) * w (u aux_sym_3336) * w (aux_sym_165 D (u aux_sym_3336 / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (aux_sym_165 D (u aux_sym_3336 / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem aux_eq_lem_8151 (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem eq_zero_of_valuation_lem_14 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ aux_sym_9590 w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [aux_sym_9590, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [aux_sym_9590, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem le_of_valuation_lem_288 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ aux_sym_5270 : Fin 4, (aux_sym_5270 = 2 ∨ aux_sym_5270 = 3) ∧ aux_sym_9590 w u 3 = u aux_sym_5270 ∧ w (u 2) ≤ w (u aux_sym_5270) ∧
      w (u 3) ≤ w (u aux_sym_5270) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [aux_sym_9590, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [aux_sym_9590, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem valuation_ne_zero_lem : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → aux_sym_49 2 w δ → AuxStruct248 w δ q → AuxNs1402 D w δ q u →
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u →
    w (lam D (aux_sym_9590 w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (aux_sym_165 D (u i / u k)) = w (lam D (aux_sym_9590 w u))) ∧
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w u = aux_sym_43 w u * w (lam D (aux_sym_9590 w u)) ^ 7 ∧
    aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≤ aux_sym_43 w u ^ 28 * w (lam D (aux_sym_9590 w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 h_step_35244 h_step_34781 h_step_16022 hnn
  obtain ⟨aux_sym_9572, aux_sym_10464, aux_sym_9278⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 h_step_35244 h_step_34781 h_step_16022 hnn
  have aux_sym_8036 := hu.ne
  obtain ⟨i0, aux_sym_8999, hs1, h_step_37854, hA1⟩ := eq_zero_of_valuation_lem_14 w u
  obtain ⟨aux_sym_5270, aux_sym_6142, h_step_49251, aux_sym_4104, aux_sym_8842⟩ := le_of_valuation_lem_288 w u
  have aux_sym_6910 : lam D (aux_sym_9590 w u) = aux_sym_165 D (u i0 / u aux_sym_5270) := by
    show aux_sym_165 D (aux_sym_9590 w u 1 / aux_sym_9590 w u 3) = _
    rw [hs1, h_step_49251]
  rw [aux_sym_6910]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 i0)
  have aux_sym_989 : w (u aux_sym_5270) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 aux_sym_5270)
  have h_step_16449 : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le h_step_37854 hA1) (by rcases aux_sym_8999 with h | h <;> rw [h] <;> simp)
  have h_step_7168 : max (w (u 2)) (w (u 3)) = w (u aux_sym_5270) :=
    le_antisymm (max_le aux_sym_4104 aux_sym_8842) (by rcases aux_sym_6142 with h | h <;> rw [h] <;> simp)
  have hM : aux_sym_4 w u = max (w (u i0)) (w (u aux_sym_5270)) := by
    rw [← h_step_16449, ← h_step_7168]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have h_step_54372 : aux_sym_4 w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have aux_sym_9897 : aux_sym_43 w u = min (w (u i0)) (w (u aux_sym_5270)) / aux_sym_4 w u := by
    unfold aux_sym_43; rw [h_step_16449, h_step_7168]
  have h_step_30143 : min (w (u i0)) (w (u aux_sym_5270)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u aux_sym_5270)) with h | h <;> rw [h] <;> assumption
  have hsa : aux_sym_43 w u * aux_sym_4 w u ≤ w (u i0) := by
    rw [aux_sym_9897, div_mul_cancel₀ _ h_step_54372]; exact min_le_left _ _
  have aux_sym_8090 : aux_sym_43 w u * aux_sym_4 w u ≤ w (u aux_sym_5270) := by
    rw [aux_sym_9897, div_mul_cancel₀ _ h_step_54372]; exact min_le_right _ _
  have aux_sym_8119 : aux_sym_43 w u ≤ 1 := by
    rw [aux_sym_9897, div_le_iff₀ (zero_lt_iff.2 h_step_54372), one_mul, hM]; exact min_le_max
  have hsne : aux_sym_43 w u ≠ 0 := by rw [aux_sym_9897]; exact div_ne_zero h_step_30143 h_step_54372
  have h_step_51939 : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u aux_sym_5270) →
      aux_sym_5167.aux_sym_6426.pp D w u i k = aux_sym_43 w u * w (aux_sym_165 D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold aux_sym_5167.aux_sym_6426.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [aux_sym_9897, hM]
    exact aux_eq_lem_8151 _ _ _
  have h_step_3861 : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have h_step_2061 : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u aux_sym_5270) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have h_step_36781 : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      aux_sym_5167.aux_sym_6426.pp D w u i k < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ∨
        aux_sym_5167.aux_sym_6426.pp D w u i k ≤ aux_sym_5167.aux_sym_6426.pp D w u i0 aux_sym_5270 := fun i k hi hk =>
    le_of_valuation_derivation_lem_142 D w aux_sym_8036
      (lt_of_le_of_lt (le_of_valuation_derivation_lem_380 D w aux_sym_8036 (Or.inl ⟨hi, aux_sym_8999⟩)) aux_sym_9572)
      (lt_of_le_of_lt (le_of_valuation_derivation_lem_380 D w aux_sym_8036 (Or.inr ⟨hk, aux_sym_6142⟩)) aux_sym_9572)
      (h_step_3861 i hi) (h_step_2061 k hk) hsa aux_sym_8090 aux_sym_8119
  have h_step_16059 : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have aux_sym_3246 : ∀ c : Fin 4 × Fin 4, aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2 < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ∨
      aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2 ≤ aux_sym_5167.aux_sym_6426.pp D w u i0 aux_sym_5270 := by
    rintro ⟨i, k⟩
    rcases h_step_16059 i with hi | hi <;> rcases h_step_16059 k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (le_of_valuation_derivation_lem_380 D w aux_sym_8036 (Or.inl ⟨hi, hk⟩)) hnn)
    · exact h_step_36781 i k hi hk
    · rw [eq_of_valuation_derivation_lem_298 D w aux_sym_8036]; exact h_step_36781 k i hk hi
    · exact Or.inl (lt_of_le_of_lt (le_of_valuation_derivation_lem_380 D w aux_sym_8036 (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u = aux_sym_5167.aux_sym_6426.pp D w u i0 aux_sym_5270 := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
      have hc' : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u = aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2 := hc
      rcases aux_sym_3246 c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, aux_sym_5270))
  have h_step_20194 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u = aux_sym_43 w u * w (aux_sym_165 D (u i0 / u aux_sym_5270)) ^ 7 := by
    rw [hep]; exact h_step_51939 i0 aux_sym_5270 rfl rfl
  have hL : w (aux_sym_165 D (u i0 / u aux_sym_5270)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at h_step_20194
    rw [h_step_20194] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, h_step_20194, ?_⟩
  · intro i k hi hk h0 h1 h2' h_step_54981
    have hia : w (u i) = w (u i0) :=
      le_antisymm (h_step_3861 i hi) (by rcases aux_sym_8999 with h | h <;> rw [h] <;> assumption)
    have aux_sym_8713 : w (u k) = w (u aux_sym_5270) :=
      le_antisymm (h_step_2061 k hk) (by rcases aux_sym_6142 with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply aux_le_lem_1864
      apply aux_le_lem_3860 hsne
      rw [← h_step_51939 i k hia aux_sym_8713, ← h_step_20194]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (aux_sym_165 D (u i0 / u i)) < w (aux_sym_165 D (u i0 / u aux_sym_5270)) := by
        apply lt_of_valuation_derivation_lem_16 D w u hia ha0 hsa aux_sym_8119
        rw [← h_step_20194]
        exact lt_of_le_of_lt (le_of_valuation_derivation_lem_380 D w aux_sym_8036 (Or.inl ⟨aux_sym_8999, hi⟩)) aux_sym_9572
      have hy : w (aux_sym_165 D (u aux_sym_5270 / u k)) < w (aux_sym_165 D (u i0 / u aux_sym_5270)) := by
        apply lt_of_valuation_derivation_lem_16 D w u aux_sym_8713 aux_sym_989 aux_sym_8090 aux_sym_8119
        rw [← h_step_20194]
        exact lt_of_le_of_lt (le_of_valuation_derivation_lem_380 D w aux_sym_8036 (Or.inr ⟨aux_sym_6142, hk⟩)) aux_sym_9572
      have t1 := le_of_valuation_derivation_lem_145 D w (aux_sym_8036 i0) (aux_sym_8036 i) (aux_sym_8036 aux_sym_5270)
      have t2 := le_of_valuation_derivation_lem_145 D w (aux_sym_8036 i) (aux_sym_8036 k) (aux_sym_8036 aux_sym_5270)
      rw [eq_of_valuation_derivation_lem_175 D w (aux_sym_8036 k) (aux_sym_8036 aux_sym_5270)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≤ (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 14 := by
      by_cases hN : aux_sym_5167.aux_sym_6426.aux_sym_7087 D w u
      · obtain ⟨hR, hjs, -, -⟩ := aux_sym_9278 hN
        rw [hR]
        calc (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 8
            ≤ (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 6 * (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 8 := by
              gcongr
          _ = (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 14 := by rw [← pow_add]
      · exact ((aux_sym_10464 hN).2).le
    rw [h_step_20194] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem lt_of_valuation_derivation_lem_39 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (aux_sym_8090 : s ≤ w b / N)
    (h : w (a * b * aux_sym_165 D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (aux_sym_165 D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * aux_sym_165 D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (aux_sym_165 D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' aux_sym_8090 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (aux_sym_165 D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem lt_of_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.aux_sym_6643 a = S.aux_sym_6643 b → S.aux_sym_6643 (aux_sym_165 D (a / b)) < X) :
    S.aux_sym_6643 (aux_sym_165 D ((if S.aux_sym_6643 b < S.aux_sym_6643 a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have aux_sym_6294 : ∀ g : F, g ≠ 0 → S.aux_sym_6643 (aux_sym_165 D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [aux_sym_165, h0]
  by_cases h1 : S.aux_sym_6643 b < S.aux_sym_6643 a
  · rw [if_pos h1, if_pos (AuxNs1941.lt_of_derivation_lem_72 S d h1)]
    exact aux_sym_6294 a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.aux_sym_6643 a = S.aux_sym_6643 b :=
        le_antisymm (not_lt.1 h1) (le_of_derivation_lem S d h2.le)
      have e : aux_sym_165 D (b / a) = -aux_sym_165 D (a / b) := by
        rw [AuxNs1941.eq_of_derivation_lem_694 hb ha, AuxNs1941.eq_of_derivation_lem_694 ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact aux_sym_6294 b hb


theorem le_of_valuation_lem_18 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    aux_sym_43 w u ≤ 1 ∧ aux_sym_43 w u ≤ max (w (u 0)) (w (u 1)) / aux_sym_4 w u ∧
      aux_sym_43 w u ≤ max (w (u 2)) (w (u 3)) / aux_sym_4 w u := by
  have hN : aux_sym_4 w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ aux_sym_4 w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : aux_sym_43 w u ≤ max (w (u 0)) (w (u 1)) / aux_sym_4 w u :=
    AuxNs1941.aux_le_lem_7579 _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, AuxNs1941.aux_le_lem_7579 _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / aux_sym_4 w u ≤ aux_sym_4 w u / aux_sym_4 w u := by
        apply AuxNs1941.aux_le_lem_7579
        rw [AuxNs1941.eq_of_valuation_lem_414]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem eq_of_derivation_lem_121 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (hL : S.aux_sym_6643 (lam D (aux_sym_9590 S.aux_sym_6643 u)) ≠ 0)
    (aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) → S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1)) < S.aux_sym_6643 (lam D (aux_sym_9590 S.aux_sym_6643 u)))
    (h23 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) → S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) < S.aux_sym_6643 (lam D (aux_sym_9590 S.aux_sym_6643 u))) :
    S.w d (lam D (aux_sym_9590 S.aux_sym_6643 u)) = S.w d (lam D (aux_sym_9590 (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := AuxNs1941.lt_of_valuation_lem_41 S.aux_sym_6643 u
  obtain ⟨-, aux_sym_8407, -, aux_sym_5404⟩ := AuxNs1941.lt_of_valuation_lem_41 (S.w d) u
  have s1 := lt_of_derivation_lem_19 S d (aux_sym_8036 0) (aux_sym_8036 1) hL aux_sym_3145
  have aux_sym_7098 := lt_of_derivation_lem_19 S d (aux_sym_8036 2) (aux_sym_8036 3) hL h23
  rw [← a1, ← aux_sym_8407] at s1
  rw [← a3, ← aux_sym_5404] at aux_sym_7098
  have nz := AuxNs1941.ne_zero_of_valuation_lem_8 S.aux_sym_6643 u aux_sym_8036
  have h_step_47767 := AuxNs1941.ne_zero_of_valuation_lem_8 (S.w d) u aux_sym_8036
  have key : lam D (aux_sym_9590 (S.w d) u) = lam D (aux_sym_9590 S.aux_sym_6643 u) -
      (aux_sym_165 D (aux_sym_9590 S.aux_sym_6643 u 1 / aux_sym_9590 (S.w d) u 1) - aux_sym_165 D (aux_sym_9590 S.aux_sym_6643 u 3 / aux_sym_9590 (S.w d) u 3)) := by
    simp only [lam]
    rw [AuxNs1941.eq_of_derivation_lem_694 (h_step_47767 1) (h_step_47767 3),
      AuxNs1941.eq_of_derivation_lem_694 (nz 1) (nz 3),
      AuxNs1941.eq_of_derivation_lem_694 (nz 1) (h_step_47767 1),
      AuxNs1941.eq_of_derivation_lem_694 (nz 3) (h_step_47767 3)]
    ring
  have hE := AuxNs1941.lt_of_derivation_lem_72 S d (Valuation.map_sub_lt _ s1 aux_sym_7098)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem le_of_valuation_lem_215 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem aux_lt_lem_1040 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) = (C.S y).w d (lam D (aux_sym_9590 ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ finsetDef_285 D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (aux_sym_9590 (C.S y').aux_sym_6643 u)) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hz
  have aux_sym_8036 := h_step_49137.ne
  have h_step_37440 := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) =
      (C.S y).w d (lam D (aux_sym_9590 ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, aux_sym_2439⟩, aux_sym_8976⟩ := AuxNs1941.aux_le_lem_4507 hG hQ K F D u h_step_49137 h_step_31185 B hB C y
    have h_step_16022 := (aux_sym_8976 q0 aux_sym_2439).1
    have aux_sym_4595 : (C.S y).aux_sym_6643 2 < 1 := AuxNs1941.lt_of_derivation_lem_24 (C.S y)
    have hnn := (hz y).1
    have hT := (h_step_37440 K F D u h_step_49137 (C.S y).aux_sym_6643 (C.S y).δ0 q0 aux_sym_4595 (C.S y).aux_sym_1668 aux_sym_2439 h_step_16022 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      valuation_ne_zero_lem hG K F D u h_step_49137 (C.S y).aux_sym_6643 (C.S y).δ0 q0 aux_sym_4595 (C.S y).aux_sym_1668 aux_sym_2439 h_step_16022 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, aux_sym_8090⟩ := le_of_valuation_lem_18 (C.S y).aux_sym_6643 u (aux_sym_8036 0)
    apply eq_of_derivation_lem_121 (C.S y) d u aux_sym_8036 hL
    · intro ht
      refine lt_of_valuation_derivation_lem_39 D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine lt_of_valuation_derivation_lem_39 D _ ht hs1 (aux_sym_8090.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have aux_sym_8701 : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (aux_sym_165 D (u i / u k)) = (C.S y).w d (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) ∧
        (C.S y).w d (aux_sym_165 D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have aux_sym_4595 : (C.S y).w d 2 < 1 := by
      rw [AuxNs1941.eq_of_derivation_lem_427]
      exact AuxNs1941.lt_of_derivation_lem_24 _
    obtain ⟨hL, hom, -, -⟩ := valuation_ne_zero_lem hG K F D u h_step_49137 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      aux_sym_4595 ((C.S y).ap d) (C.frob y d)
      (AuxNs1941.aux_le_lem_8877 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, h_step_49149, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ finsetDef_285 D ((C.S y).δ d) (C.q y d) u := fun i j =>
    mem_of_derivation_finset_lem (eq_zero_of_list_lem_24 (finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D _ u j j j).2.1)
      (finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (aux_sym_8036 j) (aux_sym_8036 i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    le_of_valuation_lem_215 (fun g hg => (hE g hg).2.2) (aux_sym_8036 i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ finsetDef_285 D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (aux_sym_9590 (C.S y').aux_sym_6643 u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := aux_sym_8701 y d i k hi hk h0 h1 h2 h3
    refine ⟨aux_sym_165 D (u i / u k), mem_of_derivation_finset_lem
      (finset_eq_zero_of_derivation_lem (mem_of_derivation_lem_27 D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (aux_sym_8701 y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with aux_sym_3145 | aux_sym_3145 <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) aux_sym_3145 le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) aux_sym_3145 le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl aux_sym_3145 h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl aux_sym_3145 le_rfl h23

def listProdDef_4 {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem mem_of_list_lem_61 {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : listProdDef_4 N L g) : g ∈ auxDef_1897 N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem of_list_lem_58 {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : listProdDef_4 a L g) : listProdDef_4 b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem of_list_lem_37 {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    listProdDef_4 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem of_list_lem_19 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : listProdDef_4 a L g) (hh : listProdDef_4 b L h) : listProdDef_4 (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem of_list_lem_6 {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : listProdDef_4 a L g) : listProdDef_4 a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem of_list_lem_45 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : listProdDef_4 a L g) (hh : listProdDef_4 b L h) : listProdDef_4 (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact of_list_lem_19 hg (of_list_lem_6 hh)

theorem of_list_lem_66 {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : listProdDef_4 a L g) (n : ℕ) : listProdDef_4 (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact of_list_lem_19 ih hg

theorem mem_of_derivation_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u := by
  simp only [aux_sym_5167.aux_sym_6426.aux_sym_1281, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_of_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : aux_sym_165 D (u i / u j) ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u := by
  simp only [aux_sym_5167.aux_sym_6426.aux_sym_1281, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem mem_of_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : aux_sym_8883 D δ u ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u := by
  simp only [aux_sym_5167.aux_sym_6426.aux_sym_1281, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem aux_eq_zero_lem_2020 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, AuxNs1941.aux_eq_lem_3119]
  simp

theorem aux_le_lem_5048 {x : Γ} (hx : aux_sym_6360 x = 0) (h : x ≤ 1) : 0 ≤ aux_sym_9748 x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [aux_sym_9748]
  unfold aux_sym_6360 at hx
  unfold aux_sym_9748
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem aux_eq_lem_768 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b :=
  (AuxNs1941.aux_eq_lem_9805 ha hb).2

theorem aux_eq_lem_5505 {a : Γ} (ha : a ≠ 0) : aux_sym_9748 a⁻¹ = -aux_sym_9748 a := by
  have h := aux_eq_lem_768 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_eq_zero_lem_2020] at h
  linarith

theorem aux_eq_lem_5544 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a / b) = aux_sym_9748 a - aux_sym_9748 b := by
  rw [div_eq_mul_inv, aux_eq_lem_768 ha (inv_ne_zero hb), aux_eq_lem_5505 hb]
  ring

theorem aux_eq_lem_5427 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => rw [pow_zero, aux_eq_zero_lem_2020]; simp
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_768 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem le_of_valuation_derivation_lem_198 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B) (S : aux_sym_348 2 K F D)
    (aux_sym_10135 : F → F) (d : S.Dir) (h : subalgebraDef_14 S aux_sym_10135 B d) (w' : Valuation F Γ) :
    0 ≤ aux_sym_9748 (S.w d (lam D (aux_sym_9590 w' u))) := by
  obtain ⟨R, hR, h_step_44942⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, aux_sym_9590 w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, aux_sym_9590 w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (aux_sym_9590 w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (aux_sym_9590 w' u) = D (aux_sym_9590 w' u 1 / aux_sym_9590 w' u 3) / (aux_sym_9590 w' u 1 / aux_sym_9590 w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have h_step_35672 : lam D (aux_sym_9590 w' u) ∈ R := by rw [hl]; exact R.mul_mem (h_step_44942 _ hU).1 hU'
  exact (h_step_44942 _ h_step_35672).2.2.2

theorem le_of_valuation_derivation_lem_278 (hG : AuxNs1678) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (h_step_49137 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (h_step_31185 : auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (aux_sym_8976 : AuxNs1402 D w δ q u)
    (hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) (aux_sym_10493 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u) = 0)
    (v : Valuation F Γ) (aux_sym_6589 : aux_sym_9762 K v) (ht : ∃ t, aux_sym_9748 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g))
    (hT : ∀ g ∈ finsetDef_285 D δ q u, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ aux_sym_9748 (w (lam D (aux_sym_9590 w u))) := by
  have aux_sym_8036 := h_step_49137.ne
  have hQ : ∀ {N : ℕ} {g : F}, listProdDef_4 N (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ finsetDef_285 D δ q u := fun h hN => mem_of_list_lem_61 (of_list_lem_58 hN h)
  have h_step_22266 : ∀ i, listProdDef_4 1 (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ)) (u i) :=
    fun i => of_list_lem_37 (List.mem_append_left _ (mem_of_derivation_lem_34 D δ u i)) (aux_sym_8036 i)
  have h_step_1508 : ∀ i j, u i / u j ∈ finsetDef_285 D δ q u := fun i j =>
    hQ (of_list_lem_45 (h_step_22266 i) (h_step_22266 j)) (by norm_num)
  have h_step_7607 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have aux_sym_1735 : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, aux_sym_9590 w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, aux_sym_9590 w u 3 = u i := ⟨_, rfl⟩
  have aux_sym_6910 : lam D (aux_sym_9590 w u) = aux_sym_165 D (u a / u b) := by
    rw [show lam D (aux_sym_9590 w u) = aux_sym_165 D (aux_sym_9590 w u 1 / aux_sym_9590 w u 3) from rfl, ha, hb]
  obtain ⟨h_step_53017, -, hep, -⟩ := valuation_ne_zero_lem hG K F D u h_step_49137 w δ q h2 hap hfr aux_sym_8976 hnn
  rw [aux_sym_6910] at h_step_53017 hep ⊢
  have h_step_47087 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0 := (hG.1.2.1 K F D u h_step_49137 w δ q h2 hap hfr).1
  have h_step_37440 := hG.1.2.2.2.2.2 K F D u h_step_49137 w δ q h2 hap hfr aux_sym_8976 hnn
  have hnA : aux_sym_4 w u = max (w (u a)) (w (u b)) := by
    rw [AuxNs1941.eq_of_valuation_lem_414, ← AuxNs1941.eq_of_valuation_lem_16 w u,
      ← AuxNs1941.eq_of_valuation_lem_88 w u, ha, hb]
  have aux_sym_9897 : aux_sym_43 w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold aux_sym_43
    rw [hnA, ← AuxNs1941.eq_of_valuation_lem_16 w u, ← AuxNs1941.eq_of_valuation_lem_88 w u,
      ha, hb]
  obtain ⟨k, l, aux_sym_8910, h_step_2218, h_step_42337⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      aux_sym_43 w u = w (u k / u l) ∧ aux_sym_4 w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [aux_sym_9897, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [aux_sym_9897, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have h_step_11949 : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (aux_sym_8036 l)), ← h_step_42337]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (h_step_1508 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (aux_sym_8036 l))] at hv1
  have h_step_33297 : aux_sym_4 v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => h_step_11949 i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have h_step_23825 : aux_sym_9748 (aux_sym_43 w u) = aux_sym_9748 (v (u k)) - aux_sym_9748 (v (u l)) := by
    rw [h_step_2218, (hT _ (h_step_1508 k l)).1, map_div₀, aux_eq_lem_5544 (aux_sym_1735 (aux_sym_8036 k)) (aux_sym_1735 (aux_sym_8036 l))]
  have h_step_26621 : aux_sym_9748 (aux_sym_43 w u) = 0 ∨ 7 ≤ aux_sym_9748 (aux_sym_43 w u) := by
    have h := h_step_31185 v aux_sym_6589 (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [h_step_23825, ← h_step_33297]
    exact h
  have h_step_23455 : u a / u b ≠ 0 := div_ne_zero (aux_sym_8036 a) (aux_sym_8036 b)
  have aux_sym_5019 : aux_sym_165 D (u a / u b) ≠ 0 := fun h => h_step_53017 (by rw [h, map_zero])
  have h_step_36136 : D (u a / u b) ≠ 0 := fun h => aux_sym_5019 (by simp [aux_sym_165, h])
  have h_step_34168 : aux_sym_165 D (u a / u b) ∈ finsetDef_285 D δ q u :=
    hQ (of_list_lem_37 (List.mem_append_left _ (mem_of_derivation_lem_13 D δ u a b)) aux_sym_5019)
      (by norm_num)
  have h_step_48725 : aux_sym_9748 (w (aux_sym_165 D (u a / u b))) = aux_sym_9748 (v (D (u a / u b))) - aux_sym_9748 (v (u a / u b)) := by
    rw [(hT _ h_step_34168).1, show aux_sym_165 D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      aux_eq_lem_5544 (aux_sym_1735 h_step_36136) (aux_sym_1735 h_step_23455)]
  have hvU : aux_sym_9748 (v (u a / u b)) = aux_sym_9748 (v (u a)) - aux_sym_9748 (v (u b)) := by
    rw [map_div₀, aux_eq_lem_5544 (aux_sym_1735 (aux_sym_8036 a)) (aux_sym_1735 (aux_sym_8036 b))]
  have h_step_48665 : aux_sym_43 w u ≠ 0 := by rw [h_step_2218]; exact h_step_7607 (div_ne_zero (aux_sym_8036 k) (aux_sym_8036 l))
  have h_step_52105 : w (aux_sym_165 D (u a / u b)) ≠ 0 := h_step_53017
  set P := aux_sym_43 w u * (aux_sym_43 w u * w (aux_sym_165 D (u a / u b)) ^ 7) with hP
  have h_step_2925 : aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero h_step_48665 (mul_ne_zero h_step_48665 (pow_ne_zero _ h_step_52105))
  have aux_sym_4682 : aux_sym_9748 P = 2 * aux_sym_9748 (aux_sym_43 w u) + 7 * aux_sym_9748 (w (aux_sym_165 D (u a / u b))) := by
    rw [hP, aux_eq_lem_768 h_step_48665 (mul_ne_zero h_step_48665 (pow_ne_zero _ h_step_52105)),
      aux_eq_lem_768 h_step_48665 (pow_ne_zero _ h_step_52105), aux_eq_lem_5427 h_step_52105]
    push_cast
    ring
  have h_step_2030 : aux_sym_9748 P ≤ 0 := by
    by_cases hN : aux_sym_7087 D w u
    · obtain ⟨hR, hjs, -, -⟩ := h_step_37440.2.2 hN
      rw [h_step_2925] at hR hjs
      have h_step_50798 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u =
          w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u l ^ 3) := by
        unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
        rw [if_pos hN, h_step_42337, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [h_step_50798] at hR hjs
      have aux_sym_6804 : w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply h_step_47087
        rw [hR, h0]
        simp
      have h_step_35628 : aux_sym_8883 D δ u ≠ 0 := by
        intro h0
        apply aux_sym_6804
        simp [h0]
      have aux_sym_7757 : listProdDef_4 14 (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ))
          ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact of_list_lem_19 (of_list_lem_19 (of_list_lem_19 (of_list_lem_19
          (of_list_lem_19 (h_step_22266 0) (h_step_22266 1)) (h_step_22266 2)) (h_step_22266 3))
          (of_list_lem_66 (of_list_lem_37 (List.mem_append_left _ (mem_of_derivation_lem_18 D δ u))
            h_step_35628) 7)) (of_list_lem_66 (h_step_22266 l) 3)
      have aux_sym_10767 : listProdDef_4 11 (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ))
          (u k / u l * (u k / u l * aux_sym_165 D (u a / u b) ^ 7)) :=
        of_list_lem_19 (of_list_lem_45 (h_step_22266 k) (h_step_22266 l)) (of_list_lem_19
          (of_list_lem_45 (h_step_22266 k) (h_step_22266 l)) (of_list_lem_66 (of_list_lem_37
            (List.mem_append_left _ (mem_of_derivation_lem_13 D δ u a b)) aux_sym_5019) 7))
      have hwP : w (u k / u l * (u k / u l * aux_sym_165 D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← h_step_2218]
      have gg := hQ (of_list_lem_45 aux_sym_7757 aux_sym_10767) (by norm_num)
      have hlt : w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * aux_sym_165 D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have aux_sym_1561 := aux_le_lem_5048 (aux_sym_6589.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, aux_eq_lem_5544 aux_sym_6804 hP0] at aux_sym_1561
      have h_step_55195 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u) =
          6 * aux_sym_9748 P + 8 * aux_sym_9748 (w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, aux_eq_lem_768 (pow_ne_zero _ hP0) (pow_ne_zero _ aux_sym_6804),
          aux_eq_lem_5427 hP0, aux_eq_lem_5427 aux_sym_6804]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := h_step_37440.2.1 hN
      rw [h_step_2925] at hR
      rw [hR, aux_eq_lem_5427 hP0] at aux_sym_10493
      omega
  have h_step_14864 := (hD _ h_step_36136).2
  have h_step_49612 : aux_sym_9748 (aux_sym_43 w u) = 0 := by omega
  have hab : aux_sym_9748 (v (u a)) = aux_sym_9748 (v (u b)) := by
    rcases aux_sym_8910 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ h_step_36136).1 (by omega)
  omega

theorem aux_le_lem_6755 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ aux_sym_9748 ((C.S y).w d (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u))) := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, aux_sym_6589, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact le_of_valuation_derivation_lem_198 hB (C.S y) (C.q y d) d hf (C.S y).aux_sym_6643
  · rw [(aux_lt_lem_1040 hG hQ K F D u h_step_49137 h_step_31185 B hB C hz).1 y d]
    have aux_sym_10493 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u h_step_49137 h_step_31185 B hB C).1.2 y).1 d
    have aux_sym_4595 : (C.S y).w d 2 < 1 := by
      rw [AuxNs1941.eq_of_derivation_lem_635]
      exact AuxNs1941.lt_of_derivation_lem_24 (C.S y)
    exact le_of_valuation_derivation_lem_278 hG h_step_49137 h_step_31185 aux_sym_4595 ((C.S y).ap d) (C.frob y d)
      (AuxNs1941.aux_le_lem_8877 hG hQ K F D u h_step_49137 h_step_31185 B hB C y d).1 ((hz y).2 d) aux_sym_10493
      v aux_sym_6589 ht hD hT

theorem eq_zero_of_sum_lem_16 {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem lt_of_derivation_lem_105 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)
    (g : C.V → F)
    (h_step_5968 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ aux_sym_6360 ((C.S y').aux_sym_6643 (g y')) =
      aux_sym_6360 ((C.S y).aux_sym_6643 (g y)) - len * (aux_sym_9748 ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := h_step_5968 y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have aux_sym_7560 := (hl h hT).2.1
  simp only at aux_sym_7560
  rw [h1, h2, (C.S y').size, (C.S y).size] at aux_sym_7560
  exact ⟨len, hlen, aux_sym_7560⟩

theorem le_of_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)
    (g : C.V → F)
    (aux_sym_9899 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ aux_sym_9748 ((C.S y).w d (g y)))
    (h_step_5968 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, aux_sym_6360 ((C.S z).aux_sym_6643 (g z)) ≤ aux_sym_6360 ((C.S y).aux_sym_6643 (g y))) (d : (C.S y).Dir) :
    0 ≤ aux_sym_9748 ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := lt_of_derivation_lem_105 C g h_step_5968 y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (aux_sym_9748 ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (aux_sym_9748 ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact aux_sym_9899 y d he

theorem eq_zero_of_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)
    (g : C.V → F)
    (aux_sym_9899 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ aux_sym_9748 ((C.S y).w d (g y)))
    (h_step_5968 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, aux_sym_6360 ((C.S z).aux_sym_6643 (g z)) ≤ aux_sym_6360 ((C.S y).aux_sym_6643 (g y))) :
    (∀ d, aux_sym_9748 ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      aux_sym_6360 ((C.S y').aux_sym_6643 (g y')) = aux_sym_6360 ((C.S y).aux_sym_6643 (g y)) := by
  have h0 : ∀ d, aux_sym_9748 ((C.S y).w d (g y)) = 0 := fun d =>
    eq_zero_of_sum_lem_16 (fun d => aux_sym_9748 ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (le_of_derivation_lem_11 C g aux_sym_9899 h_step_5968 y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := lt_of_derivation_lem_105 C g h_step_5968 y d y' d' he
  rw [hl, h0 d]
  simp

theorem eq_zero_of_derivation_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (aux_sym_9899 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ aux_sym_9748 ((C.S y).w d (g y)))
    (h_step_5968 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, aux_sym_6360 ((C.S y).aux_sym_6643 (g y)) = aux_sym_6360 ((C.S C.root).aux_sym_6643 (g C.root)) ∧
      ∀ d, aux_sym_9748 ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨aux_sym_3184, h_step_50446⟩ := Finite.exists_max (fun z => aux_sym_6360 ((C.S z).aux_sym_6643 (g z)))
  have aux_sym_5024 : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (aux_sym_6360 ((C.S a).aux_sym_6643 (g a)) = aux_sym_6360 ((C.S aux_sym_3184).aux_sym_6643 (g aux_sym_3184)) ↔
        aux_sym_6360 ((C.S b).aux_sym_6643 (g b)) = aux_sym_6360 ((C.S aux_sym_3184).aux_sym_6643 (g aux_sym_3184))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, aux_sym_6360 ((C.S z).aux_sym_6643 (g z)) ≤ aux_sym_6360 ((C.S a).aux_sym_6643 (g a)) := fun z => ha ▸ h_step_50446 z
      rw [(eq_zero_of_derivation_lem_32 C g aux_sym_9899 h_step_5968 a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, aux_sym_6360 ((C.S z).aux_sym_6643 (g z)) ≤ aux_sym_6360 ((C.S b).aux_sym_6643 (g b)) := fun z => hb ▸ h_step_50446 z
      rw [(eq_zero_of_derivation_lem_32 C g aux_sym_9899 h_step_5968 b hmax).2 d' a d (C.symm _ _ he), hb]
  have aux_sym_5102 : ∀ x, (aux_sym_6360 ((C.S C.root).aux_sym_6643 (g C.root)) = aux_sym_6360 ((C.S aux_sym_3184).aux_sym_6643 (g aux_sym_3184)) ↔
      aux_sym_6360 ((C.S x).aux_sym_6643 (g x)) = aux_sym_6360 ((C.S aux_sym_3184).aux_sym_6643 (g aux_sym_3184))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (aux_sym_5024 _ _ hbc)
  have hr := (aux_sym_5102 aux_sym_3184).mpr rfl
  intro y
  have hy := (aux_sym_5102 y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, aux_sym_6360 ((C.S z).aux_sym_6643 (g z)) ≤ aux_sym_6360 ((C.S y).aux_sym_6643 (g y)) := fun z => hy ▸ h_step_50446 z
  exact (eq_zero_of_derivation_lem_32 C g aux_sym_9899 h_step_5968 y hmax).1

theorem aux_eq_lem_5998 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [aux_sym_6360]
  rfl

theorem aux_eq_lem_5148 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem aux_eq_lem_944 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_6360]; rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_5998 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_5302 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_sym_9748]; rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_5148 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_ne_zero_lem_57 {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (h_step_54353 : aux_sym_9748 X = 0)
    (h_step_14704 : aux_sym_9748 L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ aux_sym_9748 Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → aux_sym_9748 M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((aux_sym_6360 X - 98 * aux_sym_6360 L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with h_step_3570
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have h_step_14613 : aux_sym_6360 Θ = (aux_sym_6360 X - 98 * aux_sym_6360 L) / 28 := by simp [h_step_3570, aux_sym_6360]
  have h_step_13920 : aux_sym_9748 Θ = 0 := by simp [h_step_3570, aux_sym_9748]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → aux_sym_6360 (M ^ 28 * L ^ 98) = 28 * aux_sym_6360 M + 98 * aux_sym_6360 L := fun M hM => by
    rw [aux_eq_lem_5998 (pow_ne_zero _ hM) (pow_ne_zero _ hL), aux_eq_lem_944 hM,
      aux_eq_lem_944 hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, h_step_13920, ?_, fun M hM aux_sym_7333 h_step_30511 => ?_⟩
  · refine aux_eq_lem_7864 _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, h_step_14613]; ring
    · rw [aux_eq_lem_5148 (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), aux_eq_lem_5302 hΘ,
        aux_eq_lem_5302 hL, h_step_13920, h_step_14704, h_step_54353]
      simp
  · apply ValuationDerivationNs19.aux_le_lem_9705 hΘ hM h_step_13920 aux_sym_7333
    have h := ValuationDerivationNs19.aux_le_lem_6427 hX h_step_30511
    rw [hPl M hM] at h
    rw [h_step_14613]
    linarith

theorem aux_ne_zero_lem_931 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → aux_sym_9748 L = 0 → (∀ y, (C.S y).aux_sym_6643 (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (aux_sym_9590 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ aux_sym_9748 Θ = 0 ∧ Θ ≤ (C.S C.root).aux_sym_6643 2 ∧
      ∀ y, aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hx hz L hL h_step_15150 h_step_55136
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u h_step_49137 h_step_31185 B hB C
  obtain ⟨X, h_step_12402⟩ := hQ'.1.1
  have hBA := AuxNs1941.aux_ne_zero_lem_123 hG hQ K F D u h_step_49137 h_step_31185 B hB C x d
  have hX : X ≠ 0 := by rw [← h_step_12402 x]; exact hBA.2
  have h_step_54353 : aux_sym_9748 X = 0 := by
    have hodd : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← h_step_12402 x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, h_step_13920, h_step_24436, aux_sym_2099⟩ := aux_ne_zero_lem_57 hX hL h_step_54353 h_step_15150
  have htwo := AuxNs1941.eq_of_derivation_lem_635 (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have aux_sym_4595 : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (AuxNs1941.aux_le_lem_8877 hG hQ K F D u h_step_49137 h_step_31185 B hB C x d).1
  have hH := (valuation_ne_zero_lem hG K F D u h_step_49137 ((C.S x).w d) ((C.S x).δ d) (C.q x d) aux_sym_4595
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(h_step_55136 x).2 d, hBA.1, h_step_12402 x] at hH
  have hle : X ≤ ((C.S C.root).aux_sym_6643 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [eq_of_derivation_lem_75 u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, h_step_13920, aux_sym_2099 _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).aux_sym_4058 2) hle,
    fun y => ?_⟩
  rw [h_step_12402 y, h_step_24436]

theorem eq_of_valuation_lem_29 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], aux_sym_43 w b = aux_sym_43 w u := by
  have hl := AuxNs1941.le_of_valuation_lem_38 w u
  have hs : aux_sym_43 w (aux_sym_9590 w u) = aux_sym_43 w u := by
    unfold aux_sym_43
    rw [AuxNs1941.eq_of_valuation_lem_287, max_eq_right hl.1, max_eq_right hl.2,
      AuxNs1941.eq_of_valuation_lem_16, AuxNs1941.eq_of_valuation_lem_88]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold aux_sym_43
    rw [AuxNs1941.eq_of_valuation_lem_381]
    show min (max (w (aux_sym_9590 w u 2)) (w (aux_sym_9590 w u 3))) (max (w (aux_sym_9590 w u 0)) (w (aux_sym_9590 w u 1))) /
      aux_sym_4 w (aux_sym_9590 w u) = _
    rw [min_comm]

theorem lt_of_valuation_derivation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (aux_sym_3145 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = aux_sym_4 w b) (hs : w (b 0 + b 1) < aux_sym_4 w b) (hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w b < aux_sym_5167.aux_sym_6426.aux_sym_2 D w b)
    (hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w b = w (b 1 / b 3 * lam D b ^ 7))
    (aux_sym_9572 : ¬ aux_sym_7087 D w b → aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b = (aux_sym_43 w b * aux_sym_5167.aux_sym_6426.aux_sym_2 D w b) ^ 14)
    (aux_sym_10464 : aux_sym_7087 D w b → aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b = (aux_sym_43 w b * aux_sym_5167.aux_sym_6426.aux_sym_2 D w b) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * aux_sym_8883 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have aux_sym_9897 := AuxNs1941.eq_of_valuation_lem_91 w aux_sym_3145 h23 h3
  have h_step_55853 : aux_sym_7087 D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [aux_sym_10464 (h_step_55853.2 hc), aux_sym_9897, hep]
    have h_step_39727 : w (b 0) = w (b 1) := by
      refine le_antisymm aux_sym_3145 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_step_23490 := AuxNs1941.eq_of_valuation_sum_lem_2 w hsum h23 h3 hs
    have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ b = w (b 1 * b 1 * b 3 * b 3 * aux_sym_8883 D δ b ^ 7 * b 3 ^ 3) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
      rw [if_pos (h_step_55853.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_step_39727, h_step_23490]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ aux_sym_7087 D w b := fun h => hc (h_step_55853.1 h)
    rw [aux_sym_9572 hn, aux_sym_9897, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem valuation_le_lem_4 : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), valuationDerivationDef_5 D w δ q u L Θ → w (u 0 + u 1) < aux_sym_4 w u ∧
    ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * aux_sym_8883 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, h_step_34589, aux_sym_8976, -, hnn, h_step_35783, hL, -, h_step_10213, hΘ, -, h_step_8675⟩ := id h
  have aux_sym_8036 := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap h_step_34589 aux_sym_8976 hnn
  have hH := valuation_ne_zero_lem hG K F D u hu w δ q h2 hap h_step_34589 aux_sym_8976 hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap h_step_34589).2.1
  have hle := AuxNs1941.le_of_valuation_lem_364 w u
  have hnA : aux_sym_4 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_8036 0))) (hle 0))
  have hs : w (u 0 + u 1) < aux_sym_4 w u := by
    by_cases hN : aux_sym_7087 D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have aux_sym_9897 := (T.2.1 hN).1
      unfold aux_sym_43 at aux_sym_9897
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at aux_sym_9897
      rcases min_lt_iff.1 aux_sym_9897 with aux_sym_3145 | h23
      · exact lt_of_le_of_lt (w.map_add _ _) aux_sym_3145
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have h_step_33772 : Θ ≤ aux_sym_43 w u := by
    have h_step_13662 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [h_step_10213, h_step_35783] at hR
    have h_step_45654 : Θ ^ 28 ≤ aux_sym_43 w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 h_step_13662)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h_step_45654
  have hl := AuxNs1941.le_of_valuation_lem_38 w u
  have h_step_26621 : ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have h_step_27417 : ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b → w (b 1 / b 3) = aux_sym_43 w u :=
    fun b hb h3 => by
      rw [← AuxNs1941.eq_of_valuation_lem_91 w (h_step_26621 b hb).1 (h_step_26621 b hb).2 h3,
        eq_of_valuation_lem_29 w u b hb]
  have h_step_29010 : ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h_step_35783
    · exact (AuxNs1941.eq_of_valuation_derivation_lem_296 D w _).trans h_step_35783
  have h_step_14704 : w (lam D (aux_sym_9590 w u)) ≠ 0 := h_step_35783 ▸ hL
  refine ⟨hs, fun b aux_sym_4348 h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (h_step_27417 b aux_sym_4348 h3).symm ▸ h_step_33772
  refine ⟨hc1, ?_⟩
  have h_step_31318 := h_step_27417 b aux_sym_4348 h3
  have hlb := h_step_29010 b aux_sym_4348
  have h_step_52674 := h_step_26621 b aux_sym_4348
  have h_step_37067 : b = aux_sym_9590 w u ∨ b = aux_sym_648 (aux_sym_9590 w u) := by simpa using aux_sym_4348
  obtain ⟨σ, h_step_55411, aux_sym_8090, h_step_55948⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < aux_sym_4 w u ∧ aux_sym_5167.aux_sym_6426.aux_sym_6 D w b = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    rcases h_step_37067 with h | h <;> rw [h]
    · exact ⟨_, AuxNs1941.lt_of_valuation_lem_70 w u,
        by rw [AuxNs1941.eq_of_valuation_lem_258]; exact hs,
        AuxNs1941.eq_of_valuation_derivation_lem_231 D w aux_sym_8036⟩
    · have hss : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_9590 w u) := by
        rw [AuxNs1941.lt_of_valuation_lem_70]; exact AuxNs1941.of_derivation_lem_176 hu _
      have e : aux_sym_648 (aux_sym_9590 w u) 0 + aux_sym_648 (aux_sym_9590 w u) 1 = -(aux_sym_9590 w u 0 + aux_sym_9590 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show aux_sym_9590 w u 2 + aux_sym_9590 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), aux_sym_9590 w u = u ∘ π :=
        ⟨_, AuxNs1941.lt_of_valuation_lem_70 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [AuxNs1941.aux_eq_lem_16038, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, AuxNs1941.eq_of_valuation_lem_258]; exact hs
      · rw [AuxNs1941.eq_of_valuation_derivation_lem_10, AuxNs1941.eq_of_valuation_derivation_lem_231 D w aux_sym_8036]
  subst h_step_55411
  have hbs : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) := AuxNs1941.of_derivation_lem_176 hu σ
  have h_step_50715 : AuxNs1402 D w δ q (u ∘ σ) := AuxNs1941.of_valuation_derivation_lem_49 hsy aux_sym_8976 σ
  have hnn' : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) := by
    rw [h_step_55948, AuxNs1941.eq_of_valuation_derivation_lem_352]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_step_34589 h_step_50715 hnn'
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [AuxNs1941.eq_of_valuation_derivation_lem_352, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      h_step_31318, h_step_35783]
  have hr := lt_of_valuation_derivation_lem_45 D w δ hbs.ne hbs.eq h_step_52674.1 h_step_52674.2 h3
    (by rw [AuxNs1941.eq_of_valuation_lem_451]; exact aux_sym_8090) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, h_step_10213, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have h_step_25111 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_step_45654 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_step_45654).1 ?_
    apply mul_right_cancel₀ h_step_25111
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_step_45654).1 ?_
    apply mul_right_cancel₀ h_step_25111
    rw [← hr]

theorem le_of_valuation_lem_77 {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 aux_sym_8971 aux_sym_705 aux_sym_8648 : F}
    {M : Γ} (h : X = E - A1 - A2 - aux_sym_8971 - aux_sym_705 - aux_sym_8648) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w aux_sym_8971 ≤ M) (h4 : w aux_sym_705 ≤ M) (h5 : w aux_sym_8648 ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem aux_le_lem_7846 {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem of_derivation_lem_254 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (aux_sym_7858 : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    aux_sym_1012 D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * aux_sym_4775 D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * aux_sym_165 D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * aux_sym_165 D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * aux_sym_165 D (-a1 / a3) * ((a0 + a1) / a3 * aux_sym_165 D ((a0 + a1) / a3)) +
      aux_sym_165 D (-a1 / a3) * ((a0 + a1) / a3 * aux_sym_165 D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * aux_sym_165 D (-a1 / a3) ^ 2 := by
  subst e0 e1 aux_sym_7858
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold aux_sym_198
  field_simp
  ring

theorem eq_of_derivation_lem_141 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : aux_sym_165 D (-y) = aux_sym_165 D y := by
  unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_426 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : aux_sym_4775 D δ g k = -aux_sym_4775 D δ k g := by
  unfold aux_sym_4775; rw [AuxNs1941.eq_of_derivation_lem_766 D δ g k]; ring

theorem le_of_valuation_derivation_lem_395 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ (g1 * g2) k - aux_sym_4775 D δ g1 k - aux_sym_4775 D δ g2 k) ≤ w (aux_sym_165 D k) := by
  have e : aux_sym_4775 D δ (g1 * g2) k - aux_sym_4775 D δ g1 k - aux_sym_4775 D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold aux_sym_4775; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  calc _ ≤ w 2 * w (aux_sym_165 D k) := AuxNs1941.le_of_valuation_derivation_lem_59 D h h1 h2 hk
    _ = w (aux_sym_165 D k) * w 2 := mul_comm _ _

theorem le_of_valuation_derivation_lem_157 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ k (g1 * g2) - aux_sym_4775 D δ k g1 - aux_sym_4775 D δ k g2) ≤ w (aux_sym_165 D k) := by
  rw [eq_of_derivation_lem_426 D δ k (g1 * g2), eq_of_derivation_lem_426 D δ k g1,
    eq_of_derivation_lem_426 D δ k g2]
  have e : -aux_sym_4775 D δ (g1 * g2) k - -aux_sym_4775 D δ g1 k - -aux_sym_4775 D δ g2 k =
      -(aux_sym_4775 D δ (g1 * g2) k - aux_sym_4775 D δ g1 k - aux_sym_4775 D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact le_of_valuation_derivation_lem_395 D h aux_sym_5848 h1 h2 hk

theorem le_of_valuation_derivation_lem_122 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    (k : F) : w (aux_sym_4775 D δ 1 k) ≤ w (aux_sym_165 D k) := by
  unfold aux_sym_4775
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  calc _ ≤ w 2 * w (aux_sym_165 D k) := AuxNs1941.le_of_valuation_derivation_lem_414 D h k
    _ = w (aux_sym_165 D k) * w 2 := mul_comm _ _

theorem le_of_valuation_derivation_lem_316 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (aux_sym_4775 D δ (-1) k) ≤ w (aux_sym_165 D k) := by
  have h_step_41701 : (2 : F) ≠ 0 := fun h0 => aux_sym_5848 (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [AuxNs1941.eq_zero_of_valuation_lem_39 h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (AuxNs1941.le_of_valuation_lem_116 h)
  have e : aux_sym_4775 D δ (-1) k = -δ (-1) * aux_sym_165 D k / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (aux_sym_165 D k) ≤ w 2 * w (aux_sym_165 D k) := mul_le_mul' wd le_rfl
    _ = w (aux_sym_165 D k) * w 2 := mul_comm _ _

theorem le_of_valuation_derivation_lem_363 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (aux_sym_4775 D δ (-y) k - aux_sym_4775 D δ y k) ≤ w (aux_sym_165 D k) := by
  have a := le_of_valuation_derivation_lem_395 D h aux_sym_5848 (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : aux_sym_4775 D δ (-y) k - aux_sym_4775 D δ y k =
      (aux_sym_4775 D δ (-y) k - aux_sym_4775 D δ (-1) k - aux_sym_4775 D δ y k) + aux_sym_4775 D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (le_of_valuation_derivation_lem_316 D h aux_sym_5848 hk)

theorem le_of_valuation_derivation_lem_362 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ x k + aux_sym_4775 D δ (1 / x) k) ≤ w (aux_sym_165 D k) := by
  have a := le_of_valuation_derivation_lem_395 D h aux_sym_5848 hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : aux_sym_4775 D δ x k + aux_sym_4775 D δ (1 / x) k =
      aux_sym_4775 D δ 1 k - (aux_sym_4775 D δ 1 k - aux_sym_4775 D δ x k - aux_sym_4775 D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (le_of_valuation_derivation_lem_122 D h aux_sym_5848 k) a

theorem of_derivation_lem_221 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * aux_sym_165 D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * aux_sym_165 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, eq_of_derivation_lem_141, AuxNs1941.eq_of_derivation_lem_398 D hs0 h3,
    AuxNs1941.eq_of_derivation_lem_398 D h1 h3, AuxNs1941.eq_of_derivation_lem_398 D h0 h1]
  unfold aux_sym_165
  rw [map_add]
  field_simp
  ring

theorem eq_of_derivation_lem_313 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * aux_sym_165 D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * aux_sym_165 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, eq_of_derivation_lem_141, AuxNs1941.eq_of_derivation_lem_398 D hs0 h1,
    AuxNs1941.eq_of_derivation_lem_398 D h0 h1]
  unfold aux_sym_165
  rw [map_add]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (aux_sym_7138 : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * aux_sym_8883 D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * aux_sym_165 D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (aux_sym_165 D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have h_step_28075 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have aux_sym_4104 : (b 2 + b 3) / b 1 ≠ 0 := by rw [h_step_28075]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have aux_sym_1384 : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [h_step_28075]; field_simp
  have h_step_24347 : b 1 * aux_sym_8883 D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * aux_sym_4775 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold aux_sym_8883; rw [h_step_28075]; field_simp
  have aux_sym_7167 := le_of_valuation_derivation_lem_363 D aux_sym_7138 aux_sym_5848 (one_div_ne_zero hx) aux_sym_4104
  have aux_sym_4350 := le_of_valuation_derivation_lem_362 D aux_sym_7138 aux_sym_5848 hx aux_sym_4104
  have h_step_21671 := le_of_valuation_derivation_lem_157 D aux_sym_7138 aux_sym_5848 (neg_ne_zero.2 hx) aux_sym_4104 hx
  have h_step_23866 := le_of_valuation_derivation_lem_363 D aux_sym_7138 aux_sym_5848 hx hx
  have aux_sym_6294 : aux_sym_4775 D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold aux_sym_4775; rw [AuxNs1941.eq_zero_of_derivation_lem_16]; simp
  rw [aux_sym_6294, sub_zero] at h_step_23866
  have h_step_50224 : aux_sym_4775 D δ (b 1 / b 3) (-(b 1 / b 3)) = -aux_sym_4775 D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    eq_of_derivation_lem_426 D δ _ _
  set M := max (w (aux_sym_165 D ((b 2 + b 3) / b 1))) (w (aux_sym_165 D (b 1 / b 3))) with hM
  have hsum' : w (aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      aux_sym_4775 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [aux_sym_1384, eB]
    have e : aux_sym_4775 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        aux_sym_4775 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (aux_sym_4775 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          aux_sym_4775 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (aux_sym_4775 D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + aux_sym_4775 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (aux_sym_4775 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          aux_sym_4775 D δ (b 1 / b 3) (-(b 1 / b 3)) - aux_sym_4775 D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        aux_sym_4775 D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [h_step_50224]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact aux_sym_7167.trans (le_max_left _ _)
    · exact aux_sym_4350.trans (le_max_left _ _)
    · exact h_step_21671.trans (le_max_right _ _)
    · exact h_step_23866.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * aux_sym_8883 D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        aux_sym_4775 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [h_step_24347]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem aux_le_lem_1480 {L aux_sym_10369 f mu Θ H0 H2 aux_sym_9461 aux_sym_2033 aux_sym_9049 G aux_sym_2312 : Γ} (hL : L ≠ 0) (aux_sym_706 : f ≠ 0)
    (hf1 : f < 1) (hT : aux_sym_10369 < L) (h_step_53620 : mu ≤ 1) (h_step_20609 : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : aux_sym_2033 ≤ max (G ^ 2) (max (aux_sym_10369 ^ 2) ((f * L) ^ 2)))
    (aux_sym_10340 : f * L ^ 2 ≤ max H2 (max aux_sym_2033 (max (aux_sym_10369 ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * aux_sym_10369) (L * aux_sym_10369))))))
    (h_step_48837 : aux_sym_9049 ≤ max (mu * f * L) (mu * aux_sym_10369)) (h_step_35628 : aux_sym_9461 ≤ max ((mu * G) ^ 2) (aux_sym_9049 ^ 2))
    (aux_sym_7350 : L * (mu * aux_sym_10369) ≤ max H0 (max aux_sym_9461 (max (aux_sym_9049 ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * aux_sym_9049)))))
    (aux_sym_3759 : H0 ^ 7 ≤ aux_sym_2312 * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ aux_sym_2312 * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max aux_sym_2312 (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have h_step_29828 : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' h_step_53620
  have h_step_29255 : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have h_step_51067 : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max aux_sym_2312 (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have h_step_42240 : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero h_step_20609 hL2))
  have aux_sym_2577 : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * aux_sym_10369 := by
    have aux_sym_8494 : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 aux_sym_706)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have h_step_26682 : aux_sym_10369 ^ 2 ≤ L * aux_sym_10369 := by
      calc aux_sym_10369 ^ 2 = aux_sym_10369 * aux_sym_10369 := sq aux_sym_10369
        _ ≤ L * aux_sym_10369 := mul_le_mul' hT.le le_rfl
    have h_step_25437 : f * L * aux_sym_10369 ≤ L * aux_sym_10369 := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * aux_sym_10369))) (f ^ 2 * L ^ 2) := by
      refine aux_sym_10340.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_step_26682))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_step_26682))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_step_25437))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h aux_sym_8494) (lt_irrefl _)
  have aux_sym_8847 : aux_sym_10369 ≠ 0 →
      L * (mu * aux_sym_10369) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro aux_sym_4786
    have h_step_25893 : mu * aux_sym_10369 ≠ 0 := mul_ne_zero h_step_20609 aux_sym_4786
    have h_step_10055 : L * (mu * aux_sym_10369) ≠ 0 := mul_ne_zero hL h_step_25893
    have aux_sym_8407 : (mu * aux_sym_10369) ^ 2 < L * (mu * aux_sym_10369) := by
      calc (mu * aux_sym_10369) ^ 2 = (mu * aux_sym_10369) * (mu * aux_sym_10369) := sq _
        _ < (mu * aux_sym_10369) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' h_step_53620) hT) (zero_lt_iff.2 h_step_25893)
        _ = L * (mu * aux_sym_10369) := mul_comm _ _
    have aux_sym_6691 : mu * f * L * (mu * aux_sym_10369) < L * (mu * aux_sym_10369) := by
      calc mu * f * L * (mu * aux_sym_10369) = (mu * f) * (L * (mu * aux_sym_10369)) := by ac_rfl
        _ < 1 * (L * (mu * aux_sym_10369)) := mul_lt_mul_of_pos_right h_step_29255 (zero_lt_iff.2 h_step_10055)
        _ = L * (mu * aux_sym_10369) := one_mul _
    have hW : max ((mu * aux_sym_10369) ^ 2) (mu * f * L * (mu * aux_sym_10369)) < L * (mu * aux_sym_10369) := max_lt aux_sym_8407 aux_sym_6691
    have aux_sym_10582 : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have aux_sym_8522 : aux_sym_9049 ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * aux_sym_10369) ^ 2) := by
      rw [← aux_sym_10582]; exact aux_le_lem_7846 h_step_48837
    have aux_sym_10179 : mu * f * L * aux_sym_9049 ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * aux_sym_10369)) := by
      rcases le_max_iff.1 h_step_48837 with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * aux_sym_9049 ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := aux_sym_10582
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * aux_sym_10369) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * aux_sym_10369) ^ 2) (mu * f * L * (mu * aux_sym_10369))) := by
      refine aux_sym_7350.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine h_step_35628.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine aux_sym_8522.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine aux_sym_8522.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine aux_sym_10179.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases aux_sym_2577 with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ aux_sym_2312 * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (aux_sym_2312 * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le h_step_53620) N2
        _ = aux_sym_2312 * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_step_29828)) (le_max_left _ _)
  · exact h_step_51067 (h_step_42240 h)
  · have h_step_29554 : f * L ≤ aux_sym_10369 := by
      have : (f * L) * L ≤ aux_sym_10369 * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * aux_sym_10369 := h
          _ = aux_sym_10369 * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have aux_sym_4786 : aux_sym_10369 ≠ 0 := fun h0 => by
      rw [h0] at h_step_29554
      exact mul_ne_zero aux_sym_706 hL (le_antisymm h_step_29554 zero_le)
    rcases le_max_iff.1 (aux_sym_8847 aux_sym_4786) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ aux_sym_2312 * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * aux_sym_10369)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * aux_sym_10369 * L := by gcongr
                _ = L * (mu * aux_sym_10369) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ aux_sym_2312 * (L ^ 2) ^ 7 * mu ^ 4 := aux_sym_3759
          _ ≤ aux_sym_2312 * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le h_step_53620)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_step_29828)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine h_step_51067 ?_
        have h3 : aux_sym_10369 * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc aux_sym_10369 * (mu * L) = L * (mu * aux_sym_10369) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have h_step_52567 : aux_sym_10369 ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero h_step_20609 hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (h_step_29554.trans h_step_52567) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * aux_sym_10369) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * aux_sym_10369)) := by gcongr
            _ < 1 * (L * (mu * aux_sym_10369)) := mul_lt_mul_of_pos_right h_step_29255
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero h_step_20609 aux_sym_4786)))
            _ = L * (mu * aux_sym_10369) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem le_of_valuation_derivation_lem_240 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (aux_sym_7138 : aux_sym_49 2 w δ) (frob : AuxStruct248 w δ q) (aux_sym_5848 : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ aux_sym_2312 : Γ} (hL : w (aux_sym_165 D (b 1 / b 3)) = L) (h_step_14704 : L ≠ 0)
    (hT : w (aux_sym_165 D (b 0 / b 1)) < L)
    (h5 : w (b 1 * aux_sym_8883 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (aux_sym_3759 : w (aux_sym_1012 D δ q b) ^ 7 ≤ aux_sym_2312 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (aux_sym_1012 D δ q (aux_sym_648 b)) ^ 7 ≤ aux_sym_2312 * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max aux_sym_2312 (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h_step_39727 : w (b 0) = w (b 1) := eq_of_valuation_lem_322 w hc
  have h_step_28075 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have aux_sym_838 : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have h_step_6199 : w (b 0 / b 1) = 1 := by rw [map_div₀, h_step_39727, div_self p1.ne']
  have h_step_53620 : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ aux_sym_838]; exact h13
  have h_step_20609 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have aux_sym_706 : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have h_step_45774 : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have h_step_17229 : lam D b ≠ 0 := fun h => h_step_14704 (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have h_step_37178 : b 1 * aux_sym_8883 D δ b = b 1 / b 3 * (b 1 * aux_sym_8883 D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have h_step_44077 : b 1 * aux_sym_8883 D δ b = b 1 * aux_sym_8883 D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ h_step_17229]
  have hG : (w (b 1 / b 3) * w (b 1 * aux_sym_8883 D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← h_step_37178, h_step_44077, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (aux_sym_165 D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have h_step_24347 : b 1 * aux_sym_8883 D δ b = (b 0 + b 1) / b 3 * aux_sym_4775 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold aux_sym_8883; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have h_step_23455 : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have h_step_8089 : w ((b 0 + b 1) / b 3) < 1 := by
    rw [h_step_45774]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h_step_53620) hf1
  have h_step_38059 : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact h_step_8089)).trans
      (map_one w)
  have h_step_13992 : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_38059; exact zero_ne_one h_step_38059
  have h_step_19532 : aux_sym_165 D (-b 1 / b 3) = aux_sym_165 D (b 1 / b 3) := by rw [neg_div, eq_of_derivation_lem_141]
  have h_step_49555 : w (aux_sym_165 D (-b 1 / b 3)) = L := by rw [h_step_19532, hL]
  have aux_sym_5432 := of_derivation_lem_254 D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl h_step_23455 hB0 h_step_13992
  have aux_sym_5242 := of_derivation_lem_221 D hb hs0
  have aux_sym_2439 : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      h_step_23455)))]
    exact frob.bound _
  have h_step_48837 : w ((b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (aux_sym_165 D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * aux_sym_165 D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * aux_sym_165 D (b 0 / b 1)) := by rw [← aux_sym_5242]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, h_step_45774, h_step_49555]
    · rw [map_mul, map_mul, h_step_6199, one_mul]
  have h_step_35628 : w ((b 0 + b 1) / b 3 * aux_sym_4775 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * aux_sym_8883 D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine aux_le_lem_7846 ?_
    have j := le_of_valuation_derivation_lem_363 D aux_sym_7138 aux_sym_5848 (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * aux_sym_4775 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * aux_sym_8883 D δ b + (b 0 + b 1) / b 3 * (aux_sym_4775 D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          aux_sym_4775 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [h_step_24347, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← h_step_37178]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have aux_sym_7350 : L * (w (b 1 / b 3) * w (aux_sym_165 D (b 0 / b 1))) ≤
      max (w (aux_sym_1012 D δ q b))
        (max (w ((b 0 + b 1) / b 3 * aux_sym_4775 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (aux_sym_165 D (b 0 / b 1))) =
        w (aux_sym_165 D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * aux_sym_165 D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, h_step_6199, one_mul, h_step_49555]
    rw [hX]
    refine le_of_valuation_lem_77 w (E := aux_sym_1012 D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * aux_sym_4775 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3)) ^ 2)
      (aux_sym_8971 := q ((b 0 + b 1) / b 3) * aux_sym_165 D (-b 1 / b 3) ^ 2)
      (aux_sym_705 := (b 0 + b 1) / b 3 * aux_sym_165 D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3)))
      (aux_sym_8648 := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [aux_sym_5432, ← aux_sym_5242]; ring
    · rw [map_mul, map_pow, h_step_38059, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * aux_sym_165 D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' aux_sym_2439 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_step_49555]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [h_step_45774]
    · rw [map_mul w ((b 0 + b 1) / b 3 * aux_sym_165 D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (aux_sym_165 D (-b 1 / b 3)), h_step_45774, h_step_49555]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have aux_sym_4104 : (b 2 + b 3) / b 1 ≠ 0 := by rw [h_step_28075]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have aux_sym_3777 : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have h_step_6750 : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [h_step_28075, neg_div, Valuation.map_neg]
  have h_step_11220 : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, h_step_6750]; exact hf1)).trans
      (map_one w)
  have h_step_21736 : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_11220; exact zero_ne_one h_step_11220
  have h_step_26545 : aux_sym_165 D (-b 3 / b 1) = -aux_sym_165 D (b 1 / b 3) := by
    rw [neg_div, eq_of_derivation_lem_141, AuxNs1941.eq_of_derivation_lem_398 D h3 h1,
      AuxNs1941.eq_of_derivation_lem_398 D h1 h3]
    ring
  have h_step_30208 : w (aux_sym_165 D (-b 3 / b 1)) = L := by rw [h_step_26545, Valuation.map_neg, hL]
  have E2 := of_derivation_lem_254 D δ q (aux_sym_648 b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl aux_sym_3777
    aux_sym_4104 h_step_21736
  have aux_sym_4295 := eq_of_derivation_lem_313 D hb hs0 hsum
  have h_step_37719 : w ((b 2 + b 3) / b 1 * aux_sym_165 D ((b 2 + b 3) / b 1)) = w (aux_sym_165 D (b 0 / b 1)) := by
    rw [aux_sym_4295, Valuation.map_neg, map_mul, h_step_6199, one_mul]
  have aux_sym_5010 : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      aux_sym_3777)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * aux_sym_8883 D δ b / (b 1 / b 3)) ^ 2)
        (max (w (aux_sym_165 D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := le_of_valuation_derivation_lem_162 D aux_sym_7138 aux_sym_5848 hb hs0 hsum
    rw [h_step_37719, h_step_6750, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * aux_sym_8883 D δ b / (b 1 / b 3)))
          (max (w (aux_sym_165 D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * aux_sym_8883 D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * aux_sym_8883 D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (aux_le_lem_7846 j').trans (max_le_max le_rfl (aux_le_lem_7846 le_rfl))
  have aux_sym_10340 : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (aux_sym_1012 D δ q (aux_sym_648 b))) (max (w ((b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (aux_sym_165 D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (aux_sym_165 D (b 0 / b 1)))
            (L * w (aux_sym_165 D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * aux_sym_165 D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, h_step_6750, h_step_30208]
    rw [hX]
    refine le_of_valuation_lem_77 w (E := aux_sym_1012 D δ q (aux_sym_648 b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * aux_sym_4775 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * aux_sym_165 D ((b 2 + b 3) / b 1)) ^ 2)
      (aux_sym_8971 := q ((b 2 + b 3) / b 1) * aux_sym_165 D (-b 3 / b 1) ^ 2)
      (aux_sym_705 := (b 2 + b 3) / b 1 * aux_sym_165 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * aux_sym_165 D ((b 2 + b 3) / b 1)))
      (aux_sym_8648 := aux_sym_165 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * aux_sym_165 D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, h_step_11220, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, h_step_37719]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (aux_sym_165 D (b 0 / b 1)) ^ 2 := mul_le_mul' aux_sym_5010 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_step_30208]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [h_step_6750]
    · rw [map_mul w ((b 2 + b 3) / b 1 * aux_sym_165 D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (aux_sym_165 D (-b 3 / b 1)), h_step_6750, h_step_30208, h_step_37719]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, h_step_30208, h_step_37719]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [h_step_45774]
  exact aux_le_lem_1480 h_step_14704 aux_sym_706 hf1 hT h_step_53620 h_step_20609 hG hJ2 aux_sym_10340 h_step_48837 h_step_35628 aux_sym_7350 aux_sym_3759 N2

theorem valuation_le_lem_2 : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), valuationDerivationDef_5 D w δ q u L Θ → ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := valuation_le_lem_4 hG K F D u hu w δ q L Θ h
  obtain ⟨h2, aux_sym_7138, frob, low, h_step_13830, hnn, h_step_55136, h_step_14704, -, h_step_10213, -, -, -⟩ := h
  have aux_sym_4544 := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), aux_sym_9590 w u = u ∘ π :=
    ⟨_, AuxNs1941.lt_of_valuation_lem_70 w u⟩
  have hsn : ∀ i, aux_sym_9590 w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have aux_sym_8119 := AuxNs1941.le_of_valuation_lem_38 w u
  have hac : aux_sym_648 (aux_sym_9590 w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [AuxNs1941.aux_eq_lem_16038, hs, Perm.coe_mul]; rfl
  have aux_sym_9233 : aux_sym_648 (aux_sym_648 (aux_sym_9590 w u)) = aux_sym_9590 w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', h_step_55411, h_step_49130, aux_sym_3145, h23, aux_sym_6910, h_step_55948⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      aux_sym_648 b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w b = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, aux_sym_8119.1, aux_sym_8119.2, h_step_55136, AuxNs1941.eq_of_valuation_derivation_lem_231 D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [aux_sym_9233, hs], aux_sym_8119.2, aux_sym_8119.1, ?_, ?_⟩
      · rw [AuxNs1941.eq_of_derivation_lem_446 D hsn, Valuation.map_neg, h_step_55136]
      · rw [AuxNs1941.eq_of_valuation_derivation_lem_10, AuxNs1941.eq_of_valuation_derivation_lem_231 D w hu.ne]
  have h_step_43592 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D b := by rw [h_step_55411]; exact AuxNs1941.of_derivation_lem_176 hu σ
  have h_step_8747 : ∀ i, b i ≠ 0 := h_step_43592.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := h_step_43592.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact AuxNs1941.le_of_valuation_lem_364 w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at aux_sym_4544
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← aux_sym_4544, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le aux_sym_3145 le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at aux_sym_4544
  have aux_sym_3389 := h_step_8747 0; have aux_sym_8407 := h_step_8747 1; have aux_sym_6691 := h_step_8747 2; have aux_sym_5404 := h_step_8747 3
  have h_step_41701 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_41701
  have hs0 : b 0 + b 1 ≠ 0 := h_step_43592.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 aux_sym_7138 frob).2.1
  have h_step_52020 : AuxNs1402 D w δ q b := by rw [h_step_55411]; exact AuxNs1941.of_valuation_derivation_lem_49 hR low σ
  have h_step_48778 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w b = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
    rw [h_step_55411]; exact AuxNs1941.eq_of_valuation_derivation_lem_352 D w u σ
  have h_step_40967 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_648 b) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
    rw [h_step_49130]; exact AuxNs1941.eq_of_valuation_derivation_lem_352 D w u σ'
  have aux_sym_6823 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w b < aux_sym_5167.aux_sym_6426.aux_sym_2 D w b := by rw [h_step_55948, h_step_48778]; exact hnn
  have h_step_39727 : w (b 0) = w (b 1) := eq_of_valuation_lem_322 w hc
  have h_step_6199 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_step_39727, div_self ((Valuation.ne_zero_iff w).2 aux_sym_8407)]
  have h_step_50930 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_step_39727, div_self ((Valuation.ne_zero_iff w).2 aux_sym_8407)]
  have h_step_53620 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 aux_sym_5404)]; exact h13
  have aux_sym_8090 : aux_sym_9590 w b = b := by
    unfold aux_sym_9590; simp [not_lt.2 aux_sym_3145, not_lt.2 h23]
  have hT : w (aux_sym_165 D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b h_step_43592 w δ q h2 aux_sym_7138 frob h_step_52020 aux_sym_6823).1
    have hH := (valuation_ne_zero_lem hG K F D b h_step_43592 w δ q h2 aux_sym_7138 frob h_step_52020 aux_sym_6823).2.2.1
    rw [hH, aux_sym_8090, aux_sym_6910, AuxNs1941.eq_of_valuation_lem_91 w aux_sym_3145 h23 h3] at hTi
    have hpp : aux_sym_5167.aux_sym_6426.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * aux_sym_165 D (b 0 / b 1) ^ 7) := by
      unfold aux_sym_5167.aux_sym_6426.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : aux_sym_5167.aux_sym_6426.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, h_step_6199, one_mul] at hlt
    by_contra aux_sym_1561
    rw [not_lt] at aux_sym_1561
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (aux_sym_165 D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (aux_sym_165 D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have h_step_28075 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have h_step_23490 : w (b 2) = w (b 3) := eq_of_valuation_lem_322 w (a := b 2) (b := b 3)
    (by rw [h_step_28075, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have h_step_52906 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, h_step_23490, div_self ((Valuation.ne_zero_iff w).2 aux_sym_5404)]
  have h_step_42877 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h_step_23490, div_self ((Valuation.ne_zero_iff w).2 aux_sym_5404)]
  have aux_sym_5040 : aux_sym_7087 D w b := ⟨aux_sym_6823, hc, lt_of_lt_of_le hc h13⟩
  have h_step_42038 : aux_sym_7087 D w (aux_sym_648 b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [AuxNs1941.eq_of_valuation_derivation_lem_10, h_step_40967, h_step_55948]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [h_step_28075, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [h_step_28075, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_step_10213]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have aux_sym_1489 : w ((∏ i, b i) ^ 2 * (aux_sym_1012 D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_step_13830 σ (aux_sym_1012 D δ q b / b 0)
    rw [← h_step_55411, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (aux_sym_1012 D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨aux_sym_5040, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have aux_sym_5670 : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (aux_sym_1012 D δ q (aux_sym_648 b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_step_13830 σ' (aux_sym_1012 D δ q (aux_sym_648 b) / aux_sym_648 b 0)
    rw [← h_step_49130, hK] at n
    have n' := n (Or.inl ⟨h_step_42038, rfl⟩)
    have hp : (∏ i, aux_sym_648 b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold aux_sym_344 at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have aux_sym_3759 : w (aux_sym_1012 D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have aux_sym_7699 : aux_sym_1012 D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (aux_sym_1012 D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w aux_sym_7699
    simp only [map_mul, map_pow, h_step_50930, h_step_52906, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' aux_sym_1489 le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (aux_sym_1012 D δ q (aux_sym_648 b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have aux_sym_7699 : (b 1 / b 3) ^ 4 * aux_sym_1012 D δ q (aux_sym_648 b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (aux_sym_1012 D δ q (aux_sym_648 b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w aux_sym_7699
    simp only [map_mul, map_pow, h_step_6199, h_step_42877, one_pow, mul_one] at this
    rw [this]; exact aux_sym_5670
  exact le_of_valuation_derivation_lem_240 D aux_sym_7138 frob aux_sym_5848 h_step_8747 hsum hs0 h13 hc aux_sym_6910 h_step_14704 hT aux_sym_4544 aux_sym_3759 N2

theorem le_of_valuation_lem_43 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((aux_sym_9590 w v 0 = v 0 ∧ aux_sym_9590 w v 1 = v 1) ∨ (aux_sym_9590 w v 0 = v 1 ∧ aux_sym_9590 w v 1 = v 0)) ∧
    ((aux_sym_9590 w v 2 = v 2 ∧ aux_sym_9590 w v 3 = v 3) ∨ (aux_sym_9590 w v 2 = v 3 ∧ aux_sym_9590 w v 3 = v 2)) ∧
    w (aux_sym_9590 w v 0) ≤ w (aux_sym_9590 w v 1) ∧ w (aux_sym_9590 w v 2) ≤ w (aux_sym_9590 w v 3) := by
  unfold aux_sym_9590
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem le_of_valuation_derivation_lem_317 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (aux_sym_3145 : w (s 0) ≤ w (s 1)) (aux_sym_8036 : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (aux_sym_165 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * aux_sym_6470 D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (aux_sym_8036 1)
  have h_step_14704 : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ aux_sym_3145 zero_le'
  have ht : w (aux_sym_6470 D s) ≤ w (s 1 / s 3) := by
    unfold aux_sym_6470; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (aux_sym_6470 D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem of_derivation_lem_123 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact aux_sym_6589.eq
  ne i := aux_sym_6589.ne (σ i)
  off i j hij := aux_sym_6589.off (σ i) (σ j) (fun h => hij (σ.injective h))
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := aux_sym_6589.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_lem_48 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (v ∘ σ) = aux_sym_4 w v := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_derivation_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  unfold aux_sym_165
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem eq_of_valuation_derivation_lem_299 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, eq_of_derivation_lem_212, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem eq_of_valuation_derivation_lem_254 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [eq_of_valuation_lem_48]
  rfl

theorem eq_of_valuation_derivation_lem_134 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (v ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w v := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  simp only [eq_of_valuation_derivation_lem_254]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem eq_zero_of_valuation_lem_12 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), aux_sym_9590 w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold aux_sym_9590
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem eq_of_derivation_lem_251 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x * y) = aux_sym_165 D x + aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_177 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * aux_sym_165 D x = D x := by
  unfold aux_sym_165
  exact mul_div_cancel₀ _ hx

theorem le_of_valuation_derivation_lem_226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s)
    (h23 : w (s 2) = w (s 3)) :
    w (aux_sym_165 D (s 0 / s 3)) ≤ max (w (aux_sym_165 D (s 0 / s 1))) (w (aux_sym_165 D (s 1 / s 3))) ∧
    w (aux_sym_165 D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 3)))
      (w (s 1 / s 3) * w (aux_sym_165 D (s 1 / s 3))) := by
  have h0 := h_step_2799.ne 0
  have h1 := h_step_2799.ne 1
  have h3 := h_step_2799.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have aux_sym_989 : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, eq_of_derivation_lem_251 D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := h_step_2799.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have h_step_26305 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self h_step_26305]
    have h_step_3241 : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : aux_sym_165 D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, h_step_3241, Valuation.map_neg,
      ← eq_of_derivation_lem_177 D ha0, ← eq_of_derivation_lem_177 D aux_sym_989]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem eq_of_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem aux_le_lem_2480 {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem aux_le_lem_10254 {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem le_of_valuation_derivation_lem_267 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1) (aux_sym_3145 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s) :
    aux_sym_43 w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (aux_sym_165 D (s 0 / s 1)) ^ 7 ∧
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 1)) ^ 7) :=
      by
  have aux_sym_8036 := h_step_2799.ne
  have hle : ∀ i, w (s i) ≤ aux_sym_4 w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < aux_sym_4 w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (aux_sym_8036 3)
  have aux_sym_6804 : aux_sym_4 w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / aux_sym_4 w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, aux_sym_165 D (s i / s j) = aux_sym_165 D (s i) - aux_sym_165 D (s j) := fun i j =>
    eq_of_derivation_lem_7 D (aux_sym_8036 i) (aux_sym_8036 j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (aux_sym_165 D (s i) - aux_sym_165 D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have aux_sym_4352 : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self aux_sym_6804]
  have h_step_19514 : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self aux_sym_6804]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have h_step_13030 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' aux_sym_3145 le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans h_step_13030 hμ
  have aux_sym_9897 : aux_sym_43 w s = w (s 1 / s 3) := by
    unfold aux_sym_43
    rw [max_eq_right aux_sym_3145, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨aux_sym_9897, ?_, ?_, ?_⟩
  · rw [hpp, h_step_19514, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := le_of_valuation_derivation_lem_226 D w s h_step_2799 (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with h_step_15877
    set μ := w (s 1 / s 3) with h_step_44800
    set T := w (aux_sym_165 D (s 0) - aux_sym_165 D (s 1)) with h_step_53689
    set L := w (aux_sym_165 D (s 1) - aux_sym_165 D (s 3)) with h_step_47527
    set P := w (aux_sym_165 D (s 0) - aux_sym_165 D (s 3)) with h_step_45036
    set C := w (aux_sym_165 D (s 2) - aux_sym_165 D (s 3)) with h_step_29206
    have aux_sym_6910 : w (lam D s) = L := by unfold lam; rw [hom]
    have aux_sym_4786 : w (aux_sym_165 D (s 0 / s 1)) = T := by rw [hom]
    rw [aux_sym_6910, aux_sym_4786]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' h_step_13030 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' h_step_13030 h) (le_max_right _ _)
    have h_step_51275 : α * T ≤ T := mul_le_of_le_one_left' hα
    have h_step_15917 : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have h_step_46116 : C ≤ max T L := le_trans hC' (max_le_max h_step_51275 h_step_15917)
    have h_step_32407 : w (aux_sym_165 D (s 0) - aux_sym_165 D (s 2)) ≤ max T L := by
      have : aux_sym_165 D (s 0) - aux_sym_165 D (s 2) = (aux_sym_165 D (s 0) - aux_sym_165 D (s 3)) - (aux_sym_165 D (s 2) - aux_sym_165 D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP h_step_46116)
    have h12 : w (aux_sym_165 D (s 1) - aux_sym_165 D (s 2)) ≤ max L (α * T) := by
      have : aux_sym_165 D (s 1) - aux_sym_165 D (s 2) = (aux_sym_165 D (s 1) - aux_sym_165 D (s 3)) - (aux_sym_165 D (s 2) - aux_sym_165 D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans h_step_15917 (le_max_left _ _))
    have aux_sym_4933 : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have h_step_41911 : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have h_step_50245 : α * 1 * w (aux_sym_165 D (s 0) - aux_sym_165 D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ h_step_32407
    have aux_sym_6889 : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have aux_sym_2387 : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (aux_le_lem_2480 hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (aux_le_lem_10254 hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (aux_le_lem_10254 hμ) le_rfl) (le_max_left _ _)
    have aux_sym_10300 : μ * 1 * w (aux_sym_165 D (s 1) - aux_sym_165 D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (aux_le_lem_2480 h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (aux_le_lem_10254 hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have aux_sym_3078 : pp D w s 0 1 ≤ B := by rw [hpp]; exact aux_sym_4933
    have h_step_17267 : pp D w s 0 2 ≤ B := by rw [hpp, aux_sym_4352]; exact h_step_50245
    have aux_sym_1061 : pp D w s 0 3 ≤ B := by rw [hpp, h_step_19514]; exact h_step_41911
    have aux_sym_10698 : pp D w s 1 2 ≤ B := by rw [hpp, aux_sym_4352]; exact aux_sym_10300
    have h_step_11777 : pp D w s 1 3 ≤ B := by rw [hpp, h_step_19514]; exact aux_sym_6889
    have h_step_53994 : pp D w s 2 3 ≤ B := by rw [hpp, aux_sym_4352, h_step_19514]; exact aux_sym_2387
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact aux_sym_3078 | exact h_step_17267 | exact aux_sym_1061 | exact aux_sym_10698 | exact h_step_11777 | exact h_step_53994
      | (rw [hsym]; first | exact aux_sym_3078 | exact h_step_17267 | exact aux_sym_1061 | exact aux_sym_10698 | exact h_step_11777 | exact h_step_53994)

theorem le_of_valuation_derivation_lem_52 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1) (aux_sym_3145 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w s < aux_sym_43 w s ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ aux_sym_43 w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (aux_sym_165 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨aux_sym_9897, h13, h_step_44633, hep⟩ :=
    le_of_valuation_derivation_lem_267 D w s h_step_2799 h2 aux_sym_3145 h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < aux_sym_4 w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (h_step_2799.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_step_9296 : μ * w (lam D s) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w s := by
    rw [← h13]; unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have h_step_21668 : w (s 0 / s 3) * μ * w (aux_sym_165 D (s 0 / s 1)) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w s := by
    rw [← h_step_44633]; unfold aux_sym_5167.aux_sym_6426.aux_sym_6; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have h_step_14180 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w s ≤ w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : aux_sym_43 w s ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w s := by
      rw [aux_sym_9897]
      calc μ ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s = μ * (μ * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) := mul_le_mul_left hμ1 _
        _ = μ * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 1)) ^ 7) := mul_le_mul_right               h_step_14180 _
        _ = w (s 0 / s 3) * μ * w (aux_sym_165 D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w s := h_step_21668
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) h_step_9296, aux_sym_9897, hab⟩

theorem le_of_valuation_derivation_lem_81 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1)
    (aux_sym_3145 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < aux_sym_4 w s)
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (h_step_42453 : ¬ aux_sym_7087 D w s) (hz : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ s)
    (h_step_10213 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s = (aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) ^ 14) (aux_sym_9897 : aux_sym_43 w s = w (s 1 / s 3))
    (hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have aux_sym_8036 := h_step_2799.ne
  have aux_sym_1930 : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (aux_sym_8036 i)
  have hA : aux_sym_4 w s ≠ 0 := by rw [← h3s]; exact aux_sym_1930 3
  have h_step_51935 : 0 < aux_sym_4 w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (aux_sym_1930 1) (aux_sym_1930 3)
  have h_step_54353 : aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s ≠ 0 := by
    rw [aux_sym_9897, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ s ^ 8 ≤
      (aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) ^ 6 * (aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) ^ 8 := by
    rw [← pow_add, ← h_step_10213, hz]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_53127 := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 h_step_54353))).1 hz'
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ s ≤ aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h_step_53127
  have h0 : w (s 0) ≠ aux_sym_4 w s :=
    ne_of_lt (lt_of_le_of_lt aux_sym_3145 h1)
  have e0 : aux_sym_648 s 0 = s 2 := rfl
  have e1 : aux_sym_648 s 1 = s 3 := rfl
  have e2 : aux_sym_648 s 2 = s 0 := rfl
  have aux_sym_7858 : aux_sym_648 s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ aux_sym_4 w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : aux_sym_4 w (aux_sym_648 s) = aux_sym_4 w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w aux_sym_7858).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (aux_sym_648 s i)) (Finset.mem_univ 1)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6248 at hjs
  rw [if_neg h_step_42453, if_neg h0] at hjs
  unfold aux_sym_7353 at hjs
  rw [hnA, aux_sym_9897, hep, Fin.prod_univ_four, e0, e1, e2, aux_sym_7858] at hjs
  have h4 : aux_sym_4 w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := aux_sym_8036 2
    have := aux_sym_8036 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem le_of_valuation_lem_245 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem eq_zero_of_valuation_lem_23 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨aux_sym_1264, hmul⟩ := le_of_valuation_lem_245 hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := aux_sym_1264 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem le_of_valuation_lem_109 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := eq_zero_of_valuation_lem_23 hap
  have hY := (le_of_valuation_lem_245 hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem le_of_valuation_lem_259 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := eq_zero_of_valuation_lem_23 hap
  have hY := (le_of_valuation_lem_245 hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem le_of_valuation_lem_5 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (le_of_valuation_lem_245 hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem eq_of_derivation_lem_254 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (a * b) = aux_sym_165 D a + aux_sym_165 D b := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_367 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    aux_sym_165 D (-g) = aux_sym_165 D g ∧ aux_sym_165 D (1 / g) = -aux_sym_165 D g := by
  refine ⟨by unfold aux_sym_165; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := eq_of_derivation_lem_254 D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : aux_sym_165 D 1 = 0 := by unfold aux_sym_165; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem eq_of_derivation_lem_409 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * aux_sym_165 D b - δ b / b * aux_sym_165 D a := by
  unfold symbol aux_sym_165
  ring


theorem le_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (-g) (-h) + aux_sym_4775 D δ (1 / g) (h / g)) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) ∧
    w (aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h) := by
  have aux_sym_2075 : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have h_step_12338 : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, aux_sym_2961⟩ := le_of_valuation_lem_109 hap hg
  obtain ⟨e2, aux_sym_5187, aux_sym_7560⟩ := le_of_valuation_lem_109 hap hh
  obtain ⟨aux_sym_7858, h_step_9279, h_step_27671⟩ := le_of_valuation_lem_259 hap hg
  obtain ⟨aux_sym_6595, h_step_18935, h_step_20083⟩ := le_of_valuation_lem_5 hap hh (one_div_ne_zero hg)
  obtain ⟨h_step_6791, h_step_8059⟩ := eq_of_derivation_lem_367 D hg
  obtain ⟨h_step_38745, -⟩ := eq_of_derivation_lem_367 D hh
  have h_step_30324 := eq_of_derivation_lem_254 D hh (one_div_ne_zero hg)
  have h_step_56129 : w (aux_sym_165 D g) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := le_max_left _ _
  have h_step_13490 : w (aux_sym_165 D h) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := le_max_right _ _
  constructor
  · unfold aux_sym_4775
    rw [← add_div]
    apply aux_sym_2075
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * aux_sym_165 D h - e2 * aux_sym_165 D g + aux_sym_7858 * aux_sym_165 D h + aux_sym_6595 * aux_sym_165 D g := by
      rw [div_eq_mul_one_div h g, eq_of_derivation_lem_409, eq_of_derivation_lem_409,
        aux_sym_2961, aux_sym_7560, h_step_20083, h_step_27671, h_step_30324, h_step_8059, h_step_6791, h_step_38745]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact h_step_12338 _ _ _ he1 h_step_13490
    · exact h_step_12338 _ _ _ aux_sym_5187 h_step_56129
    · exact h_step_12338 _ _ _ h_step_9279 h_step_13490
    · exact h_step_12338 _ _ _ h_step_18935 h_step_56129
  · unfold aux_sym_4775
    rw [← sub_div]
    apply aux_sym_2075
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * aux_sym_165 D h := by
      rw [eq_of_derivation_lem_409, eq_of_derivation_lem_409, aux_sym_2961, h_step_6791]
      ring
    rw [key]
    exact h_step_12338 _ _ _ he1 le_rfl

theorem aux_lt_lem_413 {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem aux_lt_lem_920 {α μ L T J x : Γ} (h_step_13030 : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (aux_sym_5952 : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have h_step_14704 : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt h_step_13030 hμ
  have h_step_8430 : α * L < T := lt_of_le_of_lt (mul_le_mul_left h_step_13030 L) hT
  have aux_sym_4786 : 0 < T := lt_of_le_of_lt zero_le hT
  have aux_sym_10160 : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right h_step_8430 h_step_14704
      _ = L * T := mul_comm _ _
  have h_step_14040 : α * T ^ 2 < L * T := by
    have h_step_51275 : α * T < L := by
      apply aux_lt_lem_413
      have aux_sym_10106 : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos h_step_14704 7) aux_sym_10106
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right h_step_51275 aux_sym_4786
  have h_step_15598 : α * J ^ 2 < L * T := by
    apply aux_lt_lem_413
    have h_step_15917 : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h_step_13030 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le aux_sym_5952 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right h_step_15917 (pow_pos h_step_14704 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h h_step_15598
  · exact mono _ h h_step_14040
  · exact mono _ h aux_sym_10160


theorem lt_of_valuation_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q)
    (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1) (aux_sym_3145 : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < aux_sym_4 w s)
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (aux_sym_165 D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (aux_sym_5952 : w (s 0 / s 3) * w (aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * aux_sym_260 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (aux_sym_165 D (s 0 / s 1)) := by
  have aux_sym_8036 := h_step_2799.ne
  set a := s 0 / s 3 with h_step_6211
  set b := s 1 / s 3 with h_step_42297
  have ha0 : a ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3)
  have aux_sym_989 : b ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have aux_sym_6910 : lam D s = aux_sym_165 D b := rfl
  have hom : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := fun x => by
    unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]
  have aux_sym_4336 : aux_sym_260 D δ q (s ∘ swap 0 2) = aux_sym_198 D δ q (-b) (-a) := by
    unfold aux_sym_260
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, h_step_6211, h_step_42297]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (aux_sym_8036 3)
  have h_step_13030 : w a ≤ w b := by
    rw [h_step_6211, h_step_42297, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left aux_sym_3145 _
  have hμ : w b < 1 := by
    rw [h_step_42297, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have h_step_41466 : 0 < w (aux_sym_165 D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact h_step_41466.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [aux_sym_6910] at hL hT hB aux_sym_5952 ⊢
  have hsq := fun x => @aux_lt_lem_920 (w a) (w b) (w (aux_sym_165 D b)) (w (aux_sym_165 D (s 0 / s 1)))
    (w (aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1))) x h_step_13030 hμ hL hT hB aux_sym_5952
  have h_step_25904 : w (aux_sym_165 D a) ≤ w (aux_sym_165 D (s 0 / s 1)) ∨ w (aux_sym_165 D a) ≤ w (aux_sym_165 D b) :=
    le_max_iff.1 (le_of_valuation_derivation_lem_226 D w s h_step_2799 (h2s.trans h3s.symm)).1
  have hJ' : w (aux_sym_4775 D δ (-b) (-a)) ≤ w (aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (aux_sym_4775 D δ (-b) (-a)) ≤ w (aux_sym_165 D (s 0 / s 1)) ∨ w (aux_sym_4775 D δ (-b) (-a)) ≤ w (aux_sym_165 D b) := by
    obtain ⟨hF, -⟩ := le_of_valuation_derivation_lem_7 D w δ hap b a aux_sym_989 ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [h_step_42297, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [h_step_6211, h_step_42297]; field_simp [aux_sym_8036 1, aux_sym_8036 3]
    rw [e1, e2] at hF
    have hs : aux_sym_4775 D δ (-b) (-a) = (aux_sym_4775 D δ (-b) (-a) + aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1)) -
        aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (aux_sym_4775 D δ (-b) (-a)) ≤ max (w (aux_sym_4775 D δ (-b) (-a) + aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1)))
        (w (aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (aux_sym_4775 D δ (-b) (-a)) = w ((aux_sym_4775 D δ (-b) (-a) + aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1)) -
            aux_sym_4775 D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases h_step_25904 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [aux_sym_4336]
  unfold aux_sym_198
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (h_step_25904.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases h_step_25904 with h | h
    · calc w a * (w (aux_sym_165 D b) * w (aux_sym_165 D a)) ≤ w a * (w (aux_sym_165 D b) * w (aux_sym_165 D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (aux_sym_165 D b) * w (aux_sym_165 D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) h_step_41466) (lt_of_le_of_lt h_step_13030 hμ)
    · calc w a * (w (aux_sym_165 D b) * w (aux_sym_165 D a)) ≤ w a * w (aux_sym_165 D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (aux_sym_165 D b) * w (aux_sym_165 D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem of_valuation_derivation_lem_83 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s)
    (h2 : w 2 < 1) (aux_sym_3145 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < aux_sym_4 w s)
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (aux_sym_165 D (s 0 / s 1)))
    (h_step_41736 : w (s 0 / s 3 * aux_sym_260 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (aux_sym_165 D (s 0 / s 1))) :
    w (s 0 * aux_sym_260 D δ q (s ∘ swap 0 2) / s 2 ^ 2 + aux_sym_165 D (s 1 / s 3) * aux_sym_9676 D s / s 2) =
      w (lam D s * aux_sym_165 D (s 0 / s 1) / s 2) := by
  have aux_sym_8036 := h_step_2799.ne
  have hN : aux_sym_4 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (aux_sym_8036 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have h_step_13030 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right aux_sym_3145 zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt h_step_13030 hμ
  have h_step_18917 : 0 < w (aux_sym_165 D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, aux_sym_4104⟩ := le_of_valuation_derivation_lem_226 D w s h_step_2799 (h2s.trans h3s.symm)
  have h_step_51275 : w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 3)) < w (aux_sym_165 D (s 0 / s 1)) := by
    rcases max_choice (w (aux_sym_165 D (s 0 / s 1))) (w (aux_sym_165 D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left h_step_18917 hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (aux_sym_165 D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (aux_sym_165 D (s 1 / s 3)) :=
            mul_le_mul' h_step_13030 hB1
        _ < _ := hT
  have h23 : w (aux_sym_165 D (s 2 / s 3)) < w (aux_sym_165 D (s 0 / s 1)) :=
    lt_of_le_of_lt aux_sym_4104 (max_lt h_step_51275 hT)
  have aux_sym_2022 : w (aux_sym_9676 D s) = w (aux_sym_165 D (s 0 / s 1)) := by
    unfold aux_sym_9676; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (aux_sym_165 D (s 1 / s 3) * aux_sym_9676 D s / s 2) = w (lam D s * aux_sym_165 D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, aux_sym_2022]; rfl
  have hA : w (s 0 * aux_sym_260 D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * aux_sym_165 D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * aux_sym_260 D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * aux_sym_260 D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [aux_sym_8036 2, aux_sym_8036 3]
    have aux_sym_4074 : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (aux_sym_8036 2))
    have hl : w (s 0 * aux_sym_260 D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * aux_sym_260 D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * aux_sym_165 D (s 0 / s 1) / s 2) =
        w (lam D s) * w (aux_sym_165 D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right aux_sym_4074]
    exact h_step_41736
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem of_valuation_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (h_step_51736 : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [aux_sym_7863] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [aux_sym_7863, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [aux_sym_7863, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h_step_51736] at h'; exact lt_irrefl _ h'

theorem le_of_valuation_derivation_lem_336 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1)
    (aux_sym_3145 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < aux_sym_4 w s)
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (aux_sym_165 D (s 0 / s 1)))
    (h_step_41736 : w (s 0 / s 3 * aux_sym_260 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (aux_sym_165 D (s 0 / s 1)))
    (hq : ∀ E, auxDef_4460 D w δ q s E → aux_sym_344 w s E ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s)
    (h_step_10213 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s = (aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) ^ 14) (aux_sym_9897 : aux_sym_43 w s = w (s 1 / s 3))
    (hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * aux_sym_6470 D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have aux_sym_8036 := h_step_2799.ne
  by_cases hL : lam D s = 0
  · have : aux_sym_6470 D s = 0 := by unfold aux_sym_6470; rw [hL, div_zero]
    rw [this]; simp
  have hN : aux_sym_4 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (aux_sym_8036 3)
  have h_step_16365 : 0 < aux_sym_4 w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < aux_sym_4 w s :=
    lt_of_le_of_lt aux_sym_3145 h1
  have hE : auxDef_4460 D w δ q s (s 0 * aux_sym_260 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      aux_sym_165 D (s 1 / s 3) * aux_sym_9676 D s / s 2) :=
    Or.inr ⟨of_valuation_derivation_lem_22 D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have h_step_5862 := of_valuation_derivation_lem_83 D w δ q s h_step_2799 h2 aux_sym_3145 h1 h2s h3s hT h_step_41736
  have h_step_13830 := hq _ hE
  rw [h_step_10213, aux_sym_9897, hep] at h_step_13830
  unfold aux_sym_344 at h_step_13830
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * aux_sym_260 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      aux_sym_165 D (s 1 / s 3) * aux_sym_9676 D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * aux_sym_6470 D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * aux_sym_260 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        aux_sym_165 D (s 1 / s 3) * aux_sym_9676 D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * aux_sym_165 D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, h_step_5862]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * aux_sym_165 D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * aux_sym_6470 D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold aux_sym_6470
      rw [Fin.prod_univ_four]
      field_simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 2, aux_sym_8036 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [aux_sym_8036 1, aux_sym_8036 3]
  rw [hP, hR] at h_step_13830
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' h_step_13830
  have h_step_21241 := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using h_step_21241

theorem le_of_valuation_derivation_lem_182 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q)
    (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1) (aux_sym_3145 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (aux_sym_165 D (s 0 / s 1)) ≤ max (w (aux_sym_1012 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (aux_sym_165 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (aux_sym_165 D ((s 0 + s 1) / s 3))))) := by
  have hs0 := h_step_2799.ne 0
  have hs1 := h_step_2799.ne 1
  have h_step_49251 := h_step_2799.ne 3
  have h_step_45025 : s 0 + s 1 ≠ 0 := h_step_2799.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := h_step_2799.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 h_step_49251
  have aux_sym_989 : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero h_step_45025 h_step_49251
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero h_step_45025 hs1
  have h_step_26270 : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have h_step_10684 : aux_sym_165 D (-s 1 / s 3) = lam D s := by
    unfold lam aux_sym_165; rw [hU, map_neg, neg_div_neg_eq]
  have h_step_46571 : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [h_step_26270, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * aux_sym_165 D (-s 1 / s 3) *
      (aux_sym_165 D ((s 0 + s 1) / s 3) - aux_sym_165 D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [h_step_10684]; unfold lam aux_sym_165; rw [h_step_46571, h_step_26270]
    exact key _ _ _ _ hc0 hx1
  have h_step_47836 : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : aux_sym_4 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 h_step_49251
  have h_step_15767 : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [h_step_47836, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at h_step_15767; exact zero_ne_one h_step_15767
  have hH : aux_sym_1012 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * aux_sym_198 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold aux_sym_1012; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra aux_sym_8036
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne aux_sym_3145 aux_sym_8036)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h_step_14152 : D (s 0 / s 1) = s 0 / s 1 * aux_sym_165 D (s 0 / s 1) := by
    unfold aux_sym_165; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have h_step_21484 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (aux_sym_165 D (s 0 / s 1)) := by
    rw [h_step_14152, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have h_step_2030 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (aux_sym_1012 D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * aux_sym_198 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = aux_sym_1012 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * aux_sym_198 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, h_step_15767, one_pow, mul_one]
  have aux_sym_1386 : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (aux_sym_4775 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (aux_sym_165 D ((s 0 + s 1) / s 3))) := by
    have h := (le_of_valuation_derivation_lem_7 D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 aux_sym_989).2
    rw [← sub_add_cancel (aux_sym_4775 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have aux_sym_4336 : w (aux_sym_198 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (aux_sym_165 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (aux_sym_165 D ((s 0 + s 1) / s 3)))) := by
    unfold aux_sym_198
    rw [h_step_10684, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (aux_sym_165 D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (aux_sym_165 D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (aux_sym_1386 _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (aux_sym_1386 _ aux_sym_989) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← h_step_21484]
  refine h_step_2030.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl aux_sym_4336

theorem le_of_valuation_derivation_lem_282 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1) (aux_sym_3145 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (aux_sym_165 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have aux_sym_8036 := h_step_2799.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [aux_sym_8036 1, aux_sym_8036 3]
  have h_step_14152 : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam aux_sym_165; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have h_step_21353 : D (s 0 / s 1) = s 0 / s 1 * aux_sym_165 D (s 0 / s 1) := by
    unfold aux_sym_165; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have h_step_46571 : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * aux_sym_165 D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, h_step_14152, ← h_step_21353]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ aux_sym_3145 zero_le
  rw [h_step_46571]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (aux_sym_165 D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (aux_sym_165 D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (aux_sym_165 D (s 0 / s 1)) := by rw [one_mul]

theorem le_of_valuation_derivation_lem_97 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1)
    (aux_sym_3145 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w s < aux_sym_5167.aux_sym_6426.aux_sym_2 D w s)
    (h_step_10213 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s = (aux_sym_43 w s * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / aux_sym_4 w s) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s ^ 2 / aux_sym_43 w s ^ 5) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s)
    (hq : ∀ E, auxDef_4460 D w δ q s E → aux_sym_344 w s E ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s)
    (aux_sym_9897 : aux_sym_43 w s = w (s 1 / s 3)) (hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * aux_sym_8883 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (aux_sym_1012 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have aux_sym_8036 := h_step_2799.ne
  have hA : aux_sym_4 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (aux_sym_8036 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * aux_sym_4 w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_step_42453 : aux_sym_7087 D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ s = w (s 1 / s 3) ^ 2 * aux_sym_4 w s ^ 7 * w (aux_sym_8883 D δ s) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_pos h_step_42453, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * aux_sym_4 w s ^ 2 * w (aux_sym_8883 D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * aux_sym_4 w s ^ 2 * w (aux_sym_8883 D δ s) ^ 2
        = (w (s 1 / s 3) * aux_sym_4 w s * w (aux_sym_8883 D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have h_step_33388 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [h_step_10213, aux_sym_9897, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * aux_sym_4 w s ^ 7 * w (aux_sym_8883 D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * aux_sym_4 w s ^ 2 * w (aux_sym_8883 D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (aux_sym_1012 D δ q s / s 0) (Or.inl ⟨h_step_42453, rfl⟩)
    have h_step_13830 : aux_sym_344 w s (aux_sym_1012 D δ q s / s 0) = (w (aux_sym_1012 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold aux_sym_344
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [h_step_13830, h_step_33388] at hE
    have h_step_42058 : (w (aux_sym_1012 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h_step_42058
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [aux_sym_9897, hep, h_step_33388] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / aux_sym_4 w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have h_step_21241 := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at h_step_21241

theorem aux_le_lem_7959 (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (h_step_14704 : L ≠ 0) (h_step_43054 : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (aux_sym_5952 : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (h_step_20046 : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 h_step_14704
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right h_step_20046 (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have h_step_10953 : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (h_step_20046.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have h_step_18917 : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 aux_sym_5952 with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp h_step_18917)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt h_step_43054)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have h_step_12186 : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 aux_sym_5952 with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := h_step_12186.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp h_step_18917) h_step_10953
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := h_step_12186
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem le_of_valuation_derivation_lem_130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1)
    (aux_sym_3145 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (aux_sym_165 D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (aux_sym_165 D (s 0 / s 1)) ≤ max (w (aux_sym_1012 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (aux_sym_165 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (aux_sym_165 D ((s 0 + s 1) / s 3))))))
    (aux_sym_5952 : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (aux_sym_165 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (aux_sym_1012 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * aux_sym_8883 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (h_step_20046 : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * aux_sym_6470 D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have aux_sym_8036 := h_step_2799.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (aux_sym_8036 i)
  have hs1 : s 1 ≠ 0 := aux_sym_8036 1
  have h_step_49251 : s 3 ≠ 0 := aux_sym_8036 3
  have aux_sym_6910 : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm aux_sym_3145
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 h_step_49251)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < aux_sym_4 w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_step_43054 : w (aux_sym_165 D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (aux_sym_165 D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (aux_sym_165 D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (h_step_2799.off 0 1 (by decide)) h_step_49251
    have e : (s 0 + s 1) / s 3 * aux_sym_165 D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold aux_sym_165
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact aux_sym_5952
  have h_step_42604 : w ((s 0 + s 1) / s 3) ^ 2 * w (aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * aux_sym_8883 D δ s / lam D s =
        (s 0 + s 1) / s 3 * aux_sym_4775 D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold aux_sym_8883
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * aux_sym_6470 D s ^ 7) = w (aux_sym_165 D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, aux_sym_6470, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact aux_le_lem_7959 _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL h_step_43054 hI hJ' hK hβ h_step_42604 h_step_20046



theorem lt_of_valuation_derivation_lem_86 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (h2 : w 2 < 1)
    (aux_sym_3145 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w s < aux_sym_43 w s ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w s) :
    w (aux_sym_165 D (s 0 / s 1)) < w (lam D s) := by
  have aux_sym_8036 := h_step_2799.ne
  obtain ⟨aux_sym_9897, -, h_step_44633, -⟩ := le_of_valuation_derivation_lem_267 D w s h_step_2799 h2 aux_sym_3145 h2s h3s
  obtain ⟨hep, -, -⟩ := le_of_valuation_derivation_lem_52 D w s h_step_2799 h2 aux_sym_3145 h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have h_step_21668 : pp D w s 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w s := le_max_left _ _
  have h := lt_of_le_of_lt h_step_21668 hnn
  rw [h_step_44633, aux_sym_9897, hep, hα] at h
  have hA : 0 < aux_sym_4 w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_8036 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (aux_sym_165 D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact aux_lt_lem_413 (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem le_of_valuation_derivation_lem_50 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (hS : auxDef_180) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q)
    (σ : Perm (Fin 4)) (h_step_16022 : AuxNs1402 D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, auxDef_4460 D w δ q (u ∘ τ) E → aux_sym_344 w (u ∘ τ) E ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) ∧ AuxNs1402 D w δ q (u ∘ σ) ∧
    (∀ E, auxDef_4460 D w δ q (u ∘ σ) E → aux_sym_344 w (u ∘ σ) E ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ (u ∘ σ)) ∧
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ∧ aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  have hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨of_derivation_lem_123 hu σ, fun τ E hE => ?_, fun E hE => ?_,
    eq_of_valuation_derivation_lem_134 D w u σ, eq_of_valuation_lem_48 w u σ⟩
  · rw [hR]; exact h_step_16022 (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem le_of_valuation_derivation_lem_407 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (b : Fin 4 → F)
    (hb : b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ aux_sym_5167.aux_sym_6426.aux_sym_6 D w b = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (aux_sym_9590 w u)) := by
  obtain ⟨π, hπ, h_step_16741, h_step_13305⟩ := eq_zero_of_valuation_lem_12 w u
  obtain ⟨h_step_23173, h_step_13929, h_step_21668, h_step_37394⟩ := le_of_valuation_lem_43 w u
  have h_step_30833 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_9590 w u) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [hπ, eq_of_valuation_derivation_lem_254, eq_of_valuation_derivation_lem_254]
    rcases h_step_16741 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h_step_13305 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, eq_of_valuation_derivation_lem_299 D w u 1 0,
        eq_of_valuation_derivation_lem_299 D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_step_42671 : aux_sym_9590 w u 0 + aux_sym_9590 w u 1 = u 0 + u 1 := by
    rcases h_step_23173 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have h_step_46026 : aux_sym_9590 w u 2 + aux_sym_9590 w u 3 = u 2 + u 3 := by
    rcases h_step_13929 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, h_step_30833, h_step_21668, ?_, rfl⟩
    rw [h_step_46026, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have h_step_30052 : aux_sym_648 (aux_sym_9590 w u) = aux_sym_9590 w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have aux_sym_8036 := (of_derivation_lem_123 hu π).ne
    rw [← hπ] at aux_sym_8036
    refine ⟨π * ρ, by rw [h_step_30052, hπ]; rfl, ?_, h_step_37394, ?_, ?_⟩
    · have h_step_4450 : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, aux_sym_7858⟩ := h_step_4450
      rw [h_step_30052, ← h_step_30833]
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [eq_of_valuation_derivation_lem_254, eq_of_valuation_derivation_lem_254, e0, e1, e2,                           aux_sym_7858]
      exact max_comm _ _
    · show w (aux_sym_9590 w u 0 + aux_sym_9590 w u 1) = _
      rw [h_step_42671]
    · rw [AuxNs1941.eq_of_derivation_lem_20 D _ (aux_sym_8036 1) (aux_sym_8036 3), Valuation.map_neg]

theorem le_of_valuation_derivation_lem_271 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D s) (hS : auxDef_180) (hTi : auxDef_4237) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (hfr : AuxStruct248 w δ q) (h_step_26863 : AuxNs1402 D w δ q s) (h_step_30833 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w s < aux_sym_5167.aux_sym_6426.aux_sym_2 D w s)
    (h_step_32101 : ∀ E, auxDef_4460 D w δ q s E → aux_sym_344 w s E ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ s)
    (aux_sym_3145 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = aux_sym_4 w s) (h3s : w (s 3) = aux_sym_4 w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * aux_sym_8883 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (h_step_20046 : Θ ≤ w (s 1 / s 3)) (h_step_8675 : Θ < 1) :
    w (s 0 / s 1 * aux_sym_6470 D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have aux_sym_8036 := h_step_2799.ne
  obtain ⟨aux_sym_9572, aux_sym_10464, aux_sym_9278⟩ := hTi K F D s h_step_2799 w δ q h2 hap hfr h_step_26863 h_step_30833
  obtain ⟨hep, aux_sym_9897, hB⟩ := le_of_valuation_derivation_lem_52 D w s h_step_2799 h2 aux_sym_3145 h2s h3s aux_sym_9572
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have h_step_42453 : aux_sym_7087 D w s := ⟨h_step_30833, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := aux_sym_9278 h_step_42453
    obtain ⟨hK1, hK2⟩ := le_of_valuation_derivation_lem_97 D w δ q s h_step_2799 h2 aux_sym_3145 h2s h3s
      hcan h_step_30833 hR hlast h_step_32101 aux_sym_9897 hep hL Θ hΘ
    have hI := le_of_valuation_derivation_lem_182 D w δ q hap hfr s h_step_2799 h2 aux_sym_3145 h2s h3s hcan
    have aux_sym_5952 := le_of_valuation_derivation_lem_282 D w s h_step_2799 h2 aux_sym_3145 h2s h3s hcan
    have hT := lt_of_valuation_derivation_lem_86 D w s h_step_2799 h2 aux_sym_3145 h2s h3s hcan aux_sym_9572
    exact le_of_valuation_derivation_lem_130 D w δ q s h_step_2799 h2 aux_sym_3145 h2s h3s hcan hL hT hI aux_sym_5952 Θ hK1 hK2 hΘ h_step_20046
  · subst hΘ
    have h1 : w (s 1) < aux_sym_4 w s := by
      have hA : 0 < aux_sym_4 w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_8036 3))
      have := h_step_8675
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (aux_sym_165 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (le_of_valuation_derivation_lem_317 D w s aux_sym_3145 aux_sym_8036 hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have h_step_42453 : ¬ aux_sym_7087 D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := aux_sym_10464 h_step_42453
      have hz := (hS K F D s h_step_2799 w δ q h2 hap hfr).2.2 h_step_30833
      have aux_sym_5952 := le_of_valuation_derivation_lem_81 D w δ s h_step_2799 h2 aux_sym_3145 h1 h2s h3s h_step_42453 hz hR aux_sym_9897 hep hL
      have aux_sym_4595 := lt_of_valuation_derivation_lem_24 D w δ q hap hfr s h_step_2799 h2 aux_sym_3145 h1 h2s h3s hT hB aux_sym_5952
      exact le_trans (le_of_valuation_derivation_lem_336 D w δ q s h_step_2799 h2 aux_sym_3145 h1 h2s h3s hcan hT aux_sym_4595 h_step_32101 hR aux_sym_9897
        hep) (le_max_left _ _)


theorem valuation_le_lem_3 : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), valuationDerivationDef_5 D w δ q u L Θ → ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b →
      w (b 0 / b 1 * aux_sym_6470 D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h_step_13057
  obtain ⟨hsum, h_step_8262⟩ := valuation_le_lem_4 hG K F D u hu w δ q L Θ h
  obtain ⟨h_step_20046, hΘ⟩ := h_step_8262 b hb h_step_13057
  obtain ⟨h2, hap, hfr, h_step_16022, hq, hnn, hL, h_step_14704, -, -, -, -, h_step_8675⟩ := h
  have hS : auxDef_180 := hG.1.2.1
  have hTi : auxDef_4237 := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, h_step_55948, hb01, h_step_48799, h_step_29010⟩ := le_of_valuation_derivation_lem_407 D w u hu b hb
  subst hσ
  obtain ⟨h_step_42545, h_step_33025, hqb, h_step_7206, h_step_28368⟩ :=
    le_of_valuation_derivation_lem_50 D w δ q u hu hS h2 hap hfr σ h_step_16022 hq
  have h2b : w ((u ∘ σ) 2) = aux_sym_4 w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [h_step_48799, Valuation.map_neg, h_step_13057, h_step_28368]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, h_step_13057]
  have h_step_30833 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) := by rw [h_step_55948, h_step_7206]; exact hnn
  exact le_of_valuation_derivation_lem_271 D w δ q (u ∘ σ) h_step_42545 hS hTi h2 hap hfr h_step_33025 h_step_30833 hqb hb01 h2b h_step_13057
    (by rw [h_step_29010, hL]; exact h_step_14704) Θ hΘ h_step_20046 h_step_8675

theorem le_of_valuation_lem_260 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, AuxNs1941.eq_zero_of_valuation_lem_39 h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (AuxNs1941.le_of_valuation_lem_116 h)

theorem le_of_valuation_derivation_lem_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (aux_sym_4775 D δ g (-x) - aux_sym_4775 D δ g x) ≤ w (aux_sym_165 D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => aux_sym_5848 (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : aux_sym_4775 D δ g (-x) - aux_sym_4775 D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * aux_sym_165 D g / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848), map_mul, mul_comm (w (aux_sym_165 D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (le_of_valuation_lem_260 h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem le_of_valuation_derivation_lem_94 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ (r * k) k - aux_sym_4775 D δ r k) ≤ w (aux_sym_165 D k) := by
  have hm := AuxNs1941.le_of_valuation_derivation_lem_59 D h hr hk hk
  rw [AuxNs1941.eq_zero_of_derivation_lem_16, sub_zero] at hm
  have e : aux_sym_4775 D δ (r * k) k - aux_sym_4775 D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold aux_sym_4775; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848), mul_comm (w (aux_sym_165 D k))]
  exact hm

theorem le_of_valuation_derivation_lem_415 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : AuxStruct248 w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ g k) ^ 2 ≤ max (w (aux_sym_198 D δ q g k)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D k)) ^ 2) := by
  have aux_sym_1386 : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : aux_sym_4775 D δ g k ^ 2 = aux_sym_198 D δ q g k - (q g / g ^ 2 * aux_sym_165 D k ^ 2 +
      q k / k ^ 2 * aux_sym_165 D g ^ 2 + aux_sym_165 D g * aux_sym_165 D k) := by
    unfold aux_sym_198; ring
  have hM1 : w (aux_sym_165 D g) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D k)) := le_max_left _ _
  have hM2 : w (aux_sym_165 D k) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (aux_sym_1386 g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (aux_sym_1386 k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem le_of_valuation_derivation_lem_387 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : aux_sym_49 2 w δ)
    (hfr : AuxStruct248 w δ q) (aux_sym_5848 : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (aux_sym_4775 D δ r x) ^ 2 ≤ max (w (aux_sym_198 D δ q (r * -x) (-x)))
      (max (w (aux_sym_165 D r)) (w (aux_sym_165 D x)) ^ 2) := by
  set M := max (w (aux_sym_165 D r)) (w (aux_sym_165 D x)) with h_step_20107
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : aux_sym_165 D (-x) = aux_sym_165 D x := by unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]
  have hf := le_of_valuation_derivation_lem_415 D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (aux_sym_165 D (r * -x))) (w (aux_sym_165 D (-x))) ≤ M := by
    rw [AuxNs1941.eq_of_derivation_lem_240 D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have aux_sym_10896 := le_of_valuation_derivation_lem_94 D h aux_sym_5848 hr hnx
  rw [hom] at aux_sym_10896
  have aux_sym_8738 := le_of_valuation_derivation_lem_111 D h aux_sym_5848 hr hx
  have e : aux_sym_4775 D δ r x = aux_sym_4775 D δ (r * -x) (-x) - (aux_sym_4775 D δ (r * -x) (-x) - aux_sym_4775 D δ r (-x)) -
      (aux_sym_4775 D δ r (-x) - aux_sym_4775 D δ r x) := by ring
  have h1 : w (aux_sym_4775 D δ r x) ≤ max (w (aux_sym_4775 D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (aux_sym_10896.trans (le_max_right _ _))
    · exact le_max_of_le_right (aux_sym_8738.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem le_of_valuation_derivation_lem_243 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : aux_sym_165 D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * aux_sym_4775 D δ x ((1 + r) * x) / aux_sym_165 D x) ^ 2 = Θ * w x) :
    w (aux_sym_4775 D δ r x) ≤ w (aux_sym_165 D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => aux_sym_5848 (by rw [e, map_zero])
  have h_step_45958 : w (aux_sym_165 D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (aux_sym_165 D x) with h_step_249
  set J := w (aux_sym_4775 D δ x ((1 + r) * x)) with h_step_5234
  set g := w (1 + r) with h_step_45057
  have aux_sym_7699 : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h_step_45958)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [aux_sym_7699, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * aux_sym_165 D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol aux_sym_165
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (AuxNs1941.le_of_valuation_lem_116 h)
  have e2 := AuxNs1941.le_of_valuation_derivation_lem_59 D h hg hx hx
  rw [AuxNs1941.eq_zero_of_derivation_lem_16, sub_zero] at e2
  have aux_sym_7858 : symbol D δ ((1 + r) * x) x = -(2 * aux_sym_4775 D δ x ((1 + r) * x)) := by
    rw [AuxNs1941.eq_of_derivation_lem_766 D δ ((1 + r) * x) x]
    unfold aux_sym_4775
    rw [mul_div_cancel₀ _ h2]
  have aux_sym_755 : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * aux_sym_4775 D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * aux_sym_165 D x := by
    rw [e1, ← aux_sym_7858]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have aux_sym_6595 : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← aux_sym_6595, aux_sym_755]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold aux_sym_4775
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848), mul_comm]
  exact hS

theorem aux_le_lem_3514 {a J l t H two : Γ} (hl : l ≠ 0)
    (aux_sym_5952 : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have h_step_17229 : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 aux_sym_5952 with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ h_step_17229]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have h_step_3082 : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 h_step_3082 with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem of_valuation_lem_43 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (AuxStruct153 : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (AuxStruct153 / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w AuxStruct153 ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (AuxStruct153 / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * AuxStruct153 ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem eq_of_valuation_lem_243 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), aux_sym_9590 w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold aux_sym_9590; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [AuxNs1941.aux_eq_lem_10309, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem le_of_valuation_lem_258 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold aux_sym_9590
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (aux_sym_9590 w u 2) ≤ w (aux_sym_9590 w u 3)
    unfold aux_sym_9590
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem eq_of_valuation_derivation_lem_279 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (aux_sym_9590 w u)) = L) : ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := eq_of_valuation_lem_243 w u (aux_sym_9590 w u) (by simp)
  have hs : ∀ i, aux_sym_9590 w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (aux_sym_165 D (aux_sym_9590 w u 3 / aux_sym_9590 w u 1)) = w (aux_sym_165 D (aux_sym_9590 w u 1 / aux_sym_9590 w u 3))
    rw [← inv_div, AuxNs1941.eq_of_derivation_lem_443 D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem eq_of_derivation_lem_167 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem of_valuation_lem_27 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem aux_le_lem_1104 {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (h_step_23845 : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 h_step_23845)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have h_step_17229 : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ h_step_17229]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem aux_lt_lem_1079 {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem le_of_valuation_derivation_lem_365 (hG : AuxNs1678) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : valuationDerivationDef_5 D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)]) (h3 : w (b 3) = aux_sym_4 w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * aux_sym_8124 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have h_step_8262 := (valuation_le_lem_4 hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, h_step_13830, -, hL, h_step_14704, -, h_step_10213, h_step_23845, -, h_step_36657⟩ := id h
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_15702
  obtain ⟨τ, hτ⟩ := eq_of_valuation_lem_243 w u b hb
  have h_step_8747 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have h_step_4386 := le_of_valuation_lem_258 w u b hb
  have aux_sym_6910 := eq_of_valuation_derivation_lem_279 D w u hu.ne L hL b hb
  have h_step_45958 : w (aux_sym_165 D (b 1 / b 3)) = L := aux_sym_6910
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (h_step_8747 1) (h_step_8747 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (h_step_8747 0) (h_step_8747 1)
  rw [if_neg hc] at h_step_8262
  have hμ := h_step_8262.2
  have h_step_27440 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (h_step_8747 3)
  have h_step_35408 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ h_step_36657
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_step_27440)] at this
  have aux_sym_3145 : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le h_step_4386 le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply AuxNs1941.eq_of_valuation_lem_150 w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, aux_sym_3145]
    exact h_step_35408
  have h_step_21075 : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt h_step_4386 h_step_35408
  have h_step_50757 : w (b 1) < w (b 2) := h23 ▸ h_step_35408
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with h_step_47321
  set v := b ∘ ⇑c with h_step_46596
  have aux_sym_10642 : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have aux_sym_3543 : v 2 = b 1 := rfl
  have h_step_38136 : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, h_step_46596, hτ]; rfl
  have h_step_42453 : ∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left h_step_21075] at h1
      exact absurd (h1.trans h_step_21075) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left h_step_50757] at h1
      exact absurd (h1.trans h_step_50757) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, aux_sym_3145]
        at h2
      exact absurd (lt_of_le_of_lt h_step_4386 h2) (lt_irrefl _)
  have h_step_27684 : w (v 0) = aux_sym_4 w v := by
    rw [aux_sym_10642, h_step_46596, AuxNs1941.eq_of_valuation_lem_339 w b c c.surjective, ← h3, h23]
  have hIs : auxDef_4460 D w δ q v (aux_sym_260 D δ q v / v 0) := Or.inr ⟨h_step_42453, Or.inl ⟨h_step_27684, rfl⟩⟩
  have hn := h_step_13830 (τ * c) (aux_sym_260 D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, h_step_10213] at hn
  unfold aux_sym_344 aux_sym_260 at hn
  rw [Fin.prod_univ_four, aux_sym_10642, hv1, aux_sym_3543, h_step_38136, of_valuation_lem_43 w b h_step_8747 _ h23, hμ] at hn
  set H := w (aux_sym_198 D δ q (-b 0 / b 3) (-b 1 / b 3)) with h_step_41540
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 h_step_23845))).1 hn'
  have hj := le_of_valuation_derivation_lem_387 D hap hfr aux_sym_5848 hr hx
  have aux_sym_10896 : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [h_step_8747 1]
  rw [aux_sym_10896, ← neg_div] at hj
  have hα : w (aux_sym_165 D (b 0 / b 1)) = w (aux_sym_6470 D b) * L := by
    unfold aux_sym_6470; rw [map_div₀, aux_sym_6910, div_mul_cancel₀ _ h_step_14704]
  have hM : max (w (aux_sym_165 D (b 0 / b 1))) (w (aux_sym_165 D (b 1 / b 3))) ≤ L * max 1 (w (aux_sym_6470 D b)) := by
    have hl' : w (aux_sym_165 D (b 1 / b 3)) = L := aux_sym_6910
    rw [hα, hl', mul_comm (w (aux_sym_6470 D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have aux_sym_5952 : (w (aux_sym_8124 D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (aux_sym_6470 D b))) ^ 2) := by
    have e : w (aux_sym_8124 D δ b) * L = w (aux_sym_4775 D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold aux_sym_8124; rw [map_div₀, aux_sym_6910, div_mul_cancel₀ _ h_step_14704]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have aux_sym_4153 : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (h_step_8747 1))]; exact h_step_4386
  rw [map_mul, map_pow, map_pow]
  by_cases aux_sym_799 : 1 < w (aux_sym_6470 D b)
  swap
  ·
    have e : max 1 (w (aux_sym_6470 D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 aux_sym_799), max_eq_left zero_le']
    rw [e] at aux_sym_5952
    have aux_sym_4786 : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact aux_le_lem_3514 h_step_14704 aux_sym_5952 hH aux_sym_4786
  have h_step_44441 : L < w (aux_sym_165 D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (aux_sym_6470 D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 h_step_14704)).2 aux_sym_799
  have h_step_40504 : w (aux_sym_165 D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h_step_44441)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [h_step_8747 1, h_step_8747 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have h_step_14152 : D (b 1 / b 3) = aux_sym_165 D (b 1 / b 3) * (b 1 / b 3) := by
    unfold aux_sym_165; rw [div_mul_cancel₀ _ hx]
  have h_step_21353 : D (b 0 / b 1) = aux_sym_165 D (b 0 / b 1) * (b 0 / b 1) := by
    unfold aux_sym_165; rw [div_mul_cancel₀ _ hr]
  have aux_sym_1682 : D (b 2 / b 3) = -(aux_sym_165 D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (aux_sym_165 D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (aux_sym_165 D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, h_step_14152, h_step_21353]
    simp only [smul_eq_mul]
    ring
  have h_step_45294 : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self h_step_27440]
  have aux_sym_8098 : w (b 1 / b 3) = Θ := hμ
  have h_step_50349 : Θ ≤ 1 := h_step_36657.le
  have hβ : w (aux_sym_165 D (b 2 / b 3)) < w (aux_sym_165 D (b 0 / b 1)) := by
    have hxl : w (aux_sym_165 D (b 1 / b 3) * (b 1 / b 3)) < w (aux_sym_165 D (b 0 / b 1)) := by
      rw [map_mul, h_step_45958, aux_sym_8098]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_50349) h_step_44441
    have eβ : w (aux_sym_165 D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold aux_sym_165; rw [map_div₀, h_step_45294, div_one]
    rw [eβ, aux_sym_1682]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' aux_sym_4153) hxl
      · rw [map_mul, map_mul, aux_sym_8098]
        exact aux_lt_lem_1079 aux_sym_4153 h_step_36657 h_step_40504
  have aux_sym_2022 : w (aux_sym_9676 D b) = w (aux_sym_165 D (b 0 / b 1)) := by
    unfold aux_sym_9676; exact w.map_add_eq_of_lt_left hβ
  have h_step_25721 : ∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right h_step_21075] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ h_step_21075)] at h1
      exact lt_irrefl _ h1
  set X := aux_sym_260 D δ q (b ∘ swap 0 2) with h_step_47152
  have h_step_13688 : w X = H := by
    rw [h_step_47152, h_step_41540]
    unfold aux_sym_260
    rw [eq_of_derivation_lem_167]
    rfl
  set E' := b 0 * X / b 2 + aux_sym_165 D (b 1 / b 3) * aux_sym_9676 D b with h_step_37010
  have h_step_2428 : auxDef_4460 D w δ q b (b 0 * X / b 2 ^ 2 + aux_sym_165 D (b 1 / b 3) * aux_sym_9676 D b / b 2) :=
    Or.inr ⟨h_step_25721, Or.inr ⟨h3 ▸ lt_of_le_of_lt h_step_4386 h_step_35408, h23.trans h3, h3, rfl⟩⟩
  have hn2 := h_step_13830 τ _ (by rw [← hτ]; exact h_step_2428)
  rw [← hτ, h_step_10213] at hn2
  have aux_sym_801 : b 0 * X / b 2 ^ 2 + aux_sym_165 D (b 1 / b 3) * aux_sym_9676 D b / b 2 = E' / b 2 := by
    rw [h_step_37010]; field_simp [h_step_8747 2]; try ring
  unfold aux_sym_344 at hn2
  rw [aux_sym_801, Fin.prod_univ_four, of_valuation_lem_27 w b h_step_8747 _ h23, aux_sym_8098] at hn2
  have hsplit : w (aux_sym_6470 D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : aux_sym_165 D (b 1 / b 3) * aux_sym_9676 D b = E' - b 0 * X / b 2 := by rw [h_step_37010]; ring
    have e2 : w (aux_sym_165 D (b 1 / b 3) * aux_sym_9676 D b) = w (aux_sym_6470 D b) * L ^ 2 := by
      rw [map_mul, aux_sym_2022, hα, h_step_45958, sq]; ac_rfl
    have aux_sym_7858 : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [h_step_8747 1, h_step_8747 2, h_step_8747 3]
        try ring
      have aux_sym_755 : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self h_step_27440]
      rw [e, map_mul, map_mul, map_mul, aux_sym_755, mul_one, aux_sym_8098, h_step_13688]
    rw [← e2, e1, ← aux_sym_7858]
    exact w.map_sub _ _
  have h_step_6786 := aux_le_lem_1104 aux_sym_4153 h_step_50349 h_step_23845 h_step_14704 hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (aux_sym_6470 D b) ^ 14 ≤ w 2 ^ 7 := by
    have h_step_30050 : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (aux_sym_6470 D b) ^ 14 = (w (b 0 / b 1) * w (aux_sym_6470 D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' h_step_6786 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_step_30050
      _ = w 2 ^ 7 := mul_one _
  exact aux_le_lem_3514 h_step_14704 aux_sym_5952 hH hT

theorem valuation_le_lem_5 : AuxNs1678 → aux_sym_8690 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), valuationDerivationDef_5 D w δ q u L Θ → ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], w (b 3) = aux_sym_4 w b →
      w ((b 0 / b 1) ^ 2 * aux_sym_8124 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have h_step_8262 := (valuation_le_lem_4 hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := valuation_le_lem_3 hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, h_step_13830, -, hL, h_step_14704, -, h_step_10213, h_step_23845, -, h_step_8675⟩ := id h
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_15702
  obtain ⟨τ, hτ⟩ := eq_of_valuation_lem_243 w u b hb
  have h_step_8747 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have h_step_4386 := le_of_valuation_lem_258 w u b hb
  have hb1 := h_step_8747 1
  have h_step_52102 := h_step_8747 3
  have aux_sym_6910 := eq_of_valuation_derivation_lem_279 D w u hu.ne L hL b hb
  have hl : aux_sym_165 D (b 1 / b 3) ≠ 0 := fun e => h_step_14704 (by rw [← aux_sym_6910]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (h_step_8747 1) (h_step_8747 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (h_step_8747 0) (h_step_8747 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at h_step_8262
    refine AuxNs1941.le_of_valuation_derivation_lem_232 b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (h_step_8747 1), add_comm]]
      exact div_ne_zero hoff (h_step_8747 1)
    have aux_sym_6595 : b 1 * aux_sym_8883 D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        aux_sym_4775 D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / aux_sym_165 D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold aux_sym_8883 lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, AuxNs1941.eq_of_valuation_lem_150 w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (h_step_8747 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (h_step_8747 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (h_step_8747 1))]
      exact hc.le
    have hj := le_of_valuation_derivation_lem_243 D hap aux_sym_5848 hr hx hg hl hr1 hg1 h_step_8262.1 (aux_sym_6595 ▸ h_step_8262.2)
    unfold aux_sym_8124 lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact le_of_valuation_derivation_lem_365 hG hu h hb h3 hc

theorem of_valuation_derivation_lem (hG : AuxNs1678) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : valuationDerivationDef_5 D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, h_step_8262⟩ := valuation_le_lem_4 hG K F D u hu w δ q L Θ h
  have h2 := valuation_le_lem_2 hG K F D u hu w δ q L Θ h
  have h3 := valuation_le_lem_3 hG K F D u hu w δ q L Θ h
  have h4 := valuation_le_lem_5 hG K F D u hu w δ q L Θ h
  have aux_sym_3246 : ∀ b ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)], AuxNs6656 D w δ b Θ := fun b hb h_step_13057 =>
    ⟨(h_step_8262 b hb h_step_13057).1, h2 b hb h_step_13057, h3 b hb h_step_13057, h4 b hb h_step_13057, (h_step_8262 b hb h_step_13057).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, aux_sym_3246 _ (by simp), aux_sym_3246 _ (by simp)⟩

theorem ne_zero_of_derivation_lem_17 (hG : AuxNs1678) (hQ : auxDef_3171) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (h_step_31185 : auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
    (hz : ∀ y, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ aux_sym_9748 L = 0 ∧ ∀ y, (C.S y).aux_sym_6643 (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (aux_sym_9590 ((C.S y).w d) u)) = L := by
  have hI := aux_lt_lem_1040 hG hQ K F D u hu h_step_31185 B hB C hz
  have aux_sym_5952 := aux_le_lem_6755 hG hQ K F D u hu h_step_31185 B hB C hz
  have aux_sym_8036 : ∀ y, lam D (aux_sym_9590 (C.S y).aux_sym_6643 u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, aux_sym_2439⟩ := (AuxNs1941.aux_le_lem_4507 hG hQ K F D u hu h_step_31185 B hB C y).1
    have aux_sym_8976 := ((AuxNs1941.aux_le_lem_4507 hG hQ K F D u hu h_step_31185 B hB C y).2 q0 aux_sym_2439).1
    have aux_sym_4595 : (C.S y).aux_sym_6643 2 < 1 := by simpa using (C.S y).small
    have hH := valuation_ne_zero_lem hG K F D u hu (C.S y).aux_sym_6643 (C.S y).δ0 q0 aux_sym_4595 (C.S y).aux_sym_1668 aux_sym_2439 aux_sym_8976 (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := eq_zero_of_derivation_lem_64 C (fun y => lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) aux_sym_8036
    (fun y d hd => aux_sym_5952 y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).aux_sym_6643 (lam D (aux_sym_9590 (C.S C.root).aux_sym_6643 u)),
    (Valuation.ne_zero_iff _).mpr (aux_sym_8036 C.root), (C.S C.root).aux_sym_4058 _, fun y => ?_⟩
  have hc : (C.S y).aux_sym_6643 (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) =
      (C.S C.root).aux_sym_6643 (lam D (aux_sym_9590 (C.S C.root).aux_sym_6643 u)) :=
    aux_eq_lem_7864 _ _ ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 y))
      ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 C.root)) (hK y).1
      (((C.S y).aux_sym_4058 _).trans ((C.S C.root).aux_sym_4058 _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact aux_eq_lem_7864 _ _ ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 y))
    ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).aux_sym_4058 _).symm)

theorem aux_lt_lem_1296 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u → ∀ y,
      aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C x hx y
  have aux_sym_5024 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S a).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S a).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S a).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S a).w e) u) →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S b).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S b).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S b).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact lt_of_derivation_lem_28 hG hQ h_step_49137 h_step_31185 hB C b e' (lt_of_derivation_lem_52 h_step_49137.ne C hE (ha.2 e))
  have h_step_38872 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S a).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S a).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S a).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S a).w e) u) →
      (aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S b).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S b).aux_sym_6643 u ∧
        ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S b).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact aux_sym_5024 _ _ hbc ih
  have h_step_14939 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u ∧
      ∀ e, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S x).w e) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := lt_of_derivation_lem_66 (C.S x) e h_step_49137.ne 1 (by simpa using hx)
    simpa using this
  have h_step_50477 := h_step_38872 x C.root (h_step_14939 x (C.conn x)) hPx
  exact h_step_38872 C.root y (C.conn y) h_step_50477

theorem aux_ne_zero_lem_399 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → aux_sym_9748 L = 0 → (∀ y, (C.S y).aux_sym_6643 (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (aux_sym_9590 ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ aux_sym_9748 X = 0 ∧ X < L ^ 98 ∧ ∀ y, aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hz L hL h_step_15150 h_step_55136
  have hQ' := hQ K F D u h_step_49137 h_step_31185 B hB C
  obtain ⟨X, h_step_12402⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.fld_2792 C.root
  obtain ⟨d⟩ := AuxNs1941.nonempty_of_derivation_lem (C.S C.root) hBt.1
  have hBA := AuxNs1941.aux_ne_zero_lem_123 hG hQ K F D u h_step_49137 h_step_31185 B hB C C.root d
  have hX : X ≠ 0 := by rw [← h_step_12402 C.root]; exact hBA.2
  have h_step_54353 : aux_sym_9748 X = 0 := by
    have hodd : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← h_step_12402 C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, h_step_54353, ?_, h_step_12402⟩
  have htwo := AuxNs1941.eq_of_derivation_lem_635 (C.S C.root) d
  have aux_sym_4595 : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (AuxNs1941.aux_le_lem_8877 hG hQ K F D u h_step_49137 h_step_31185 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := valuation_ne_zero_lem hG K F D u h_step_49137 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    aux_sym_4595 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u h_step_49137 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    aux_sym_4595 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(h_step_55136 C.root).2 d] at hep
  have aux_sym_8119 := (le_of_valuation_lem_18 ((C.S C.root).w d) u (h_step_49137.ne 0)).1
  rw [← h_step_12402 C.root, ← hBA.1]
  have aux_sym_6505 : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have h_step_13662 : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : aux_sym_7087 D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← h_step_13662]
    set s := aux_sym_43 ((C.S C.root).w d) u
    set e := aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S C.root).w d) u
    have aux_sym_7598 : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact aux_lt_lem_1341 (pow_ne_zero 6 aux_sym_7598) (aux_lt_lem_634 hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← h_step_13662, hep]
    set s := aux_sym_43 ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 aux_sym_6505) hs1
    have := aux_lt_lem_634 h1 13
    exact this

theorem aux_ne_zero_lem_697 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → aux_sym_9748 L = 0 → (∀ y, (C.S y).aux_sym_6643 (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (aux_sym_9590 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ aux_sym_9748 Θ = 0 ∧ Θ < 1 ∧ ∀ y, aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hz L hL h_step_15150 h_step_55136
  obtain ⟨X, hX, h_step_54353, h_step_1819, h_step_12402⟩ := aux_ne_zero_lem_399 hG hQ K F D u h_step_49137 h_step_31185 B hB C hz L hL h_step_15150 h_step_55136
  obtain ⟨Θ, hΘ, h_step_13920, h_step_24436, -⟩ := aux_ne_zero_lem_57 hX hL h_step_54353 h_step_15150
  refine ⟨Θ, hΘ, h_step_13920, ?_, fun y => by rw [h_step_12402 y, h_step_24436]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [h_step_24436]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd h_step_1819 (not_lt.2 h2)

theorem aux_le_lem_5443 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem aux_le_lem_458 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem aux_le_lem_10445 {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem aux_le_lem_10476 {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem eq_of_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198
  rw [eq_of_derivation_lem_426 D δ g h]
  ring

theorem le_of_valuation_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : AuxStruct248 w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have h_step_26317 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have aux_sym_7115 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have h_step_29777 : w (aux_sym_4775 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have aux_sym_6872 : w (aux_sym_165 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have aux_sym_4181 : w (aux_sym_165 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold aux_sym_198
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le h_step_29777 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (aux_sym_165 D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' h_step_26317 (by rw [sq]; exact mul_le_mul' aux_sym_4181 aux_sym_4181)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (aux_sym_165 D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' aux_sym_7115 (by rw [sq]; exact mul_le_mul' aux_sym_6872 aux_sym_6872)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' aux_sym_6872 aux_sym_4181

theorem le_of_valuation_derivation_lem_329 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (aux_sym_7138 : aux_sym_49 2 w δ) (aux_sym_5848 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ (1 / x) k) ≤ max (w (aux_sym_4775 D δ x k)) (w (aux_sym_165 D k)) := by
  have a := le_of_valuation_derivation_lem_362 D aux_sym_7138 aux_sym_5848 hx hk
  have e : aux_sym_4775 D δ (1 / x) k = (aux_sym_4775 D δ x k + aux_sym_4775 D δ (1 / x) k) - aux_sym_4775 D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem le_of_valuation_lem_75 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem le_of_valuation_lem_206 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact le_of_valuation_lem_75 ha (by rw [Valuation.map_neg]; exact hb)

theorem aux_le_lem_3781 {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem of_derivation_lem_137 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    aux_sym_9676 D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        aux_sym_165 D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * aux_sym_165 D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have h_step_22360 : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold aux_sym_9676
  rw [AuxNs1941.eq_of_derivation_lem_398 D h0 h1, AuxNs1941.eq_of_derivation_lem_398 D h2 h3,
    AuxNs1941.eq_of_derivation_lem_398 D hs0 h3, neg_div, eq_of_derivation_lem_141,
    AuxNs1941.eq_of_derivation_lem_398 D h1 h3]
  rw [e2]
  unfold aux_sym_165
  simp only [map_neg, map_add]
  field_simp
  ring

theorem aux_eq_lem_6728 {F : Type} [Field F] {β U a l g aux_sym_5369 aux_sym_4354 aux_sym_3073 aux_sym_3093 : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : aux_sym_3073 = β ^ 2 * aux_sym_5369 + β * l * (a - l))
    (hY : aux_sym_3093 = (β / U) ^ 2 * aux_sym_4354 + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = aux_sym_3073 - U ^ 2 * aux_sym_3093 - 2 * (β ^ 2 * aux_sym_5369) +
      β ^ 2 * (aux_sym_4354 + aux_sym_5369 - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem of_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    aux_sym_1012 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * aux_sym_198 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * aux_sym_165 D (-s 1 / s 3) * (aux_sym_165 D ((s 0 + s 1) / s 3) - aux_sym_165 D (-s 1 / s 3)) := by
  unfold aux_sym_1012; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem le_of_valuation_derivation_lem_377 (hG : AuxNs1678) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (aux_sym_7138 : aux_sym_49 2 w δ) (frob : AuxStruct248 w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (aux_sym_198 D δ q (1 / U) (β / U) + aux_sym_198 D δ q U β - aux_sym_165 D U ^ 2) ≤
      w 2 * max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) ^ 2 := by
  have h_step_41701 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_41701
  have h_step_35783 := hG.1.1.2.1 K F D u hu w δ q h2 aux_sym_7138 frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have h_step_10499 : aux_sym_165 D (1 / U) = -aux_sym_165 D U := by
    rw [one_div]; exact AuxNs1941.eq_of_derivation_lem_443 D hU
  have wi : w (aux_sym_165 D (1 / U)) = w (aux_sym_165 D U) := by rw [h_step_10499, Valuation.map_neg]
  have h_step_20234 : w (aux_sym_4775 D δ U β) ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) :=
    le_max_left _ _
  have mU : w (aux_sym_165 D U) ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have aux_sym_8287 : w (aux_sym_165 D β) ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have h_step_18241 : w (aux_sym_4775 D δ (1 / U) β) ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) :=
    (le_of_valuation_derivation_lem_329 D aux_sym_7138 aux_sym_5848 hU hβ).trans (max_le h_step_20234 aux_sym_8287)
  have h_step_518 : size D w δ U β ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) :=
    max_le h_step_20234 (max_le mU aux_sym_8287)
  have h_step_468 : size D w δ (1 / U) β ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) :=
    max_le h_step_18241 (max_le (wi ▸ mU) aux_sym_8287)
  have h_step_33500 : size D w δ β (1 / U) ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) := by
    refine max_le ?_ (max_le aux_sym_8287 (wi ▸ mU))
    rw [eq_of_derivation_lem_426 D δ β (1 / U), Valuation.map_neg]; exact h_step_18241
  have h_step_41064 : size D w δ (1 / U) (1 / U) ≤
      max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : aux_sym_4775 D δ (1 / U) (1 / U) = 0 := by
      unfold aux_sym_4775; rw [AuxNs1941.eq_zero_of_derivation_lem_16]; simp
    rw [this, map_zero]; exact zero_le
  have h_step_32119 : size D w δ 1 β ≤ max (w (aux_sym_4775 D δ U β)) (max (w (aux_sym_165 D U)) (w (aux_sym_165 D β))) := by
    refine max_le ((le_of_valuation_derivation_lem_122 D aux_sym_7138 aux_sym_5848 β).trans aux_sym_8287) (max_le ?_ aux_sym_8287)
    have : aux_sym_165 D 1 = 0 := by unfold aux_sym_165; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (h_step_35783 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (h_step_35783 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have aux_sym_7858 := (h_step_35783 U β (1 / U) hU hβ hiU).1
  have aux_sym_755 := (h_step_35783 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at aux_sym_7858
  rw [mul_one] at aux_sym_755
  rw [wi, h_step_10499, neg_sq] at e2
  have aux_sym_2347 : aux_sym_198 D δ q (1 / U) (β / U) = aux_sym_198 D δ q (β * (1 / U)) (1 / U) := by
    rw [eq_of_derivation_lem_38, mul_one_div]
  have aux_sym_7377 : aux_sym_198 D δ q β (1 / U) = aux_sym_198 D δ q (1 / U) β := eq_of_derivation_lem_38 D δ q _ _
  have e : aux_sym_198 D δ q (1 / U) (β / U) + aux_sym_198 D δ q U β - aux_sym_165 D U ^ 2 =
      (aux_sym_198 D δ q (β * (1 / U)) (1 / U) - aux_sym_198 D δ q β (1 / U) - aux_sym_198 D δ q (1 / U) (1 / U)) +
      (aux_sym_198 D δ q (1 / U) (1 / U) - aux_sym_165 D U ^ 2) -
      (aux_sym_198 D δ q 1 β - aux_sym_198 D δ q U β - aux_sym_198 D δ q (1 / U) β) -
      (aux_sym_198 D δ q 1 β - aux_sym_198 D δ q 1 β - aux_sym_198 D δ q 1 β) := by
    rw [aux_sym_2347, aux_sym_7377]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_step_33500 h_step_41064) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact aux_sym_7858.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_step_518 h_step_468) 2))
  · exact aux_sym_755.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_step_32119 h_step_32119) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem le_of_valuation_derivation_lem_297 (hG : AuxNs1678) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : valuationDerivationDef_5 D w δ q u L Θ)
    (hO : One D w δ u L Θ) (aux_sym_9897 : aux_sym_43 w u = 1) :
    w (aux_sym_9676 D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, aux_sym_7138, frob, -, h_step_13830, hnn, -, h_step_14704, -, h_step_10213, -, -, h_step_36657⟩ := h
  obtain ⟨aux_sym_6910, hs, h_step_6656, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have h_step_41701 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_41701
  have h_step_28833 : w 2 ≤ 1 := h2.le
  have h_step_19229 : Θ ≤ 1 := h_step_36657.le
  have hle := AuxNs1941.le_of_valuation_lem_364 w u
  have aux_sym_1930 : aux_sym_4 w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have aux_sym_2099 : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = aux_sym_4 w u := by
    unfold aux_sym_43 at aux_sym_9897; rwa [div_eq_one_iff_eq aux_sym_1930] at aux_sym_9897
  have h_step_35356 : max (w (u 0)) (w (u 1)) = aux_sym_4 w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [aux_sym_2099] at this
  have h_step_2920 : max (w (u 2)) (w (u 3)) = aux_sym_4 w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [aux_sym_2099] at this
  have h_step_28075 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_step_13929 : w (u 2 + u 3) < aux_sym_4 w u := by rw [h_step_28075, Valuation.map_neg]; exact hs
  have h_step_39727 : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [h_step_35356] at this; rw [this] at hs; exact lt_irrefl _ hs
  have h_step_23490 : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [h_step_2920] at this; rw [this] at h_step_13929; exact lt_irrefl _ h_step_13929
  have aux_sym_6643 : w (u 0) = aux_sym_4 w u := by rw [← h_step_35356, h_step_39727, max_self]
  have aux_sym_3055 : w (u 1) = aux_sym_4 w u := by rw [← h_step_39727]; exact aux_sym_6643
  have h_step_14579 : w (u 2) = aux_sym_4 w u := by rw [← h_step_2920, h_step_23490, max_self]
  have aux_sym_9490 : w (u 3) = aux_sym_4 w u := by rw [← h_step_23490]; exact h_step_14579
  have wall : ∀ i, w (u i) = aux_sym_4 w u := by
    intro i; fin_cases i
    exacts [aux_sym_6643, aux_sym_3055, h_step_14579, aux_sym_9490]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self aux_sym_1930]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [aux_sym_3055]; exact hs
  have h_step_3689 : aux_sym_9590 w u = u := by unfold aux_sym_9590; simp [h_step_39727, h_step_23490]
  rw [h_step_3689] at aux_sym_6910 h_step_6656
  obtain ⟨-, c2, aux_sym_10146, -, aux_sym_4544⟩ := h_step_6656 aux_sym_9490
  rw [if_pos hc, rat 1 3, mul_one] at aux_sym_4544
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at aux_sym_10146
  have h_step_54988 : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le h_step_28833))
      (pow_le_pow_right_of_le_one' h_step_19229 (by norm_num))
  have h_step_53386 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le h_step_19229
  have h_step_40010 : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans h_step_54988
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_45916 : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have h_step_23455 : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : aux_sym_165 D (-u 1 / u 3) = lam D u := by
    rw [neg_div, eq_of_derivation_lem_141]; rfl
  have wl : w (aux_sym_165 D (-u 1 / u 3)) = L := by rw [hl, aux_sym_6910]
  have h_step_41741 : lam D u ≠ 0 := fun e => h_step_14704 (by rw [← aux_sym_6910, e, map_zero])
  have h_step_51267 : w (aux_sym_165 D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : aux_sym_165 D (u 0 / u 1) = aux_sym_6470 D u * lam D u := by
      unfold aux_sym_6470; exact (div_mul_cancel₀ _ h_step_41741).symm
    rw [e, map_mul, aux_sym_6910, mul_pow]
    exact mul_le_mul' (aux_sym_10146.trans h_step_54988) le_rfl
  have h_step_34809 : w (((u 0 + u 1) / u 3) * aux_sym_165 D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := of_derivation_lem_221 D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * aux_sym_165 D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * aux_sym_165 D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine le_of_valuation_lem_75 ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' h_step_40010 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact h_step_51267
  have h_step_54296 : (w ((u 0 + u 1) / u 3) * w (aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have h_step_24347 : u 1 * aux_sym_8883 D δ u = ((u 0 + u 1) / u 3) * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold aux_sym_8883; field_simp
    rw [h_step_24347, map_div₀, aux_sym_6910, div_pow] at aux_sym_4544
    have h_step_5768 : w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 h_step_14704)).1 aux_sym_4544
    have aux_sym_5035 := le_of_valuation_derivation_lem_363 D aux_sym_7138 aux_sym_5848 (div_ne_zero h1 h3) h_step_45916
    rw [← neg_div] at aux_sym_5035
    have h_step_22545 : w ((u 0 + u 1) / u 3) * w (aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * aux_sym_165 D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - aux_sym_4775 D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl aux_sym_5035
    refine (pow_le_pow_left₀ zero_le h_step_22545 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * aux_sym_165 D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact aux_le_lem_5443 h_step_19229 h_step_34809
    · rw [max_eq_left hh]; exact aux_le_lem_458 h_step_19229 h_step_5768
  have h_step_49599 : (w ((u 0 + u 1) / u 3) * w (aux_sym_165 D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    aux_le_lem_5443 h_step_19229 (by rw [wl, mul_pow]; exact mul_le_mul' h_step_40010 le_rfl)
  have h_step_16294 : (w ((u 0 + u 1) / u 3) * w (aux_sym_165 D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    aux_le_lem_5443 h_step_19229 (by rw [← map_mul]; exact h_step_34809)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (aux_sym_165
      D (-u 1 / u 3))) (w (aux_sym_165 D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := aux_le_lem_3781 h_step_54296 (aux_le_lem_3781 h_step_49599 h_step_16294)

  have hK : w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_step_10213]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have h_step_44979 : aux_sym_7087 D w u := ⟨hnn, hc, by rw [aux_sym_9490, ← aux_sym_3055]; exact hc⟩
  have hac := AuxNs1941.aux_eq_lem_16038 u
  have h_step_42038 : aux_sym_7087 D w (aux_sym_648 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [AuxNs1941.eq_of_valuation_derivation_lem_10, hac, AuxNs1941.eq_of_valuation_derivation_lem_352]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [aux_sym_9490]; exact h_step_13929
    · show w (u 2 + u 3) < w (u 1)
      rw [aux_sym_3055]; exact h_step_13929
  have aux_sym_3759 : w (aux_sym_1012 D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_step_13830 1 (aux_sym_1012 D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨h_step_44979, rfl⟩)
    rw [hK] at n'
    unfold aux_sym_344 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have aux_sym_7699 : (∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0 =
        aux_sym_1012 D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [aux_sym_7699] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (aux_sym_1012 D δ q (aux_sym_648 u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_step_13830 (swap 0 2 * swap 1 3) (aux_sym_1012 D δ q (aux_sym_648 u) / aux_sym_648 u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨h_step_42038, rfl⟩)
    rw [hK] at n'
    unfold aux_sym_344 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have aux_sym_7699 : (∏ i, aux_sym_648 u i) ^ 2 * (aux_sym_1012 D δ q (aux_sym_648 u) / aux_sym_648 u 0) ^ 7 / aux_sym_648 u 0 =
        aux_sym_1012 D δ q (aux_sym_648 u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (aux_sym_1012 D δ q (aux_sym_648 u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [aux_sym_7699] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have h_step_32089 : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination h_step_28075
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [h_step_32089]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have h_step_36949 : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [h_step_32089, neg_div, Valuation.map_neg, rat]
  have h_step_32931 : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have h_step_970 : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [h_step_32931, rat]
  have aux_sym_7998 : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := of_derivation_lem_71 D δ q u h1b
  have hY := of_derivation_lem_71 D δ q (aux_sym_648 u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show aux_sym_648 u 0 = u 2 from rfl, show aux_sym_648 u 1 = u 3 from rfl,
    show aux_sym_648 u 3 = u 1 from rfl] at hY
  have h_step_11751 : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have h_step_32519 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [h_step_28075]; field_simp
  have h_step_10499 : aux_sym_165 D (1 / (-u 1 / u 3)) = -aux_sym_165 D (-u 1 / u 3) := by
    rw [one_div]; exact AuxNs1941.eq_of_derivation_lem_443 D h_step_23455
  have h_step_31225 : aux_sym_165 D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = aux_sym_165 D ((u 0 + u 1) / u 3) - aux_sym_165 D (-u 1 / u
      3) :=
    AuxNs1941.eq_of_derivation_lem_398 D h_step_45916 h_step_23455
  rw [h_step_11751, h_step_32519, h_step_10499, h_step_31225] at hY
  have h_step_8354 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := of_derivation_lem_137 D hu.ne h_step_8354 hs0
  have h_step_7688 := aux_eq_lem_6728 h_step_23455 hg hX hY
  have aux_sym_8407 : w (aux_sym_1012 D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, h_step_36949, one_pow, mul_one]; exact aux_sym_3759
  have aux_sym_6691 : w ((-u 1 / u 3) ^ 2 * (aux_sym_1012 D δ q (aux_sym_648 u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, aux_sym_7998, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := le_of_valuation_derivation_lem_9 D frob h_step_23455 h_step_45916
  have aux_sym_5404 : w (2 * (((u 0 + u 1) / u 3) ^ 2 * aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (aux_le_lem_10445 hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := le_of_valuation_derivation_lem_377 hG hu h2 aux_sym_7138 frob h_step_23455 h_step_45916
  have aux_sym_9087 : w (((u 0 + u 1) / u 3) ^ 2 * (aux_sym_198 D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      aux_sym_165 D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (aux_le_lem_10445 hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (aux_sym_198 D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - aux_sym_165 D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (aux_sym_165 D (-u 1 / u 3))) (w (aux_sym_165 D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have aux_sym_7089 : w (2 * (((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * aux_sym_165 D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact aux_le_lem_10476 h_step_40010 h_step_34809 h_step_19229
  have h_step_26222 := le_of_valuation_lem_75 (le_of_valuation_lem_75 (le_of_valuation_lem_206 (le_of_valuation_lem_206 aux_sym_8407 aux_sym_6691)
    aux_sym_5404) aux_sym_9087) aux_sym_7089
  rw [← h_step_7688] at h_step_26222
  simp only [map_mul, wl, h_step_970, h_step_36949, mul_one, mul_pow] at h_step_26222
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at h_step_26222
  exact le_of_mul_le_mul_right h_step_26222 (pow_pos (zero_lt_iff.2 h_step_14704) 7)

theorem aux_lt_lem_365 : AuxNs1678 → auxDef_3171 → auxDef_8836 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 u ∧
      ∀ d, aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).aux_sym_6643 (lam D (aux_sym_9590 (C.S y).aux_sym_6643 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (aux_sym_9590 ((C.S y).w d) u)) = L) →
    (∀ y, aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, aux_sym_5167.AuxNs1603.auxDef_8484 u (C.S y) L Θ) →
    ∀ y, aux_sym_5167.AuxNs1603.aux_decl_789 u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C hz L Θ h_step_55136 h_step_10213 hN y aux_sym_9897
  obtain ⟨q0, aux_sym_2439⟩ := (AuxNs1941.aux_le_lem_4507 hG hQ K F D u h_step_49137 h_step_31185 B hB C y).1
  have h_step_45557 := (AuxNs1941.aux_le_lem_4507 hG hQ K F D u h_step_49137 h_step_31185 B hB C y).2 q0 aux_sym_2439
  have aux_sym_4595 : (C.S y).aux_sym_6643 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, h_step_15150, hΘ, h_step_13920, h_step_36657, hO, -⟩ := hN y
  exact le_of_valuation_derivation_lem_297 hG h_step_49137 ⟨aux_sym_4595, (C.S y).aux_sym_1668, aux_sym_2439, h_step_45557.1, h_step_45557.2, (hz y).1, (h_step_55136 y).1, hL, h_step_15150,
    h_step_10213 y, hΘ, h_step_13920, h_step_36657⟩ hO aux_sym_9897

end ValuationDerivationNs19

theorem aux_lem_14537 : auxDef_2896 := by
  intro hG hQ K F _ _ _ _ _ D u h_step_49137 h_step_31185 B hB C x hx
  have hz := ValuationDerivationNs19.aux_lt_lem_1296 hG hQ K F D u h_step_49137 h_step_31185 B hB C x hx
  obtain ⟨L, hL, h_step_15150, h_step_55136⟩ := ValuationDerivationNs19.ne_zero_of_derivation_lem_17 hG hQ h_step_49137 h_step_31185 hB C hz
  obtain ⟨Θ, hΘ, h_step_13920, h_step_36657, h_step_10213⟩ :=
    ValuationDerivationNs19.aux_ne_zero_lem_697 hG hQ K F D u h_step_49137 h_step_31185 B hB C hz L hL h_step_15150 h_step_55136
  have hN : ∀ y, aux_sym_5167.AuxNs1603.auxDef_8484 u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, aux_sym_2439⟩ := (ValuationDerivationNs19.AuxNs1941.aux_le_lem_4507 hG hQ K F D u h_step_49137 h_step_31185 B hB C y).1
    have h_step_45557 := (ValuationDerivationNs19.AuxNs1941.aux_le_lem_4507 hG hQ K F D u h_step_49137 h_step_31185 B hB C y).2 q0 aux_sym_2439
    have aux_sym_4595 : (C.S y).aux_sym_6643 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, h_step_15150, hΘ, h_step_13920, h_step_36657, ?_, fun e => ?_⟩
    · exact ValuationDerivationNs19.of_valuation_derivation_lem hG h_step_49137
        ⟨aux_sym_4595, (C.S y).aux_sym_1668, aux_sym_2439, h_step_45557.1, h_step_45557.2, (hz y).1, (h_step_55136 y).1, hL, h_step_15150, h_step_10213 y, hΘ, h_step_13920, h_step_36657⟩
    · have htwo := ValuationDerivationNs19.AuxNs1941.eq_of_derivation_lem_635 (C.S y) e
      have hBC := ValuationDerivationNs19.AuxNs1941.aux_le_lem_8877 hG hQ K F D u h_step_49137 h_step_31185 B hB C y e
      have hBA := (ValuationDerivationNs19.AuxNs1941.aux_ne_zero_lem_123 hG hQ K F D u h_step_49137 h_step_31185 B hB C y e).1
      have h_step_20664 : (C.S y).w e 2 < 1 := by rw [htwo]; exact aux_sym_4595
      exact ValuationDerivationNs19.of_valuation_derivation_lem hG h_step_49137
        ⟨h_step_20664, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (h_step_55136 y).2 e, hL, h_step_15150,
          hBA.trans (h_step_10213 y), hΘ, h_step_13920, h_step_36657⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    ValuationDerivationNs19.aux_lt_lem_365 hG hQ K F D u h_step_49137 h_step_31185 B hB C hz L Θ h_step_55136 h_step_10213 hN y⟩⟩

end aux_sym_5167.AuxNs1603
