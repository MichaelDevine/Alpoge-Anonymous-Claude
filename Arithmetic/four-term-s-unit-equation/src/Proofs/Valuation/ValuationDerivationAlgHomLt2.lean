import Proofs.Valuation.ValuationDerivationAlgHomDefs

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F}
  {u θ η : Fin 4 → F} {B : Set F} {T : (F → F) → (F → F) → Set F} {C : AuxNs2334 D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
omit [IsAlgClosed K] [CharZero F] in
theorem aux_sym_2191.aux_sym_117 {aux_sym_2926 : C.V → Prop} {A : aux_sym_10287 C → Prop} (R : aux_sym_2191 C aux_sym_2926 A) (f : (F → F) → F) {Y : Γ} (aux_sym_3415 : Y ≠ 0)
    (hY : aux_sym_9748 Y = 0) (hT : ∀ e, f (aux_decl_102 C e) ∈ aux_sym_2464 C e) (hC : ∀ x, ¬ aux_sym_2926 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).aux_sym_6643 (f ((C.S x).δ d)) →
      (C.S x).aux_sym_6643 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).aux_sym_6643 (f ((C.S x).δ d)))
    (hB : ∀ e : aux_sym_10287 C, aux_sym_2926 e.1 → A e → W C e (f (aux_decl_102 C e)) < Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e (f (aux_decl_102 C e)))) (e : aux_sym_10287 C) (h : A e) :
    W C e (f (aux_decl_102 C e)) < Y := by
  have k := R.le f aux_sym_3415 hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => aux_sym_7842 _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).aux_sym_8492 ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace aux_sym_8455
variable (h : aux_sym_8455 E u θ η C t) (hz : ∀ x m, AuxNs149 u m (C.S x).aux_sym_6643 → (C.S x).aux_sym_6643 (aux_sym_2275 (aux_sym_130 m u) * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) ^ 4) ≤ t ^ 12)
include h
omit [IsAlgClosed K] in
theorem aux_sym_8421 (x : C.V) : (C.S x).aux_sym_6643 4 < t := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.aux_decl_148 h.aux_decl_162
include hz
omit [IsAlgClosed K] in
theorem aux_le_lem_7594 {x : C.V} (a : AuxNs149 u m (C.S x).aux_sym_6643) {y : F} (p : aux_sym_3628 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (C.S x).aux_sym_6643 y) :
    (C.S x).aux_sym_6643 (y ^ 7 * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ)) ≤ (C.S x).aux_sym_6643 8 := by
  have k := hz x m a
  rw [map_mul, aux_sym_2275, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.aux_sym_5889, ← map_mul, ← h.aux_sym_5862 x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).aux_sym_6643 (by ring)).trans_le k).trans_eq (congrArg (C.S x).aux_sym_6643 (by norm_num))
omit [IsAlgClosed K] in
theorem aux_sym_76 {x : C.V} (a : AuxNs149 u m (C.S x).aux_sym_6643) {y : F} (p : aux_sym_3628 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (C.S x).aux_sym_6643 y) (d d' : (C.S x).Dir) :
    (C.S x).aux_sym_6643 (aux_sym_7019 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d') 1 - aux_sym_7019 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).aux_sym_6643 (aux_sym_157 (aux_sym_130 m u) 0 * (aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d') - aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d)) ^ 4) < t ^ 4 ∧
    (y = 1 → (C.S x).aux_sym_6643 (AuxStruct291 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d') - AuxStruct291 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d)) < t) ∧
    (C.S x).aux_sym_6643 (aux_sym_2033 E (aux_sym_130 m u) ((C.S x).δ d') - aux_sym_2033 E (aux_sym_130 m u) ((C.S x).δ d)) ≤ t * max 1 ((C.S x).aux_sym_6643 (aux_sym_2701 E (aux_sym_130 m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := aux_le_lem_628 (C.S x) d d'
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := p.shift (h.aux_le_lem_7594 hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / ι c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 aux_sym_6438
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.aux_sym_8421 x), aux_sym_6438⟩
  rw [map_mul, p.aux_sym_5889, ← map_mul, show (28 : ℕ) = 7 * 4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.aux_sym_8421 x)) zero_le' four_ne_zero
theorem aux_sym_5691 {e : aux_sym_10287 C} (a : AuxNs149 u m (W C e)) : W C e (aux_sym_10006 E (aux_sym_130 m u)) = 1 ∧ W C e (aux_sym_2701 E (aux_sym_130 m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.aux_sym_283 a.up
  have a1 := h.aux_decl_238 e (by decide) p.p1
  have a3 := h.aux_decl_238 (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).aux_sym_6643 (by simp only [aux_sym_6886, aux_sym_2701]; ring)).trans_le
    ((C.S e.1).aux_sym_6643.map_sub_le p.p2 p.p1))
  have k : W C e (-(aux_sym_2701 E (aux_sym_130 m u) 1 3 * aux_sym_2701 E (aux_sym_130 m u) 2 3 * (aux_sym_2701 E (aux_sym_130 m u) 2 3 - aux_sym_2701 E (aux_sym_130 m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.aux_decl_238 e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [aux_sym_2701, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((aux_lt_lem_1175 _ _ aux_lem_10182 ((p.aux_sym_2850 (h.aux_le_lem_7594 hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem aux_decl_395 {e : aux_sym_10287 C} {v : Valuation F Γ} {z f : F} {n : ℕ} (c : aux_sym_9950 E u θ η C m e v z n) (hf : f ∈ aux_sym_4070 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e))
    {Y : Γ} (aux_sym_3415 : Y ≠ 0) (hY : aux_sym_9748 Y = 0) (a : W C e f = Y) : v f = 1 :=
  aux_eq_lem_13886 c.pl (fun z => aux_sym_3415 (by rw [← a, z, map_zero])) ((c.tm _ (h.aux_sym_2179 e m hf)).1.symm.trans ((congrArg aux_sym_9748 a).trans hY))
theorem ne_zero_of_valuation_lem_25 {e : aux_sym_10287 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : aux_sym_9950 E u θ η C m e v z n) (a : AuxNs149 u m (W C e)) :
    aux_decl_102 C e (aux_sym_157 (aux_sym_130 m u) 0) / aux_sym_157 (aux_sym_130 m u) 0 ∈ v.valuationSubring ∧ v (aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e) ^ 4) ≤ 1 ∧
      (n ≠ 0 → v (aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e) ^ 4) = 1 → n = 8) := by
  have x0 : aux_decl_102 C e (aux_sym_157 (aux_sym_130 m u) 0) / aux_sym_157 (aux_sym_130 m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (aux_lt_lem_1207 v (c.reg.toAuxStruct54.aux_sym_6713 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := aux_lem_13051 (c.hd (aux_decl_181 E (aux_sym_130 m u)))
  obtain ⟨b, aux_sym_8407, b', aux_sym_6691, e1⟩ := c.reg.aux_sym_3429 (fun z => by simpa [z] using (h.aux_sym_5691 hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e)) c.pl c.ht c.reg.aux_sym_6275 (c.reg.toAuxStruct54.aux_sym_6713 0) c.hm (neg_mem c.reg.aux_sym_74.2.1) aux_sym_8407 aux_sym_6691
    (by rwa [c.reg.toAuxStruct54.aux_sym_3928]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem aux_sym_10462 {x : C.V} (a : AuxNs3684 u (C.S x)) (m : Fin 4) : AuxNs4419 E (C.S x) (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (C.q x) := by
  have b := h.toAuxStruct65.aux_decl_215 a
  have g : ∀ i, aux_sym_157 (aux_sym_130 m u) i = -u (aux_sym_130 m id i) / u (aux_sym_130 m id 3) := fun i => by rw [aux_sym_157, aux_sym_9750 u m i, aux_sym_9750 u m 3]
  refine ⟨h.aux_sym_653 b m, h.aux_le_lem_7594 hz (b.aux_decl_7 m) (h.aux_sym_653 b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (aux_sym_130 m id i) (aux_sym_130 m id 3), fun i => k (aux_sym_130 m id i) (aux_sym_130 m id 3), fun d i => by
      rw [aux_sym_9750 θ m i, aux_sym_9750 θ m 3, aux_sym_9750 η m i, aux_sym_9750 η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (aux_ne_lem_244 m _ _ (by decide)) (aux_ne_lem_244 m _ _ (by decide)) (aux_ne_lem_244 m _ _ (by decide)),
      h.hH x b d _ _ _ (aux_ne_lem_244 m _ _ (by decide)) (aux_ne_lem_244 m _ _ (by decide)) (aux_ne_lem_244 m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.aux_sym_1771 (aux_sym_130 m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.aux_sym_1771 (aux_sym_130 m id 3)
    exact ⟨c1 - c2, by rw [aux_sym_9750 θ m i, aux_sym_9750 θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k : ∀ m i : Fin 4, aux_sym_130 m id (aux_sym_130 m id i) = i := by decide
    exact ⟨aux_sym_130 m id i, aux_sym_130 m id j, by rw [aux_sym_9750 u m (aux_sym_130 m id i), aux_sym_9750 u m (aux_sym_130 m id j), k, k]; exact c⟩
theorem aux_sym_1216 (hw : ∀ e m, aux_sym_10453 u m (W C e) → W C e (aux_sym_2275 (aux_sym_130 m u) * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) ^ 4) ≤ t ^ 12) : False := by
  have N := h.toAuxStruct65
  haveI := C.finite
  have d0 := fun x => (N.aux_decl_308 x).some
  obtain ⟨x0, aux_sym_3119, top⟩ := Set.exists_max_image {x | AuxNs3684 u (C.S x)}
    (fun x => max t ((C.S x).aux_sym_6643 (AuxStruct291 E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).aux_sym_6643 (AuxStruct291 E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have aux_sym_4655 : t ≤ Y := hY ▸ le_max_left _ _
  have aux_sym_3415 := h.aux_decl_148.trans_le aux_sym_4655
  obtain ⟨y, hy⟩ : ∃ y : K, (C.S x0).aux_sym_6643 (ι y) = Y := by
    rcases max_choice t ((C.S x0).aux_sym_6643 (AuxStruct291 E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have h_step_25304 : aux_sym_9748 Y = 0 := by rw [← hy, (C.S x0).aux_sym_4058]
  have h_step_17454 : aux_sym_9748 (Y ^ 4) = 0 := by rw [← hy, ← map_pow, (C.S x0).aux_sym_4058]
  have la : ∀ x, AuxNs3684 u (C.S x) → ∀ d m,
      (C.S x).aux_sym_6643 (AuxStruct291 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) - AuxStruct291 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).aux_sym_6643 (aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) - AuxStruct291 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).aux_sym_6643 (AuxStruct291 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).aux_sym_6643 (aux_sym_7019 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.aux_sym_10462 hz a 0
    have aux_sym_8407 : (C.S x).aux_sym_6643 (AuxStruct291 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) - AuxStruct291 E u θ η ((C.S x).δ d)) < t :=
      (v.pt.aux_sym_7536 v.hz (aux_lem_32320 _ d) m).trans_lt (h.aux_sym_8421 x)
    have aux_sym_6691 : (C.S x).aux_sym_6643 (AuxStruct291 E u θ η ((C.S x).δ d) - AuxStruct291 E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.aux_sym_76 hz ((N.aux_decl_215 a).aux_decl_7 0) v.pt (d0 x) d).2.2.1 rfl
    have aux_sym_5404 := ((C.S x).aux_sym_6643.map_add_lt aux_sym_8407 aux_sym_6691).trans_le aux_sym_4655
    rw [sub_add_sub_cancel] at aux_sym_5404
    have aux_sym_9087 := (C.S x).aux_sym_6643.map_add_le aux_sym_5404.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at aux_sym_9087
    obtain ⟨aux_sym_7089, aux_sym_4226⟩ := (h.aux_sym_10462 hz a m).aux_sym_1895 d ((h.two x).trans_le aux_sym_4655) aux_sym_9087
    have aux_sym_3940 := (C.S x).aux_sym_6643.map_add_lt aux_sym_4226 aux_sym_5404
    rw [sub_add_sub_cancel] at aux_sym_3940
    exact ⟨aux_sym_5404, aux_sym_3940, aux_sym_9087, aux_sym_7089⟩
  have aux_sym_4330 : ∀ {A : aux_sym_10287 C → Prop} (m : Fin 4), aux_sym_2191 C (fun x => AuxNs3684 u (C.S x)) A → (∀ e, A e → AuxNs149 u m (W C e)) →
      ∀ e, A e → W C e (aux_sym_7019 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e) 1) ≤ Y := fun m R o => R.le (fun δ => aux_sym_7019 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) δ 1) aux_sym_3415.ne' h_step_25304
    (fun e => h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.aux_sym_283 (o _ a).up
      exact ((h.aux_sym_76 hz (o _ a).up p d d').1.trans aux_sym_4655).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun R r _ g => r.aux_sym_74.2.2 g) fun v z n c =>
      c.reg.aux_sym_74.2.2 (aux_lem_26548 (h.aux_decl_395 c (by simp [aux_sym_4070]) one_ne_zero aux_lem_10182 (h.aux_sym_5691 hz (o e a)).1))
  have aux_sym_3178 := N.aux_lem_1124.le (fun δ => AuxStruct291 E (aux_sym_130 0 u) (aux_sym_130 0 θ) (aux_sym_130 0 η) δ) aux_sym_3415.ne' h_step_25304 (fun e => h.aux_sym_2179 e 0 (by simp [aux_sym_4070]))
    (fun x _ d d' a b => (((h.aux_sym_76 hz (a.aux_decl_7 0).up (h.aux_sym_653 (fun i => aux_sym_9352 _ d (a i)) 0) d d').2.2.1 rfl).trans_le aux_sym_4655).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.aux_decl_7 0) (h.aux_sym_2179 e 0 (by simp [aux_sym_4070]))
      (fun R r g _ => (r.aux_decl_202 g).2.2.2.1) fun v z n c => (c.reg.aux_decl_202 (h.mem_of_valuation_lem_2 c a)).2.2.2.1
  have aux_sym_2906 : ∀ m x, ¬ AuxNs3684 u (C.S x) → ∀ d d', aux_sym_10453 u m (W C ⟨x, d⟩) →
      Y ^ 4 ≤ (C.S x).aux_sym_6643 (aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) ^ 4) → (C.S x).aux_sym_6643 (aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d') ^ 4 -
        aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) ^ 4) < (C.S x).aux_sym_6643 (aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) ((C.S x).δ d) ^ 4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.aux_sym_283 (N.aux_sym_6833 _ m a).up
    exact lt_of_valuation_lem_139 _ (((h.aux_sym_76 hz (N.aux_sym_6833 _ m a).up p d d').2.1.trans_le (pow_le_pow_left' aux_sym_4655 4)).trans_le b)
  have aux_sym_10653 := fun m => (N.aux_lem_9108 m).le (fun δ => aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) δ ^ 4) (pow_pos aux_sym_3415 4).ne' h_step_17454
    (fun e => h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun x a d d' b c => aux_sym_2906 m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).aux_sym_6643.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.aux_decl_215 a).aux_sym_6713 h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.aux_sym_6833 e m a) (h.aux_sym_2179 e m (by simp [aux_sym_4070]))
      (fun R r g _ => (r.aux_decl_202 g).2.2.2.2.1 fun z => by simpa [z] using (h.aux_sym_5691 hz (N.aux_sym_6833 e m a)).1)
      fun v z n c => (h.ne_zero_of_valuation_lem_25 hz c (N.aux_sym_6833 e m a)).2.1
  obtain ⟨e0, m, s0, aux_sym_5270⟩ : ∃ (e : aux_sym_10287 C) (m : Fin 4), aux_sym_10453 u m (W C e) ∧ W C e (aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e) ^ 4) = Y ^ 4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = AuxStruct291 E u θ η ((C.S x0).δ (d0 x0)) * ι y⁻¹ := ⟨_, rfl⟩
    have sc : ∀ (w : Valuation F Γ) x, w (ι y) = Y → w (x * ι y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have aux_sym_10634 := fun d => (alg_hom_eq_lem_27 (C.S x0) d y).trans hy
    have L1 : (C.S x0).aux_sym_6643 L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ aux_sym_3415, hY]; exact le_max_right _ _
    have aux_sym_10648 : ∀ {X}, (C.S x0).aux_sym_6643 (X - AuxStruct291 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).aux_sym_6643 (X * ι y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ aux_sym_3415]
    have aux_sym_7338 := N.aux_decl_215 aux_sym_3119
    have h_step_22266 : ∀ j, (C.S x0).aux_sym_6643 (aux_sym_157 u j) = 1 := (aux_sym_112 (h.aux_sym_653 aux_sym_7338 0)).1
    have val : ∀ d m {X}, AuxNs149 u m ((C.S x0).w d) → (C.S x0).aux_sym_6643 L = 1 →
        (C.S x0).aux_sym_6643 (X - AuxStruct291 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (aux_sym_157 u 0 * aux_sym_157 u 1 * aux_sym_157 u 2 * L ^ 4) =
          (C.S x0).w d (aux_sym_157 (aux_sym_130 m u) 0 * X ^ 4) / Y ^ 4 * (C.S x0).w d (aux_sym_157 u (aux_sym_130 m id 3)) ^ 4 := fun d m X a b c => by
      rw [aux_lem_16686 h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.aux_decl_137 h.ne (i := 1) (by decide),
        a.aux_decl_137 h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← aux_sym_3679 _ d ((aux_sym_10648 c).trans_eq b.symm), sc _ _ (aux_sym_10634 d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have aux_sym_10448 : (C.S x0).aux_sym_6643 L < 1 → (C.S x0).aux_sym_6643 (aux_sym_157 u 0 * aux_sym_157 u 1 * aux_sym_157 u 2 * L ^ 4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, h_step_22266, h_step_22266, h_step_22266, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v : AuxNs4419 E (C.S x0) u θ η (C.q x0) := h.aux_sym_10462 hz aux_sym_3119 0
    obtain ⟨d, i, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := v.exit ((C.fld_2792 x0).imp fun _ a => ⟨a.1, a.2.1, fun g aux_sym_6713 b d =>
        ⟨(a.2.2 g aux_sym_6713 b d).1, (a.2.2 g aux_sym_6713 b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).aux_sym_6643 _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ aux_sym_3415, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq aux_sym_3415.ne', div_eq_one_iff_eq aux_sym_3415.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => aux_sym_10648 (la x0 aux_sym_3119 d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [aux_sym_157, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (aux_lt_lem_1207 _ (h.ne 3)).ne'] at this
        have un : aux_sym_3254 u (W C ⟨x0, d⟩) := fun i => of_valuation_lem_9.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (aux_lt_lem_1175 _ d aux_lem_10182 c).le) fun c => ?_, ?_⟩
        · rw [← aux_sym_3679 _ d ((aux_sym_10648 (la x0 aux_sym_3119 d 0).1).trans_eq c.symm), sc _ _ (aux_sym_10634 d), div_le_one₀ aux_sym_3415]; exact aux_sym_3178 _ un
        · rw [sc _ _ (aux_sym_10634 d), div_le_one₀ aux_sym_3415]; exact aux_sym_4330 0 N.aux_lem_1124 (fun _ z => z.aux_decl_7 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (aux_sym_348.aux_lt_lem_159 _ d ((aux_sym_10448 c).trans_eq (by rw [map_pow, h_step_22266, one_pow]))).le⟩
        rcases aux_sym_9043 ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.aux_decl_7 0) c (la x0 aux_sym_3119 d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos aux_sym_3415 4), map_mul, a.aux_sym_6713 h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (aux_sym_3178 ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.aux_sym_6833 ⟨x0, d⟩ m a) c (la x0 aux_sym_3119 d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos aux_sym_3415 4)).2 (aux_sym_10653 m ⟨x0, d⟩ a)))⟩
    rw [aux_sym_157, map_div₀, Valuation.map_neg, div_lt_one₀ (aux_lt_lem_1207 _ (h.ne 3))] at aux_sym_8407
    have a : aux_sym_10453 u i (W C ⟨x0, d⟩) := aux_sym_8407.trans_le (aux_sym_896 _ _ _)
    rw [val d i (N.aux_sym_6833 _ i a) (L1.lt_or_eq.resolve_left fun c => aux_sym_5404.not_gt (aux_lt_lem_1175 _ d aux_lem_10182 (aux_sym_10448 c)))
      (la x0 aux_sym_3119 d i).2.1] at aux_sym_5404
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (aux_sym_10653 i _ a) ((one_le_div₀ (pow_pos aux_sym_3415 4)).1
      (aux_sym_5404.trans (mul_le_of_le_one_right' (pow_le_one' (aux_sym_6691 _) 4))))⟩
  have R := (N.aux_lem_9108 m).top (fun δ => aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) δ ^ 4) h_step_17454 (fun e => h.aux_sym_2179 e m (by simp [aux_sym_4070])) (aux_sym_2906 m) (aux_sym_10653 m)
  have h_step_30105 : ∀ {e v z n}, aux_sym_9950 E u θ η C m e v z n → aux_sym_10453 u m (W C e) ∧ W C e (aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_5372 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e) ^ 4) = Y ^ 4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.ne_zero_of_valuation_lem_25 hz c (N.aux_sym_6833 _ m a.1)).2.2 n0
    (h.aux_decl_395 c (by simp [aux_sym_4070]) (pow_pos aux_sym_3415 4).ne' h_step_17454 a.2)
  have aux_sym_6713 : ∀ e, aux_sym_10453 u m (W C e) → W C e (aux_sym_157 (aux_sym_130 m u) 0) < 1 := fun e a => ((N.aux_sym_6833 e m a).aux_sym_6713 h.ne).2.2 a
  have h_step_10668 := R.aux_sym_117 (fun _ => aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_2701 E (aux_sym_130 m u) 0 3 ^ 8) one_ne_zero aux_lem_10182 (fun e => h.aux_sym_2179 e m (by simp [aux_sym_4070]))
    (fun _ _ _ _ _ a => aux_sym_1626 (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.aux_decl_238 e (by decide) ((aux_sym_112 (h.aux_sym_653 (N.aux_decl_215 a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact aux_sym_6713 e b.1)
    fun e a => h.fin (N.aux_sym_6833 e m a.1) (h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun R r g _ => (r.aux_decl_202 g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.toAuxStruct54.aux_sym_3928] using aux_le_lem_714 c.pl c.ht c.reg.aux_sym_6275 (c.reg.toAuxStruct54.aux_sym_6713 0) c.hm (one_mem _) (zero_mem _)
        ((h_step_30105 c a).imp_right Eq.ge)
  have h_step_8056 := R.aux_sym_117 (fun δ => aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_2033 E (aux_sym_130 m u) δ ^ 8) (pow_pos h.aux_decl_148 8).ne' (h.tod 8) (fun e => h.aux_sym_2179 e m (by simp [aux_sym_4070]))
    (fun x nb d d' a b => by
      have o := (N.aux_sym_6833 _ m a.1).up
      obtain ⟨z, p⟩ := h.aux_sym_283 o
      refine lt_of_valuation_lem_139 _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.aux_sym_76 hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.aux_decl_148 8) ?_
      rcases max_choice 1 ((C.S x).aux_sym_6643 (aux_sym_2701 E (aux_sym_130 m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.aux_sym_6713 h.ne).2.2 (N.aux_lem_10884 nb a.1)
      · rw [← map_pow, ← map_mul]; exact aux_sym_10808 _ d aux_lem_10182 fun d' => h_step_10668 ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.aux_sym_10462 hz a m).aux_sym_4775 e.2).trans_eq (h.aux_sym_8248 e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.aux_decl_148 8) (aux_sym_6713 e b.1)))
    fun e a => h.fin (N.aux_sym_6833 e m a.1) (h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun R r g _ => (r.aux_decl_202 g).2.2.2.2.2.2) fun v z n c => by
      have := aux_le_lem_714 c.pl c.ht c.reg.aux_sym_6275 (c.reg.toAuxStruct54.aux_sym_6713 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.ne_zero_of_valuation_lem_25 hz c (N.aux_sym_6833 e m a.1)).1 (c.reg.all 1 (by decide)).1) ((h_step_30105 c a).imp_right Eq.ge)
      rw [c.reg.toAuxStruct54.aux_sym_3928] at this
      exact (congrArg v (by rw [aux_sym_2033]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [aux_sym_4070]) (aux_sym_157 (aux_sym_130 m u) 0) (by simp [aux_sym_4070])
  have fin := R.le (fun _ => 1 / aux_sym_157 (aux_sym_130 m u) 0) one_ne_zero aux_lem_10182 t1 (fun _ _ _ _ _ => aux_sym_1626)
    (fun e a _ => by rw [map_div₀, (N.aux_decl_215 a).aux_sym_6713 h.ne, map_one, div_one])
    (fun e a => h.fin (N.aux_sym_6833 e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.aux_sym_6833 e m a.1
      rcases h_step_30105 c a with rfl | rfl
      · rw [map_div₀, aux_eq_lem_13886 c.pl (c.reg.toAuxStruct54.aux_sym_6713 0) c.hm, map_one, div_one]
      refine ((aux_decl_348 c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.aux_decl_395 c (by simp [aux_sym_4070]) one_ne_zero aux_lem_10182 (h.aux_sym_5691 hz o).1) (h.aux_decl_395 c (by simp [aux_sym_4070]) one_ne_zero aux_lem_10182 (h.aux_sym_5691 hz o).2)
        (h.aux_decl_395 c (by simp [aux_sym_4070]) (pow_pos aux_sym_3415 4).ne' h_step_17454 a.2) ((h.aux_sym_8248 e).trans_lt h.aux_decl_162) (h.aux_sym_5691 hz o).1 (h.aux_sym_5691 hz o).2
        ((h.aux_sym_8248 e).trans_le aux_sym_4655) ?_ (aux_sym_4330 m (N.aux_lem_9108 m) (fun e => N.aux_sym_6833 e m) e a.1) (by rw [h.aux_sym_8248]; exact h_step_8056 e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | aux_sym_3129
        · rw [map_zero] at b ⊢; exact aux_lt_lem_1207 _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (aux_lt_lem_1207 _ aux_sym_3129)])
          rwa [map_div₀, div_le_one₀ (aux_lt_lem_1207 _ aux_sym_3129)] at this
      · have := hw e m a.1
        rw [map_mul, aux_sym_2275, map_div₀, map_mul, map_pow, o.aux_decl_137 h.ne (i := 1) (by decide), o.aux_decl_137 h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.aux_sym_8248]) e0 ⟨s0, aux_sym_5270⟩
  rw [map_div₀, map_one, div_le_one₀ (aux_lt_lem_1207 _ ((h.dt.aux_sym_130 m).aux_sym_6713 0))] at fin
  exact fin.not_gt (aux_sym_6713 e0 s0)
omit hz in
theorem aux_sym_2761 {e : aux_sym_10287 C} {v : Valuation F Γ} (b : valuationDef_6 (C.S e.1) (C.q e.1 e.2) (aux_sym_2464 C e) e.2 v) (i : Fin 4) :
    aux_sym_61 v u i = 0 ∨ aux_sym_61 v u i = 8 := by
  by_cases a : aux_sym_10453 u i (W C e)
  · obtain ⟨z, n, c⟩ := h.aux_sym_7311 (h.aux_sym_6833 e i a) b
    have := h.aux_sym_8847.resolve_left (fun k => h.aux_sym_1216 k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [aux_sym_61, aux_eq_lem_427 h.ne (fun i j => (b.2.2.2.2 _ (h.aux_sym_638 e i j)).2) (le_antisymm (aux_sym_896 _ _ _) (not_lt.1 a)), sub_self]
end aux_sym_8455

end aux_sym_5167.AuxNs1603
