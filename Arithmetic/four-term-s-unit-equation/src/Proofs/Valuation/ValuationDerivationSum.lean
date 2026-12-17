import Proofs.Valuation.ValuationDerivationAlgHomEq5

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

noncomputable def aux_decl_944 (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) : F :=
  if AuxNs4571 w v then (if w (aux_sym_165 D (v 0 / v 1)) < w (aux_sym_165 D (v 0 / v 3)) then (v 3 / v 1) ^ 2 * aux_sym_241 D v 2 3 1
    else (aux_sym_241 D v 1 3 3)⁻¹ * aux_sym_241 D v 0 1 3 ^ 2) else aux_sym_241 D v 2 3 1

theorem aux_sym_9970.aux_eq_zero_lem_2035 {v : Fin 4 → F} (s : aux_sym_9970 D v) : aux_sym_165 D (v 0 / v 1) = aux_sym_165 D (v 0 / v 3) - aux_sym_165 D (v 1 / v 3) ∧
    v 0 * aux_sym_165 D (v 0 / v 3) + v 1 * aux_sym_165 D (v 1 / v 3) + v 2 * aux_sym_165 D (v 2 / v 3) = 0 := by
  have h := congrArg D s.aux_decl_324
  simp only [map_add, map_zero] at h
  simp only [aux_eq_lem_13914 (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3 * h - D (v 3) * s.aux_decl_324

theorem aux_le_lem_1915 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b :=
  ((aux_sym_2097 ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le

theorem aux_sym_9247 {a b c x y z : F} (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : a * x + b * y + c * z = 0) :
    z = -(b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (1 - (x - y) / x) ^ 6)) / c := by
  have e : 1 - (x - y) / x = y / x := by field_simp; ring
  have f : b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (y / x) ^ 6) = b * y + a * x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h

theorem aux_lem_16571 {a b c d x y t T : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) : (d / b) ^ 2 * (b⁻¹ ^ 2 * (c * (d * (-(b * y * T) / c) ^ 7))) =
    -((d⁻¹ ^ 2 * (b * (d * y ^ 7)))⁻¹ * (d⁻¹ ^ 2 * (a * (b * t ^ 7))) ^ 2 * (T / (t / x) ^ 2) ^ 7) *
      ((d / c) ^ 6 / (-(a * x ^ 7) / (b * y ^ 7)) ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem aux_lem_30445 : auxDef_1244 := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, AuxNs1828 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.fld_2792 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (aux_lt_lem_1300 _).1 (C.S x).aux_sym_1668 h.1
  choose q0 hq using hq
  have aux_sym_8367 := s.aux_decl_290 σ
  have aux_sym_4960 := fun x d => hL.2.1 K F D u s _ _ _ ((aux_lt_lem_1300 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have aux_sym_4077 := fun x d k => aux_iff_lem_840 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have aux_sym_789 := fun x d => lt_of_valuation_lem_50 hA hB' hC hD hL aux_sym_8367 ((aux_lt_lem_1300 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [iff_of_valuation_lem_5 σ ((aux_sym_4960 x d).2.1 σ), (aux_sym_4077 x d k).2]; simp
  have aux_sym_849 := fun x => lt_of_valuation_lem_50 hA hB' hC hD hL aux_sym_8367 (aux_lt_lem_1300 (C.S x)).1 (C.S x).aux_sym_1668 (hq x) fun k => by
    rw [iff_of_valuation_lem_5 σ ((hL.2.1 K F D u s _ _ _ (aux_lt_lem_1300 _).1 (C.S x).aux_sym_1668 (hq x)).2.1 σ),
      (aux_sym_4077 x (C.aux_decl_308 s hB x).some k).1]; simp
  have aux_sym_10535 := fun w => aux_sym_9759 w u σ
  have aux_sym_5086 := aux_ne_zero_lem_545 s.ne f hB C sub
  have mu := fun δ a => aux_mem_lem_1255 one_pos (mem_of_derivation_lem D δ u (σ a))
  have aux_sym_1403 := fun δ a b => aux_mem_lem_1255 one_pos (aux_mem_lem_2792 (D := D) δ u (σ a) (σ b))
  have aux_sym_5495 := fun δ a b c => aux_sym_7224 (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => aux_lem_24445 s.ne (C.S x0) (i := σ i)
  have aux_sym_4002 := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨aux_sym_9003, aux_sym_6212⟩ := aux_sym_8367.aux_eq_zero_lem_2035
  have v0 := aux_sym_8367.ne 0; have v1 := aux_sym_8367.ne 1; have v2 := aux_sym_8367.ne 2; have v3 := aux_sym_8367.ne 3
  have aux_sym_10440 : ¬ AuxNs4571 (C.S x0).aux_sym_6643 v := fun o => nm 3 (fun d =>
    (AuxNs4571.aux_sym_303 aux_sym_8367 ⟨aux_sym_348.aux_lt_lem_159 _ d o.1, aux_sym_348.aux_lt_lem_159 _ d o.2⟩).2.trans (aux_sym_10535 _)) m
  obtain ⟨d0, aux_sym_4058⟩ : ∃ d, AuxNs4571 ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((aux_sym_789 x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (aux_sym_10535 _)) m
  have ne : aux_sym_241 D v 0 1 3 ≠ 0 ∧ aux_sym_241 D v 1 3 3 ≠ 0 := by
    have := ((aux_sym_789 x0 d0).1 aux_sym_4058).1
    rw [(aux_sym_4960 x0 d0).2.1] at this
    constructor <;> intro z <;> exact (aux_sym_4960 x0 d0).1 (by rw [← this, z]; simp)
  have h_step_18781 : aux_sym_165 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [aux_sym_241, z])
  have h_step_48573 : aux_sym_165 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [aux_sym_241, z])
  have h_step_29933 : aux_sym_165 D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [aux_sym_241, z] using (((aux_sym_789 x0 d0).1 aux_sym_4058).2).symm)
  have aux_sym_2758 : ∀ x d, AuxNs4571 ((C.S x).w d) v → (C.S x).w d (-(v 0 * aux_sym_165 D (v 0 / v 3) ^ 7) / (v 1 * aux_sym_165 D (v 1 / v 3) ^ 7)) = 1 :=
    fun x d o => by
      rw [show -(v 0 * aux_sym_165 D (v 0 / v 3) ^ 7) / (v 1 * aux_sym_165 D (v 1 / v 3) ^ 7) = -(aux_sym_241 D v 0 3 3 / aux_sym_241 D v 1 3 3) by
        unfold aux_sym_241; field_simp, Valuation.map_neg, map_div₀, ((aux_sym_789 x d).1 o).2, div_self (by simpa using ne.2)]
  have h_step_51309 : aux_sym_241 D v 2 3 1 ≠ 0 := by
    intro z
    have z : aux_sym_165 D (v 2 / v 3) = 0 := by simpa [aux_sym_241, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := aux_sym_4002 0 1 fun c => h_step_18781 (by rw [aux_sym_165]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o : AuxNs4571 ((C.S x).w d) v
    · have := aux_sym_2758 x d o
      rw [show aux_sym_165 D (v 0 / v 3) = -(v 1 * aux_sym_165 D (v 1 / v 3)) / v 0 by field_simp; linear_combination aux_sym_6212 - v 2 * z,
        show -(v 0 * (-(v 1 * aux_sym_165 D (v 1 / v 3)) / v 0) ^ 7) / (v 1 * aux_sym_165 D (v 1 / v 3) ^ 7) = (v 1 / v 0) ^ 6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((aux_sym_789 x d).2 o).1.trans ((aux_sym_789 x d).2 o).2.1.symm)
  have z0 : ∀ w, aux_decl_944 D w v ≠ 0 := fun w => by unfold aux_decl_944; split_ifs <;> simp [*]
  have dom : ∀ x d, aux_sym_6360 ((C.S x).w d (aux_decl_944 D ((C.S x).w d) v)) = aux_sym_6360 ((C.S x).w d (aux_decl_944 D (C.S x).aux_sym_6643 v)) ∧
      (C.S x).w d (aux_decl_944 D (C.S x).aux_sym_6643 v) ≤ (C.S x).w d (aux_decl_944 D ((C.S x).w d) v) ∧ (¬ AuxNs4571 (C.S x).aux_sym_6643 v → AuxNs4571 ((C.S x).w d) v →
      (C.S x).w d (aux_decl_944 D (C.S x).aux_sym_6643 v) < (C.S x).w d (aux_decl_944 D ((C.S x).w d) v)) := by
    intro x d
    by_cases o : AuxNs4571 (C.S x).aux_sym_6643 v
    · have aux_sym_9748 : ∀ d, AuxNs4571 ((C.S x).w d) v := fun d => ⟨aux_sym_348.aux_lt_lem_159 (C.S x) d o.1, aux_sym_348.aux_lt_lem_159 (C.S x) d o.2⟩
      simp only [aux_decl_944, o, aux_sym_9748 d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r aux_sym_6612 aux_sym_6612
      · exact ⟨rfl, le_rfl⟩
      · have aux_sym_3308 : ∀ w : Valuation F Γ, w (aux_sym_165 D (v 0 / v 1) / aux_sym_165 D (v 0 / v 3)) < 1 ↔ w (aux_sym_165 D (v 0 / v 1)) < w (aux_sym_165 D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := aux_sym_8492 (C.S x) d (fun d => aux_sym_2758 x d (aux_sym_9748 d)) ((aux_sym_3308 _).2 r) fun c => aux_sym_6612 ((aux_sym_3308 _).1 c)
        have e1 := aux_sym_2758 x d (aux_sym_9748 d)
        generalize hη : aux_sym_165 D (v 0 / v 1) / aux_sym_165 D (v 0 / v 3) = η at e0 t1 t2
        generalize he : -(v 0 * aux_sym_165 D (v 0 / v 3) ^ 7) / (v 1 * aux_sym_165 D (v 1 / v 3) ^ 7) = e at t1 t2 e1
        generalize hT : 1 - e * (1 - η) ^ 6 = T at t1 t2
        have h23 : aux_sym_165 D (v 2 / v 3) = -(v 1 * aux_sym_165 D (v 1 / v 3) * T) / v 2 := by
          rw [← hT, ← hη, ← he, aux_sym_9003]; exact aux_sym_9247 v1 v2 h_step_29933 h_step_48573 aux_sym_6212
        have id : (v 3 / v 1) ^ 2 * aux_sym_241 D v 2 3 1 = -((aux_sym_241 D v 1 3 3)⁻¹ * aux_sym_241 D v 0 1 3 ^ 2 * (T / η ^ 2) ^ 7) *
            ((v 3 / v 2) ^ 6 / e ^ 2) := by
          unfold aux_sym_241; rw [h23, ← hη, ← he]; exact aux_lem_16571 v0 v1 v2 v3 h_step_29933 h_step_48573 h_step_18781
        have aux_sym_5940 : (C.S x).w d η ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero h_step_18781 h_step_29933))
        have h_step_12735 : aux_sym_6360 ((C.S x).w d η ^ 2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, aux_sym_1385]
        have aux_sym_2778 : 1 ≤ (C.S x).w d (T / η ^ 2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 aux_sym_5940)]; exact t1
        have aux_sym_3129 : (C.S x).w d (T / η ^ 2) ≠ 0 := (zero_lt_one.trans_le aux_sym_2778).ne'
        have ly : aux_sym_6360 ((C.S x).w d (T / η ^ 2)) = 0 := by
          have a := aux_lem_10854 aux_sym_3129 aux_sym_5940
          rw [show (C.S x).w d (T / η ^ 2) * (C.S x).w d η ^ 2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ aux_sym_5940], h_step_12735] at a
          have b := aux_le_lem_1915 aux_sym_5940 t1
          have c := aux_le_lem_1915 ((zero_lt_iff.2 aux_sym_5940).trans_le t1).ne' t2
          rw [aux_sym_1385] at c; linarith
        have aux_sym_5336 : (C.S x).w d ((v 3 / v 2) ^ 6 / e ^ 2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((aux_sym_9748 d).aux_sym_303 aux_sym_8367).1, div_self (by simpa)]; simp
        have aux_sym_5555 : (C.S x).w d ((v 3 / v 1) ^ 2 * aux_sym_241 D v 2 3 1) =
            (C.S x).w d ((aux_sym_241 D v 1 3 3)⁻¹ * aux_sym_241 D v 0 1 3 ^ 2) * (C.S x).w d (T / η ^ 2) ^ 7 := by
          rw [id, map_mul, aux_sym_5336, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [aux_sym_5555]
        exact ⟨by rw [aux_lem_10854 (by simp [ne]) (pow_ne_zero _ aux_sym_3129), aux_lem_27474 aux_sym_3129, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ aux_sym_2778)⟩
      · exact absurd (aux_sym_348.aux_lt_lem_159 (C.S x) d aux_sym_6612) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases aux_sym_9748 : AuxNs4571 ((C.S x).w d) v
      swap
      · simp [aux_decl_944, o, aux_sym_9748]
      obtain ⟨aux_sym_8753, aux_sym_10939⟩ := aux_sym_9748.aux_sym_303 aux_sym_8367
      have aux_sym_9490 : (C.S x).aux_sym_6643 (v 3) = aux_sym_4 (C.S x).aux_sym_6643 v := of_valuation_lem_9.2 fun j => aux_sym_348.aux_le_lem_8242 (C.S x) d (of_valuation_lem_9.1 aux_sym_10939 j)
      have aux_sym_2416 : (C.S x).aux_sym_6643 (v 2) = aux_sym_4 (C.S x).aux_sym_6643 v := of_valuation_lem_9.2 fun j => aux_sym_348.aux_le_lem_8242 (C.S x) d (of_valuation_lem_9.1 (aux_sym_8753.trans aux_sym_10939) j)
      obtain ⟨-, aux_sym_3055, r⟩ := (aux_sym_849 x).2 o
      simp only [aux_decl_944, o, aux_sym_9748, aux_sym_348.aux_lt_lem_159 (C.S x) d (r aux_sym_2416 aux_sym_9490), if_true, if_false]
      have lt : (C.S x).w d (aux_sym_241 D v 2 3 1) < (C.S x).w d ((v 3 / v 1) ^ 2 * aux_sym_241 D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 aux_sym_9748.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, aux_sym_9490.trans aux_sym_3055.symm, div_self (by simpa), one_pow, one_mul]
  have aux_sym_4803 : ∀ x d, aux_sym_9748 ((C.S x).w d (aux_decl_944 D ((C.S x).w d) v)) ≤ aux_sym_9748 ((C.S x).w d (aux_decl_944 D (C.S x).aux_sym_6643 v)) := fun x d =>
    (((aux_sym_2097 (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat : ∀ x, (∀ d, 0 ≤ aux_sym_9748 ((C.S x).w d (aux_decl_944 D ((C.S x).w d) v))) → ∀ d, aux_sym_9748 ((C.S x).w d (aux_decl_944 D (C.S x).aux_sym_6643 v)) = 0 :=
    fun x h => eq_zero_of_sum_lem_4 ((C.S x).fin _) (fun a => (h a).trans (aux_sym_4803 x a)) ((C.S x).sum _).le
  obtain ⟨Y, -, h_step_25304, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (aux_decl_944 D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ aux_sym_4803 x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c : ∀ a b : F, a ∈ auxDef_1897 1 (aux_sym_1281 D ((C.S e.1).δ e.2) u) → b ∈ auxDef_1897 1 (aux_sym_1281 D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, iff_of_valuation_list_lem (fun g hg => (t g (sub _ _ hg)).2.2) (of_list_lem_4 (by norm_num) hb)
          (of_list_lem_4 (by norm_num) ha)]
      have z : aux_decl_944 D ((C.S e'.1).w e'.2) v = aux_decl_944 D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (aux_sym_1403 _ 0 1) (aux_sym_1403 _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.aux_lem_9355 he (sub _ _ ?_) n
      unfold aux_decl_944
      split_ifs
      · exact of_list_lem_4 (by norm_num) (mem_of_list_lem_15 (pow_ne_zero 2 (div_ne_zero v3 v1)) (mem_of_list_lem_56 2 (mem_of_list_lem_32 one_pos
          (mem_of_derivation_lem D _ u (σ 3)) (mem_of_derivation_lem D _ u (σ 1)) v1)) (aux_sym_5495 _ 2 3 1))
      · exact of_list_lem_4 (by norm_num) (mem_of_list_lem_15 (inv_ne_zero ne.2) (mem_of_list_lem_44 (aux_sym_5495 _ 1 3 3)) (mem_of_list_lem_56 2 (aux_sym_5495 _ 0 1 3)))
      · exact of_list_lem_4 (by norm_num) (aux_sym_5495 _ 2 3 1))
    (fun ⟨x, d⟩ => (aux_sym_5086 ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o : AuxNs4571 ((C.S x).w d) v
      swap
      · rw [aux_decl_944, if_neg o]; exact (h2 _ _ _ (((aux_sym_789 x d).2 o).2.1.trans (aux_sym_10535 _)) h_step_51309).1
      have aux_sym_1186 := (o.aux_sym_303 aux_sym_8367).2.trans (aux_sym_10535 _)
      have a := congrArg aux_sym_9748 ((aux_sym_789 x d).1 o).1
      rw [(aux_sym_4960 x d).2.1, show aux_sym_9748 (aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d, aux_eq_lem_11043 (by simp [ne]),
        aux_lem_10337 (by simp [ne]) (by simp [ne])] at a
      have b : 0 ≤ aux_sym_9748 ((C.S x).w d (aux_sym_241 D v 0 1 3)) ∧ _ ≤ aux_sym_9748 ((C.S x).w d (aux_sym_241 D v 0 1 3)) := h2 _ _ _ aux_sym_1186 ne.1
      have c : 0 ≤ aux_sym_9748 ((C.S x).w d (aux_sym_241 D v 1 3 3)) := (h2 _ _ _ aux_sym_1186 ne.2).1
      rw [aux_decl_944, if_pos o]
      split_ifs with r
      · have e1 := aux_sym_2758 x d o
        have : (C.S x).w d (aux_sym_165 D (v 1 / v 3)) = (C.S x).w d (aux_sym_165 D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← aux_sym_9003])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, h_step_48573]), Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, this] at e1
        have e2 : (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [h_step_29933]) e1
        have aux_sym_6544 : aux_sym_241 D v 2 3 3 ≠ 0 := by simpa [aux_sym_241, v1, v2, v3] using h_step_51309
        have g : 0 ≤ aux_sym_9748 ((C.S x).w d (aux_sym_241 D v 2 3 3)) := (h2 _ _ _ aux_sym_1186 aux_sym_6544).1
        have k := h1 (σ 1)
        simp only [aux_sym_61, e2, ← aux_sym_1186] at b k
        rw [show (v 3 / v 1) ^ 2 * aux_sym_241 D v 2 3 1 = (v 3 / v 1) ^ 4 * aux_sym_241 D v 2 3 3 by unfold aux_sym_241; field_simp, map_mul,
          aux_lem_10337 (by simp [v1, v3]) (by simpa), map_pow, aux_eq_lem_11043 (by simp [v1, v3]), aux_eq_lem_12649 v3 v1]
        change aux_sym_9748 ((C.S x).w d (v 1)) - aux_sym_9748 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ aux_sym_9748 ((C.S x).w d (v 1)) - aux_sym_9748 ((C.S x).w d (v 3)) at k
        change _ ∧ aux_sym_9748 ((C.S x).w d (v 1)) - aux_sym_9748 ((C.S x).w d (v 3)) + (aux_sym_9748 ((C.S x).w d (v 1)) - aux_sym_9748 ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, aux_eq_lem_12649 (pow_ne_zero _ ne.1) ne.2, map_pow, aux_eq_lem_11043 (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg aux_sym_9748 (hY ⟨x0, d⟩)).trans h_step_25304
  have := (((aux_sym_6745 (by simp [z0]) (by simp [z0])).1 ((dom x0 d0).2.2 aux_sym_10440 aux_sym_4058)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)

end aux_sym_5167.aux_sym_6426
