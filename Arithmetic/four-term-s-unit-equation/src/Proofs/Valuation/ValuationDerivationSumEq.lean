import Proofs.Valuation.ValuationDerivationAlgHomMem3

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem eq_of_valuation_lem_198 [IsAlgClosed K] [CharZero K] (hA : auxDef_11994) (hL : Loc) {v : Fin 4 → F} (s : aux_sym_9970 D v) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : aux_sym_49 2 w δ) (fr : AuxStruct248 w δ q) (aux_sym_6612 : aux_sym_5257 D w δ q v 0)
    (r1 : aux_sym_5257 D w δ q v 1) (o : AuxNs4571 w v) :
    (w (aux_sym_241 D v 0 1 3) * w (aux_sym_241 D v 1 3 3)) ^ 7 = aux_sym_5734 D w δ v ∧ w (aux_sym_241 D v 0 3 3) = w (aux_sym_241 D v 1 3 3) := by
  have aux_sym_4960 := hL.2.1 K F D v s w δ q h2 ap fr
  have aux_sym_1186 := (o.aux_sym_303 s).2
  have a := hA hL K F D v s w δ q h2 ap fr (aux_sym_1186 ▸ o.1) (aux_sym_1186 ▸ o.2) aux_sym_6612
  have b := hA hL K F D _ (s.aux_decl_290 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [aux_sym_9759, ← aux_sym_1186]; exact o.2)
    (by rw [aux_sym_9759, ← aux_sym_1186]; exact o.1) ((iff_of_valuation_lem_5 _ (aux_sym_4960.2.1 _) 0).2 r1)
  rw [eq_of_valuation_lem_85, eq_of_valuation_lem_85, aux_sym_4960.2.1, ← a] at b
  change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
  rw [eq_of_valuation_lem_284 w s.ne 1 0] at b
  simp only [eq_of_valuation_lem_247 aux_sym_1186] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => aux_sym_4960.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩

theorem aux_lem_27115 (hD : auxDef_4473) : auxDef_5480 := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m aux_sym_5278
  have sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, AuxNs1828 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.fld_2792 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (aux_lt_lem_1300 _).1 (C.S x).aux_sym_1668 h.1
  choose q0 hq using hq
  have aux_sym_8367 := s.aux_decl_290 σ
  have aux_sym_4960 := fun x d => hL.2.1 K F D u s _ _ _ ((aux_lt_lem_1300 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have aux_sym_4077 := fun x d k => aux_iff_lem_840 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (aux_lt_lem_1300 _).1 (C.S x).aux_sym_1668 (hq x)
  have aux_sym_2679 : X ≠ 0 := hX x0 ▸ (s0 x0).1
  have h_step_29963 : aux_sym_9748 X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).aux_sym_6643 _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).aux_sym_4058]
  have aux_sym_4936 : ∀ x d, aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => aux_eq_lem_1849 (aux_sym_4960 x d).1 aux_sym_2679
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans h_step_29963.symm)
  have aux_sym_3555 := fun x d k => (iff_of_valuation_lem_5 σ ((aux_sym_4960 x d).2.1 σ) k).2 ((aux_sym_4077 x d k).2.2 trivial)
  have aux_sym_789 := fun x d o => eq_of_valuation_lem_198 (aux_lem_11073 hD) hL aux_sym_8367 ((aux_lt_lem_1300 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (aux_sym_3555 x d 0)
    (aux_sym_3555 x d 1) o
  have h_step_19714 := fun x => hL.2.1 K F D _ aux_sym_8367 _ _ _ (aux_lt_lem_1300 _).1 (C.S x).aux_sym_1668 (hq x)
  have aux_sym_6265 : ∀ x, aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have aux_sym_10892 : ∀ x d, aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((aux_sym_4960 x d).2.1 σ).trans (aux_sym_4936 x d)
  simp only [aux_sym_10892] at aux_sym_789
  have aux_sym_1289 := fun d => aux_lt_lem_800 s.ne (C.S x0) d σ aux_sym_5278
  replace aux_sym_1289 := fun d => (aux_sym_1289 d).trans_eq (eq_of_valuation_lem_306 _ u σ).symm
  replace aux_sym_5278 := aux_sym_5278.trans_eq (eq_of_valuation_lem_306 _ u σ).symm
  have h_step_10457 := fun e => aux_le_lem_1649 s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have aux_sym_9440 := fun δ => aux_mem_lem_1255 one_pos (aux_mem_lem_1130 (D := D) δ u (σ 0) (σ 1))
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
  have h_step_31829 := aux_sym_8367.off 0 1 (by decide)
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back : ∀ x d {a b : F}, (C.S x).w d a = (C.S x).w d b → (C.S x).aux_sym_6643 a = (C.S x).aux_sym_6643 b := fun x d _ _ h =>
    le_antisymm (aux_sym_348.aux_le_lem_8242 _ d h.le) (aux_sym_348.aux_le_lem_8242 _ d h.ge)
  have units : ∀ x d, AuxNs4571 ((C.S x).w d) v → ¬ AuxNs4571 (C.S x).aux_sym_6643 v → (C.S x).aux_sym_6643 (v 0) = (C.S x).aux_sym_6643 (v 1) →
      ∀ i, (C.S x).aux_sym_6643 (v i) = aux_sym_4 (C.S x).aux_sym_6643 v := fun x d o n e i => by
    have aux_sym_9490 : (C.S x).aux_sym_6643 (v 3) = aux_sym_4 (C.S x).aux_sym_6643 v := of_valuation_lem_9.2 fun j => aux_sym_348.aux_le_lem_8242 _ d (of_valuation_lem_9.1 (o.aux_sym_303 aux_sym_8367).2 j)
    have aux_sym_3055 : (C.S x).aux_sym_6643 (v 1) = (C.S x).aux_sym_6643 (v 3) := le_antisymm (of_valuation_lem_9.1 aux_sym_9490 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (aux_sym_3055.trans aux_sym_9490), aux_sym_3055.trans aux_sym_9490, (back x d (o.aux_sym_303 aux_sym_8367).1).trans aux_sym_9490, aux_sym_9490]
  have aux_sym_10440 : ¬ AuxNs4571 (C.S x0).aux_sym_6643 v := fun o => nm 3 (fun d =>
    (AuxNs4571.aux_sym_303 aux_sym_8367 ⟨aux_sym_348.aux_lt_lem_159 _ d o.1, aux_sym_348.aux_lt_lem_159 _ d o.2⟩).2.trans (aux_sym_10535 _)) m
  obtain ⟨d0, aux_sym_4058⟩ : ∃ d, AuxNs4571 ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((aux_sym_10621 aux_sym_8367 (hD K F D _ aux_sym_8367 _ (aux_sym_1289 d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (aux_sym_10535 _)) m
  obtain ⟨h_step_39726, aux_sym_6612⟩ := hD K F D _ aux_sym_8367 _ aux_sym_5278
  have pu := (aux_sym_10621 aux_sym_8367 h_step_39726).resolve_right fun p => aux_sym_10440 ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 aux_sym_4058 aux_sym_10440 (pu.1.trans pu.2.symm)
  have ne : aux_sym_241 D v 0 1 3 ≠ 0 ∧ aux_sym_241 D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact aux_sym_2679 (by rw [← (aux_sym_789 x0 d0 aux_sym_4058).1, z]; simp)
  have h_step_18781 : aux_sym_165 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [aux_sym_241, z])
  have h_step_48573 : aux_sym_165 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [aux_sym_241, z])
  have aux_sym_6549 : ∀ x d, AuxNs4571 ((C.S x).w d) v → (C.S x).w d (aux_sym_165 D (v 0 / v 1)) < (C.S x).w d (aux_sym_165 D (v 0 / v 3)) →
      (C.S x).w d (aux_sym_165 D (v 1 / v 3)) = (C.S x).w d (aux_sym_165 D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a : (C.S x).w d (aux_sym_165 D (v 1 / v 3)) = (C.S x).w d (aux_sym_165 D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← aux_sym_9003])
      have b := (aux_sym_789 x d o).2
      simp only [aux_sym_241, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, h_step_48573]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0 : ∀ x d, AuxNs4571 ((C.S x).w d) v → (C.S x).aux_sym_6643 (aux_sym_241 D v 0 1 3 * aux_sym_241 D v 1 3 3) ^ 7 = X := fun x d o => by
    rw [← map_pow]
    exact aux_eq_lem_1849 (by simp [ne]) aux_sym_2679 (by rw [← (aux_sym_789 x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [h_step_29963, (C.S x).aux_sym_4058])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0 + v 1) / v 3) ^ 7 * (aux_sym_241 D v 1 3 3 ^ 2 * (v 3 / v 1) ^ 6) := ⟨_, rfl⟩
  have aux_sym_6713 : g ≠ 0 := by rw [hg]; simp [h_step_31829, v1, v3, ne]
  have start : (C.S x0).w d0 (g ^ 7) = X * (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
    obtain ⟨τ, t0, t1, t2, aux_sym_9222⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have aux_sym_8738 : (C.S x0).aux_sym_6643 (v 2 + v 3) < aux_sym_4 (C.S x0).aux_sym_6643 v := by
      rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination aux_sym_8367.aux_decl_324, Valuation.map_neg]
    have N : aux_sym_7087 D (C.S x0).aux_sym_6643 (v ∘ τ) := ⟨by rwa [eq_of_valuation_lem_306 _ v τ, aux_sym_6, eq_of_valuation_lem_85 _ v τ 0 1, eq_of_valuation_lem_85 _ v τ 2 3, t0, t1, t2, aux_sym_9222, max_comm],
      by simpa [t0, t1, un] using aux_sym_8738, by simpa [t0, t1, aux_sym_9222, un] using aux_sym_8738⟩
    have a := aux_lem_13841 hL.2.1 (aux_sym_8367.aux_decl_290 τ) (aux_lt_lem_1300 _).1 (C.S x0).aux_sym_1668 (hq x0) N (fun i => (un _).trans (aux_sym_9759 _ v τ).symm)
      (by rw [(h_step_19714 x0).2.1, aux_sym_6265, ← c0 x0 d0 aux_sym_4058, eq_of_valuation_lem_306 _ v τ, map_mul, ← eq_of_valuation_lem_247 (un 3), ← eq_of_valuation_lem_247 (un 3),
            show 14 = 2 * 7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (aux_le_lem_9175 _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt aux_sym_5278) (zero_le'.trans_lt aux_sym_5278))) zero_le' (by norm_num))
    obtain ⟨ρ, E, aux_sym_9724, h_step_38355, aux_sym_3392⟩ := aux_sym_3555 x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (aux_sym_8367.aux_decl_290 τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹ * ρ) _ E
      (by simp [aux_sym_9724, ← t0]) (.inl ⟨N, rfl⟩) (by convert h_step_38355 using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(h_step_19714 x0).2.1]; exact (h_step_19714 x0).1)) (pow_lt_one₀ zero_le' (aux_lt_lem_1300 _).1 (by norm_num)))
    rw [prod_eq_of_valuation_lem_10 _ v τ, (h_step_19714 x0).2.1, aux_sym_6265] at a b
    rw [prod_eq_of_valuation_lem_10 _ v ρ, aux_sym_10892, aux_sym_9724] at aux_sym_3392
    simp only [Function.comp_apply, t0, t1, t2, aux_sym_9222] at a b
    generalize aux_sym_1012 D _ _ _ / v 2 = aux_sym_5432 at a b
    have h_step_4217 : ((C.S x0).aux_sym_6643 ((∏ i, v i) ^ 2 / v 2) * (C.S x0).aux_sym_6643 E ^ 7) ^ 7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at aux_sym_3392 ⊢
      exact aux_eq_lem_1849 (fun z => aux_sym_2679 (aux_sym_3392 ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) aux_sym_2679 (by rw [← aux_sym_3392, (C.S x0).size]) (by rw [h_step_29963, (C.S x0).aux_sym_4058])
    have c := (C.S x0).aux_sym_6643.map_sub_lt (aux_lt_lem_151 (b.trans_eq h_step_4217.symm)) (aux_lt_lem_151 (a.trans_eq h_step_4217.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (aux_sym_348.aux_lt_lem_159 _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show aux_sym_165 D (v 3 / v 1) = -aux_sym_165 D (v 1 / v 3) by rw [aux_eq_lem_13914 v3 v1, aux_eq_lem_13914 v1 v3]; ring, Fin.prod_univ_four] at aux_sym_3392
    obtain ⟨-, h_step_39727⟩ := aux_sym_6549 x0 d0 aux_sym_4058 (aux_sym_348.aux_lt_lem_159 _ d0 (aux_sym_6612 un))
    have h_step_23490 := (aux_sym_4058.aux_sym_303 aux_sym_8367).1
    have p := (aux_sym_789 x0 d0 aux_sym_4058).1
    have aux_sym_2337 : (v 0 + v 1) * aux_sym_165 D (v 1 / v 3) = -(v 2 * aux_sym_165 D (v 2 / v 3) + v 0 * aux_sym_165 D (v 0 / v 1)) := by
      rw [aux_sym_9003]; linear_combination aux_sym_6212
    have h_step_19007 := aux_sym_4058.2
    have p1 := pos ((C.S x0).w d0) v1; have aux_sym_838 := pos ((C.S x0).w d0) v3; have aux_sym_10818 := pos ((C.S x0).w d0) h_step_48573
    have pt := pos ((C.S x0).w d0) h_step_18781
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (aux_sym_3392.trans p.symm)
    rw [hg, ← aux_sym_3392]
    unfold aux_sym_241 at eq ⊢
    generalize aux_sym_165 D (v 1 / v 3) = y at eq aux_sym_2337 aux_sym_10818 ⊢
    generalize aux_sym_165 D (v 2 / v 3) = z at eq aux_sym_2337 ⊢
    generalize aux_sym_165 D (v 0 / v 1) = t at eq aux_sym_2337 pt
    have := p1.ne'; have := aux_sym_838.ne'; have := aux_sym_10818.ne'
    have lt : (C.S x0).w d0 (v 0 * t) < (C.S x0).w d0 (v 2 * z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have : (C.S x0).w d0 (v 2 * z) ^ 7 = (C.S x0).w d0 (v 0 * t) ^ 7 * ((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_step_39727, h_step_23490] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3) ^ 4 * (C.S x0).w d0 (v 1) ^ 3 / (C.S x0).w d0 y ^ 7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, h_step_39727]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 h_step_19007)
    have eβ : (C.S x0).w d0 (v 0 + v 1) = (C.S x0).w d0 (v 3) * (C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff aux_sym_10818.ne', ← map_mul, aux_sym_2337, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, h_step_23490]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_step_39727, h_step_23490, eβ]
    field_simp
  let P := fun w : Valuation F Γ => AuxNs4571 w v ∧ w (aux_sym_165 D (v 0 / v 1)) < w (aux_sym_165 D (v 0 / v 3))
  let val := fun e : Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g ^ 7) else 0
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ aux_sym_6360 (val e') = aux_sym_6360 (val e) - l * aux_sym_9748 (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c : ∀ a b : F, a ∈ auxDef_1897 1 (aux_sym_1281 D ((C.S e.1).δ e.2) u) → b ∈ auxDef_1897 1 (aux_sym_1281 D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, iff_of_valuation_list_lem (fun g hg => (t g (sub _ _ hg)).2.2) (of_list_lem_4 (by norm_num) hb)
        (of_list_lem_4 (by norm_num) ha)]
      exact id
    have p : P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (aux_sym_1403 _ 0 1) (aux_sym_1403 _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.aux_lem_9355 he (sub _ _ ?_) (by simp [aux_sym_6713])
    rw [hg]
    exact of_list_lem_4 (by norm_num) (mem_of_list_lem_56 7 (mem_of_list_lem_15 (pow_ne_zero 7 (div_ne_zero h_step_31829 v3)) (mem_of_list_lem_56 7
      (mem_of_list_lem_32 one_pos (aux_mem_lem_1130 _ u (σ 0) (σ 1)) (mem_of_derivation_lem D _ u (σ 3)) v3)) (mem_of_list_lem_15 (pow_ne_zero 2 ne.2)
      (mem_of_list_lem_56 2 (aux_sym_5495 _ 1 3 3)) (mem_of_list_lem_56 6 (mem_of_list_lem_32 one_pos (mem_of_derivation_lem D _ u (σ 3)) (mem_of_derivation_lem D _ u (σ 1)) v1)))))
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (val e) := fun ⟨x, d⟩ => (aux_sym_5086 ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (h_step_10457 ⟨x, d⟩).imp_right fun h4 => by
      by_cases p : P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [aux_sym_9748]
      have aux_sym_1186 := (p.1.aux_sym_303 aux_sym_8367).2.trans (aux_sym_10535 _)
      have c : 0 ≤ aux_sym_9748 ((C.S x).w d (aux_sym_241 D v 1 3 3)) := (h2 _ _ _ aux_sym_1186 ne.2).1
      have k := h1 (σ 1)
      rw [aux_sym_61, ← aux_sym_1186] at k
      change aux_sym_9748 ((C.S x).w d (v 1)) - aux_sym_9748 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ aux_sym_9748 ((C.S x).w d (v 1)) - aux_sym_9748 ((C.S x).w d (v 3)) at k
      change min (aux_sym_9748 ((C.S x).w d (v 0))) (aux_sym_9748 ((C.S x).w d (v 1))) ≤ aux_sym_9748 ((C.S x).w d (v 0 + v 1)) at h4
      rw [(aux_sym_6549 x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, aux_eq_lem_11043 (by simp [aux_sym_6713]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        aux_lem_10337 (by simp [h_step_31829, v3]) (by simp [ne, v1, v3]), aux_lem_10337 (by simp [ne]) (by simp [v1, v3]), aux_eq_lem_11043 (by simp [h_step_31829, v3]),
        aux_eq_lem_11043 (by simp [ne]), aux_eq_lem_11043 (by simp [v1, v3]), aux_eq_lem_12649 h_step_31829 v3, aux_eq_lem_12649 v3 v1]
      push_cast; omega
  have p0 : P ((C.S x0).w d0) := ⟨aux_sym_4058, aux_sym_348.aux_lt_lem_159 _ d0 (aux_sym_6612 un)⟩
  have q0 : (C.S x0).w d0 ((v 3 / v 1) ^ 7) ≠ 0 := by simp [v1, v3]
  have aux_sym_2344 : aux_sym_6360 ((C.S x0).w d0 ((v 3 / v 1) ^ 7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, aux_sym_1385]
  have aux_sym_7933 : aux_sym_6360 (val ⟨x0, d0⟩) = aux_sym_6360 X := by simp only [val, if_pos p0]; rw [start, aux_lem_10854 aux_sym_2679 q0, aux_sym_2344, add_zero]
  have aux_sym_543 : aux_sym_9748 (val ⟨x0, d0⟩) < 0 := by
    have : 1 < (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 aux_sym_4058.2) (by norm_num)
    rw [aux_sym_6745 one_ne_zero q0, aux_sym_2344, aux_sym_1385, aux_lem_10182] at this
    simp only [val, if_pos p0]; rw [start, aux_lem_10337 aux_sym_2679 q0, h_step_29963, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right aux_sym_543.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [aux_sym_6713])
  have aux_sym_8407 : aux_sym_6360 X < aux_sym_6360 (val e1) := by
    have : (aux_sym_9748 (val ⟨x0, d0⟩) : ℝ) < 0 := by exact_mod_cast aux_sym_543
    rw [e, aux_sym_7933]; nlinarith
  refine (C.max val (aux_sym_6360 X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 aux_sym_8407).elim fun Y y =>
    aux_sym_543.ne ((congrArg aux_sym_9748 (y.2.2 _)).trans y.2.1)
  have p : P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc : P (C.S x).aux_sym_6643 := by
    by_contra k
    refine absurd (aux_le_lem_1915 (a := (C.S x).aux_sym_6643 (g ^ 7)) (b := X) (by simp [aux_sym_6713]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := aux_sym_6549 x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have h_step_11184 : (C.S x).aux_sym_6643 (v 0 + v 1) ≤ (C.S x).aux_sym_6643 (v 1) := (C.S x).aux_sym_6643.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o : AuxNs4571 (C.S x).aux_sym_6643 v
    · rw [← c0 x d p.1, show g = aux_sym_241 D v 0 1 3 * aux_sym_241 D v 1 3 3 * (((v 0 + v 1) / v 1) ^ 7 *
        (aux_sym_165 D (v 1 / v 3) / aux_sym_165 D (v 0 / v 1)) ^ 7 * (v 1 / v 0)) by
          rw [hg]; unfold aux_sym_241; generalize aux_sym_165 D (v 1 / v 3) = y; generalize aux_sym_165 D (v 0 / v 1) = t at h_step_18781 ⊢; field_simp,
        map_mul _ _ (_ * (v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 h_step_11184))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ h_step_18781)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have aux_sym_3759 : aux_sym_4 (C.S x).aux_sym_6643 v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have aux_sym_9551 := aux_le_lem_9175 (D := D) (C.S x).aux_sym_6643 v 1 3
    rw [← aux_sym_6265 x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self aux_sym_3759, one_pow, mul_one,
      ← eq_of_valuation_lem_247 (un 3)]
    by_cases z : aux_sym_6 D (C.S x).aux_sym_6643 v < aux_sym_2 D (C.S x).aux_sym_6643 v
    · rw [(h_step_19714 x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [aux_sym_43, un 0, un 1, un 2, un 3, max_self, min_self, div_self aux_sym_3759, one_pow, div_one]
      gcongr
    have nz : ¬ auxDef_5698 D (C.S x).aux_sym_6643 v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (aux_sym_8367.aux_decl_290 (Equiv.swap 1 i.succ)) _ (by rw [eq_of_valuation_lem_306]; exact aux_lt_lem_800 aux_sym_8367.ne _ d _ hi)).1
      rw [aux_sym_9759, ← (p.1.aux_sym_303 aux_sym_8367).2] at this
      fin_cases i
      · exact z (by rw [aux_sym_7863, aux_sym_6, eq_of_valuation_lem_85 _ v _ 0 1, eq_of_valuation_lem_85 _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.aux_sym_303 aux_sym_8367).1 ▸ p.1.1)).trans (p.1.aux_sym_303 aux_sym_8367).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [aux_sym_5734, dif_neg nz, show 14 = 2 * 7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 aux_sym_3759)).2
      (un 1 ▸ h_step_11184)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left aux_sym_9551) 2)) 7
  have all : ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨aux_sym_348.aux_lt_lem_159 _ d' pc.1.1, aux_sym_348.aux_lt_lem_159 _ d' pc.1.2⟩, aux_sym_348.aux_lt_lem_159 _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [aux_sym_6713], by simp only [(C.S x).size]⟩,
    fun h => eq_zero_of_sum_lem_4 ((C.S x).fin _) h ((C.S x).sum _).le⟩

end aux_sym_5167.aux_sym_6426
