import Proofs.Padic.PadicMatrixSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module Filter Topology aux_sym_6671.aux_sym_2902
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open E (AuxStruct297 AuxNs181 aux_sym_7106 aux_sym_274 aux_sym_3254)
open W (aux_sym_816 aux_sym_8415 auxDef_194)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : MatrixSumStruct n} {S : aux_sym_10109}
abbrev aux_sym_1197 (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* auxDef_8242 l := algebraMap ℚ_[l] (auxDef_8242 l)
omit [Fact l.Prime] in
theorem aux_eq_lem_8987 (α : aux_sym_9930 m n ℚ) (β : aux_sym_9930 n r ℚ) (y : aux_sym_3583 r ℝ) : aux_sym_816 (α * β) y = aux_sym_816 α (aux_sym_816 β y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec _ _ _).symm
omit [Fact l.Prime] in
theorem aux_eq_lem_450 (γ : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_816 (aux_sym_7836.aux_sym_3395 γ.1) y = aux_sym_47 γ y := congrArg (· *ᵥ y) (E.PadicMatrixNs.aux_eq_lem_14678 γ)
omit [Fact l.Prime] in
theorem of_ring_hom_lem_197 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {g : aux_sym_5046 n K} (h : Lie.AuxNs120 L g) : Lie.AuxNs120 L (g.map f) :=
  ⟨h.1.map f.mapMatrix, of_ring_hom_lem_115 f h.2⟩
omit [Fact l.Prime] in
theorem aux_lem_273 {K : Type} [Field K] {g : aux_sym_5046 n K} (h : Lie.AuxNs120 L g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ Lie.AuxNs120 L g⁻¹ :=
  have d := (isUnit_iff_isUnit_det g).1 h.1
  ⟨mul_nonsing_inv g d, nonsing_inv_mul g d, .of_mul_eq_one _ (nonsing_inv_mul g d), aux_sym_10576.aux_decl_130 h.2 (mul_nonsing_inv g d)⟩
omit [Fact l.Prime] in
theorem aux_lem_5329 {D₀ D : AuxStruct54} {ι N N' X X'} (h : aux_sym_8415 D₀ D ι N X) (a : N ≤ N') (b : X ≤ X') : aux_sym_8415 D₀ D ι N' X' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans a, q.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 b), h.2.2.2.2.2⟩
variable {D : AuxStruct54} {U₀ 𝔱 : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {k : AuxStruct297} {p E : ℕ} {v : aux_sym_7836.AuxNs5604 p} {w : ℕ → aux_sym_5527 D.n} {W : aux_sym_5046 D.n ℚ_[l]}
  {ε : aux_sym_5046 D.n (auxDef_8242 l)}
omit [Fact l.Prime] in
theorem aux_lem_14328 (aux_sym_3795 : auxDef_306) (C : D.AuxNs171) {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) (z : aux_sym_5046 D.n ℤ) (q : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z)
    (N : ℕ) (p : 0 < N) : aux_sym_2711 N (γ.1 * z) (z * γ.1) :=
  aux_sym_3795 D C _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => aux_sym_6933⟩) z q N p
theorem aux_lem_15090 (h : ∀ j, w j ∈ D.aux_sym_5807 3 ∧ aux_sym_2711 (l ^ j) (w j).1 (w (j + 1)).1) (t : aux_sym_7292 (fun j => (w j).1) W) : aux_sym_5717 D.L W := by
  obtain ⟨W', t'⟩ := aux_exists_lem_420 (l := l) (x := fun j => (w j)⁻¹.1) fun j => by
    have := aux_sym_6724 (aux_sym_6724 (aux_sym_6933 (A := (w j)⁻¹.1)) (h j).2) (aux_sym_6933 (A := (w (j + 1))⁻¹.1))
    rw [Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact aux_lem_4726 this
  exact aux_lem_25151 (t.aux_sym_41 fun j a => (((aux_lem_8125 D 3).1 _).1 (h j).1).1.1 a ▸ aux_sym_6933)
    (((t'.mul t).eq (.const 1) fun j => (w j).inv_mul ▸ aux_sym_6933).trans aux_eq_lem_7853) t.aux_sym_2926 t'.aux_sym_2926
theorem aux_lem_26026 (h : AuxNs2746 S U₀ y k v E x w 𝔱 W) : aux_sym_7292 (fun j => (w j).1) W := h.lim.congr fun _ => aux_eq_lem_2241 _
theorem aux_lem_7815 (h : AuxNs2746 S U₀ y k v E x w 𝔱 W) : aux_sym_5717 D.L W := aux_lem_15090 (fun j => ⟨(h.aux_sym_3262 j).1, (h.aux_sym_3262 j).2.1⟩) (aux_lem_26026 h)
theorem aux_lem_8646 (aux_sym_3795 : auxDef_306) (h : AuxNs2746 S U₀ y k v E x w 𝔱 W) : aux_sym_9993 D W :=
  aux_lem_3363 (aux_lem_26026 h) fun z q j => aux_lem_14328 aux_sym_3795 (S.C D) (h.aux_sym_3262 j).1 z q _ (aux_sym_17 j)
omit [Fact l.Prime] in
theorem aux_lem_29400 (h : aux_sym_10278.AuxNs363 D) : auxDef_194 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.cut.aux_sym_10990.1
theorem aux_sym_6709 {V : Set (aux_sym_3583 D.n ℚ_[l])} {N : aux_sym_6650 D.n (auxDef_8242 l)} (h : ∀ a ∈ V, ε *ᵥ (aux_sym_1197 l ∘ a) ∈ N) : aux_sym_130 ε V ≤ N :=
  Submodule.span_le.2 fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem aux_mem_lem_2184 {V : Set (aux_sym_3583 D.n ℚ_[l])} {a} (h : a ∈ V) : ε *ᵥ (aux_sym_1197 l ∘ a) ∈ aux_sym_130 ε V := Submodule.subset_span ⟨a, h, rfl⟩
theorem submodule_mem_of_matrix_lem_2 (c : ε ∈ aux_decl_138 D.L (auxDef_8242 l)) (e : D.aux_sym_5619 𝔱 = 𝔱) (h : Lie.AuxNs120 D.L W) {a} (m : a ∈ aux_sym_130 ε (W.mulVec '' (aux_sym_9275 '' (𝔱 : Set _)))) :
    (W.map (aux_sym_1197 l))⁻¹ *ᵥ a ∈ Submodule.span (auxDef_8242 l) (aux_sym_10744 (auxDef_8242 l) '' (𝔱 : Set _)) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine aux_sym_6709 ?_ m
  rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
  rw [Submodule.mem_comap]
  obtain ⟨-, i, a'⟩ := aux_lem_273 (of_ring_hom_lem_197 (aux_sym_1197 l) h)
  rw [← e]
  refine submodule_mem_lem_28 fun t' u' => ?_
  rw [← one_mulVec (aux_sym_10744 _ t'), ← i, ← mulVec_mulVec, mulVecLin_apply, ← aux_sym_10576.aux_sym_1028 a'.2, ← aux_eq_lem_14165 c, aux_eq_lem_2050, ← aux_sym_10576.aux_sym_1028 (of_ring_hom_lem_197 (aux_sym_1197 l) h).2,
    show aux_sym_1197 l ∘ aux_sym_9275 t = _ from eq_of_ring_hom_lem_31 _ t, aux_eq_lem_13835, aux_sym_2247, aux_iff_lem_1823.1 (e.ge u) t' u', show aux_sym_10744 (auxDef_8242 l) 0 = 0 from funext fun _ => Rat.cast_zero,
    mulVec_zero, mulVec_zero, mulVec_zero]

theorem aux_lem_28747 (S : aux_sym_10109) : auxDef_9284 S := by
  intro aux_sym_2416 aux_sym_8372 aux_sym_10719 loc aux_sym_8678 aux_sym_5928 aux_sym_2886 aux_sym_10622 D₀ U₀ y k l _ ε aux_sym_10991 cr mt aux_sym_6281 aux_sym_10199 pr h_step_11407 I
  obtain ⟨k', p, v, E, x, w, 𝔱, W, h_step_11544, a, ⟨a0, a1⟩, st, le, nz, aux_sym_7933, l1, aux_sym_6682, ht, aux_sym_4537⟩ := aux_sym_8372 D₀ U₀ y k l ε aux_sym_10991 cr mt aux_sym_6281 aux_sym_10199 pr
  refine or_iff_not_imp_left.2 fun ne => ?_
  have c := aux_sym_3892.2 pr.2.1
  have kw := (aux_lem_7815 st).1
  obtain ⟨h, h_step_36266, hl⟩ := aux_sym_10719 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 h_step_11544 (lt_of_le_of_ne (l1.trans inf_le_left) fun e => ne (aux_eq_lem_12931 c pr.1 pr.2.2 nz
    (aux_sym_7933.trans_eq e) fun x => (l1 (e.ge ⟨x, rfl⟩)).2)) a (aux_sym_7933 a0) aux_sym_6682 (fun e => nz (le_bot_iff.1 (aux_sym_7933.trans_eq e)))
    (of_submodule_lem_15 st.pt.2.2.1 st.pt.2.2.2 (of_ring_hom_lem_197 (aux_sym_1197 l) kw) (submodule_mem_of_matrix_lem_2 c st.pt.2.2.2 kw a1)) aux_sym_4537
  refine ⟨h_step_11544, a, h, h_step_36266, aux_sym_7933, l1.trans inf_le_right, a0, ht, hl, fun pa => ?_⟩
  obtain ⟨D, ι, ε', t, W', 𝔥, 𝔰, h', Z, aux_sym_2344, aux_sym_9828, gen⟩ := loc D₀ U₀ y k' l p v E x w 𝔱 W st ε h_step_11544 a h h_step_36266 pr (le ▸ ⟨a0, a1⟩) (le ▸ nz)
    (le ▸ ne) (le ▸ aux_sym_7933) (le ▸ aux_sym_7933.trans (l1.trans inf_le_right)) hl pa
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ : ∃ M, M ∣ 15 ∧ 3 ≤ M ∧ M.Coprime l ∧ 3 ∣ M * l := by
    by_cases e : l = 3
    · exact ⟨5, by decide, by decide, by rw [e]; decide, by rw [e]; decide⟩
    · exact ⟨3, by decide, le_rfl, (Nat.coprime_primes Nat.prime_three Fact.out).2 (Ne.symm e), dvd_mul_right _ _⟩
  obtain ⟨aux_sym_10448, ⟨X₀, aux_sym_10091⟩, pl, -⟩ := aux_sym_2344.aux_sym_10091
  have sl : Top.auxDef_13952 D₀ := let ⟨_, E, p, a, _⟩ := aux_sym_10991; ⟨E, p, a⟩
  obtain ⟨c₀, r, z, hw⟩ := aux_sym_2416 D₀ cr D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw D ι (X₀ + 3) 3 aux_sym_10448 le_rfl (aux_lem_5329 aux_sym_10091 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨-, t1, t2, aux_sym_9222, aux_sym_8421, -⟩ := aux_sym_2344.aux_sym_3069
  obtain ⟨c₁, hz⟩ := aux_sym_10622 D l M ε' aux_sym_10448 aux_sym_1112 aux_sym_9946 aux_sym_3185 pl Z w₀ _ _ _ em (aux_sym_8678 D l M ε' aux_sym_10448 aux_sym_1112 aux_sym_9946 aux_sym_3185 pl (.inr ⟨D₀, ι, X₀, sl, aux_sym_10091⟩) aux_sym_9828)
    (t1 Z (.inr t2)).1 aux_sym_9222 aux_sym_8421
  obtain ⟨c₂, he⟩ := aux_sym_2886 D₀ D ι sl cr
  obtain ⟨k₂, aux_sym_5336, aux_sym_5555, hc⟩ := aux_sym_5928 D₀ U₀ y k' l p v E x w 𝔱 W st D ι ε' t W' 𝔥 𝔰 h' Z M aux_sym_2344 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185
  have h_step_42991 := aux_lem_15314 st.pt.1 aux_sym_5336 aux_sym_5555.2.1
  have aux_sym_9982 := aux_lem_15314 st.pt.2.1 aux_sym_5336 aux_sym_5555.2.1
  obtain ⟨η, hy⟩ := aux_exists_lem_182 h_step_42991
  obtain ⟨η', hx⟩ := aux_exists_lem_182 aux_sym_9982
  obtain ⟨X, xl, Γ, N, j, A, B, d, α₀, u₀, s0, lv, aux_sym_3308, aux_sym_10648, aux_sym_1303, aux_sym_6636, aux_sym_1749, aux_sym_3836⟩ := hc ((c₂ + 1) * c₁ + c₂)
    (max (max η η') (finrank ℚ k₂ + E + p))
  rw [ge_iff_le, max_le_iff, max_le_iff] at xl
  have aux_sym_9368 : 2 ≤ X := s0.2.2.2.1
  obtain ⟨w', f, wl, aux_sym_4243, aux_sym_403, fa⟩ := he X Γ N _ A k₂ _ y p v E d s0 lv aux_sym_3308 (by
      rintro b (rfl | rfl)
      exacts [aux_lem_10944 (st.aux_sym_3262 _).1 aux_sym_9982 (aux_sym_7599 hx xl.1.2), ⟨h_step_42991, aux_sym_7599 hy xl.1.1⟩]) aux_sym_5555 xl.2
    (Nat.Coprime.mul_left (st.aux_sym_10990.2.2.2.2.coprime_mul_right_right).symm (st.aux_sym_10990.2.2.2.2.coprime_mul_left_right.symm.pow_left j))
    (st.aux_sym_3262 j).2.2 aux_sym_10648 aux_sym_1303 (lt_of_le_of_lt (by gcongr <;> [linarith; omega]) aux_sym_6636)
  have := hz _ w' f B (gen M aux_sym_1112 aux_sym_9946 α₀ u₀) aux_sym_4243 aux_sym_403 fun s α u b aux_sym_10648 => by
    obtain ⟨γ, g, β, m, e⟩ := aux_sym_3836 s α u b aux_sym_10648
    obtain ⟨_, _, -, -, q⟩ := s0.2.2.2.2.2.2
    rw [← aux_eq_lem_8987, ← Matrix.mul_assoc, e, aux_eq_lem_8987, aux_eq_lem_450, aux_sym_4243.2 γ g _ ((q β (Finset.mem_insert_of_mem m)).1.2.2.2.1 y h_step_42991.1), fa β m,
      mul_zero]
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have aux_sym_2778 : (1 : ℝ) ≤ (N + X + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have y2 : (w' : ℝ) ≤ (N + X + 2) ^ c₂ := wl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  refine aux_sym_1749.not_ge ((show (l : ℝ) ^ B ≤ (w' + 2) ^ c₁ by exact_mod_cast this).trans ?_)
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mul_of_one_le_right (by positivity) aux_sym_2778)
  rw [pow_succ]
  nlinarith
end aux_sym_6671.E7
