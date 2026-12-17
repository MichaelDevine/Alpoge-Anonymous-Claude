import Proofs.MvPolynomial.MvpolyPolyMatrix230
import Proofs.Matrix.MatrixSubmoduleFinset8
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs3977
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562 aux_sym_6671.aux_sym_2902.aux_sym_463 aux_sym_6671.aux_sym_2902.aux_sym_6501
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_decl_297)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : AuxStruct54} {U V : aux_sym_5898 D.n} {x x' y : aux_sym_3583 D.n ℝ} {t : aux_sym_3583 D.n ℤ} {γ : aux_sym_5527 D.n} {aux_sym_10149 : D.AuxNs171} {σ : ℂ ≃+* ℂ} {u v : ℕ → aux_sym_5046 D.n ℤ}

theorem aux_eq_lem_15017 (h : x ∈ D.aux_sym_179 V y) : D.aux_sym_179 V x = D.aux_sym_179 V y := by
  exact Set.ext fun z => and_congr_right' ⟨fun a => sub_add_sub_cancel z x y ▸ add_mem a h.2,
    fun a => sub_sub_sub_cancel_right z x y ▸ sub_mem a h.2⟩
theorem aux_lem_18597 (h : auxDef_4889 D.L D.y₀ γ) : (D.aux_sym_5619 U).map (aux_sym_5088 γ).mulVecLin = D.aux_sym_5619 (U.map (aux_sym_5088 γ).mulVecLin) := by
  have i : ∀ a, aux_sym_7426 ℚ γ *ᵥ a = 0 ↔ a = 0 := fun a => ⟨fun e => by
    rw [← one_mulVec a, ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, e, mulVec_zero], fun e => by rw [e, mulVec_zero]⟩
  have k : ∀ z, aux_sym_7426 ℚ γ *ᵥ z ∈ D.aux_sym_5619 (U.map (aux_sym_5088 γ).mulVecLin) ↔ z ∈ D.aux_sym_5619 U := fun z => by
    rw [aux_iff_lem_1823, aux_iff_lem_1823]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => (congrArg (· = 0) (aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 h) a z)).to_iff.symm.trans (i _))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => (k z).2 m) fun z m => ?_
  have e : aux_sym_7426 ℚ γ *ᵥ aux_sym_7426 ℚ γ⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]
  exact ⟨_, (k _).1 (e.symm ▸ m), e⟩
theorem aux_le_lem_1761 (h : V ≤ D.aux_sym_5619 U) : U ≤ D.aux_sym_5619 V := by
  exact fun a m => aux_iff_lem_1823.2 fun b k => by rw [aux_eq_lem_10312, aux_iff_lem_1823.1 (h k) a m, neg_zero]
theorem aux_sym_1626 (h : x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y) : ∀ w ∈ aux_sym_4713 U, ad D.L ℝ x *ᵥ w = ad D.L ℝ y *ᵥ w := by
  intro w m
  rw [← sub_eq_zero, ← sub_mulVec, ← aux_sym_6328, aux_eq_lem_10312, aux_iff_lem_1689.1 h.2 w m, neg_zero]
theorem aux_sym_10867 (aux_sym_1530 : D.AuxNs458 U y) (h : x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y) : D.AuxNs458 U x := by
  exact ⟨⟨h.1, aux_sym_1530.1.2.1, fun a m => aux_sym_1626 h _ (aux_sym_7515 m) ▸ aux_sym_1530.1.2.2 a m⟩, fun W s l => aux_sym_1530.2 W s fun w m => l ⟨m.1,
    -(ad D.L ℝ y *ᵥ w), by rw [mulVecLin_apply, mulVec_neg, aux_sym_1626 h _ (aux_sym_10238 aux_sym_1530.1.2.2 w m.1), aux_eq_lem_12914 aux_sym_1530.1.1 m.2, neg_neg]⟩⟩
theorem aux_eq_lem_15963 (g : auxDef_4889 D.L D.y₀ γ) : aux_decl_12 D (γ.1 *ᵥ t) (γ.1 *ᵥ t) = aux_decl_12 D t t := by
  conv_rhs => rw [aux_decl_12, ← aux_eq_lem_15457 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem finset_card_le_lem_71 (aux_sym_2767 : auxDef_1901) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) (aux_sym_10448 : aux_sym_5618) (bs : aux_sym_2288)
    (P P' : aux_sym_5527 D.n) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ y U (B : ℕ), D.aux_sym_22 P c y → D.AuxNs458 U y → D.AuxNs313 U B →
    ∃ S : Finset (aux_sym_3583 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y, ∀ γ ∈ D.aux_sym_5807 3, aux_sym_2902.AuxNs2409 D (D.aux_sym_5619 U) t x →
      |aux_decl_12 D t t| ≤ B → D.aux_sym_22 P' c (aux_sym_47 γ x) → aux_sym_47 γ x ∈ S := by
  obtain ⟨a, ha⟩ := aux_sym_10448 D
  obtain ⟨C1, h1⟩ := aux_sym_1650 aux_sym_2767 P hc
  obtain ⟨aux_sym_2246, h2⟩ := aux_sym_1650 aux_sym_2767 P' hc
  obtain ⟨aux_sym_6164, h3⟩ := bs D P P' c hc
  obtain ⟨aux_sym_8862, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := aux_decl_11 ((2 * (C aux_sym_2246 * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈aux_sym_8862⌉₊ * (.X + 1) + C ⌈aux_sym_6164⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U B r aux_sym_1530 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, aux_sym_1860, -⟩ := aux_sym_10256 D U y aux_sym_1530.1
  obtain ⟨s, v, aux_sym_2167, -⟩ := h1 U y B r aux_sym_1530.1 d
  obtain ⟨N, nb, aux_sym_9322⟩ := (ha (D.aux_sym_5619 U) _ ((ha U _ s).2 ⊥ (show (⊥ : aux_sym_5898 D.n) ≤ _ from bot_le)).2).1 y aux_sym_1860
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 (aux_sym_2246 * N ^ 2 + ⌈aux_sym_8862⌉₊ * (B + 1) + ⌈aux_sym_6164⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : aux_sym_3583 D.n ℝ) => ∃ V t, D.aux_sym_5787 V p ∧ D.AuxNs244 V N (of fun i j => d (0, i, j)) ∧
      aux_sym_2902.AuxNs2409 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - matrixDef_73 (of fun i j => d (2, i, j)) *ᵥ y ∈ aux_sym_4713 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ ⟨V', t', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩
    obtain rfl := le_antisymm (aux_sym_5684 a2 a1 fun _ => (aux_sym_6691.2 _).1) (aux_sym_5684 aux_sym_6691 aux_sym_8407 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (aux_injective_lem_139 D.mem
      (by rw [aux_eq_lem_12982, aux_eq_lem_12982, aux_sym_6438, aux_sym_9087] : ad D.L ℚ (aux_sym_7755 t) = ad D.L ℚ (aux_sym_7755 t'))) i)
    refine aux_eq_lem_4048 aux_sym_5791 aux_sym_8407 ⟨a1.1, ((aux_sym_4713 V).smul_mem_iff (aux_decl_421 aux_sym_2167).ne').1 ?_⟩ a3 aux_sym_5404
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem aux_sym_6135 aux_sym_7089)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g ((aux_sym_5791 D _ y aux_sym_1860).1 x m).1).1
  obtain ⟨-, v', h_step_7448, aux_sym_8407⟩ := h2 _ _ N r' o' (aux_sym_122.aux_lem_17073 g aux_sym_9322)
  have p' := aux_lem_30875 g pi
  have aux_sym_6691 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (aux_sym_3752 (aux_lem_313 p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← trace_eq_lem_82, ← aux_decl_12, aux_eq_lem_15963 g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have aux_sym_5404 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [aux_eq_lem_13430, aux_eq_lem_13430, transpose_mul, mul_assoc, aux_eq_lem_12043 g, ← mul_assoc, aux_sym_2364 aux_sym_2167 (aux_sym_10867 aux_sym_1530 m).1, ← mul_assoc]
    refine congrArg (· * _) (aux_lem_10768 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_122.aux_lem_31129, aux_sym_122.aux_lem_31129, aux_sym_122.aux_eq_lem_5950 (aux_sym_10256 D _ y aux_sym_1860).2.2.2.1 m.2
      (aux_sym_2070.2 (aux_le_lem_1761 le_rfl) (aux_decl_233 aux_sym_2167 b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact aux_sym_7726 aux_sym_2167 aux_sym_1530.1)
  refine aux_sym_7370 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_step_7448, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(aux_sym_8407 i j).trans (Nat.cast_le.2 (by omega)), (aux_sym_119 (aux_sym_6691 i j)).trans (Nat.cast_le.2 (by omega)),
      (aux_sym_119 (aux_sym_5404 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := aux_sym_115 aux_sym_1530.1 (aux_decl_233 aux_sym_2167 (y - u)) fun z k => (aux_decl_287 aux_sym_2167 _ k).trans (mul_eq_zero_of_right _ ((aux_eq_lem_3627 _ _).trans
      (((aux_sym_9828 D).2 y aux_sym_1530.1.1).2.2 U ((aux_sym_5655 D U y).2 aux_sym_1530).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, aux_sym_838 aux_sym_2167 aux_sym_1530.1 hu] at e
    change (B : ℝ) • matrixDef_73 γ.1 *ᵥ x - matrixDef_73 (γ.1 * v) *ᵥ y ∈ _
    rw [aux_eq_lem_13430, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact aux_sym_122.aux_mem_lem_127 (Submodule.smul_mem _ _ (add_mem m.2 hz))

theorem aux_eq_lem_13497 (m0 : aux_sym_67) (aux_sym_3262 : aux_sym_7836) (pc : aux_sym_5976) (aux_sym_1338 : auxDef_6274) (mv : aux_sym_10149.AuxNs1714 σ x x' v) (aux_sym_3836 : AuxNs339 v V V) (p : aux_sym_2902.AuxNs2409 D V t x) :
    ∃ t', aux_sym_2902.AuxNs2409 D V t' x' ∧ aux_decl_12 D t' t' = aux_decl_12 D t t := by
  have hx := (aux_sym_10149.wf _ _ _ _ mv).2.1
  obtain ⟨v', aux_sym_5312, -⟩ := (m0 D (auxDef_13783 aux_sym_10149) σ x x' v mv).1
  obtain ⟨l1, aux_sym_1247, -⟩ := aux_sym_3262 D v v' aux_sym_5312
  have hd := fun a h => aux_sym_1338 D (auxDef_13783 aux_sym_10149) σ x x' v a (pc D D aux_sym_10149 aux_sym_10149) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (aux_sym_6513 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', ⟨(l1 _ _ lt).2.2.2.1 V V aux_sym_3836 p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : AuxNs339 v (Submodule.span ℚ {aux_sym_7755 t}) (Submodule.span ℚ {aux_sym_7755 t'}) := aux_sym_1247 _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (aux_lem_33123 aux_sym_5312) _ _ ((k D v' v (aux_lem_33123 aux_sym_5312) V V ((k D v v' aux_sym_5312 V V aux_sym_3836).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' aux_sym_5312 _ _ d1).2.2.2.1).1).1
    have d3 : AuxNs339 v (V ⊓ D.aux_sym_5619 (Submodule.span ℚ {aux_sym_7755 t})) (V ⊓ D.aux_sym_5619 (Submodule.span ℚ {aux_sym_7755 t'}) ⊓ D.aux_sym_5619 (D.aux_decl_364 x')) :=
      aux_sym_1247 _ _ fun b hb => by
        have e := submodule_iff_lem_14.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 V V aux_sym_3836 hb.1, submodule_iff_lem_14.2 ?_⟩, (aux_iff_lem_372 hx).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have aux_sym_5663 := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' aux_sym_5312 _ _ d3).1)
    exact (aux_iff_lem_372 hx).1 (aux_sym_5663.ge ⟨ha, submodule_iff_lem_14.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [aux_eq_lem_4819, aux_eq_lem_4819] at this
    exact_mod_cast this.symm

variable (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (c1 : AuxNs335) (aux_sym_1771 : aux_sym_9258) (aux_sym_7413 : auxDef_10222)
include aux_sym_10256 aux_sym_5655 c2 m0 c1 aux_sym_1771 aux_sym_7413
theorem aux_eq_lem_11987 (m : aux_sym_10149.AuxNs1714 σ y y u) (aux_sym_1530 : D.AuxNs458 U y) (h : x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y) : ∃ x' ∈ D.aux_sym_179 (D.aux_sym_5619 U) y, ∃ v v',
    aux_sym_10149.AuxNs1714 σ x x' v ∧ aux_sym_7879 D v v' ∧ AuxNs339 v' U U ∧ ∀ w ∈ aux_sym_10903 U, aux_sym_41 v *ᵥ w = aux_sym_41 u *ᵥ w := by
  obtain ⟨W, le, aux_sym_8248, e⟩ := (aux_sym_5655 D _ y).1 (aux_sym_10256 D U y aux_sym_1530.1).2.2.2.1
  obtain ⟨W', -, a1, a2, -, a3⟩ := aux_sym_1771 D (auxDef_13783 aux_sym_10149) σ y y u W (c1 D aux_sym_10149) m aux_sym_8248
  obtain ⟨u', aux_sym_4892, -⟩ := (m0 D (auxDef_13783 aux_sym_10149) σ y y u m).1
  obtain rfl : W = W' := by
    have b := (k D u u' aux_sym_4892 _ _ ((k D u u' aux_sym_4892 W W' a1).2.1 W W (aux_sym_7413 D aux_sym_10149 σ y u W m aux_sym_8248)).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x', hx, v, mv, aux_sym_6438⟩ := a3 x (e.ge h)
  obtain ⟨v', aux_sym_5312, -⟩ := (m0 D (auxDef_13783 aux_sym_10149) σ x x' v mv).1
  have aux_sym_1945 := aux_sym_7413 D aux_sym_10149 σ y u U m aux_sym_1530
  have z : ∀ w ∈ aux_sym_10903 U, aux_sym_41 v *ᵥ w = aux_sym_41 u *ᵥ w := fun w s => by
    rw [← sub_eq_zero, ← sub_mulVec, ← aux_eq_lem_4200]
    refine mul_le' (W := ⊥) (fun a ha => (aux_lem_19343 (aux_sym_5312.c.aux_sym_60 aux_sym_4892.c)).1 fun N p i => ?_) w s
    obtain ⟨γ, hγ, e1, e2⟩ := aux_sym_6438 N p
    obtain ⟨b, hb, aux_sym_7858⟩ := aux_sym_1945 N p a ha
    rw [show (v N - u N) *ᵥ a = v N *ᵥ a - (γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) - (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, aux_injective_lem_79 ((aux_sym_2902.aux_eq_lem_11509 γ.1 b).trans ((c2 D W y γ hγ aux_sym_8248 e1).2 _ (aux_le_lem_1761 le hb)))]; abel]
    exact dvd_sub (dvd_add (aux_lem_32960 e2 a i) (by
      rw [mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (aux_sym_7858 j).mul_left _)) (aux_sym_7858 i)
  exact ⟨x', e.le hx, v, v', mv, aux_sym_5312, ((k D v v' aux_sym_5312 U U ((aux_iff_lem_713 aux_sym_5312.c).2 fun w s =>
    z w s ▸ (aux_iff_lem_713 aux_sym_4892.c).1 aux_sym_1945 w s)).2.2.2.2 le_rfl).1, z⟩
include lv aux_sym_5791 aux_sym_6849
theorem aux_sym_1274 (m : aux_sym_10149.AuxNs1714 σ y y u) (m' : aux_sym_10149.AuxNs1714 σ x x v) (aux_sym_1530 : D.AuxNs458 U y) (h : x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y) :
    ∀ N : ℕ, 0 < N → ∀ a, aux_sym_7755 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - v N) *ᵥ a) i := by
  obtain ⟨x', hx, w, w', aux_sym_4542, ww, aux_sym_4323, z⟩ := aux_eq_lem_11987 aux_sym_10256 aux_sym_5655 c2 m0 c1 aux_sym_1771 aux_sym_7413 m aux_sym_1530 h
  obtain ⟨β, hβ, e, s⟩ := (m0 D (auxDef_13783 aux_sym_10149) σ x x' w aux_sym_4542).2.1 1 (one_mem _) x v ((aux_sym_122.aux_sym_324 x).symm ▸ m')
  have aux_sym_1945 : AuxNs6696 u := (aux_sym_10149.wf _ _ _ _ m).2.2.2.1
  have aux_sym_3836 : AuxNs6696 v := (aux_sym_10149.wf _ _ _ _ m').2.2.2.1
  replace s : aux_sym_41 v = aux_sym_7848 (aux_sym_5088 β) * aux_sym_41 w := (aux_sym_3133 (by simpa only [Units.val_one, mul_one] using s)).trans
    ((aux_eq_lem_308 _ _).trans (congrArg (· * _) (aux_lem_10617 _)))
  have g := (((lv D 3).1 β).1 hβ).1
  have aux_sym_1860 := (aux_sym_10256 D U y aux_sym_1530.1).2.2.2.1
  have b : U.map (aux_sym_5088 β).mulVecLin = U := Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun a ha => by
    have := (aux_iff_lem_713 aux_sym_3836).1 (aux_sym_7413 D aux_sym_10149 σ x v U m' (aux_sym_10867 aux_sym_1530 h)) _ ((aux_iff_lem_713 ww.symm.c).1 aux_sym_4323 _ (aux_iff_lem_1497.2 ha))
    rwa [s, ← mulVec_mulVec, ww.aux_sym_1850, aux_sym_587, aux_iff_lem_1497] at this) (Submodule.equivMapOfInjective _
      (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (aux_eq_lem_10532 β).1)) U).finrank_eq.le
  obtain ⟨W, le, aux_sym_8248, e'⟩ := (aux_sym_5655 D _ y).1 aux_sym_1860
  have f := (c2 D W y β hβ aux_sym_8248 (by
    rw [e', ← aux_eq_lem_15017 hx, (aux_sym_122.aux_sym_79 lv aux_sym_6849 g ((aux_sym_5791 D _ y aux_sym_1860).1 x' hx).1).2.1, aux_lem_18597 g, b, ← e, aux_eq_lem_15017 h, aux_eq_lem_15017 hx])).2
  refine fun N p a ha => (aux_lem_19343 (aux_sym_1945.aux_sym_60 aux_sym_3836)).2 ?_ N p
  rw [aux_eq_lem_4200, sub_mulVec, s, ← mulVec_mulVec, z _ (aux_iff_lem_1497.2 ha), sub_eq_zero]
  exact aux_decl_321 fun φ => ((eq_of_linear_map_lem_49 φ _ _).trans (f _ (aux_le_lem_1761 le ((aux_iff_lem_713 aux_sym_1945).1 (aux_sym_7413 D aux_sym_10149 σ y u U m aux_sym_1530) _ (aux_iff_lem_1497.2 ha) φ)))).symm

theorem aux_lem_27486 (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (aux_sym_9828 : auxDef_11408) (aux_sym_10448 : aux_sym_5618) (bs : aux_sym_2288) (aux_sym_3262 : aux_sym_7836) (pc : aux_sym_5976) (aux_sym_1338 : auxDef_6274) (aux_sym_8421 : aux_sym_3388) (S : aux_sym_10109) :
    auxDef_1313 S := by
  classical
  intro D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose κ aux_sym_9222 using fun P P' => finset_card_le_lem_71 (D := D) aux_sym_2767 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6849 aux_sym_9828 aux_sym_10448 bs P P' c0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  obtain ⟨e, he⟩ := aux_decl_11 (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y k₀ U t x B hk aux_sym_1530 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_47765 := (aux_sym_6849 D D _ U y ((lv D 3).2 γ g) aux_sym_1530.1).2.2.2.2 aux_sym_1530
  rw [aux_sym_122.aux_eq_lem_9447] at h_step_47765
  choose Q aux_sym_5078 hQ using fun P' => aux_sym_9222 P P' _ _ B hr h_step_47765 (aux_sym_122.aux_lem_17073 g de)
  obtain ⟨k₁, i₁, d₁⟩ := (aux_sym_8421 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (aux_sym_8421 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, aux_sym_5312, aux_sym_3836, -⟩ := aux_eq_lem_11987 aux_sym_10256 aux_sym_5655 c2 m0 c1 aux_sym_1771 aux_sym_7413 m aux_sym_1530 h
    obtain ⟨t', p, q⟩ := aux_eq_lem_13497 m0 aux_sym_3262 pc aux_sym_1338 mv (k D v' v aux_sym_5312.symm U U aux_sym_3836).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (aux_sym_122.aux_sym_7798 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' _ _ (aux_lem_18597 g ▸ (aux_sym_122.aux_sym_79 lv aux_sym_6849 g (aux_sym_10256 D U y aux_sym_1530.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (aux_lem_18597 g ▸ aux_lem_30875 g p) (by rwa [aux_eq_lem_15963 g, q]) r⟩, _, aux_sym_122.aux_sym_10662 β γ x' ▸
        ((m0 D (auxDef_13783 _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (aux_sym_5078 P').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h'))))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => aux_sym_1274 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6849 c2 m0 c1 aux_sym_1771 aux_sym_7413 m m' aux_sym_1530 h⟩

end aux_sym_6671.aux_sym_2639.AuxNs3977
