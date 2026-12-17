import Proofs.Matrix.MatrixSubmoduleFinset8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)

variable {D : AuxStruct54} {u u' : ℕ → aux_sym_5046 D.n ℤ} {y : aux_sym_3583 D.n ℝ}

theorem aux_eq_zero_lem_549 {U : aux_sym_5898 D.n} {r : aux_sym_3583 D.n ℚ} (o : ∀ a ∈ U, aux_decl_12 D r a = 0) {w : aux_sym_3583 D.n ℝ} (hw : w ∈ aux_sym_4713 U) :
    aux_decl_12 D (aux_sym_8218 r) w = 0 := by
  have z := aux_sym_122.aux_lem_7492 (Matrix.toLinearMap₂' ℝ (aux_sym_9261 D.L ℝ) (aux_sym_8218 r)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', aux_sym_122.aux_eq_lem_5730, show _ ⬝ᵥ _ = _ from o a ha]; simp) hw
  rwa [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z

theorem aux_sym_1338 (m0 : aux_sym_67) (aux_sym_3262 : aux_sym_7836) (hk : aux_sym_7685) (el : auxDef_7869) : auxDef_6274 := by
  intro D T σ y y' u a pa m h
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨α, Q, a1, a2, a3, aux_sym_6438⟩ := el D y (T.wf _ _ _ _ m).1 a h
  obtain ⟨β, -, aux_sym_6691, aux_sym_5404, -⟩ := hk D D T T σ α y y' y' u u pa a1 m (a2.symm ▸ m)
  obtain ⟨a', c1, c2⟩ := (aux_sym_3262 D u u' w).2.2.1 a _ (aux_sym_6438 ▸ (aux_sym_3262 D u u' w).2.2.2 α β Q aux_sym_6691)
  refine ⟨a', ?_, c1⟩
  obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.2 a3
  have e : aux_sym_4062 (β - 1) = aux_sym_4062 β - 1 := (map_sub (Rat.castHom ℝ).mapMatrix β 1).trans (by rw [map_one]; rfl)
  rw [aux_sym_8701, aux_eq_lem_10312, aux_eq_lem_11692, ← c2, mul_comm, map_mul, aux_eq_lem_15563, ← mulVec_mulVec, map_sub, Polynomial.aeval_X, map_one, map_one, e,
    sub_mulVec, one_mulVec, ← aux_sym_5404, sub_self, mulVec_zero, neg_zero]

theorem aux_lem_5341 : auxDef_6843 := by
  intro aux_sym_2616 m0 aux_sym_3262 sp pc aux_sym_1338 D C σ y u m
  obtain ⟨u', w, -⟩ := (m0 D (auxDef_13783 C) σ y y u m).1
  obtain ⟨hy, -, aux_sym_10939, -⟩ := C.wf _ _ _ _ m
  have l1 := (aux_sym_3262 D u u' w).1
  let c : aux_sym_3583 D.n ℤ →+ aux_sym_3583 D.n ℚ := (Int.castAddHom ℚ).compLeft _
  let A := (D.aux_sym_5619 (D.aux_decl_364 y)).toAddSubgroup.comap c
  choose ρ r1 r2 using fun a : A => show ∃ b : A, aux_sym_6097 u (aux_sym_7755 a.1) (aux_sym_7755 b.1) ∧
      ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a.1 - b.1) i by
    obtain ⟨a', h1, h2⟩ := aux_sym_1338 D (auxDef_13783 C) σ y y u _ (pc D D C C) m ((aux_iff_lem_372 hy).1 a.2)
    obtain ⟨b, rfl, h3⟩ := (l1 _ _ h2).2.2.2.2.2 a.1 rfl
    exact ⟨⟨b, (aux_iff_lem_372 hy).2 h1⟩, h2, h3⟩
  have key := aux_sym_2616 A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => -aux_decl_12 D a.1 b.1) fun b b' => by
      rw [← neg_add, aux_decl_12, aux_decl_12, aux_decl_12, ← dotProduct_add, ← mulVec_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show -aux_decl_12 D (a.1 + a'.1) b.1 = -aux_decl_12 D a.1 b.1 + -aux_decl_12 D a'.1 b.1 by rw [aux_decl_12, add_dotProduct, neg_add]; rfl) ρ
    (fun a b => congrArg Neg.neg (aux_eq_lem_3627 (L := D.L) a.1 b.1)) (fun a ne => neg_pos.2 (not_le.1 fun e => ne (Subtype.ext (funext fun i => by
      have := ((sp D).2 y hy).2.1 (aux_sym_8218 (aux_sym_7755 a.1)) ((aux_iff_lem_372 hy).1 a.2) (by
        rw [aux_decl_12, aux_sym_122.aux_eq_lem_5730, show _ ⬝ᵥ _ = _ from aux_eq_lem_4819 a.1 a.1]; exact_mod_cast e)
      simpa [aux_sym_8218, aux_sym_7755] using congrFun this i)))) (fun a b => congrArg Neg.neg (by
      have := ((l1 _ _ (r1 a)).2.2.1 _ _ (r1 b)).2.2.1
      rw [aux_eq_lem_4819, aux_eq_lem_4819] at this
      exact_mod_cast this.symm)) fun a => by
      have e : ∀ i, (3 : ℤ) ∣ ((ρ a).1 - a.1) i := fun i => by
        rw [show (ρ a).1 - a.1 = (u 3 - 1) *ᵥ a.1 - (u 3 *ᵥ a.1 - (ρ a).1) by rw [sub_mulVec, one_mulVec]; abel]
        refine dvd_sub ?_ (r2 a 3 three_pos i)
        rw [mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (aux_sym_10939 i j).mul_right _
      choose b hb using e
      replace hb : (ρ a - a).1 = 3 • b := funext fun i => (hb i).trans (nsmul_eq_mul 3 _).symm
      have : c (ρ a - a).1 ∈ D.aux_sym_5619 (D.aux_decl_364 y) := (ρ a - a).2
      rw [hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Submodule.smul_mem_iff _ (by norm_num)] at this
      exact ⟨⟨b, this⟩, Subtype.ext hb⟩
  intro a ha N i hN
  have := r2 ⟨a, (aux_iff_lem_372 hy).2 ha⟩ N hN i
  rwa [key] at this

theorem split {U : aux_sym_5898 D.n} (h : D.aux_sym_5787 U y) (a : aux_sym_3583 D.n ℚ) : ∃ b ∈ U, ∀ x ∈ U, aux_decl_12 D (a - b) x = 0 := by
  have e : ∀ z, z ∈ (toBilin' (aux_sym_9261 D.L ℚ)).orthogonal U → ∀ x ∈ U, aux_decl_12 D z x = 0 := fun z hz x hx =>
    (aux_eq_lem_3627 z x).trans ((toBilin'_apply' _ x z).symm.trans (hz x hx))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (aux_sym_9261 D.L ℚ)) (W := U) fun x z h => by
    rwa [toBilin'_apply', aux_eq_lem_3627, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun z a b => aux_sym_122.aux_sym_5360 h a (e z b))
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := a)))
  exact ⟨b, hb, (add_sub_cancel_left b z).symm ▸ e z hz⟩

theorem aux_iff_lem_443 : D.aux_sym_1508 (D.aux_decl_364 y) = ⊥ ↔ D.aux_decl_364 y ≤ D.aux_sym_5619 (D.aux_decl_364 y) :=
  Submodule.span_eq_bot.trans ⟨fun h a ha => aux_iff_lem_1823.2 fun x hx => h _ ⟨x, hx, a, ha, rfl⟩,
    fun h _ ⟨x, hx, a, ha, e⟩ => e ▸ aux_iff_lem_1823.1 (h ha) x hx⟩
theorem aux_le_lem_1761 {U : aux_sym_5898 D.n} : U ≤ D.aux_sym_5619 (D.aux_sym_5619 U) := fun a ha => aux_iff_lem_1823.2 fun x hx => by
  rw [aux_eq_lem_10312, aux_iff_lem_1823.1 hx a ha, neg_zero]

theorem aux_lem_12048 : auxDef_4290 := by
  intro m0 k aux_sym_3262 sp pc aux_sym_1338 rc D C σ y y' u m ⟨hy, cm⟩
  obtain ⟨u', w, m', -⟩ := (m0 D (auxDef_13783 C) σ y y' u m).1
  have hy' := (C.wf _ _ _ _ m).2.1
  have w' := aux_lem_33123 w
  rw [aux_iff_lem_443] at cm
  have h1 : ∀ a ∈ D.aux_sym_5619 (D.aux_decl_364 y), ∃ a' ∈ D.aux_sym_5619 (D.aux_decl_364 y'), aux_sym_6097 u a a' := fun a h =>
    (aux_sym_1338 D (auxDef_13783 C) σ y y' u a (pc D D C C) m ((aux_iff_lem_372 hy).1 h)).imp fun _ e => ⟨(aux_iff_lem_372 hy').2 e.1, e.2⟩
  have h2 : ∀ a ∈ D.aux_sym_5619 (D.aux_decl_364 y'), ∃ a' ∈ D.aux_sym_5619 (D.aux_decl_364 y), aux_sym_6097 u' a a' := fun a h =>
    (aux_sym_1338 D (auxDef_13783 C) _ y' y u' a (pc D D C C) m' ((aux_iff_lem_372 hy').1 h)).imp fun _ e => ⟨(aux_iff_lem_372 hy).2 e.1, e.2⟩
  have c1 := (aux_sym_3262 D u u' w).2.1 _ _ h1
  have c2 := (k D u' u w' _ _ ((aux_sym_3262 D u' u w').2.1 _ _ h2)).2.2.2.1
  have r1 := (k D u' u w' _ _ (k D u u' w _ _ c1).2.2.2.1).1
  have r2 := (k D u u' w _ _ ((k D u u' w _ _ c2).2.1 _ _ c1).1).1
  rw [inf_of_le_left (show D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y)) ≤ D.aux_sym_5619 (D.aux_decl_364 y) from fun z hz => aux_iff_lem_1823.2 fun x hx =>
    aux_iff_lem_1823.1 hz x (cm hx))] at r2
  have aux_sym_8320 := aux_le_lem_1761.trans ((Submodule.eq_of_le_of_finrank_le inf_le_left (r1.trans r2)).ge.trans inf_le_right)
  refine ⟨⟨hy', aux_iff_lem_443.2 aux_sym_8320⟩, (aux_sym_3262 D u u' w).2.1 _ _ fun a ha => ?_⟩
  obtain ⟨a', a1, a2⟩ := h1 a (cm ha)
  obtain ⟨s, s1, s2⟩ := split (aux_lem_4423 (aux_lem_32166 hy')) a'
  have aux_sym_8407 := sub_mem a1 (aux_sym_8320 s1)
  obtain ⟨b, aux_sym_6691, aux_sym_5404⟩ := h2 _ aux_sym_8407
  replace aux_sym_5404 := ((aux_sym_3262 D u' u w').1 _ _ aux_sym_5404).1
  have e1 := rc D C σ y y' u _ _ m ((aux_iff_lem_372 hy).1 aux_sym_6691) aux_sym_5404
  rw [show aux_decl_12 D y' (aux_sym_8218 (a' - s)) = 0 from (aux_eq_lem_3627 _ _).trans (aux_eq_zero_lem_549 s2 (aux_lem_32166 hy').2.2), Complex.ofReal_zero, mul_zero,
    map_eq_zero, mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at e1
  have l : D.aux_decl_364 y ≤ D.aux_decl_364 y ⊓ LinearMap.ker (toBilin' (aux_sym_9261 D.L ℚ) b) := sInf_le ⟨fun x hx z hz => by
    rw [aux_iff_lem_1823.1 (cm hz.1) x hx.1]; exact zero_mem _, aux_eq_lem_7561.ge ⟨(aux_lem_32166 hy).2.2, aux_lem_33201.2 fun φ => by
      have := congrArg φ ((aux_eq_lem_3627 _ _).trans e1)
      rw [LinearMap.mem_ker, toBilin'_apply', ← map_zero φ, ← this]
      simp only [dotProduct, mulVec, map_sum, aux_sym_8218, aux_sym_9261, of_apply, ← Rat.smul_def, ← zsmul_eq_mul, map_smul, map_zsmul,
        Function.comp, smul_eq_mul]⟩⟩
  have e2 : aux_decl_12 D b a = 0 := (toBilin'_apply' _ b a).symm.trans (l ha).2
  rw [(((aux_sym_3262 D u u' w).1 _ _ aux_sym_5404).2.2.1 _ _ a2).2.2.1] at e2
  have aux_sym_7858 := ((sp D).2 y' hy').2.1 _ ((aux_iff_lem_372 hy').1 aux_sym_8407) (by
    rw [aux_decl_12, aux_sym_122.aux_eq_lem_5730, mulVec_sub, dotProduct_sub, show _ ⬝ᵥ _ = _ from e2, show _ ⬝ᵥ _ = _ from s2 s s1]; simp)
  obtain rfl : a' = s := sub_eq_zero.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun aux_sym_7858 i))
  exact ⟨_, s1, a2⟩

end aux_sym_6671.aux_sym_2902.aux_sym_6501
