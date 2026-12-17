import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleIff4
import Proofs.MvPolynomial.MvpolyIdealRingHomLe3
set_option autoImplicit false

namespace AuxNs6005.AuxNs4693
open MvPolynomial IntermediateField aux_sym_10583 aux_sym_10583.aux_sym_5787 AuxNs AuxNs5267 AuxNs5267.AuxNs5404 AuxNs3482
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem aux_sym_2804 (aux_sym_8622 : auxDef_12252) (cut : AuxNs4361) : AuxNs6120 := fun M κ δ D k G ok G' hG => by
  obtain ⟨L, _, _, x, hx, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra aux_sym_7787 L) (x : Fin (M + 1) → L),
      aux_sym_407 aux_sym_7787 x = D.I ∧ Top aux_sym_7787 x := by
    obtain ⟨L, _, _, x, hx, -⟩ := aux_lem_9777 D.I D.prime
    exact ⟨_, _, _, _, aux_eq_lem_10676.trans hx, aux_lem_14863⟩
  obtain ⟨e, he, Δ, h_step_1397, hΔ, cn⟩ := aux_sym_8622 M κ δ D k G ok
  replace cn : ∀ a ∈ B aux_sym_7787 x 1, ∃ A : AuxStruct153 M aux_sym_7787, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A := fun a ha =>
    cn L x a hx ((aux_iff_lem_2.1 h).ge mem_top) fun O hO => (ha O hO).trans_eq (pow_one _)
  have two := D.two
  have le := ok.le
  have n1 : k + k ≤ G := le_trans (aux_decl_769 1 0 ((Le.aux_decl_256 (aux_sym_8093 0)).add (Le.aux_decl_256 (aux_sym_8093 0)))) hG
  have aux_sym_6544 : ∀ d ≤ G', e + (e + 1) * (d + 1) ≤ G := fun d l => le_trans (aux_decl_769 3 20 ((Le.aux_decl_256 (aux_decl_548 he)).add
    (((Le.aux_decl_256 (aux_decl_548 he)).add Le.aux_sym_373).mul ((Le.aux_decl_256 (aux_sym_8093 20)).add Le.aux_sym_373)))) hG
  have n0 := aux_sym_6544 0 G'.zero_le
  have hh : Hom (aux_sym_407 aux_sym_7787 x) := hx ▸ D.hom
  have hY : ∀ p ∈ D.P G, aux_sym_407 aux_sym_7787 x ≤ aux_sym_407 aux_sym_7787 p := fun p hp => hx.le.trans hp.2.1
  have fx : ∀ p {l}, p ∈ D.P l → ∀ (τ : aux_sym_7787 ≃+* aux_sym_7787) i, τ.toRingHom (p i) = p i := fun p _ hp τ i => aux_iff_lem_145.1 (hp.2.2.1 i) τ
  have d0 : aeval x Δ ≠ 0 := fun a => h_step_1397 (hx.le a)
  have pt : ∀ (b : L) (d n : ℕ) (A : AuxStruct153 M aux_sym_7787), b ≠ 0 → A.IsHomogeneous n → e + n ≤ G → aeval x Δ ^ d * b = aeval x A →
      ∃ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ c, (b, c) ∈ aux_sym_9184 x p → c ≠ 0 := fun b d n A aux_sym_3389 hA l q => by
    obtain ⟨p, hp, a⟩ := ok.dense (Δ * A) ⟨fun m => (D.prime.mem_or_mem m).elim h_step_1397 fun m =>
      mul_ne_zero (pow_ne_zero d d0) aux_sym_3389 (q.trans (hx.ge m)), _, l, hΔ.mul hA⟩
    rw [map_mul, mul_ne_zero_iff] at a
    refine ⟨p, ⟨hp, a.1⟩, fun c hc c0 => a.2 ?_⟩
    have : (aeval x Δ ^ d * b, aeval p Δ ^ d * c) ∈ aux_sym_9184 x p := mul_mem (pow_mem (aeval_lem_50 aux_sym_3469 Δ) d) hc
    rw [q, c0, mul_zero] at this
    exact aux_eq_lem_12336 (hY p hp) (aeval_lem_50 aux_sym_3469 A) this
  have val : ∀ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ b ∈ B aux_sym_7787 x 1, ∃ c, (b, c) ∈ aux_sym_9184 x p := fun p hp b hb =>
    let ⟨A, _, a⟩ := cn b hb; ⟨aeval p A / aeval p Δ, A, Δ, hp.2, a, mul_div_cancel₀ _ hp.2⟩
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := ok.dense Δ ⟨h_step_1397, e, by omega, hΔ⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hY p hp ((aeval_X _ l).trans h)))⟩
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have nd : ∀ v : auxDef_7064 M, aux_sym_407 aux_sym_7787 x ≤ aux_sym_407 aux_sym_7787 v → aux_sym_387 D.F v = 0 → v = 0 := fun v a => D.nd v (hx.ge.trans a)
  have dim : Algebra.trdeg aux_sym_7787 (AuxStruct153 M aux_sym_7787 ⧸ aux_sym_407 aux_sym_7787 x) = (κ + 1 : ℕ) := by rw [hx]; exact D.dim
  have aux_sym_6979 := aux_sym_308 hh x0 D.aux_sym_2222 nd
  obtain ⟨φ, hφ⟩ := h.alg_hom_eq_lem_346 (y := aux_sym_387 D.F x) (aux_eq_lem_12931 (fun i => IsIntegral.of_pow (by omega) (aux_lem_18954 (aux_sym_6979 i)))
    (fun P hP => (aeval_bind₁ x D.F P).symm.trans (hx.ge (D.maps P (hx.le hP)))) dim)
  obtain ⟨V, v1, v2, v3⟩ := aux_sym_7269 (B aux_sym_7787 x 1) φ.toLinearMap δ
  have st : ∀ n (u : Fin n → L), (∀ j, u j ∈ B aux_sym_7787 x 1) → (∀ j, φ (u j) ∈ Submodule.span aux_sym_7787 (Set.range u) ^ δ) → ∀ j, u j ∈ V :=
    fun n u a b j => v3 _ (Submodule.span_le.2 (Set.range_subset_iff.2 a)) ((Submodule.map_span_le _ _ _).2 (Set.forall_mem_range.2 b))
      (Submodule.subset_span ⟨j, rfl⟩)
  have xV := st _ x (fun i => submodule_le_lem_2 (Submodule.subset_span ⟨i, rfl⟩)) fun i => mvpoly_submodule_iff_lem_3.2 ⟨_, D.aux_sym_2222 i, (hφ i).symm⟩
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite aux_sym_7787 (B aux_sym_7787 x 1) := Module.Finite.iff_fg.2 (hr _).1
  haveI := Submodule.finiteDimensional_of_le v1
  obtain ⟨N, β, q, hq⟩ := aux_sym_288 V (fun p hp b hb => val p hp b (v1 hb)) fun b hb aux_sym_3389 =>
    let ⟨A, a, c⟩ := cn b (v1 hb); pt b 1 _ A aux_sym_3389 a (by omega) (by rw [pow_one, c])
  haveI : Nontrivial V := ⟨⟨⟨_, xV l⟩, 0, fun e => hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, aux_sym_8790⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have h_step_12309 : ∀ j, w j ∈ V := fun j => aux_sym_8790 ▸ (β j).2
  have hw : ∀ j, w j ∈ B aux_sym_7787 x 1 := fun j => v1 (h_step_12309 j)
  have sp : V ≤ Submodule.span aux_sym_7787 (Set.range w) := by
    rw [aux_sym_8790, show (Set.range fun j => (β j : L)) = V.subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent aux_sym_7787 w := aux_sym_8790 ▸ β.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  choose g hg eg using fun j => mvpoly_submodule_iff_lem_3.1 (pow_le_pow_left' sp δ (v2 ⟨w j, h_step_12309 j, rfl⟩))
  replace eg : ∀ j, φ (w j) = aux_sym_387 g w j := fun j => (eg j).symm
  choose A hA eA using fun j => cn _ (hw j)
  have aux_sym_7635 : ∀ i, IsIntegral (Algebra.adjoin aux_sym_7787 (Set.range w)) (x i) := fun i => of_subalgebra_lem_23 (Algebra.span_le_adjoin aux_sym_7787 _ (sp (xV i)))
  have step : ∀ (v : auxDef_7064 M) z, aux_sym_407 aux_sym_7787 (Sum.elim x w) ≤ aux_sym_407 aux_sym_7787 (Sum.elim v z) →
      aux_sym_407 aux_sym_7787 (Sum.elim x w) ≤ aux_sym_407 aux_sym_7787 (Sum.elim (aux_sym_387 D.F v) (aux_sym_387 g z)) := fun v z aux_sym_6589 => by
    convert aux_lem_15903 aux_sym_6589 φ (Sum.elim (fun i => rename Sum.inl (D.F i)) fun j => rename Sum.inr (g j)) (by
      rintro (i | j) <;> simp [aeval_rename, aux_sym_387, hφ, eg]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, aux_sym_387, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : auxDef_7064 M) z (c : aux_sym_7787), c ≠ 0 → aux_sym_407 aux_sym_7787 (Sum.elim x w) ≤ aux_sym_407 aux_sym_7787 (Sum.elim v z) →
      aux_sym_407 aux_sym_7787 (Sum.elim x w) ≤ aux_sym_407 aux_sym_7787 (Sum.elim (c • v) (c ^ 1 • z)) := fun v z c hc aux_sym_6589 => by
    obtain ⟨s, s1⟩ := h.aux_sym_226 hh hc
    have s2 := fun j => h.eq_of_alg_hom_lem_69 hh hl s ((map_ne_zero _).2 hc) s1 (hw j)
    convert aux_lem_15903 aux_sym_6589 s (fun i => C c * X i) (by rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := aux_sym_124 fun j => aux_lem_18954 (hw j)
  have hψ : ∀ τ : aux_sym_7787 ≃+* aux_sym_7787, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P)) ∧ (∀ j, ψ (w j) = w j) ∧
      ∃ u : aux_sym_7787, ∀ j, g j - u • MvPolynomial.map τ.toRingHom (g j) ∈ aux_sym_407 aux_sym_7787 w := fun τ => by
    obtain ⟨ψ, aux_sym_8407⟩ := h.lift ((aeval x : AuxStruct153 M aux_sym_7787 →ₐ[aux_sym_7787] L).toRingHom.comp (MvPolynomial.map τ.toRingHom)) fun P =>
      ⟨fun a => hx.ge (by
        have := aux_sym_7594 ok (by omega) τ.symm (P := MvPolynomial.map τ.toRingHom P) (hx.le a)
        rwa [MvPolynomial.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from RingHom.ext τ.symm_apply_apply,
          MvPolynomial.map_id] at this), fun a => hx.ge (aux_sym_7594 ok (by omega) τ (hx.le a))⟩
    replace aux_sym_8407 : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P) := aux_sym_8407
    have aux_sym_5404 : ∀ c, ψ (algebraMap aux_sym_7787 L c) = algebraMap aux_sym_7787 L (τ.toRingHom c) := fun c => by simpa using aux_sym_8407 (C c)
    have aux_sym_9087 : ∀ i, ψ (x i) = x i := fun i => by simpa using aux_sym_8407 (X i)
    obtain ⟨u, hu⟩ := aux_decl_96 h hh hl φ _ ψ aux_sym_5404 aux_sym_9087 (fun i O hO => by rw [hφ]; exact aeval_le_of_mvpoly_lem_4 O hO x (D.aux_sym_2222 i))
      (by rw [funext hφ]; exact aux_sym_6979) fun i i' => by
        have c2 := hx.ge (den ok ((((D.aux_sym_2222 i).map τ.toRingHom).mul (D.aux_sym_2222 i')).sub (((D.aux_sym_2222 i').map τ.toRingHom).mul (D.aux_sym_2222 i)))
          (by omega) fun p hp => by
            obtain ⟨c, hc⟩ := ok.aux_sym_472 p (D.aux_sym_19 G.zero_le hp)
            refine mul_left_cancel₀ ((map_ne_zero τ.toRingHom).2 (left_ne_zero_of_smul hc.1)) ?_
            have aux_sym_5663 := fx _ hc τ i
            have aux_sym_6133 := fx _ hc τ i'
            simp only [map_sub, map_mul, ← aux_sym_1933 τ.toRingHom τ.toRingHom (fun _ => rfl) (fx p hp τ), aux_sym_387, Pi.smul_apply,
              smul_eq_mul] at aux_sym_5663 aux_sym_6133 ⊢
            linear_combination aeval p (D.F i') * aux_sym_5663 - aeval p (D.F i) * aux_sym_6133)
        rw [aeval_iff_lem_7, map_sub, map_mul, map_mul, ← aux_sym_8407, ← aux_sym_8407, sub_eq_zero] at c2
        rw [hφ, hφ]
        exact c2
    have a2 := st _ (fun j => ψ (w j)) (fun j => by
      have := mem_of_ring_hom_alg_hom_lem_5 ψ (fun c => ⟨_, aux_sym_5404 c⟩) x0 (hw j)
      rwa [funext aux_sym_9087] at this) fun j => by
        rw [hu _ (hw j), eg]
        exact Submodule.smul_mem _ _ (mvpoly_submodule_iff_lem_3.2 ⟨_, (hg j).map _, (aux_sym_1933 _ ψ aux_sym_5404 (fun _ => rfl) _).symm⟩)
    have aux_sym_6691 : ∀ j, ψ (w j) = w j := fun j => by
      subst aux_sym_8790
      refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2 j⟩) (y := β j) fun i => ?_)
      refine (aux_eq_lem_12336 (hY _ (hq i).1.1) ((hq i).2 ⟨_, a2 j⟩) (aux_lem_7174 _ ψ aux_sym_8407 (fx _ (hq i).1.1 τ) ((hq i).2 (β j)))).trans ?_
      rw [β.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨ψ, aux_sym_8407, aux_sym_6691, u, fun j => ?_⟩
    have := hu _ (hw j)
    rw [aux_sym_6691, eg] at this
    rw [aeval_iff_lem_7, map_sub, map_smul, ← aux_sym_1933 _ ψ aux_sym_5404 aux_sym_6691, sub_eq_zero]
    exact this
  have hw' := aux_sym_5638 h hh hl (r := 0) hw
  have mp : ∀ P ∈ aux_sym_407 aux_sym_7787 w, bind₁ g P ∈ aux_sym_407 aux_sym_7787 w := fun P hP => by
    rw [aeval_iff_lem_7, aeval_bind₁, show (fun i => aeval w (g i)) = fun i => φ (w i) from (funext eg).symm, ← comp_aeval_apply,
      aeval_iff_lem_7.1 hP, map_zero]
  have aux_sym_3183 : ∀ z : auxDef_7064 N, aux_sym_407 aux_sym_7787 w ≤ aux_sym_407 aux_sym_7787 z → aux_sym_387 g z = 0 → z = 0 := fun z hz h0 => by
    obtain ⟨u, u1, rfl⟩ := aux_le_lem_2095 (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [aux_sym_7635 i, of_subalgebra_lem_23 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := aeval_iff_lem_7.1 (u1 (x := rename Sum.inl P) (aeval_iff_lem_7.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1 (sp (xV i))
        have := aeval_iff_lem_7.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i)) (aeval_iff_lem_7.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : aux_sym_7787)).infinite_compl.image (smul_left_injective aux_sym_7787 a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := scale _ _ c hc u1
    rwa [a2, smul_zero, pow_one] at this
  have aux_sym_1186 : N + 1 ≤ T 23 k := by
    have := aux_lem_451 (x := x) hA (by
      rw [← funext eA]
      exact li.map' (LinearMap.mulLeft aux_sym_7787 _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ d0)))
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (aux_decl_769 3 20 ((Le.aux_decl_256 (aux_sym_8093 20)).pow ((Le.aux_decl_256 he).add Le.aux_sym_373)))
  refine ⟨N, ⟨two, D.pos, aux_sym_407 aux_sym_7787 w, RingHom.ker_isPrime _, hw', (le_antisymm (aux_le_lem_8484 fun j => aux_lem_18954 (hw j)) (aux_le_lem_8484 aux_sym_7635)).trans dim,
    g, hg, mp, aux_sym_3183⟩, ⟨aux_decl_769 1 23 ((Le.aux_decl_256 (Nat.le_of_succ_le aux_sym_1186)).add (Le.aux_decl_256 (aux_sym_8093 23))), fun z hz => ?_, fun z hz => ?_,
    fun H ⟨H0, d, ld, hH⟩ => ?_⟩, fun P hP h1 => ?_, fun L' _ _ y φ' W hy ty hφ' aux_sym_3055 aux_sym_2416 a ha => ?_⟩
  · obtain ⟨I, f⟩ := aux_sym_3939 (R := T 23 k) (aux_sym_8093 23) (fun _ m => m.2.trans (aux_le_lem_4708 _ _)) (top ok hx) (fun j => (hA j).totalDegree_le.trans
      (aux_decl_769 1 20 ((Le.aux_decl_256 he).add Le.aux_sym_373))) ((Fintype.card_fin _).trans_le (aux_sym_8093 23)) ((Fintype.card_fin _).trans_le aux_sym_1186)
    have u1 := of_mvpoly_lem_378 hw' (fun _ _ h _ => h) (aeval x Δ)
    have aux_sym_8753 := of_mvpoly_lem_378 (aux_sym_5638 h hh hl (w := fun j => aeval x (A j)) fun j O hO => aeval_le_of_mvpoly_lem_4 O hO x (hA j))
      (fun _ _ h _ => h) (aeval x Δ)⁻¹
    rw [funext eA] at u1
    rw [show (fun i => (aeval x Δ)⁻¹ * aeval x (A i)) = w from funext fun j => by rw [← eA, inv_mul_cancel_left₀ d0]] at aux_sym_8753
    exact u1.trans (cut aux_sym_7787 L _ _ _ _ _ f aux_sym_7787 z fun P m d => hz P (aux_sym_8753 m) (d.trans (aux_decl_548 (aux_le_lem_10082 (aux_le_lem_10082 le_rfl)))))
  · have a0 : aux_sym_387 g z ≠ 0 := fun h => hz.1 (aux_sym_3183 z hz.2.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
    replace hi : aeval z (g i) ≠ 0 := hi
    refine ⟨_, smul_ne_zero (inv_ne_zero hi) a0, of_mvpoly_lem_378 hw' (fun _ P m _ => (aeval_bind₁ z g P).symm.trans (hz.2.1 (mp P m))) _,
      fun j => aux_iff_lem_145.2 fun τ => ?_, aux_sym_9112.aux_sym_256⟩
    obtain ⟨-, -, -, u, t⟩ := hψ τ
    replace t : ∀ j, aeval z (g j) = u * τ.toRingHom (aeval z (g j)) := fun j => by
      have := aeval_iff_lem_7.1 (hz.2.1 (t j))
      rwa [map_sub, map_smul, ← aux_sym_1933 τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => aux_iff_lem_145.1 (hz.2.2.1 i) τ, sub_eq_zero] at this
    show τ.toRingHom ((aeval z (g i))⁻¹ * aeval z (g j)) = (aeval z (g i))⁻¹ * aeval z (g j)
    rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero _).2 hi) hi]
    linear_combination τ.toRingHom (aeval z (g j)) * t i - τ.toRingHom (aeval z (g i)) * t j
  · have hX := hH.mul (isHomogeneous_X aux_sym_7787 0)
    obtain ⟨τ, _, c, -, fb⟩ := AuxNs4500.aux_sym_347 (aux_sym_407 aux_sym_7787 (Sum.elim x w)) one_ne_zero scale (fin 0)
    obtain ⟨C, hC⟩ := AuxNs6005.G.aux_sym_8976 (aux_sym_5638 h hh hl (r := 0) (w := Sum.elim x w) (Sum.rec (fun i O _ => (aux_sym_340.aux_le_lem_5747 O x i).trans_eq
      (pow_one _).symm) hw)) Sum.inl fun u m z => by
        rw [← Sum.elim_comp_inl_inr u] at m
        refine funext (Sum.rec (congrFun z) fun j => (map_eq_zero (⊤ : ValuationSubring aux_sym_7787).valuation).1 (le_zero_iff.1
          ((fb _ _ m ⊤ j).trans ((pow_one _).trans_le (Finset.sup_le fun p _ => ?_)))))
        rw [z, Pi.zero_apply, mul_zero, map_zero]
    obtain ⟨p, hp, a2⟩ := pt (aeval w (H * X 0)) (d + 1) _ (bind₁ A (H * X 0))
      (by rw [map_mul, aeval_X]; exact mul_ne_zero H0 (li.ne_zero 0)) (hX.aeval A hA) (aux_sym_6544 d ld)
      (by rw [aeval_bind₁, ← funext eA, aeval_eq_of_mvpoly_lem_2 hX])
    choose z a1 using fun j => val p hp _ (hw j)
    have aux_sym_6438 := a2 _ (aeval_lem_50 a1 _)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at aux_sym_6438
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, aux_sym_6438.2⟩, aux_sym_3962 (hY p hp.1) a1, fun j => aux_iff_lem_145.2 fun τ => ?_, (hp.1.2.2.2.mono ((aux_sym_8093 60).trans hG)).map step
      (fun v z m => (AuxNs223.aux_le_lem_6177 (Sum.elim v z) Sum.inr).trans (hC _ m)) (aux_sym_3962 (hY p hp.1) (by rintro (i | j); exacts [aux_sym_3469 i, a1 j]))⟩, aux_sym_6438.1⟩
    obtain ⟨ψ, aux_sym_8407, aux_sym_6691, -⟩ := hψ τ
    exact aux_eq_lem_12336 (hY p hp.1) (aux_sym_6691 j ▸ aux_lem_7174 _ ψ aux_sym_8407 (fx p hp.1 τ) (a1 j)) (a1 j)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [aeval_iff_lem_7] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (aux_iff_lem_2.2 ty).alg_hom_eq_lem_346 (y := w) hy.symm
    have aux_sym_3129 : y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have cm : ∀ b, ρ (φ' b) = φ (ρ b) := fun b => by
      obtain ⟨P, Q, -, rfl⟩ := aux_iff_lem_2.2 ty b
      have : ∀ i, ρ (φ' (y i)) = φ (ρ (y i)) := fun i => by
        rw [hρ, eg, show φ' (y i) = aeval y (g i) from congrFun hφ' i, comp_aeval_apply, funext hρ]
        rfl
      simp only [map_div₀, comp_aeval_apply, this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1 (sp (v3 (W.map ρ.toLinearMap) (by
      rintro _ ⟨b, hb, rfl⟩
      have := mem_of_ring_hom_alg_hom_lem_5 ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) aux_sym_3129 (s := b) (j := 1) fun O h => (aux_sym_3055 b hb O h).trans_eq (pow_one _).symm
      rw [show (fun i => ρ.toRingHom (y i)) = w from funext hρ] at this
      exact aux_le_lem_5486 hw this) (by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [← Submodule.map_pow]
      exact ⟨φ' b, aux_sym_2416 ⟨b, hb, rfl⟩, cm b⟩) ⟨a, ha, rfl⟩))
    exact (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).2 ⟨c, ρ.toRingHom.injective (by
      show ρ _ = ρ a
      simpa [hρ] using hc)⟩
end AuxNs6005.AuxNs4693
