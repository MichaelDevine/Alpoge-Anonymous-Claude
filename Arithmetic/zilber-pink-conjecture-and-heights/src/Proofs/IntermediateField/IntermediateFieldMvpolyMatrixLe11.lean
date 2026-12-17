import Proofs.MvPolynomial.MvpolyMatrixFinrank39

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604.aux_sym_10804
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial aux_sym_2832.C
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} {𝔥 : Lie (g + r)} {T : aux_sym_3628 (g + r)}

theorem aux_decl_91 (K : Subfield ℂ) (t : Set ℂ) (hK : Countable K) (ht : t.Countable) :
    ∃ L : Subfield ℂ, K ≤ L ∧ t ⊆ L ∧ Countable L ∧ IsAlgClosed L := by
  have : Countable (Subfield.closure (K ∪ t : Set ℂ)) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.union hK ht).le_aleph0 le_rfl))
  have s : (K ∪ t : Set ℂ) ⊆ (algebraicClosure (Subfield.closure (K ∪ t : Set ℂ)) ℂ).toSubfield := fun x h =>
    IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure h⟩ : Subfield.closure (K ∪ t : Set ℂ))
  exact ⟨_, fun x h => s (.inl h), fun x h => s (.inr h), ((Algebraic.countable (Subfield.closure (K ∪ t : Set ℂ)) ℂ).mono
    fun _ h => mem_algebraicClosure_iff.1 h).to_subtype, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed⟩

variable (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (aux_sym_8407 : aux_sym_10729) (b : DetComplexDerivStruct g r M 𝒯) (a : aux_sym_5787 𝔥 T)
include l a in
theorem aux_sym_7269 : ∃ 𝔮, aux_sym_7570 𝔮 T ∧ 𝔥 ≤ 𝔮 ∧ 𝔮 ≤ 𝔥.normalizer :=
  let ⟨_, hp, h⟩ := (l.fld_1691 g r).2.1
  ⟨_, (h T a.1).1.aux_lem_23197 l a, le_inf (fun A m => (hp A).2 (a.2.1 A m)) 𝔥.le_normalizer, inf_le_right⟩
include G l a in
theorem aux_mem_lem_147 : ∀ q ∈ aux_sym_10858 g r, q ∈ closure (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) → q ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) := by
  intro q hq cl
  obtain ⟨𝔮, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_7269 l a
  obtain ⟨m1, aux_sym_1112, -, aux_sym_3185⟩ := l.fld_172 g r g r
  obtain ⟨𝔨, h_step_40631⟩ := aux_sym_3185 𝔮 𝔥 𝔮 aux_sym_1323.2.1 aux_sym_1492 aux_sym_4257 le_rfl
  have aux_sym_2756 : ∀ {s y : aux_sym_3628 (g + r)}, s ∈ aux_sym_10858 g r → y ∈ aux_sym_10858 g r → aux_sym_2836 s y ∈ aux_sym_10858 (g + g) (r + r) := fun u v => (m1 _ _).1.2 ⟨u, v⟩
  have a₂ := (h_step_40631 _).2 ⟨T, T, rfl, aux_sym_1323, aux_sym_1323, aux_mem_lem_1481 _ a.1⟩
  let Γ : Subgroup (aux_sym_5458 ((g + g) + (r + r))) :=
    { carrier := {δ | AuxNs3229 δ ∧ ∃ γ ∈ aux_sym_5353 g r M, ∀ s ∈ aux_sym_10858 g r, ∀ y ∈ aux_sym_10858 g r, aux_sym_47 δ.1 (aux_sym_2836 s y) = aux_sym_2836 s (aux_sym_47 γ.1 y)}
      mul_mem' := fun ⟨u, γ, v, w⟩ ⟨u', γ', v', w'⟩ => ⟨aux_sym_7901 l u u', γ * γ', mul_mem v v', fun s hs y hy => by
        rw [aux_sym_10662 G l u' u (aux_sym_2756 hs hy), w' s hs y hy, w s hs _ (aux_sym_9938 G l (aux_sym_9218 l v') hy),
          aux_sym_10662 G l (aux_sym_9218 l v') (aux_sym_9218 l v) hy]⟩
      one_mem' := ⟨fun _ => one_mulVec _, 1, one_mem _, fun s _ y _ => by rw [aux_sym_324, aux_sym_324]⟩
      inv_mem' := fun ⟨u, γ, v, w⟩ => ⟨aux_lem_7420 l u, γ⁻¹, inv_mem v, fun s hs y hy => by
        have i := aux_sym_9218 l (inv_mem v)
        have := aux_sym_3653 G l u (aux_sym_2756 hs (aux_sym_9938 G l i hy))
        rwa [w s hs _ (aux_sym_9938 G l i hy), ← aux_sym_10662 G l i (aux_sym_9218 l v) hy, mul_inv_cancel, aux_sym_324] at this⟩ }
  obtain ⟨δ, ⟨-, γ, v, w⟩, X, hX, e⟩ := (l.aux_sym_3307 _ _).2.2 Γ 𝔨 _ (fun _ h => h.1) a₂ _ (aux_sym_2756 a.1 hq) (map_mem_closure (f := aux_sym_2836 T)
    ((Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_id).matrix_reindex _ _) cl (by
      rintro _ ⟨γ, v, y, hy, rfl⟩
      obtain ⟨δ, u, -, w⟩ := aux_sym_1112 1 γ (fun _ => one_mulVec _) (aux_sym_9218 l v)
      simp only [aux_sym_324] at w
      exact ⟨δ, ⟨u, γ, v, w⟩, _, a₂.aux_lem_26489.2 ((h_step_40631 _).2 ⟨T, y, rfl, aux_sym_1323, aux_sym_1323.aux_lem_26489.1 (aux_subset_lem_45 aux_sym_1492 T hy), hy⟩), (w T a.1 y hy.1).symm⟩))
  obtain ⟨s, y, rfl, a1, a2, a3⟩ := (h_step_40631 X).1 (a₂.aux_lem_26489.1 hX)
  obtain ⟨rfl, -, -, e⟩ := fromBlocks_inj.1 ((reindex _ _).injective (e.trans (w s a1.1 y a2.1)))
  exact ⟨γ, v, y, a3, e⟩

include G l k aux_sym_8407 b a
theorem gen (K : Subfield ℂ) [Countable K] :
    ∃ x ∈ aux_sym_179 𝔥 T, aux_sym_5355 𝔥 T ≤ aux_sym_332 K (co M x) ∧ aux_sym_179 𝔥 T ⊆ F.aux_decl_367 (aux_sym_10858 g r) (co M) K x := by
  obtain ⟨D, Φ, Ξ, h⟩ := l.fld_1393 g r 𝔥 T a
  obtain ⟨op, aux_sym_3836, z, -, im⟩ := h.op
  have aux_sym_5420 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    complex_analytic_of_mvpoly_lem_9 (aux_lem_11905 aux_sym_8407 (fun i j => h.aux_sym_5420 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (aux_sym_3063 g r M) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.fld_2914 _ D (Set.range fun Q w => eval (co M (Φ w)) (map K.subtype Q)) op
    (aux_sym_3836.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact aux_sym_5420 _)
  have m₀ : Φ w₀ ∈ aux_sym_179 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : aux_sym_179 𝔥 T ⊆ F.aux_decl_367 (aux_sym_10858 g r) (co M) K (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := aux_lem_29386 b m₀.1
  refine ⟨_, m₀, ?_, sub⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (aux_lem_29386 b a.1)
    obtain ⟨Ψ, ρ, aux_sym_9724, -, d, inj, mem⟩ := aux_sym_3151 l aux_sym_8407 b a hc rfl
    obtain ⟨j, hj⟩ := G.f.fld_1867 _ _ Ψ ρ aux_sym_9724 d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c₀ (eval_ne_zero_of_subfield_complex_lem (sub (aux_mem_lem_1481 _ a.1)) hc).1 _).2
      ⟨j, aux_iff_lem_877.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact eval_eq_zero_of_mvpoly_subfield_lem (sub hy.1) hy.2 j o e

theorem aux_sym_84 (K : Subfield ℂ) [Countable K] (r1 : ∀ x ∈ aux_sym_179 𝔥 T, aux_sym_332 K (co M x) ≤ aux_sym_5355 𝔥 T) (x : aux_sym_3063 g r M → ℂ) (o : aux_sym_10349 𝒯 x)
    (hx : ∀ n (P : MvPolynomial (aux_sym_3063 g r M) ℂ), P.IsHomogeneous n → (∀ y ∈ aux_sym_179 𝔥 T, eval (co M y) P = 0) → eval x P = 0) :
    ∃ y ∈ aux_sym_179 𝔥 T, aux_sym_5591 (co M y) x := by
  classical
  obtain ⟨⟨U, hU, xU⟩, aux_sym_3591⟩ := o
  obtain ⟨x₀, m₀, -, sub⟩ := gen G l k aux_sym_8407 b a K
  have x0 := aux_lem_29386 b m₀.1
  obtain ⟨D, Φ, Ξ, h⟩ := l.fld_1393 g r 𝔥 T a
  obtain ⟨op, aux_sym_3836, z, -, im⟩ := h.op
  have aux_sym_5420 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    complex_analytic_of_mvpoly_lem_9 (aux_lem_11905 aux_sym_8407 (fun i j => h.aux_sym_5420 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  choose cc hcc using aux_sym_3591
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.aux_sym_138 (co M) c₀ '' {y ∈ aux_sym_179 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ aux_sym_179 𝔥 T, co M y c₀ ≠ 0 → eval (F.aux_sym_138 (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have aux_sym_10578 : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, aux_sym_1323, aux_sym_1492⟩ := mvpoly_complex_iff_lem_7 P c₀
    (aux_sym_1492 x).1 (hx n Q aux_sym_1323 fun y a => (aux_sym_1492 _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using aux_sym_10578 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := mvpoly_complex_iff_lem_7 P c₀
    obtain ⟨n', Q', -, q'⟩ := mvpoly_complex_iff_lem_7 P' c₀
    refine ((G.f.fld_1347 _ D _ op aux_sym_3836 (aux_sym_5420 Q).differentiableOn).2 _ (aux_sym_5420 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : aux_sym_3063 g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.fld_1734 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (aux_sym_5355 𝔥 T) A pr rfl
    (mvpoly_complex_ne_zero_of_ideal_lem pr fun j => by
      by_contra! n
      have c0 : co M x₀ c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((eval_ne_zero_of_subfield_complex_lem (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ c0 _).2 ⟨j, aux_iff_lem_877.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.aux_sym_138 (co M) c₀ y) P).trans (eval_eq_zero_of_mvpoly_subfield_lem (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, aux_sym_5953⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, aux_sym_7098⟩ := b.proper K aux_sym_5953 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := aux_sym_7098 p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, aux_sym_4847⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (aux_sym_3653 G l (aux_sym_9218 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.aux_sym_138, aux_lem_30461 ⟨s, s0, aux_sym_4847⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun aux_sym_4847 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have aux_sym_6077 := fun i => (continuous_lem_204 aux_sym_8407 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (aux_sym_6077 i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (aux_sym_6077 c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => aux_lem_29386 b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := aux_mem_lem_147 G l a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, aux_sym_4847⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun aux_sym_4847 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.aux_sym_138, ← aux_lem_30461 ⟨s, s0, aux_sym_4847⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := (l.fld_256 g r 𝔥 T a).2.1 y hy.1
      have := aux_sym_3151 l aux_sym_8407 b n1 hy.2 aux_sym_1186
      rwa [aux_sym_6544] at this)
    _ aux_sym_10578 ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]


theorem aux_decl_128 (gc : aux_sym_5553) (hg : aux_sym_8606 g M c 𝒯) {𝔮 h_step_15204 : Lie (g + r)} {𝔲 aux_sym_2540 : Sub r} {a' : aux_sym_3628 (g + r)} (sl : AuxNs386 𝔮 𝔥 h_step_15204 aux_sym_2540)
    (u : aux_decl_215 g 𝔲 ≤ 𝔥) (q : aux_sym_7570 𝔮 T) (w : a' ∈ aux_sym_179 𝔥 T) (q' : aux_sym_7570 h_step_15204 a') {𝒬 : Finset (MvPolynomial (aux_sym_3063 g r M × aux_sym_3063 g r M) ℂ)}
    (h1 : ∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.aux_sym_4014) ∧ ∃ n, P.IsHomogeneous n)
    (h2 : ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, (∀ P ∈ 𝒬, eval (fun i => co M p i.1 * co M p' i.2) P = 0) ↔
      ∃ γ ∈ aux_sym_5353 g r M, ∃ γ' ∈ aux_sym_5353 g r M, aux_sym_7570 𝔮 (aux_sym_47 γ.1 p) ∧ aux_sym_7570 h_step_15204 (aux_sym_47 γ'.1 p') ∧ aux_sym_47 γ'.1 p' ∈ aux_sym_179 𝔥 (aux_sym_47 γ.1 p)) :
    ∀ x ∈ aux_sym_179 𝔥 T, aux_sym_332 (aux_sym_4696 F.aux_sym_4014 (co M a')) (co M x) ≤ aux_sym_5355 𝔥 T := by
  intro x hx
  have x0 := aux_lem_29386 b hx.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have aux_sym_1123 := of_subfield_complex_lem_17 F.aux_sym_4014 (co M a')
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (aux_sym_4696 F.aux_sym_4014 (co M a')) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  refine k.fld_1566 _ _ _ ((fun δ : aux_sym_5458 (g + r) => (fun y i => co M y (j i) / co M y c₀) ''
    {y ∈ aux_sym_179 𝔥 (aux_sym_47 δ.1 a') | co M y c₀ ≠ 0}) '' {δ | aux_sym_7570 h_step_15204 (aux_sym_47 δ.1 a')}) aux_sym_1123 ((Set.to_countable _).image _) ?_ fun t ht => ?_
  · rintro _ ⟨δ, (z : aux_sym_7570 h_step_15204 (aux_sym_47 δ.1 a')), rfl⟩
    have aux_sym_7014 := z.up sl.le.2.2.1 q.2.1
    obtain ⟨D, Φ, Ξ, h⟩ := l.fld_1393 g r 𝔥 _ ((((l.fld_1691 g r).2.2 _ z.1).2.2.2.1 𝔥 a.2.1).2 ((aux_sym_7014.aux_le_lem_7911 l).trans sl.le.2.1))
    have im := h.op.2.2.2.2
    have e1 := (l.fld_1646 g r 𝔮 𝔥 h_step_15204 𝔲 aux_sym_2540 _ _ sl u aux_sym_7014 (aux_mem_lem_1481 _ z.1) z).2.1
    have e2 := (l.fld_1646 g r 𝔮 𝔥 h_step_15204 𝔲 aux_sym_2540 _ _ sl u q w q').2.1
    have aux_sym_7858 := q.aux_eq_lem_13396 l aux_sym_7014
    have aux_sym_755 := q'.aux_eq_lem_13396 l z
    refine ⟨aux_sym_5355 𝔥 (aux_sym_47 δ.1 a'), by omega, {w ∈ D | co M (Φ w) c₀ ≠ 0}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (aux_lem_11905 aux_sym_8407 (fun a b => h.aux_sym_5420 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _).div
        (aux_lem_11905 aux_sym_8407 (fun a b => h.aux_sym_5420 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _) hw.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := im.ge hy.1
      exact ⟨w, ⟨hw, hy.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨im.le ⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.fld_2850 _ aux_sym_1123).1 _ _ t hj ht
    have aux_sym_8277 : ∀ t ∈ F.aux_sym_4014, σ t = t := fun t h => fx t ((le_sup_left : F.aux_sym_4014 ≤ _) h)
    obtain ⟨p, -, -, -, hp, par⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (aux_sym_8277 _ (aux_mem_lem_50 hg.aux_sym_5190.1)) x hx.1
    obtain ⟨γ, hγ, δ, -, a1, a2, a3⟩ := (h2 p hp a' w.1).1 fun P m => by
      have := congrArg σ ((h2 x hx.1 a' w.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simp only [aux_sym_324]
        exact ⟨q.aux_lem_26489.1 (aux_subset_lem_45 sl.le.1 T hx), q', ((l.fld_256 g r 𝔥 T a).2.1 x hx).2.1.ge w⟩⟩ P m)
      obtain ⟨n, hP⟩ := (h1 P m).2
      obtain ⟨s, -, e⟩ := par
      obtain ⟨s', -, e'⟩ := aux_lem_7253 (of_ring_hom_complex_lem_8 (aux_lem_29386 b w.1) fx)
      have z : eval (fun i : aux_sym_3063 g r M × aux_sym_3063 g r M => σ (co M x i.1) * σ (co M a' i.2)) P = 0 := by
        simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, aux_sym_8277 _ ((h1 P m).1 _)] at this ⊢
        exact this
      rw [← mul_eq_zero_of_right ((s * s') ^ n) z, ← aux_lem_5346 hP]
      exact congrArg (eval · P) (funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans
        (mul_mul_mul_comm _ _ _ _))
    have pr := aux_lem_29024 par (((b.mem γ).1 hγ).2 p hp)
    refine ⟨_, ⟨δ, a2, rfl⟩, aux_sym_47 γ.1 p, ⟨⟨a1.1, by simpa using neg_mem a3.2⟩, ?_⟩, funext fun i => by
      rw [← hσ, map_div₀]; exact aux_lem_30461 pr _ _⟩
    obtain ⟨s, s0, e⟩ := pr
    rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)

end aux_sym_2832.aux_sym_604.aux_sym_10804
