import Proofs.MvPolynomial.MvpolyMatrixSubfield5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe11
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists4
import Proofs.Polynomial.PolyRingHomAlgHom5

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_604.AuxNs1402
open aux_sym_9078 Matrix MvPolynomial AuxNs893 aux_sym_2832.C aux_sym_2832.aux_sym_604.aux_sym_10804
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

theorem aux_lem_13773 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := aux_iff_lem_10.1 h
  aux_iff_lem_10.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem subset_of_subfield_complex_lem_2 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (ι : κ → κ') (h : ∀ T k, θ T k = θ' T (ι k))
    (K : Subfield ℂ) : F.mvpolyComplexCoeffDef_14 θ K ⊆ F.mvpolyComplexCoeffDef_14 θ' K := by
  rintro _ ⟨n, P, a, b, rfl⟩
  exact ⟨n, rename ι P, a.rename_isHomogeneous, aux_lem_13773 b ι, funext fun T => by
    rw [eval_rename]; exact congrArg (eval · P) (funext (h T))⟩

theorem aux_lem_1026 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t :=
  let ⟨P, a, b⟩ := ht
  ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero a, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact b⟩

theorem aux_lem_11780 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ aux_sym_4696 K x :=
  le_sup_right (a := K) (Subfield.subset_closure ⟨c₀, c, rfl⟩)

theorem of_subfield_complex_lem_8 {κ κ' : Type} {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ} (h : ∀ c₀ c, ∃ d₀ d, y c / y c₀ = x d / x d₀) :
    subfieldComplexDef_11 K x y := fun c₀ c => by
  obtain ⟨d₀, d, e⟩ := h c₀ c
  rw [e]
  exact isAlgebraic_algebraMap (⟨_, aux_lem_11780 K x d₀ d⟩ : aux_sym_4696 K x)

variable (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213)
include l in
theorem aux_le_lem_1857 (𝔥 : Lie (g + r)) : aux_decl_215 g ⊥ ≤ 𝔥 := fun A h => by
  obtain ⟨S, hS, rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 ⊥ A).1 h
  rw [(Submodule.mem_bot ℚ).1 hS, show aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) (0 : aux_sym_8656 g r ℚ) 0 = 0 by simp [aux_sym_241, aux_sym_7739]]
  exact 𝔥.zero_mem

include G l k b
theorem aux_decl_389 : aux_sym_3872 := by
  intro good alg pr g M lv
  have aux_sym_6523 := lv.mono (show 6 ≤ 7 by norm_num) le_rfl
  have hg := (good g M aux_sym_6523).good
  have key : ∀ r, ∃ D : AuxNs462 g r M ⊥, (∀ K : Subfield ℂ, F.mvpolyComplexCoeffDef_14 (co M) K = F.mvpolyComplexCoeffDef_14 D.θ K) ∧
      ∀ K, ∀ T ∈ aux_sym_10858 g r, aux_sym_332 K (D.θ T) = aux_sym_332 K (co M T) := fun r => by
    obtain ⟨h_step_53088, md'⟩ := (b.aux_sym_4840 g r M _ _ hg).1
    have aux_sym_9404 := b.aux_sym_9596 g r M _ _ hg
    obtain ⟨D, e, -, d⟩ := AuxNs893.aux_sym_220.aux_lem_26175 l.fld_1691 aux_sym_9404 md'
    have d' : ∀ T i, co M T i = D.θ T (e.symm i) := fun T i => by rw [d, e.apply_symm_apply]
    exact ⟨D, fun K => (subset_of_subfield_complex_lem_2 _ d' K).antisymm (subset_of_subfield_complex_lem_2 _ d K), fun K T t =>
      (aux_le_lem_6591 k.hRK (aux_lem_29386 aux_sym_9404 t) (D.aux_sym_82 t) (of_subfield_complex_lem_8 fun c₀ c => ⟨_, _, by rw [d, d]⟩)).antisymm
        (aux_le_lem_6591 k.hRK (D.aux_sym_82 t) (aux_lem_29386 aux_sym_9404 t) (of_subfield_complex_lem_8 fun c₀ c => ⟨_, _, by rw [d', d']⟩))⟩
  refine ⟨⟨hg, fun r 𝔥 T a => ?_, fun r K hK p hp => ?_⟩, fun r 𝔥 T a => ?_⟩
  · obtain ⟨D, e, -⟩ := key r
    have al : D.aux_sym_9507 := alg g M aux_sym_6523 r ⊥ D
    have s : D.aux_sym_1043 _ := ⟨𝔥, T, a, aux_le_lem_1857 l 𝔥, rfl⟩
    have e1 : F.aux_sym_4243 (co M) = D.aux_sym_4243 := e ⊤
    rw [aux_sym_8288, aux_sym_3558, e1, e]
    exact ⟨(al.1.sub _ s).1, by simpa using al.2 𝔥 T a (aux_le_lem_1857 l 𝔥), AuxNs462.of_scheme_lem_475 G al.1 s⟩
  · obtain ⟨D, e, aux_sym_5656⟩ := key r
    have al : D.aux_sym_9507 := alg g M aux_sym_6523 r ⊥ D
    have e1 : F.aux_sym_4243 (co M) = D.aux_sym_4243 := e ⊤
    have e2 : aux_decl_322 M K p = D.aux_decl_367 K p := by rw [aux_decl_322, F.aux_decl_367, e]; rfl
    have aux_sym_7858 := AuxNs462.finrank_eq_lem_9 l al hp
    rw [finrank_bot, add_zero, aux_sym_2974, sup_eq_left.2 (aux_le_lem_1857 l _)] at aux_sym_7858
    obtain ⟨d0, q, -⟩ := b.aux_sym_10487 g r M _ _ hg ⊥ D
    simp only [aux_sym_8288, aux_sym_3558, aux_sym_3724, e1, e2, sd, ← aux_sym_7858, ← aux_sym_5656 K p hp]
    exact ⟨((G.f.fld_1557 _ _ _ D.θ D.𝒯 D.model).2 d0 K hK p hp).1, ((q K).2.2 p hp).2.2.1 hK,
      ((G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 K hK p hp).2⟩
  · have aux_sym_9404 := b.aux_sym_9596 g r M _ _ hg
    obtain ⟨𝔮, s1, s2, aux_sym_7098⟩ := aux_sym_7269 l a
    obtain ⟨h_step_15204, aux_sym_2540, -, sl, -⟩ := l.aux_sym_9614 g r 𝔮 𝔥 ⊥ T s1 s2 aux_sym_7098 (aux_le_lem_1857 l 𝔥)
    obtain ⟨a', w, aux_sym_9858, -⟩ := sl.ex T s1
    obtain ⟨𝒬, h1, h2⟩ := (pr g M lv r 𝔮 𝔥 h_step_15204 aux_sym_2540 T a' sl s1 w aux_sym_9858).2
    have r1 := aux_decl_128 G l k b.hB1 aux_sym_9404 a b.aux_sym_1388 hg sl (aux_le_lem_1857 l 𝔥) s1 w aux_sym_9858 h1 h2
    have aux_sym_1123 := of_subfield_complex_lem_17 F.aux_sym_4014 (co M a')
    refine ⟨{h ∈ F.aux_sym_4243 (co M) | ∀ y ∈ aux_sym_179 𝔥 T, h y = 0}, fun _ h => h.1, Set.Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨γ, hγ, y, hy, rfl⟩
      exact ⟨aux_sym_9938 G l (aux_sym_9218 l hγ) hy.1, fun h m => (aux_lem_28813 m.1 (((aux_sym_9404.mem γ).1 hγ).2 y hy.1)).2 (m.2 y hy)⟩
    · obtain ⟨z, hz, p⟩ := aux_sym_84 G l k b.hB1 aux_sym_9404 a _ r1 _ (aux_sym_9404.off y hy.1) fun n P h z =>
        hy.2 _ ⟨⟨n, P, h, fun _ => trivial, rfl⟩, z⟩
      obtain ⟨γ, hγ, e⟩ := aux_sym_9404.sep z hz.1 y hy.1 p
      exact ⟨γ, hγ, z, hz, e⟩

omit l in
theorem aux_lem_29566 (aux_sym_3452 : aux_sym_4553) : subfieldComplexDef_7 := by
  refine ⟨fun g r M M' L L' d T t c₀ c => ?_, fun g₁ r₁ g r M K L₁ L s hs T t => ?_⟩
  · have M0 := L'.good.aux_sym_5190.1
    obtain ⟨ι, hι⟩ := (aux_sym_3452 g r 0 M).2 M' M0 d
    have aux_sym_9404 := b.aux_sym_9596 g r M _ _ L.good
    refine (G.f.fld_2850 _ (of_subfield_complex_lem_17 F.aux_sym_4014 (co M T))).2.1 _ ((Set.countable_range fun γ : aux_sym_5458 (g + r) =>
      co M' (aux_sym_47 γ.1 T) c / co M' (aux_sym_47 γ.1 T) c₀).mono ?_)
    rintro _ ⟨σ, fx, rfl⟩
    obtain ⟨T', u, -, -, t', p⟩ := b.aux_sym_1388 g r M' M0 L'.good.aux_sym_7594 σ
      (fx _ (le_sup_left (a := F.aux_sym_4014) (aux_mem_lem_50 M0))) T t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (aux_lem_29386 aux_sym_9404 t)
    have h1 : σ (co M T i) ≠ 0 := (map_ne_zero σ).2 hi
    obtain ⟨γ, -, rfl⟩ := aux_sym_9404.sep T t T' t' (by
      obtain ⟨s, s0, e⟩ := p
      refine ⟨s * (σ (co M T i) / co M T i), mul_ne_zero s0 (div_ne_zero h1 hi), funext fun j => ?_⟩
      have := fx _ (aux_lem_11780 F.aux_sym_4014 (co M T) i j)
      rw [map_div₀, div_eq_iff h1] at this
      rw [hι, e, Pi.smul_apply, Pi.smul_apply, ← hι, this, smul_eq_mul, smul_eq_mul]
      ring)
    exact ⟨γ, (aux_lem_30461 p c₀ c).trans (map_div₀ σ _ _).symm⟩
  · obtain ⟨π₁, π₂, e, aux_sym_6786⟩ := (b.hB1 g r).2 g₁ r₁ M
    have m₁ := b.aux_sym_9596 g₁ r₁ M _ _ L₁.good
    have m := b.aux_sym_9596 g r M _ _ L.good
    obtain ⟨c₁, h₁⟩ := (m₁.off s hs).2 none
    obtain ⟨c₂, h₂⟩ := (m.off T t).2 none
    choose u u1 aux_sym_8753 using fun x => aux_sym_6786 x (none, c₂) (Or.inr rfl)
    choose v v1 v2 using fun x => aux_sym_6786 (none, c₁) x (Or.inl rfl)
    have z : co M (aux_sym_2836 s T) ≠ 0 := fun z => mul_ne_zero h₁ h₂ (by
      simpa only [e s hs T t, u1, aux_sym_8753, Pi.zero_apply] using congrFun z (u (none, c₁)))
    have a1 := (k.hRK _ _ K _ _ (aux_lem_29386 m₁ hs) z).2.1
    rw [((k.hRK _ _ K _ _ z (aux_lem_29386 m₁ hs)).2.2.1).1 (of_subfield_complex_lem_8 fun c₀ c => ⟨u c₀, u c, by
      simp only [e s hs T t, u1, aux_sym_8753, mul_div_mul_right _ _ h₂]⟩)] at a1
    have a2 := aux_le_lem_6591 k.hRK (K := aux_sym_4696 K (co M s)) z (aux_lem_29386 m t) (of_subfield_complex_lem_8 fun c₀ c => ⟨v c₀, v c, by
      simp only [e s hs T t, v1, v2, mul_div_mul_left _ _ h₁]⟩)
    omega

omit G l k b in
theorem aux_lem_9941 (n : ℕ) : Countable (Lie n) := by
  have : Countable (Submodule ℚ (AuxNs196 n ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (AuxNs196 n ℚ) => Submodule.span ℚ (s : Set (AuxNs196 n ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem low (hb : aux_sym_4553) (fb : auxDef_9064) (aux_sym_1303 : subfieldComplexDef_7) : auxDef_9967 := by
  intro g r j M M' V K c₀ I n p L aux_sym_1733 L' h_step_21805 d hV aux_sym_1123 h_step_42480 aux_sym_3048 hn hp ind
  induction j with
  | zero => simp
  | succ j ih =>
    have i0 := ih (Fin.init p) (fun i h => h_step_21805 i (by omega)) (fun i => hp _)
      (ind.comp (Prod.map Fin.castSucc id) ((Fin.castSucc_injective j).prodMap fun _ _ h => h))
    obtain ⟨ι, hι⟩ := (hb g r 0 M).2 M' L'.good.aux_sym_5190.1 d
    have aux_sym_9404 := b.aux_sym_9596 g r M _ _ L.good
    have mb' := b.aux_sym_9596 g r M' _ _ L'.good
    obtain ⟨𝒯, aux_sym_1403⟩ := (b.aux_sym_4840 g r M _ _ L.good).1
    obtain ⟨h_step_53088, aux_sym_6072⟩ := (b.aux_sym_4840 g r M' _ _ L'.good).1
    obtain ⟨-, -, -, n1, aux_sym_6544⟩ := G.f.fld_1254 _ _ _ (G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1
    have sV : V ⊆ aux_sym_10858 g r := by
      obtain ⟨_, -, rfl⟩ := aux_sym_3048
      exact fun _ h => h.1
    have aux_sym_3843 := fun i => sV (hp i).1
    obtain ⟨π, hπ⟩ := (hb g r j M').1
    obtain ⟨hs, aux_sym_4847⟩ := hπ (Fin.init p) fun i => aux_sym_3843 _
    show _ ≤ sd (aux_sym_2836 (aux_sym_3452 j (Fin.init p)) (p (Fin.last j)))
    generalize aux_sym_3452 j (Fin.init p) = s at hs aux_sym_4847 i0
    let y : Fin (j + 1) → Fin (aux_sym_3558 M V) → ℂ := fun i a => F.aux_sym_138 (co M) c₀ (p i) (I a)
    let F₀ := (IntermediateField.adjoin K (Set.range fun x : Fin j × Fin (aux_sym_3558 M V) => y x.1.castSucc x.2)).toSubfield
    have aux_sym_2803 : K ≤ F₀ := fun x h => IntermediateField.algebraMap_mem _ (⟨x, h⟩ : K)
    have cF : Countable F₀ := Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le ((Set.countable_range _).union (Set.countable_range _)).le_aleph0 le_rfl))
    obtain ⟨K₁, e₁⟩ : ∃ K₁, K₁ = (algebraicClosure F₀ ℂ).toSubfield := ⟨_, rfl⟩
    have c₁ : Countable K₁ := e₁ ▸ aux_sym_3620.aux_sym_4146.complex_of_subfield_lem_5 F₀
    have a₁ : IsAlgClosed K₁ := e₁ ▸ aux_sym_3620.aux_sym_4146.complex_of_subfield_lem F₀
    have k₁ : K ≤ K₁ := e₁ ▸ fun x h => IntermediateField.algebraMap_mem _ (⟨x, aux_sym_2803 h⟩ : F₀)
    have aux_sym_7635 : AlgebraicIndependent K₁ (y (Fin.last j)) := by
      rw [e₁]
      refine (IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 ?_).2).algebraicClosure
      convert ind.comp (Sum.elim (fun a => (Fin.last j, a)) (Prod.map Fin.castSucc id))
        (Function.Injective.sumElim (Prod.mk_right_injective _) ((Fin.castSucc_injective j).prodMap fun _ _ h => h)
          fun a x h => (Fin.castSucc_lt_last x.1).ne' (congrArg Prod.fst h)) using 1
      funext x
      cases x <;> rfl
    have m1 : ∀ (i : Fin j) c, co M (p i.castSucc) c / co M (p i.castSucc) c₀ ∈ K₁ := fun i c => by
      rw [e₁]
      refine aux_sym_3620.aux_sym_4146.complex_mem_of_subfield_lem (y i.castSucc)
        (fun x h => isAlgebraic_algebraMap (⟨x, aux_sym_2803 h⟩ : F₀)) (fun a => IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩)
        (ind.comp (fun a => (i.castSucc, a)) (Prod.mk_right_injective _)) _ fun h => ?_
      have x0 := aux_lem_29386 aux_sym_9404 (aux_sym_3843 i.castSucc)
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ (hp _).2 _).2 ⟨Fin.cons c I, by
        convert h using 1
        funext a
        refine Fin.cases rfl (fun _ => rfl) a⟩
      rw [← (L.gen r K h_step_42480 _ (aux_sym_3843 _)).2.1] at this
      exact absurd (this.trans (n1 _ _ (aux_lem_18486 aux_sym_3048 (hp _).1))) (Nat.not_succ_le_self _)
    have aux_sym_1112 : ∀ c c', co M' s c / co M' s c' ∈ K₁ := fun c c' => by
      rw [aux_sym_4847, aux_sym_4847, ← Finset.prod_div_distrib]
      refine prod_mem fun i _ => mem_of_subfield_complex_lem_15 (aux_lem_1026 (sup_le (le_of_complex_lem_46 K₁) (Subfield.closure_le.2 ?_))
        (aux_sym_1303.1 g r M M' L L' d _ (aux_sym_3843 i.castSucc) _ _))
      rintro _ ⟨a, a', rfl⟩
      rw [← div_div_div_cancel_right₀ (hp i.castSucc).2]
      exact div_mem (m1 i a') (m1 i a)
    have t := aux_sym_3843 (Fin.last j)
    have tV := (hp (Fin.last j)).1
    have r1 : aux_sym_3558 M V ≤ aux_sym_332 K₁ (co M' (p (Fin.last j))) :=
      (((k.hRK _ _ K₁ _ _ (aux_lem_29386 aux_sym_9404 t) (aux_lem_29386 aux_sym_9404 t)).1 c₀ (hp _).2 _).2 ⟨I, aux_sym_7635⟩).trans
        (aux_le_lem_6591 k.hRK (aux_lem_29386 mb' t) (aux_lem_29386 aux_sym_9404 t) (of_subfield_complex_lem_8 fun c₀ c => ⟨_, _, by rw [hι, hι]⟩))
    generalize p (Fin.last j) = T at t tV r1
    let Z := fun 𝔥 : Lie (g * j + g + (r * j + r)) => aux_sym_1032 (aux_sym_5353 g r M) {T' | aux_sym_7570 𝔥 (aux_sym_2836 s T')}
    have : ∀ 𝔥, ∃ u : Finset ℂ, F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) (Z 𝔥) →
        F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 (co M) (Subfield.closure (u : Set ℂ))) (Z 𝔥) := fun 𝔥 => by
      by_cases h : F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) (Z 𝔥)
      · exact ((G.f.fld_560 _ _ _ _).1 _ h).1.imp fun _ x _ => x
      · exact ⟨∅, fun x => absurd x h⟩
    choose u hu using this
    have := aux_lem_9941 (g * j + g + (r * j + r))
    obtain ⟨K', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_decl_91 K₁ (⋃ 𝔥, (u 𝔥 : Set ℂ)) c₁ (Set.countable_iUnion fun _ => Finset.countable_toSet _)
    obtain ⟨aux_sym_2778, y2, -⟩ := L'.gen r K₁ a₁ T t
    obtain ⟨T', t1, t2⟩ := (G.f.fld_1557 _ _ _ _ _ aux_sym_6072).1 _ K' aux_sym_2778 aux_sym_3657
    have aux_sym_9222 : T' ∈ V := aux_lem_18486 (of_complex_lem_416 k₁ aux_sym_3048) tV ⟨t1.1, fun f h => t1.2 f (subset_of_subfield_complex_lem_2 ι hι K₁ h)⟩
    obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := L.gen r K' aux_sym_9236 T' t1.1
    have r2 : aux_sym_3558 M V ≤ aux_sym_3558 M (aux_decl_322 M K' T') := by
      rw [aux_sym_619]
      refine r1.trans (y2.ge.trans (((G.f.fld_1254 _ _ _ (G.f.fld_1818 _ _ _ _ _ aux_sym_6072).1).2.2.2.1 _ _ t2).trans
        ((L'.gen r K' aux_sym_9236 T' t1.1).2.1.le.trans (aux_le_lem_6591 k.hRK (aux_lem_29386 aux_sym_9404 t1.1) (aux_lem_29386 mb' t1.1) fun c c' =>
          aux_lem_1026 (sup_le_sup_right (le_of_complex_lem_46 K') _) (aux_sym_1303.1 g r M M' L L' d _ t1.1 c c')))))
    have aux_sym_10544 : aux_decl_322 M K' T' = V := by_contra fun h => absurd ((aux_sym_6544 _ aux_sym_7014).2 V hV
      ((aux_lem_18486 (of_complex_lem_416 (k₁.trans aux_sym_5336) aux_sym_3048) aux_sym_9222).ssubset_of_ne h)) (not_lt.2 r2)
    obtain ⟨𝔨, f1, f2, aux_sym_2616⟩ := fb _ _ g r s hs T' t1.1
    have aux_sym_9157 := hn 𝔨 T' f1 (aux_sym_10544.superset.trans (aux_lem_18486 (K := K') (by
      rw [f2]
      exact of_complex_lem_416 (Subfield.closure_le.2 ((Set.subset_iUnion (fun 𝔥 => (u 𝔥 : Set ℂ)) _).trans aux_sym_5555))
        (hu _ (by have := aux_sym_1733 r 𝔨 T' f1; rwa [f2] at this))) (aux_mem_lem_2483 _ (aux_mem_lem_1481 _ t1.1))))
    have aux_sym_2756 : ∀ {x : aux_sym_3628 (g + r)}, x ∈ aux_sym_10858 g r → aux_sym_2836 s x ∈ aux_sym_10858 (g * j + g) (r * j + r) := fun h =>
      ((l.fld_172 _ _ g r).1 _ _).1.2 ⟨hs, h⟩
    have L2 : aux_sym_8736 (g * j + g) M' := h_step_21805 (j + 1) le_rfl
    have ad := ((l.fld_1691 _ _).2.2 _ (aux_sym_2756 t)).1
    obtain ⟨-, aux_sym_2416, aux_sym_9490⟩ := L2.aux_sym_6591 _ _ _ ad
    obtain ⟨π₁, π₂, e, -⟩ := (b.hB1 g r).2 (g * j) (r * j) M'
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (aux_lem_29386 (b.aux_sym_9596 _ _ M' _ _ (h_step_21805 j (Nat.le_succ j)).good) hs)
    have aux_sym_4648 := aux_lem_18486 aux_sym_9490 (aux_mem_lem_2483 _ (aux_mem_lem_1481 _ (aux_sym_2756 t))) (show aux_sym_2836 s T' ∈ _ from ⟨aux_sym_2756 t1.1, by
      rintro _ ⟨m, P, h1, h2, rfl⟩ z
      have ev : ∀ x ∈ aux_sym_10858 g r, eval (co M' x) (bind₁ (fun i => C (co M' s (π₁ i) / co M' s c) * X (π₂ i)) P) =
          (co M' s c)⁻¹ ^ m * eval (co M' (aux_sym_2836 s x)) P := fun x h => by
        rw [eval_eq_lem_132, ← aux_lem_5346 h1]
        refine congrArg (eval · P) (funext fun i => ?_)
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, e s hs x h, smul_eq_mul]
        ring
      have := t1.2 _ ⟨_, _, h1.aeval _ fun i => isHomogeneous_C_mul_X (co M' s (π₁ i) / co M' s c) (π₂ i),
        of_mvpoly_subfield_lem_8 (fun a => le_of_complex_lem_46 K₁ (h2 a)) _ fun i => (mvpoly_complex_of_subfield_lem (aux_sym_1112 _ _)).mul (mvpoly_complex_of_subfield_lem_2 _ _), rfl⟩
        ((ev T t).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev T' t1.1).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hc))⟩)
    have h_step_39768 := (L2.gen _ F.aux_sym_4014 inferInstance _ (aux_sym_2756 t1.1)).2.2 {aux_sym_2836 s T'} rfl
      (Set.singleton_subset_iff.2 (mem_of_complex_lem_189 _ _ (aux_sym_2756 t1.1)))
    have aux_sym_2875 := Nat.sInf_le (s := {m | ∃ S, AuxNs576 M' S ∧ {aux_sym_2836 s T'} ⊆ S ∧ aux_sym_3558 M' S = m}) (m := sd (aux_sym_2836 s T))
      ⟨_, ⟨_, _, ad, aux_le_lem_1857 l _, rfl⟩, Set.singleton_subset_iff.2 aux_sym_4648, aux_sym_2416⟩
    rw [aux_sym_3724, F.aux_sym_3781, sub_left_inj, Nat.cast_inj] at h_step_39768
    rw [h_step_39768, aux_sym_2616] at aux_sym_2875
    rw [Nat.succ_mul]
    exact (Nat.add_le_add i0 aux_sym_9157).trans aux_sym_2875

end aux_sym_2832.aux_sym_604.AuxNs1402
