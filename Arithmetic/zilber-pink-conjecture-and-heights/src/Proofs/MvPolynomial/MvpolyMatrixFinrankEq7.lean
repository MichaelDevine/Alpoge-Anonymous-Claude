import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero5
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}

theorem aux_eq_lem_4636 (hA : auxDef_5434) (lw : Lw g M) {c₀ : aux_sym_6119 g M} {γ : aux_sym_5458 (g + r)} (hγ : AuxStruct23 M γ) {l : ℕ} (hl : 0 < l)
    {T T' : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) (h' : T' ∈ aux_sym_10858 g r)
    (h_step_51736 : aux_sym_2832.co M T' (none, c₀) ≠ 0) (e : ∀ a, aux_sym_8115 l a → aux_sym_2578 l c₀ T a = aux_sym_2578 l c₀ T' a) (b : AuxStruct24 (g + r)) (hb : aux_sym_8115 l b) :
    aux_sym_2578 l c₀ (aux_sym_47 γ.1 T) b = aux_sym_2578 l c₀ (aux_sym_47 γ.1 T') b := by
  obtain ⟨-, -, k, hk⟩ := hA g r M lw c₀ γ hγ.1 fun a b => dvd_trans (by norm_num) (hγ.2 a b)
  have e0 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := (hk T h h0 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := (hk T' h' h_step_51736 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [e _ ((aux_iff_lem_1978 hA lw hγ).1 (by rwa [e0])), a2, e0] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : aux_sym_6957 g r M m} {c₀ : aux_sym_6119 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {aux_sym_3377 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))}
  {ρ : Bool → Γ →* aux_sym_5458 (g + r)} {G : aux_sym_9917 g r 𝕃} {l k : ℕ} {w : Option (Fin n) → ℂ} {q : Fin k → AuxNs473 (aux_sym_4202 g r) (Fin m)}
  {σ : Fin k → Γ → 𝕃 ≃ₐ[AuxNs187 T] 𝕃}
theorem i_union_le_of_alg_hom_lem (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_2765 : auxDef_5463) (hA : auxDef_5434) (h_step_7039 : aux_sym_9078.aux_sym_6091.subgroupDef_57) (h_step_38400 : aux_sym_9078.aux_sym_6091.iUnionDef_8) (lw : Lw g M)
    (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (hl : 0 < l) [FiniteDimensional (AuxNs187 T) (G.K l T ξ)] (hq : ∀ i, (w, q i) ∈ 𝒮)
    (aux_sym_2124 : ∀ i γ, aux_sym_5849 G c₀ ξ l (σ i γ) (aux_sym_5466 γ.1 (q i))) (B : Set (G.K l T ξ →ₐ[AuxNs187 T] 𝕃)) {K c' : ℕ}
    (hB : ∀ i, aux_sym_907 K c' fun γ => aux_sym_81 (G.K l T ξ) (σ i γ) ∈ B) :
    (B ∩ ⋃ i, Set.range fun γ => aux_sym_81 (G.K l T ξ) (σ i γ)).ncard * K ≤
      c' * (⋃ i, Set.range fun γ => aux_sym_81 (G.K l T ξ) (σ i γ)).ncard := by
  have M0 := aux_lt_lem_882 lw
  have mem : ∀ i (γ : Γ), (w, aux_sym_5466 γ.1 (q i)) ∈ 𝒮 := fun i γ => C.aux_sym_3836.aux_sym_5928.aux_sym_940 _ γ.2 _ (hq i)
  have mul : ∀ i (x a : Γ) j, aux_sym_2646 j (aux_sym_5466 (x * a).1 (q i)).1 = aux_sym_47 (ρ j x).1 (aux_sym_2646 j (aux_sym_5466 a.1 (q i)).1) := fun i x a j =>
    (congrArg (fun y : AuxNs473 (aux_sym_4202 g r) (Fin m) => aux_sym_2646 j y.1) (aux_sym_561 h_step_14905 C x a (hq i))).trans (aux_eq_lem_684 h_step_14905 aux_sym_2765 C x (mem i a) j)
  have eqv : ∀ i i' (a b x : Γ), aux_sym_81 (G.K l T ξ) (σ i a) = aux_sym_81 (G.K l T ξ) (σ i' b) →
      aux_sym_81 (G.K l T ξ) (σ i (x * a)) = aux_sym_81 (G.K l T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [aux_iff_lem_1633 (aux_sym_2124 _ _) (aux_sym_2124 _ _)] at e ⊢
    refine ⟨e.1, fun j y hy => ?_⟩
    rw [mul, mul]
    exact aux_eq_lem_4636 hA lw (C.st j x) hl (aux_ne_zero_lem_509 C j (mem i a)).1 (aux_ne_zero_lem_509 C j (mem i a)).2.1 (aux_ne_zero_lem_509 C j (mem i' b)).1
      (aux_ne_zero_lem_509 C j (mem i' b)).2.1 (e.2 j) y hy
  obtain ⟨H, H1, H2, aux_sym_5587⟩ := aux_sym_9078.aux_sym_6091.aux_lem_29259 ρ (32 * l ^ 2 * M ^ 2) (by positivity)
  refine h_step_38400 _ k K c' (fun i => Set.range fun γ => aux_sym_81 (G.K l T ξ) (σ i γ)) B (fun i i' => ?_) fun i =>
    h_step_7039 Γ _ (fun γ => aux_sym_81 (G.K l T ξ) (σ i γ)) _ B K c' H (eqv i i) (fun a h hh => ?_) (fun _ h => h) (hB i)
  · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨a, rfl⟩, b, e⟩
    ext ι
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
  · refine (aux_iff_lem_1633 (aux_sym_2124 _ _) (aux_sym_2124 _ _)).2 ⟨rfl, fun j y _ => ?_⟩
    obtain ⟨-, -, _, a1⟩ := hA g r M lw c₀ _ (C.st j h).1 (aux_lem_18810 C j h)
    rw [mul]
    exact congrFun ((a1 _ (aux_ne_zero_lem_509 C j (mem i a)).1 (aux_ne_zero_lem_509 C j (mem i a)).2.1 l hl).2 (aux_sym_5587 h hh j)) y
end

set_option maxHeartbeats 800000 in
theorem aux_lem_9750 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_2765 : auxDef_5463) (aux_sym_9870 : aux_sym_5475.auxDef_1825) : auxDef_9485 := by
  intro h_step_48560 h_step_33585 h_step_34987 h_step_56148 h_step_1535 aux_sym_4465 h_step_31777 hA h_step_18729 h_step_40258 h_step_11731 h_step_7039 h_step_38400 g r M m n lw
  classical
  have M0 := aux_lt_lem_882 lw
  obtain ⟨C', c1, h_step_33585⟩ := h_step_33585 g r M m n lw
  obtain ⟨aux_sym_10146, h_step_48560⟩ := h_step_48560 g r M c1 (Fin n)
  obtain ⟨cH, h_step_34987⟩ := h_step_34987 g r M m n lw
  refine ⟨C', (c1 + 1) * aux_sym_10146 + 1 + (c1 + 1) + M + aux_sym_10146 + 1, fun X => ?_⟩
  by_cases aux_sym_5471 : 2 ≤ X
  swap
  · exact ⟨0, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (aux_sym_5471 hD.two).elim⟩
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_step_27990 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_step_48560⟩ := h_step_48560 (X ^ (c1 + 1)) (aux_sym_5471.trans h_step_27990)
  refine ⟨B₀, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_step_31185 aux_sym_5944 hu hrk => ?_⟩
  obtain ⟨aux_sym_3377, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, aux_sym_9858⟩ :=
    h_step_33585 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD h_step_31185 ((aux_sym_9569 (by omega)).trans aux_sym_5944)
  replace hC := of_mvpoly_subgroup_lem_3 hC (aux_sym_9569 (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, aux_sym_5201, R, hP, hG⟩ := h_step_48560 (Fin m) (mvpolyOptionDef aux_sym_3377) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) aux_sym_3377, by simp [mvpolyOptionDef]⟩ hC.aux_sym_3836
  have hL := aux_sym_4465 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ aux_sym_3377 𝒮 Γ ρ s₀ y k β aux_sym_5201 R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) q) → aux_sym_10325 ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨aux_sym_2733, h_step_12163, h_step_46537, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (aux_lem_13950 ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have aux_sym_10016 : aux_sym_3377.totalDegree ≤ X ^ (c1 + 1) := (mvpoly_le_lem_129 hC.nd).trans (by exact_mod_cast hC.aux_sym_3836.size.1)
  refine .inr ⟨aux_sym_3377, aux_sym_2733, hC.nd, aux_sym_10016.trans (aux_sym_9569 (by omega)), h_step_12163, (aux_sym_9078.aux_sym_6091.le_of_exp_lem_10 aux_sym_5471 h_step_46537).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp aux_sym_9989 aux_sym_7812 => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp aux_sym_9989
  have aux_sym_9034 : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (aux_sym_9569 (Nat.le_add_right M (c1 + 1)))
    have b := aux_sym_9569 (Nat.le_add_left (c1 + 1) M)
    have d := aux_sym_9569 (show M + (c1 + 1) + 1 ≤ (c1 + 1) * aux_sym_10146 + 1 + (c1 + 1) + M + aux_sym_10146 + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have aux_sym_9554 : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have aux_sym_8380 : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, aux_sym_6996, aux_sym_7398, h_step_24275, h_step_12883⟩ := h_step_11731 n s₀ y hP.pos hP.ind
  have uH := h_step_12883.1
  obtain ⟨q₀, hq₀⟩ := aux_sym_9870 _ _ _ _ 𝒮 Γ hC.aux_sym_3836.aux_sym_5928 hC.aux_sym_3836.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, aux_sym_1600, aux_sym_2720⟩ := h_step_1535 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ aux_sym_3377 𝒮 Γ ρ hD hC _ hq₀ aux_sym_6996
  obtain ⟨hφ, hσ, hst⟩ := aux_sym_2720 _ aux_sym_9554 (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨aux_sym_6025, e1⟩ := hφ s hs
  have eT : (fun j => val aux_sym_6025 (T j)) = fun j => val ev (T j) := funext fun j =>
    (eq_of_complex_lem_1012 (fun j => val aux_sym_6025 (T j)) j).symm.trans (by rw [← e1.1, s1, eq_of_complex_lem_1012])
  obtain ⟨-, iU, fL, -, sub, -⟩ := h_step_34987 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD aux_sym_9554 ok
  obtain ⟨-, -, fl, -⟩ := h_step_34987 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have aux_sym_7136 : aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) (aux_sym_7398.comap G.j) := fun x => by
    have e : G.j (aux_sym_1037 T x) = aux_sym_1037 (fun i => aux_sym_7026 s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (aux_sym_1037 T) = aux_sym_1037 fun i => aux_sym_7026 s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun aux_sym_1600 (finSuccEquiv n i)
        rw [eq_of_complex_lem_1012] at this
        simpa [aux_sym_1037] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (h_step_24275 x).1), ?_⟩
    rw [← (h_step_24275 x).2, ← e]
    exact (comap_lem_9 (RingHom.id 𝕃) G.j (O := aux_sym_7398.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (aux_sym_7026 s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.aux_sym_1028 i).2 u₀ uH
  choose σ σa h_step_20168 using fun i (γ : Γ) => hσ _ (hC.aux_sym_3836.aux_sym_5928.aux_sym_940 _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[AuxNs187 T] 𝕃} {q}, aux_sym_5849 G c₀ ξ (l ^ n₀) s' q → aux_sym_5849 G c₀ ξ l s' q := fun h =>
    aux_lem_23936 (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have aux_sym_5601 : ∀ i γ, aux_sym_5849 G c₀ ξ (l ^ n₀) (σ i γ) (aux_sym_5466 γ.1 (β i u₀)) := fun i γ => aux_lem_23267 aux_sym_8380 (h_step_20168 i γ)
  have aux_sym_1032 : ∀ s' : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, aux_sym_5849 G c₀ ξ (l ^ n₀) s' (aux_sym_5466 γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : aux_sym_7026 s₀ y u₀ = w := aux_sym_1600.trans (by simpa only [aux_sym_3096.eq_of_alg_hom_lem_170] using up.1.symm)
    obtain ⟨β', aux_sym_8407, rfl⟩ := hP.aux_sym_7575 u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' aux_sym_8407
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ aux_lem_23267 aux_sym_8380 up⟩
  have aux_sym_1028 : ∀ i, aux_sym_7398.valuation ((β i u₀).2 I.z) < 1 → aux_sym_10325 ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have aux_sym_5436 := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := h_step_40258 _ s₀ y _ aux_sym_5436 ⟨u₀, uH, fun e => aux_ne_zero_lem_977 hC (hq i) (by
      rw [(mvpoly_aeval_eq_lem_109 hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_step_12883.2.2 _ _ _ _ (aux_sym_9078.aux_sym_6091.of_complex_lem_350 s₀ y).1 aux_sym_5436 (aux_sym_9078.aux_sym_6091.of_complex_lem_350 s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have aux_sym_5532 := fun i (γ : Γ) n₁ 𝓗 (h : aux_sym_7398.valuation ((β i u₀).2 I.z) < 1) =>
    h_step_31777 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ aux_sym_3377 𝒮 Γ ρ s₀ y k β aux_sym_5201 R i γ (κ i) u₀ aux_sym_7398 l n₁ 𝓗 hD hC hP h_step_12883 h
      (aux_sym_1028 i h) lp aux_sym_9034
  have h_step_26026 := fun i γ => aux_sym_5532 i γ 1
  simp only [pow_one] at h_step_26026
  let 𝓗 : Fin k → AuxNs196 (g + r) ℤ → Prop := fun i a => aux_sym_7398.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', AuxNs2139 l t.isLeft a
    (aux_sym_7835 ρ (κ i) (R i) γ' t) ∧ aux_decl_241 (l ^ n₀) 𝔲 (aux_sym_2646 false s.2.1) (aux_sym_2646 true s.2.1) t (aux_sym_7835 ρ (κ i) (R i) γ' t)
  have h_step_43545 : ∀ i a b, AuxNs2139 l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', aux_lem_7023 h h2, h3⟩
  choose 𝓑 h_step_37615 using fun i => aux_sym_9078.aux_sym_6091.aux_lem_89 fun ι : G.K l T ξ →ₐ[AuxNs187 T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[AuxNs187 T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ aux_sym_7398.comap G.j ↔ ι a ∈ aux_sym_7398.comap G.j) ∧ (aux_sym_7398.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      AuxStruct26 l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (aux_sym_9078.aux_sym_6091.aux_sym_68 (aux_sym_7398.comap G.j) s') t
  have sat : ∀ i, aux_sym_305 (aux_sym_7398.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (h_step_37615 i ι).1 h
    exact (h_step_37615 i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := aux_sym_9078.aux_sym_6091.aux_lem_89 fun ι : G.K l T ξ →ₐ[AuxNs187 T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = aux_sym_81 _ σ
  have hI' : (⋃ i, Set.range fun γ => aux_sym_81 (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := aux_sym_1032 s' h1
      exact ⟨i, γ, (aux_iff_lem_1633 (down (aux_sym_5601 i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have aux_sym_4293 : ∀ i, (𝓑 i).card * K ≤ aux_sym_10146 * Module.finrank (AuxNs187 T) (G.K l T ξ) := fun i => by
    have h_step_9125 : ∀ i' γ, aux_sym_81 (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (aux_sym_7835 ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (h_step_37615 i _).1 h
      have b := comap_iff_of_complex_lem hA lw I (down (aux_sym_5601 i' γ)) a1
      exact (h_step_26026 i' γ _ (b.1.1 a2) (h_step_43545 i)).1 ((b.2 _ _).1 a3)
    have u := i_union_le_of_alg_hom_lem (K := K) (c' := aux_sym_10146) h_step_14905 aux_sym_2765 hA h_step_7039 h_step_38400 lw hC lp.pos hq (fun i γ => down (aux_sym_5601 i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, aux_sym_81 (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := h_step_9125 i' a ha
        refine aux_lem_2448 (hF i (aux_sym_1028 i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', aux_sym_6691, aux_sym_5404⟩ := h_step_9125 i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := aux_eq_lem_10698 ρ t (γ * a⁻¹)
        have := aux_lem_14668 a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', aux_lem_7023 (aux_lem_30491 this) aux_sym_6691, aux_sym_5404⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (h_step_18729 n 𝕃 T hb (G.K l T ξ) _ I₀ aux_sym_7136 hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (AuxNs187 T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ aux_sym_10146 * I₀.card * Module.finrank (AuxNs187 T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, aux_sym_6025, aux_sym_7398.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      aux_sym_4299 := fun i => by rw [← e1.2.1 i, aux_sym_9858]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    h_step_56148 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ aux_sym_3377 𝒮 Γ ρ G l hD hC lo ok, aux_sym_7136, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨aux_mem_lem_694 p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      aux_mem_lem_694 p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => aux_sym_4293 i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact aux_sym_9569 (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := aux_sym_9078.aux_sym_6091.aux_lem_89 fun ι : G.K (l ^ n₀) T ξ →ₐ[AuxNs187 T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = aux_sym_81 _ σ
    obtain ⟨ι, h1, h2⟩ := (h_step_18729 n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ aux_sym_7136 hI₁).1 (aux_sym_81 _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := aux_sym_1032 s₁ h3
    have b := comap_iff_of_complex_lem hA lw I v h2
    have b' := comap_iff_of_complex_lem (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun aux_sym_4070 => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (h_step_37615 i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((h_step_26026 i γ _ ac (h_step_43545 i)).2 ⟨ac, γ, aux_lem_8345, (aux_sym_5532 i γ n₀ _ ac aux_lem_28978).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((aux_sym_5532 i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 aux_sym_4070
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end aux_sym_2832.aux_sym_7288.aux_sym_2249
