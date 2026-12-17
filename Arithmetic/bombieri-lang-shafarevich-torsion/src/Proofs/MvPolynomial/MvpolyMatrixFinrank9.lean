import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem3
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : AuxStruct27 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def aux_sym_360 (O : ValuationSubring L) (ι : G.K T ξ →ₐ[AuxNs187 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem iff_of_alg_hom_lem_9 (hP : auxDef_6416) (I : AuxStruct7 g M m) (O : ValuationSubring L) (σ : L ≃ₐ[AuxNs187 T] L) (l : ℕ) (v v' : aux_decl_822 g ℤ)
    (t : aux_sym_6522 g M) : ((aux_sym_360 G T ξ O (aux_sym_81 _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (aux_sym_9697 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (aux_sym_360 G T ξ O (aux_sym_81 _ σ)) ↔ aux_sym_9697 (ξ I.ζ) G.U G.U' (aux_sym_68 O σ)) ∧
    (AuxStruct26 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (aux_sym_360 G T ξ O (aux_sym_81 _ σ)) t ↔
      AuxStruct26 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (aux_sym_68 O σ) t) :=
  ⟨(hP g M _ _ (aux_sym_81 (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (aux_sym_68 O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem comap_iff_of_alg_hom_complex_lem (hP : auxDef_6416) (I : AuxStruct7 g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[AuxNs187 T] L} {l : ℕ} {c₀ : aux_sym_6119 g M}
    {p : aux_sym_4230 g n m} (h : complexDef_312 G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : aux_decl_822 g ℤ) (t : aux_sym_6522 g M) :
    ((aux_sym_360 G T ξ (O.comap G.j) (aux_sym_81 _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (aux_sym_9697 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (aux_sym_360 G T ξ (O.comap G.j) (aux_sym_81 _ σ)) ↔
      aux_sym_9697 (p.2.2 I.ζ) (aux_decl_215 l c₀ (aux_decl_162 p.2)) (aux_decl_215 l c₀ (aux_decl_177 p.2)) O) ∧
    (AuxStruct26 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (aux_sym_360 G T ξ (O.comap G.j) (aux_sym_81 _ σ)) t ↔
      AuxStruct26 l v v' (p.2.2 I.ζ) (p.2.2 I.z) (aux_decl_215 l c₀ (aux_decl_162 p.2)) (aux_decl_215 l c₀ (aux_decl_177 p.2)) O t) := by
  have e1 : aux_decl_215 l c₀ (aux_decl_162 p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : aux_decl_215 l c₀ (aux_decl_177 p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (aux_sym_81 (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem aux_lem_89 {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem aux_lem_22754 : auxDef_11581 := by
  intro h_step_48560 h_step_33585 h_step_18321 h_step_34987 h_step_1535 aux_sym_6489 h_step_18729 h_step_40258 h_step_11731 aux_sym_9051 h_step_56148 h_step_11142 aux_sym_4465 h_step_7039 h_step_38400 h_step_24139 h_step_37381 h_step_31777 hJ2 h_step_34109 aux_sym_9870 g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, h_step_33585⟩ := h_step_33585 g M m n lv
  obtain ⟨c2, h_step_18321⟩ := h_step_18321 g M m n lv
  obtain ⟨aux_sym_10146, h_step_48560⟩ := h_step_48560 g c2 (Fin n)
  obtain ⟨_, h_step_34987⟩ := h_step_34987 g M m n lv.1 M0
  obtain ⟨_, aux_sym_9051⟩ := aux_sym_9051 g M m n lv
  refine ⟨(c1 + 1) * aux_sym_10146 + 1 + (c1 + 1) + M + aux_sym_10146, ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD aux_sym_5944 aux_sym_5150 aux_sym_6589 hN
  have aux_sym_5471 := hD.two
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨aux_sym_3377, 𝒮, Γ, ρ, hC, s, hs, s1, s2, aux_sym_7098, aux_sym_9858⟩ := h_step_33585 L I c₀ t τ τ' S X Z T ξ ev N hD ((aux_sym_9569 (by omega)).trans aux_sym_5944)
  replace hC := hC.mono (aux_sym_9569 (Nat.le_add_right c1 1))
  have h_step_27990 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, aux_sym_5201, R, hP, hG⟩ := h_step_48560 (Fin m) (X ^ (c1 + 1) : ℕ) (mvpolyOptionDef aux_sym_3377) 𝒮 Γ ρ (by exact_mod_cast aux_sym_5471.trans h_step_27990)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) aux_sym_3377, by simp [mvpolyOptionDef]⟩ hC.aux_sym_5928 hC.hs hC.conn hC.aux_sym_7739 hC.four hC.fld_984
    (h_step_18321 L I c₀ S X Z T ξ ev N _ aux_sym_3377 𝒮 Γ ρ hD.mod aux_sym_5471 h_step_27990 hC)
  have hL := aux_sym_4465 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ aux_sym_3377 𝒮 Γ ρ r y k β aux_sym_5201 R hD hC hP
  have hκ : ∀ i, ∃ κ : aux_sym_5458 g, (∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ aux_sym_472 g M ∧ AuxNs1940 32 κ.1 1 ∧
      ∃ b, aux_sym_9136 M (sym b) c₀ ≠ 0 ∧ AuxNs6770 (fun u => auxDef_10143 false (β i u).1) b ∧
        AuxNs6770 (fun u => auxDef_10143 true (β i u).1) (auxDef_2809 κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have aux_sym_10624 : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => aux_mem_lem_694 hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := eq_of_complex_lem_1012 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, aux_sym_3096.aux_lem_585 ev (aux_sym_10624 _) (aux_sym_3096.aux_sym_8037 _ aux_sym_10624 Q), hD.mod.aux_sym_4299, e, zero_mul]
    exact (hC.aux_sym_5928.mem s hs).1 (by simp [mvpolyComplexDef_27, mvpolyOptionDef, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.aux_sym_4299, e, aux_sym_3096.aux_sym_290])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_step_27990)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (auxDef_10143 false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ aux_sym_5150) aux_sym_6589 hN' with aux_sym_4595 | ⟨aux_sym_2733, h_step_12163, h_step_46537, hl⟩
  · left
    rw [s2'] at aux_sym_4595
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := aux_sym_4595
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨aux_sym_3377, aux_sym_2733, hC.nd, hC.deg.trans (aux_sym_9569 (by omega)), h_step_12163, (le_of_exp_lem_10 aux_sym_5471 h_step_46537).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp aux_sym_9989 aux_sym_7812 => ?_⟩
  have aux_sym_9034 : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (aux_sym_9569 (by omega))) aux_sym_7812
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) →
      aux_sym_907 K aux_sym_10146 fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨aux_sym_8380, c₁⟩ | t
    · obtain ⟨aux_sym_5336, aux_sym_5555, b, -, aux_sym_3657⟩ := hκ i h rfl
      refine (hl l lp aux_sym_9989 i).1 ⟨b, aux_sym_3657⟩ (fun e => S0 ?_) v'
      have h_step_53618 : auxDef_10143 false s.2.1 ∈ aux_sym_5475.aux_sym_7103 g := (hC.aux_sym_8060 s hs).1.1
      have e2 : τ' = aux_sym_47 (κ i).1 τ := by
        rw [← aux_sym_7098, ← s2', aux_decl_177, e]
        exact ((h_step_34109 g _).2 _ ((hJ2 g).2.2.2 _ _ h_step_53618).1).2.1
      obtain ⟨-, _, hk⟩ := h_step_24139 g M lv c₀ (κ i) aux_sym_5336 fun a b => dvd_trans (by norm_num) (aux_sym_5555 a b)
      rw [← hD.mod.aux_sym_4299, hD.ty.2.2.2.1, aux_sym_3096.aux_lem_432 ev (aux_sym_10624 _) (aux_sym_10624 _), hD.mod.aux_sym_4299, hD.mod.aux_sym_4299,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp aux_sym_9989 i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, aux_sym_6996, aux_sym_7398, hO, h_step_12883⟩ := h_step_11731 n r y hP.pos hP.ind
  have uH := h_step_12883.1
  obtain ⟨q₀, hq₀⟩ := aux_sym_9870 _ _ _ _ 𝒮 Γ hC.aux_sym_5928 hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, aux_sym_1600, hφ, hσ⟩ := h_step_1535 g M m n lv L I c₀ T ξ _ aux_sym_3377 𝒮 Γ ρ l hb aux_sym_10624 hC lo _ hq₀ aux_sym_6996
  obtain ⟨aux_sym_6025, e1, -⟩ := hφ s hs
  have eT : (fun j => val aux_sym_6025 (T j)) = fun j => val ev (T j) := funext fun j =>
    (eq_of_complex_lem_1012 (fun j => val aux_sym_6025 (T j)) j).symm.trans (by rw [← e1.1, s1, eq_of_complex_lem_1012])
  haveI := (aux_sym_9051 L I c₀ S X Z T ξ ev N l G hD.mod aux_sym_5471 lp.pos ok).1
  have aux_sym_4122 : ∀ a, G.U a ∈ aux_sym_4464 T ∧ G.U' a ∈ aux_sym_4464 T := fun a => by
    have := (h_step_34987 L I c₀ S X Z T ξ ev N l G hD.mod aux_sym_5471 lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨aux_mem_lem_694 p0 (by push_cast; exact this.1), aux_mem_lem_694 p0 (by push_cast; exact this.2)⟩
  have aux_sym_7136 : aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) (aux_sym_7398.comap G.j) := fun x => by
    have e : G.j (aux_sym_1037 T x) = aux_sym_1037 (fun i => aux_sym_7026 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (aux_sym_1037 T) = aux_sym_1037 fun i => aux_sym_7026 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun aux_sym_1600.1 (finSuccEquiv n i)
        rw [eq_of_complex_lem_1012] at this
        simpa [aux_sym_1037] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(h_step_37381 g M L ℂ G.j aux_sym_7398 l v v 0 (aux_sym_1037 T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (aux_sym_7026 r y u₀, aux_sym_5466 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.aux_sym_5928.aux_sym_940 _ γ.2 _ ((hP.aux_sym_1028 i).2 u₀ uH)
  choose σ σa h_step_20168 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), aux_sym_5466 (x * a).1 (β i u₀) = aux_sym_5466 x.1 (aux_sym_5466 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.aux_sym_1028 i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), aux_sym_81 (G.K T ξ) (σ i a) = aux_sym_81 (G.K T ξ) (σ i' b) →
      aux_sym_81 (G.K T ξ) (σ i (x * a)) = aux_sym_81 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [aux_iff_lem_792 G T ξ (h_step_20168 _ _) (h_step_20168 _ _)] at e ⊢
    have pa := (hC.aux_sym_8060 _ (mem i a)).1
    have pb := (hC.aux_sym_8060 _ (mem i' b)).1
    simp only [aux_sym_110, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.aux_sym_2144 x _ (mem i a)).1, (hC.aux_sym_2144 x _ (mem i a)).2, (hC.aux_sym_2144 x _ (mem i' b)).1,
      (hC.aux_sym_2144 x _ (mem i' b)).2]
    exact ⟨e.1, aux_lem_25334 h_step_24139 lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      aux_lem_25334 h_step_24139 lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, aux_sym_5587⟩ := aux_lem_29259 ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have h_step_54555 : ∀ i (a : Γ), ∀ h ∈ H, aux_sym_81 (G.K T ξ) (σ i (h * a)) = aux_sym_81 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [aux_iff_lem_792 G T ξ (h_step_20168 _ _) (h_step_20168 _ _)]
    have pa := (hC.aux_sym_8060 _ (mem i a)).1
    simp only [aux_sym_110, Prod.mk.injEq]
    rw [mul, (hC.aux_sym_2144 h _ (mem i a)).1, (hC.aux_sym_2144 h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := h_step_24139 g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := h_step_24139 g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (aux_sym_5587 h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (aux_sym_5587 h hh _)⟩
  obtain ⟨I₀, hI⟩ := aux_lem_89 fun ι : G.K T ξ →ₐ[AuxNs187 T] L =>
    ∃ σ : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = aux_sym_81 _ σ
  have hI' : (⋃ i, Set.range fun γ => aux_sym_81 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := aux_sym_6489 g M m n lv L I c₀ T ξ _ aux_sym_3377 𝒮 Γ ρ l G hb aux_sym_10624 aux_sym_4122 hC lp.pos ok hφ s' h1
      obtain rfl : aux_sym_7026 r y u₀ = w := aux_sym_1600.1.trans (by simpa only [aux_sym_3096.eq_of_alg_hom_lem_170] using up.1.symm)
      obtain ⟨β', aux_sym_8407, rfl⟩ := hP.aux_sym_7575 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' aux_sym_8407
      exact ⟨i, ⟨γ, hγ⟩, (aux_iff_lem_792 G T ξ (h_step_20168 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨aux_sym_5369, aux_sym_4354⟩ := h_step_18729 n L T hb (G.K T ξ) _ I₀ aux_sym_7136 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_step_20168 i 1).2.1 I.z
    rw [this]; simpa using x0
  have aux_sym_9286 : ∀ i, aux_sym_7398.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s := fun i h => by
    have aux_sym_5436 := (h_step_11142 g M m n lv L I c₀ T ξ _ aux_sym_3377 𝒮 Γ ρ r y (β i) hb aux_sym_10624 hC (hP.aux_sym_1028 i)).1 I.z
    obtain ⟨s, -, h2⟩ := h_step_40258 _ r y _ aux_sym_5436 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_step_12883.2.2 _ _ _ _ (of_complex_lem_350 r y).1 aux_sym_5436 (of_complex_lem_350 r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have aux_sym_5532 := fun i (γ : Γ) v' (h : aux_sym_7398.valuation ((β i u₀).2 I.z) < 1) =>
    h_step_31777 g M m n lv L I c₀ t X T ξ _ aux_sym_3377 𝒮 Γ ρ r y (β i) (aux_sym_5201 i) l (R i) γ (κ i) u₀ aux_sym_7398 v v' hb aux_sym_10624 hD.ty x0 hC (hP.aux_sym_1028 i)
      h_step_12883 (z0 i) lp aux_sym_9034 (hP.aux_sym_5201 i).1 (hP.aux_sym_5201 i).2.2 (hP.aux_sym_3790 i false).1 (hP.aux_sym_3790 i false).2 (hκ i (aux_sym_9286 i h))
  refine ⟨G, aux_sym_6025, aux_sym_7398.comap G.j, { hD with mod := { hD.mod with
      aux_sym_4299 := fun i => by rw [← e1.2.1 i, aux_sym_9858]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← aux_sym_7098]; exact e1.2.2,
    h_step_56148 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ aux_sym_3377 𝒮 Γ ρ l G hD hC lp lo ok, aux_sym_7136, fun aux_sym_4070 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := aux_sym_5369 (aux_sym_81 _ s')
    have e : aux_sym_360 G T ξ (aux_sym_7398.comap G.j) (aux_sym_81 _ s') = aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := iff_of_alg_hom_lem_9 G T ξ h_step_37381 I (aux_sym_7398.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_iff_of_alg_hom_complex_lem G T ξ h_step_37381 I aux_sym_7398 (h_step_20168 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((aux_sym_5532 i γ v (b.1.1 (a.1.2 h))).1 aux_sym_4070))
  · obtain ⟨B, hB⟩ := aux_lem_89 fun ι : G.K T ξ →ₐ[AuxNs187 T] L =>
      (aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        AuxStruct26 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι) t
    have sat : aux_sym_305 (aux_sym_7398.comap G.j) B := fun ι h ι' h2 => by
      have e : aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι = aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_step_38400 _ k K aux_sym_10146 (fun i => Set.range fun γ => aux_sym_81 (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := aux_sym_4354 B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : aux_sym_10146 ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (AuxNs187 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ aux_sym_10146 * I₀.card * Module.finrank (AuxNs187 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : aux_sym_7398.valuation ((β i u₀).2 I.z) < 1
        · exact h_step_7039 Γ _ (fun γ => aux_sym_81 (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K aux_sym_10146 H (eqv i i) (h_step_54555 i) (fun a ha => (aux_sym_5532 i a v' h).2
            ((comap_iff_of_alg_hom_complex_lem G T ξ h_step_37381 I aux_sym_7398 (h_step_20168 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (aux_sym_9286 i h))
        · have : ((B : Set _) ∩ Set.range fun γ => aux_sym_81 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_iff_of_alg_hom_complex_lem G T ξ h_step_37381 I aux_sym_7398 (h_step_20168 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := iff_of_alg_hom_lem_9 G T ξ h_step_37381 I (aux_sym_7398.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end aux_sym_9078.aux_sym_6091
