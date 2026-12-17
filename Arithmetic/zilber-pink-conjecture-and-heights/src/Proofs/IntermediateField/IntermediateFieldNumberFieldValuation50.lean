import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly54
import Proofs.NumberField.NumberFieldMatrixFinrank26
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly43
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq7
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation48
set_option autoImplicit false
noncomputable section

section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
set_option maxHeartbeats 800000 in
theorem aux_lem_16781 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_2765 : auxDef_5463) (aux_sym_9870 : aux_sym_5475.auxDef_1825) : mvpolyFinrankPrimeDef → intermediateFieldFinrankCardDef_2 → mvpolyAevalDef_20 → ringHomAlgHomComplexDef_5 → auxDef_8420 → subgroupPrimeDef → auxDef_5434 → aux_sym_9078.aux_sym_6091.mvpolyCardDef_18 → aux_sym_9078.aux_sym_6091.complexDef_549 → aux_sym_9078.aux_sym_6091.mvpolyComplexDef_15 →
  aux_sym_9078.aux_sym_6091.subgroupDef_57 → aux_sym_9078.aux_sym_6091.iUnionDef_8 → mvpolyFinrankRingHomDef_2 := by
  intro h_step_48560 h_step_34987 h_step_56148 h_step_1535 aux_sym_4465 h_step_31777 hA h_step_18729 h_step_40258 h_step_11731 h_step_7039 h_step_38400 g r M m n lw R₀ hB₀ hg₀ hr₀ h_step_7816 hm₀ hn₀ h_step_33585
  classical
  have M0 := aux_lt_lem_882 lw
  obtain ⟨C', c1, h_step_22297, h_step_38429, h_step_33585⟩ := h_step_33585 m n R₀ hB₀ le_rfl hm₀ hn₀
  obtain ⟨aux_sym_10146, h_step_13976, h_step_48560⟩ := h_step_48560 g r M c1 (Fin n) _ (hB₀.E 10) (aux_sym_3620.aux_sym_8093 10 hg₀) (aux_sym_3620.aux_sym_8093 10 hr₀) (aux_sym_3620.aux_sym_8093 10 h_step_7816) h_step_38429
    (aux_sym_3620.aux_sym_8093 10 ((Fintype.card_fin n).trans_le hn₀))
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_13976 h_step_48560
  obtain ⟨cH, h_step_34987⟩ := h_step_34987 g r M m n lw
  refine ⟨C', (c1 + 1) * aux_sym_10146 + 1 + (c1 + 1) + M + aux_sym_10146 + 1, h_step_22297, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 52) hB₀ ?_) (by norm_num); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun X => ?_⟩
  by_cases aux_sym_5471 : 2 ≤ X
  swap
  · exact ⟨0, Nat.zero_le _, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (aux_sym_5471 hD.two).elim⟩
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_step_27990 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_step_20034, h_step_48560⟩ := h_step_48560 (X ^ (c1 + 1)) (aux_sym_5471.trans h_step_27990)
  refine ⟨B₀, AuxNs893.R.shift (c := c1 + 1) (hB₀.E 54) (aux_sym_3620.aux_le_lem_9176 (by norm_num) _) (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 10) hB₀ ?_) (by norm_num); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
    Nat.lt_two_pow_self.le h_step_20034, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_step_31185 aux_sym_5944 hu hrk => ?_⟩
  clear h_step_20034 h_step_22297 h_step_38429 h_step_13976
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
end
section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_6091.aux_sym_5345 MvPolynomial
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091.I (prod_mem_lem_28)
variable {g r M m : ℕ}
theorem aux_lem_32968 (h : aux_sym_9078.aux_sym_6091.auxDef_10561) (g r M m : ℕ) (R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_step_7816 : M ≤ R₀)
    (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧ ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : aux_sym_6957 g r M m) t, AuxNs400 S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, h_step_12990, H⟩ := h m R₀ hB₀ hm₀
  have h_step_50038 := AuxNs893.R.card_le_lem_140 hB₀ hg₀ hr₀ h_step_7816
  obtain ⟨c', h_step_26022, hc⟩ := aux_sym_3620.aux_sym_1315.ex <| ((aux_sym_3620.aux_sym_1315.aux_decl_6.add (aux_sym_3620.aux_sym_1315.const (Fintype.card (aux_sym_3063 g r M) + 1))).pow c)
  refine ⟨c', (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_26022]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun σ _ L _ _ _ S C X Z T ξ ev N I t h aux_sym_9368 aux_sym_5944 => ?_⟩
  obtain ⟨Y, aux_sym_2778, h_step_28263⟩ : ∃ Y, Y = X + (Fintype.card (aux_sym_3063 g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X aux_sym_9368).trans aux_sym_5944⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, aux_sym_4958 f D B → aux_sym_4958 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_step_28263 _ (((p.mono d le_rfl).aux_sym_60 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := aux_sym_4958.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (prod_mem_lem_28 T I.u)) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (prod_mem_lem_28 T I.u')) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).aux_sym_60 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).aux_sym_60 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, h1, h2, h3, h4, q⟩
    refine ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (aux_sym_4958.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := aux_sym_4257 c
      have := aux_sym_4257 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
theorem aux_le_lem_10271 (n c2 aux_sym_10146 aux_sym_4544 aux_sym_6327 R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (b₀ : n ≤ R₀) (b₂ : c2 ≤ R₀) (b₃ : aux_sym_10146 ≤ R₀) (h_step_42786 : aux_sym_4544 ≤ R₀)
    (b₆ : aux_sym_6327 ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ aux_sym_2423 n c2 X ^ aux_sym_6327 → N ≤ (X + l) ^ aux_sym_10146 →
    aux_sym_10862 n c2 aux_sym_4544 X l ((X + l) ^ aux_sym_10146) N ≤ X ^ c := by
  have hR : aux_sym_3620.aux_sym_1315 _ (aux_sym_10732 n) := ((aux_sym_3620.aux_sym_1315.const _).mul aux_sym_3620.aux_sym_1315.aux_decl_6).mul aux_sym_3620.aux_sym_1315.aux_decl_6
  have hK : aux_sym_3620.aux_sym_1315 _ (aux_sym_8570 n c2) := ((aux_sym_3620.aux_sym_1315.aux_decl_6.pow c2).mul (hR.mul (((aux_sym_3620.aux_sym_1315.const (n + 4)).add
    (((aux_sym_3620.aux_sym_1315.aux_decl_6.pow c2).add (aux_sym_3620.aux_sym_1315.const 1)).mul hR)).pow n))).add (aux_sym_3620.aux_sym_1315.const 1)
  have hY : aux_sym_3620.aux_sym_1315 _ (aux_sym_2423 n c2) := (((aux_sym_3620.aux_sym_1315.aux_decl_6.add hK).pow c2).add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow c2)).add aux_sym_3620.aux_sym_1315.aux_decl_6
  have hl : aux_sym_3620.aux_sym_1315 _ fun X => aux_sym_2423 n c2 X ^ aux_sym_6327 := hY.pow aux_sym_6327
  have hW := (aux_sym_3620.aux_sym_1315.aux_decl_6.add hl).pow aux_sym_10146
  obtain ⟨aux_sym_3954, h_step_15794, hW⟩ : ∃ c, c ≤ aux_sym_3620.E 1 R₀ ∧ aux_sym_3620.aux_sym_1315 c fun X => (X + aux_sym_2423 n c2 X ^ aux_sym_6327) ^ aux_sym_10146 := by
    refine ⟨_, ?_, hW⟩
    exact (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hB₀ ?_) (by norm_num); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (aux_sym_3620.aux_sym_1315.const 2)).pow aux_sym_4544
  have hD := (aux_sym_3620.aux_sym_1315.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, h_step_26022, hc⟩ := aux_sym_3620.aux_sym_1315.ex <| (((hW.mul hD).add (hW.mul (hE.add (aux_sym_3620.aux_sym_1315.const 1)))).add
    (((hE.add (aux_sym_3620.aux_sym_1315.aux_decl_6.mul hD)).add ((aux_sym_3620.aux_sym_1315.const 2).mul aux_sym_3620.aux_sym_1315.aux_decl_6)).add hl)).add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow c2)
  refine ⟨c, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_26022]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ aux_sym_10146 ≤ (X + aux_sym_2423 n c2 X ^ aux_sym_6327) ^ aux_sym_10146 := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ aux_sym_10146 = W at h4
  unfold aux_sym_10862 aux_sym_9634
  beta_reduce
  gcongr
theorem aux_lem_716 (h_step_34477 : aux_sym_3096.intermediateFieldMvpolyFinrankDef_3) (hST : aux_sym_3096.auxDef_13006) (h_step_47016 : mvpolyFinrankRingHomDef_2) (hH : intermediateFieldFinrankCardDef) (h_step_30684 : mvpolyComplexDef_5) (h_step_11193 : aux_sym_9078.aux_sym_6091.auxDef_9282) (h_step_3885 : aux_sym_9078.aux_sym_6091.auxDef_663)
    (h_step_18106 : numberFieldRingHomAlgHomDef_14) (hW : aux_sym_10314) (hP : aux_sym_9078.aux_sym_6091.auxDef_11241) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M)
    (R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_step_7816 : M ≤ R₀) (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) (h_step_8759 : AuxNs2428 g r M R₀) :
    ∃ C c : ℕ, C ≤ aux_sym_3620.E 10 R₀ ∧ c ≤ aux_sym_3620.E 56 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ aux_sym_3620.E 22 (aux_sym_3620.E 54 R₀ + X) ∧
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : aux_sym_6957 g r M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_7292 g r M)
    (T₁ T₂ : aux_sym_3628 (g + r)) (𝔲 : Sub r) (k : AuxStruct297) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ) (N : ℕ), AuxStruct54 I C t (fun i => y i) X Z T ξ ev N → aux_sym_6738 I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → aux_sym_9860 𝔲 → Module.finrank ℚ (aux_sym_10014 𝔲 T₁) = Module.finrank ℚ (aux_sym_10014 𝔲 T₂) → AuxStruct21 𝔲 (X ^ c) B T₁ T₂ t ∨
    aux_sym_7418 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → aux_sym_10006 (l ^ n) (aux_decl_241 (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (aux_sym_2578 (l ^ n) c₀ T₁)
          (aux_sym_2578 (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_step_22297, h_step_9344, h_step_47016⟩ := h_step_47016 g r M m n lv R₀ hB₀ hg₀ hr₀ h_step_7816 hm₀ hn₀ h_step_8759
  obtain ⟨aux_sym_10146, h_step_13976, hH⟩ := hH g r M m n lv R₀ hB₀ hg₀ hr₀ h_step_7816 hm₀ hn₀
  obtain ⟨aux_sym_4544, h_step_5808, h_step_34477⟩ := h_step_34477 n R₀ hB₀ hn₀
  obtain ⟨aux_sym_6327, h_step_38813, hP⟩ := hP R₀ hB₀
  obtain ⟨c, h_step_12990, hc⟩ := aux_le_lem_10271 n c2 aux_sym_10146 aux_sym_4544 aux_sym_6327 _ (hB₀.E 54) (aux_sym_3620.aux_sym_8093 54 hn₀) h_step_9344 (aux_sym_3620.up h_step_13976) (aux_sym_3620.up h_step_5808) (aux_sym_3620.up h_step_38813)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_12990
  refine ⟨C, c, h_step_22297, h_step_12990, fun X => ?_⟩
  obtain ⟨B₀, h_step_20034, h_step_47016⟩ := h_step_47016 X
  refine ⟨B₀, h_step_20034, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat aux_sym_5944 MX aux_sym_4960 rk => ?_⟩
  clear h_step_20034 h_step_22297 h_step_12990 h_step_9344 h_step_13976 h_step_5808 h_step_38813
  have aux_sym_5471 := hd.two
  have aux_sym_514 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X aux_sym_5471 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_47016 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (aux_sym_8570 n c2 X) hd hat (aux_sym_514.trans aux_sym_5944) aux_sym_4960 rk with h | ⟨J, aux_sym_2733, aux_sym_5952, h_step_27322, h_step_12163, h_step_16038, hl⟩
  · exact .inl (aux_lem_13950 h (by exact_mod_cast aux_sym_514) le_rfl)
  right
  obtain ⟨l, lp, aux_sym_6285, aux_sym_4378, aux_sym_9989⟩ := hP (aux_sym_2423 n c2 X) aux_sym_2733 (aux_sym_5471.trans (Nat.le_add_left _ _)) h_step_12163
    (h_step_16038.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have aux_sym_1614 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) aux_sym_6285
  obtain ⟨n₀, e, G, aux_sym_6025, O, B, n0, hd', ok, hto, hU, sep, aux_sym_7136, hBc, sat, hB⟩ := hl l lp aux_sym_9989
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) aux_sym_6285)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ aux_sym_6025 N G l hd' odd ok
  obtain ⟨-, -, h_step_28277, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ aux_sym_6025 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X aux_sym_5471 l _ aux_sym_4378 hN
  have aux_sym_3759 : 0 < Module.finrank (AuxNs187 T) (G.K l T ξ) := Module.finrank_pos
  have aux_sym_5737 : 0 < (X + l) ^ aux_sym_10146 := pow_pos (by omega) _
  have aux_sym_6308 : X ^ aux_sym_10146 ≤ (X + l) ^ aux_sym_10146 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, aux_sym_2052, hψ, h_step_13476⟩ := h_step_34477 L T hd'.mod.basis κ x ((X + l) ^ aux_sym_10146) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono aux_sym_6308 (pow_le_pow_right₀ one_le_two aux_sym_6308)) aux_sym_5952 h_step_27322 sep aux_sym_7136 sat
    (aux_lt_lem_703 aux_sym_3759 aux_sym_5737 hBc)
  have aux_sym_8921 : aux_sym_3096.aux_sym_377 T (ψ : L) ≤ Module.finrank (AuxNs187 T) (G.K l T ξ) := aux_sym_2988 _ ψ
  generalize Module.finrank (AuxNs187 T) (G.K l T ξ) = N₁ at hF aux_sym_3759 hψ h_step_13476 aux_sym_8921
  generalize (X + l) ^ aux_sym_10146 = W at hF aux_sym_5737 hψ h_step_13476
  have aux_sym_1682 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have aux_sym_8077 : N₁ * W * aux_sym_10732 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold aux_sym_10732; ring
  rw [aux_sym_1682] at hψ
  change aux_sym_4240 T (ψ : L) _ (2 ^ aux_sym_9634 n aux_sym_4544 X W N₁) at hψ
  rw [aux_sym_8077] at h_step_13476
  unfold aux_sym_10862 at hF
  have aux_sym_1531 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_13476 aux_sym_1531
  generalize aux_sym_9634 n aux_sym_4544 X W N₁ = E at hF hψ
  have x0 : val aux_sym_6025 (ψ : L) ≠ 0 := fun e => aux_sym_2052 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ aux_sym_6025 ψ D E N₁ Z hd'.mod.indep hψ aux_sym_8921 (by omega) (by omega) e))
  have z0 : val aux_sym_6025 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((aux_sym_4958.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have aux_sym_10729 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_3885 m _ L _ X Z T ξ aux_sym_6025 N ψ D _ hd'.mod aux_sym_10729 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_step_7897 : 0 < X * D := Nat.mul_pos (by omega) aux_sym_1531
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine aux_lem_11278 (aux_lem_12440 hW ((hW k).2.1 _ p0) (h_step_18106 k (Fin m) y (y I.z) (val aux_sym_6025 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le aux_sym_10729 (one_le_pow₀ one_le_two)) (Nat.mul_pos h_step_7897 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_step_47882 ⟨aux_sym_10634, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← comap_iff_of_ring_hom_lem_22, e, comap_iff_of_ring_hom_lem_22, map_natCast] at this
    have h_step_36111 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ aux_sym_10634 i)
    refine h_step_11193 m n L _ X Z T ξ aux_sym_6025 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 aux_sym_7136
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_step_36111 fun σ h1 h2 => ?_
    exact h_step_13476 _ ((hB σ h1).2 (h_step_30684 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ aux_sym_6025 N (l ^ n₀) _ G _ O' (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_step_36111
      (hM O' e l n₀ lp aux_sym_1614 n0 (u l (Dvd.intro_left _ rfl))) (of_alg_hom_lem_118 aux_sym_7136 σ) ((comap_iff_of_ring_hom_lem_22 _ O _).2 h1) h2 (hB σ h1).1))
  have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_5417 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_1247
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_step_7897
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := aux_le_lem_10673 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have aux_sym_7098 := log_le_lem_728 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have aux_sym_9858 : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem aux_lem_2123 : aux_sym_3096.mvpolyRingHomAevalDef_8 → aux_sym_3096.intermediateFieldMvpolyFinrankDef_3 → aux_sym_3096.auxDef_13006 → aux_sym_9078.aux_sym_6091.auxDef_10561 → mvpolyFinrankRingHomDef_2 → intermediateFieldFinrankCardDef → mvpolyComplexDef_5 → aux_sym_9078.aux_sym_6091.auxDef_9282 → aux_sym_9078.aux_sym_6091.auxDef_663 → numberFieldRingHomAlgHomDef_14 → aux_sym_10314 →
  aux_sym_9078.aux_sym_6091.auxDef_11241 → numberFieldFinrankAlgHomDef := by
  intro h2 h_step_34477 hST h_step_25021 h_step_47016 hH h_step_30684 h_step_11193 h_step_3885 h_step_18106 hW hP g r M m lv R₀ hB₀ hg₀ hr₀ h_step_7816 hm₀ h_step_8759
  obtain ⟨c1, h_step_38429, hR⟩ := aux_lem_32968 h_step_25021 g r M m R₀ hB₀ hg₀ hr₀ h_step_7816 hm₀
  obtain ⟨C, aux_sym_9197, h_step_22297, h_step_4662⟩ : ∃ C, c1 ≤ C ∧ C ≤ aux_sym_3620.E 56 R₀ ∧ aux_sym_3620.E 56 R₀ ≤ C := ⟨_, aux_sym_3620.up h_step_38429, le_rfl, le_rfl⟩
  obtain ⟨C', h_step_51558, h2⟩ := h2 m C _ (hB₀.E 56) (aux_sym_3620.aux_sym_8093 56 hm₀) h_step_22297
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_51558
  obtain ⟨c, h_step_26022, hc⟩ := aux_sym_3620.aux_sym_1315.ex <| (((aux_sym_3620.aux_sym_1315.aux_decl_6.add (aux_sym_3620.aux_sym_1315.const M)).add (aux_sym_3620.aux_sym_1315.const (2 * (g + r)))).pow C').pow (C + 1)
  have h_step_12990 : c ≤ aux_sym_3620.E 66 R₀ := (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 61) hB₀ ?_) (by norm_num); rw [h_step_26022]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
  clear h_step_26022
  refine ⟨aux_sym_3620.E 10 R₀, c, aux_sym_3620.aux_le_lem_9176 (by norm_num) _, h_step_12990, fun P aux_sym_3199 => ⟨_, le_rfl, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz aux_sym_4960 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P aux_sym_3199
  have h0 := aux_sym_6339 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, aux_sym_4746, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, aux_sym_4627, aux_sym_8566, mod, aux_sym_2075⟩
  · have aux_sym_10825 : 0 < G.natAbs := Int.natAbs_pos.2 aux_sym_4746
    refine .inr (aux_lem_11278 ((hW k).2.1 _ aux_sym_10825) (fun O ⟨aux_sym_10634, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aux_sym_3096.aux_sym_8037 O aux_sym_10634 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_lem_728 (a := P ^ c) aux_sym_10825 (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have aux_sym_5471 : 2 ≤ X := by omega
  obtain ⟨aux_sym_10149, cn, h_step_809, h_step_44444, aux_sym_7077⟩ := aux_lem_716 h_step_34477 hST h_step_47016 hH h_step_30684 h_step_11193 h_step_3885 h_step_18106 hW hP g r M m n lv (aux_lt_lem_882 lv) R₀ hB₀ hg₀ hr₀ h_step_7816 hm₀
    (nm.le.trans hm₀) h_step_8759
  obtain ⟨aux_sym_8252, h_step_34486, aux_sym_7077⟩ := aux_sym_7077 X
  have hC := h_step_44444.trans h_step_4662
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) (hC.trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left aux_sym_8566 _)).trans hc
  rcases aux_sym_7077 L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨aux_sym_5471, mod, aux_sym_2075, hR _ L _ _ X _ T ξ ev N' I t mod aux_sym_5471 (up _ aux_sym_9197)
    (aux_sym_6694 (algebraMap k ℂ) his h_step_809 (by omega)), z0⟩ hat
    (up _ hC) (by omega) aux_sym_4960 rk with h | h
  · exact .inl (aux_lem_13950 h top (aux_sym_3620.up (AuxNs893.R.shift (hB₀.E 66) (aux_sym_3620.aux_le_lem_9176 (by norm_num) _) h_step_12990
      ((aux_sym_8566.trans ((Nat.le_self_pow (by omega) _).trans hc)).trans Nat.lt_two_pow_self.le) h_step_34486)))
  · exact .inr (aux_lem_11278 h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt aux_sym_4627 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))
end aux_sym_2832.aux_sym_7288.K
end
