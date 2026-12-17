import Proofs.NumberField.NumberFieldMvpolyFinrank40
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly43
import Proofs.NumberField.NumberFieldMatrixFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly54
import Proofs.NumberField.NumberFieldMvpolyMatrix28
import Proofs.MvPolynomial.MvpolyMatrixSubgroup4
import Proofs.MvPolynomial.MvpolyMatrixFinrank9
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation8
import Proofs.NumberField.NumberFieldValuationMatrixEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation5
import Proofs.NumberField.NumberFieldMatrixFinrank25
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq7
set_option autoImplicit false
noncomputable section
attribute [local irreducible] aux_sym_3620.E
section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
set_option maxHeartbeats 800000 in
theorem aux_lem_21025 : auxDef_4500 → auxDef_538 → auxDef_10423 → intermediateFieldComplexCardDef → auxDef_12418 → auxDef_4493 → mvpolyCardDef_18 → complexDef_549 → mvpolyComplexDef_15 → auxDef_13858 → aevalDef_7 → auxDef_9132 → AuxNs5132 → subgroupDef_57 → iUnionDef_8 →
    auxDef_8036 → auxDef_6416 → subgroupPrimeDef_4 → aux_sym_5475.aux_sym_2033 → aux_sym_5475.complexAnalyticDef_5 → aux_sym_5475.auxDef_1825 → auxDef_11346 := by
  intro h_step_48560 h_step_33585 h_step_18321 h_step_34987 h_step_1535 aux_sym_6489 h_step_18729 h_step_40258 h_step_11731 aux_sym_9051 h_step_56148 h_step_11142 aux_sym_4465 h_step_7039 h_step_38400 h_step_24139 h_step_37381 h_step_31777 hJ2 h_step_34109 aux_sym_9870 g M m n lv R₀ hR h_step_39855 hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, h_step_33585⟩ := h_step_33585 g M m n lv R₀ hR h_step_39855 hm₀ hn₀
  obtain ⟨c2, b₂, h_step_18321⟩ := h_step_18321 g M m n lv R₀ hR h_step_39855 hm₀ hn₀
  obtain ⟨aux_sym_10146, b₃, h_step_48560⟩ := h_step_48560 g c2 (Fin n) _ (hR.E 5) (aux_sym_3620.aux_sym_8093 5 h_step_39855.1.aux_sym_1786) b₂ (aux_sym_3620.aux_sym_8093 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [aux_sym_3620.aux_eq_lem_9873] at b₃
  obtain ⟨_, h_step_34987⟩ := h_step_34987 g M m n lv.1 M0
  obtain ⟨_, aux_sym_9051⟩ := aux_sym_9051 g M m n lv
  refine ⟨(c1 + 1) * aux_sym_10146 + 1 + (c1 + 1) + M + aux_sym_10146, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 17) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 17) b₃)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 17 h_step_39855.1.le.1)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 17) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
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
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open Matrix Complex
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
set_option maxHeartbeats 1600000 in
theorem aux_le_lem_6471 (n c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (aux_sym_8874 : n ≤ R₀) (aux_sym_3948 : c2 ≤ R₀) (aux_sym_9030 : aux_sym_10146 ≤ R₀) (aux_sym_9824 : aux_sym_10046 ≤ R₀) (h_step_11586 : aux_sym_4544 ≤ R₀) (aux_sym_3949 : aux_sym_6327 ≤ R₀) :
    ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ aux_sym_4598 n c2 X ^ aux_sym_6327 → N ≤ (X + l) ^ aux_sym_10046 →
    aux_sym_5389 n c2 aux_sym_4544 X l ((X + l) ^ aux_sym_10146) N ≤ X ^ c := by
  have hR₁ : aux_sym_3620.aux_sym_1315 _ (aux_sym_10732 n) := ((aux_sym_3620.aux_sym_1315.const _).mul aux_sym_3620.aux_sym_1315.aux_decl_6).mul aux_sym_3620.aux_sym_1315.aux_decl_6
  have hK : aux_sym_3620.aux_sym_1315 _ (aux_sym_4889 n c2) := ((aux_sym_3620.aux_sym_1315.const _).mul (hR₁.mul (((aux_sym_3620.aux_sym_1315.const (n + 4)).add
    (((aux_sym_3620.aux_sym_1315.aux_decl_6.pow c2).add (aux_sym_3620.aux_sym_1315.const 1)).mul hR₁)).pow n))).add (aux_sym_3620.aux_sym_1315.const 1)
  have hY : aux_sym_3620.aux_sym_1315 _ (aux_sym_4598 n c2) := (((aux_sym_3620.aux_sym_1315.aux_decl_6.add hK).pow c2).add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow c2)).add aux_sym_3620.aux_sym_1315.aux_decl_6
  have hl : aux_sym_3620.aux_sym_1315 _ (fun X => aux_sym_4598 n c2 X ^ aux_sym_6327) := hY.pow aux_sym_6327
  have hW := (aux_sym_3620.aux_sym_1315.aux_decl_6.add hl).pow aux_sym_10146
  have hN := (aux_sym_3620.aux_sym_1315.aux_decl_6.add hl).pow aux_sym_10046
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (aux_sym_3620.aux_sym_1315.const 2)).pow aux_sym_4544
  have hD := (aux_sym_3620.aux_sym_1315.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := aux_sym_3620.aux_sym_1315.ex <| (((hN.mul hD).add (hN.mul (hE.add (aux_sym_3620.aux_sym_1315.const 1)))).add
    (((aux_sym_3620.aux_sym_1315.aux_decl_6.mul (hE.add (aux_sym_3620.aux_sym_1315.aux_decl_6.mul hD))).add aux_sym_3620.aux_sym_1315.aux_decl_6).add hl)).add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow c2)
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 aux_sym_8874)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 aux_sym_3948)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 aux_sym_9030)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 aux_sym_9824)
    have aux_sym_9087 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 h_step_11586)
    have aux_sym_7089 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 aux_sym_3949)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible exact aux_sym_9087 _
      | with_reducible exact aux_sym_7089 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + aux_sym_4598 n c2 X ^ aux_sym_6327) ^ aux_sym_10046 := h2.trans (by gcongr)
  have h4 : (X + l) ^ aux_sym_10146 ≤ (X + aux_sym_4598 n c2 X ^ aux_sym_6327) ^ aux_sym_10146 := by gcongr
  generalize (X + l) ^ aux_sym_10146 = W at h4
  unfold aux_sym_5389 aux_sym_9634
  beta_reduce
  gcongr
theorem aux_lem_716 (h_step_34477 : aux_sym_3096.intermediateFieldMvpolyFinrankDef_3) (hST : aux_sym_3096.auxDef_13006) (h_step_47016 : auxDef_11346) (hH : intermediateFieldComplexCardDef_2) (hD : auxDef_6716) (h_step_30684 : mvpolyPrimeComplexDef_2) (h_step_11193 : auxDef_9282) (h_step_3885 : auxDef_663)
    (h_step_12279 : numberFieldFinrankRingHomDef_47) (hP : auxDef_11241) (g M m n : ℕ) (lv : AuxNs34 g M) (R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (h_step_39855 : aux_sym_3620.AuxNs3916 g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_6522 g M) (τ τ' : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : aux_decl_822 g ℤ)
    (v' : ℕ → aux_decl_822 g ℤ) (𝒬 : Finset ℕ), AuxStruct249 I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    auxDef_4041 𝔥 τ → AuxNs244 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → aux_sym_10006 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') O t) →
    aux_sym_270 τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, h_step_47016⟩ := h_step_47016 g M m n lv R₀ hR h_step_39855 hm₀ hn₀
  obtain ⟨aux_sym_10146, b₃, hH⟩ := hH g M m n lv.1 (aux_lt_lem_1122 lv) R₀ hR h_step_39855.1.aux_sym_1786 h_step_39855.1.le.1 hm₀ hn₀
  obtain ⟨aux_sym_10046, b₄, hD⟩ := hD g M m n lv R₀ hR h_step_39855 hm₀ hn₀
  obtain ⟨aux_sym_4544, h_step_42786, h_step_34477⟩ := h_step_34477 n R₀ hR hn₀
  obtain ⟨aux_sym_6327, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, h_step_55852, hc⟩ := aux_le_lem_6471 n c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 _ (hR.E 20) (aux_sym_3620.aux_sym_8093 20 hn₀) b₂ (aux_sym_3620.up b₃) (aux_sym_3620.up b₄) (aux_sym_3620.up h_step_42786) (aux_sym_3620.up b₆)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_55852
  refine ⟨c, h_step_55852, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd aux_sym_5944 hz aux_sym_5150 hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ h_step_42786 b₆ h_step_55852
  have aux_sym_5471 := hd.two
  have aux_sym_514 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X aux_sym_5471 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_47016 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (aux_sym_4889 n c2 X) hd (aux_sym_514.trans aux_sym_5944) aux_sym_5150 hpr hN₀ with
    h | ⟨J, aux_sym_2733, aux_sym_5952, h_step_27322, h_step_12163, h_step_16038, hl⟩
  · exact .inl (aux_lem_30828 h (by exact_mod_cast aux_sym_514))
  right
  obtain ⟨l, lp, aux_sym_6285, aux_sym_4378, aux_sym_9989⟩ := hP (aux_sym_4598 n c2 X) aux_sym_2733 (aux_sym_5471.trans (Nat.le_add_left _ _)) h_step_12163
    (h_step_16038.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have aux_sym_1614 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) aux_sym_6285
  obtain ⟨G, aux_sym_6025, O, hd', ok, hto, sep, aux_sym_7136, hex, hB⟩ := hl l lp aux_sym_9989
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) aux_sym_6285)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ aux_sym_6025 N l G hd'.mod aux_sym_5471 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ aux_sym_6025 N l G hd'.mod aux_sym_5471 lp.pos ok
  have hF := hc X aux_sym_5471 l _ aux_sym_4378 hN
  have aux_sym_3759 : 0 < Module.finrank (AuxNs187 T) (G.K T ξ) := Module.finrank_pos
  have aux_sym_5737 : 0 < (X + l) ^ aux_sym_10146 := pow_pos (by omega) _
  have aux_sym_6308 : X ^ aux_sym_10146 ≤ (X + l) ^ aux_sym_10146 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, aux_sym_2052, hψ, h_step_13476⟩ := h_step_34477 L T hd'.mod.basis κ x ((X + l) ^ aux_sym_10146) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono aux_sym_6308 (pow_le_pow_right₀ one_le_two aux_sym_6308)) aux_sym_5952 h_step_27322 sep aux_sym_7136 sat
    (aux_lt_lem_703 aux_sym_3759 aux_sym_5737 hBc)
  have aux_sym_8921 : aux_sym_3096.aux_sym_377 T (ψ : L) ≤ Module.finrank (AuxNs187 T) (G.K T ξ) := aux_sym_2988 _ ψ
  generalize Module.finrank (AuxNs187 T) (G.K T ξ) = N₁ at hF aux_sym_3759 hψ h_step_13476 aux_sym_8921
  generalize (X + l) ^ aux_sym_10146 = W at hF aux_sym_5737 hψ h_step_13476
  have aux_sym_1682 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have aux_sym_8077 : N₁ * W * aux_sym_10732 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold aux_sym_10732; ring
  rw [aux_sym_1682] at hψ
  change aux_sym_4240 T (ψ : L) _ (2 ^ aux_sym_9634 n aux_sym_4544 X W N₁) at hψ
  rw [aux_sym_8077] at h_step_13476
  unfold aux_sym_5389 at hF
  have aux_sym_1531 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_13476 aux_sym_1531
  generalize aux_sym_9634 n aux_sym_4544 X W N₁ = E at hF hψ
  have x0 : val aux_sym_6025 (ψ : L) ≠ 0 := fun e => aux_sym_2052 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ aux_sym_6025 ψ D E N₁ Z hd'.mod.indep hψ aux_sym_8921 (by omega) (by omega) e))
  have aux_sym_10729 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_3885 m _ L _ X Z T ξ aux_sym_6025 N ψ D _ hd'.mod aux_sym_10729 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_step_12279 k (Fin m) y (y I.z) (val aux_sym_6025 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le aux_sym_10729 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, aux_sym_1137⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, aux_sym_10634, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (comap_iff_of_ring_hom_lem_22 _ O' _).1 wp
      have h_step_44937 : ¬ p ∣ N := fun h => aux_sym_1137 (h.mul_right _)
      have aux_sym_8466 := aux_eq_lem_14526 O' vp pp h_step_44937
      have h_step_55485 : O'.valuation (2 * N : ℂ) = 1 := by
        have := aux_eq_lem_14526 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_step_44937
        simpa using this
      have hM' := hM O' rfl l lp aux_sym_1614 (by rintro rfl; exact aux_sym_1137 (Dvd.intro_left _ rfl))
      refine h_step_11193 m n L _ X Z T ξ aux_sym_6025 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 aux_sym_7136 aux_sym_8466 aux_sym_10634 fun σ h1 h2 => ?_
      exact h_step_13476 _ (hB σ h1 (h_step_30684 g M m n lv L I c₀ t τ τ' _ X Z T ξ aux_sym_6025 N l G v (v' l) O' (aux_sym_68 O σ) hd' lp odd ok hto
        hz' h_step_55485 aux_sym_10634 hM' (of_alg_hom_lem_118 aux_sym_7136 σ) ((comap_iff_of_ring_hom_lem_22 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_5417 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_1247
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := aux_le_lem_10673 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) aux_sym_1531)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := log_sum_le_lem_75 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have aux_sym_7098 := log_le_lem_728 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have aux_sym_9858 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem aux_lem_21200 : aux_sym_3096.mvpolyRingHomAevalDef_8 → aux_sym_3096.intermediateFieldMvpolyFinrankDef_3 → aux_sym_3096.auxDef_13006 → complexDef_470 → auxDef_11346 → intermediateFieldComplexCardDef_2 → auxDef_6716 → mvpolyPrimeComplexDef_2 → auxDef_9282 → auxDef_663 → numberFieldFinrankRingHomDef_47 → auxDef_11241 → auxDef_12792 := by
  intro h2 h_step_34477 hST h_step_25021 h_step_47016 hH hD h_step_30684 h_step_11193 h_step_3885 h_step_12279 hP g M m lv R₀ hR₀ h_step_39855 hm₀
  choose cn aux_sym_8874 aux_sym_7077 using fun n => aux_lem_716 h_step_34477 hST h_step_47016 hH hD h_step_30684 h_step_11193 h_step_3885 h_step_12279 hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (h_step_39855.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := h_step_25021 g M m R₀ hR₀ h_step_39855.1.aux_sym_1786 h_step_39855.1.le.2 hm₀
  obtain ⟨C, b₂, aux_sym_9197, hC⟩ : ∃ C, C ≤ aux_sym_3620.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, aux_sym_3620.up b₁,
    fun n hn => by have := aux_sym_8874 n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (aux_sym_3620.aux_sym_8093 21 hm₀) b₂
  rw [aux_sym_3620.aux_eq_lem_9873] at b₃
  refine ⟨C' * (C + 1), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 29) b₂)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 29) b₃)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz aux_sym_5150 hpr aux_sym_3199 hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ aux_sym_8874
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) aux_sym_3199 with ⟨G, Q, aux_sym_4746, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, aux_sym_4627, aux_sym_8566, mod, aux_sym_2075⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have aux_sym_10825 : 0 < G.natAbs := Int.natAbs_pos.2 aux_sym_4746
    have s1 := log_sum_le_lem_75 𝒬 aux_sym_10825 fun p hp => by
      obtain ⟨pp, -, w, wp, aux_sym_10634, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := aux_eq_lem_14526 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aux_sym_3096.aux_sym_8037 w aux_sym_10634 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_lem_728 (a := P ^ C') aux_sym_10825 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have aux_sym_7098 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have aux_sym_5471 : 2 ≤ X := aux_sym_3199.trans aux_sym_4627
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left aux_sym_8566 _)
    exact_mod_cast this
  rcases aux_sym_7077 n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨aux_sym_5471, mod, aux_sym_2075, hat, hR _ L _ X _ T ξ ev N' I t mod aux_sym_5471 (up _ aux_sym_9197) (aux_sym_6694 (algebraMap k ℂ) his aux_sym_4627)⟩
    (up _ (hC n nm)) hz aux_sym_5150 hpr (hk.trans aux_sym_4627) (hN.trans (Nat.pow_le_pow_right two_pos aux_sym_4627)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, aux_sym_10634, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, aux_sym_10634, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt aux_sym_4627 hl)⟩) with h | h
  · exact .inl (aux_lem_30828 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 aux_sym_4627)) top))
end aux_sym_9078.aux_sym_6091.aux_sym_5345
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open Matrix Complex NumberField IsDedekindDomain
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem aux_eq_lem_12838 (g M : ℕ) : ∃ (m : ℕ) (I : AuxStruct7 g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : aux_sym_6119 g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (aux_sym_6119 g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem number_field_finrank_ne_zero_lem_2 (hC : auxDef_12792) (hH : finrankDef_7) (g M m : ℕ) (lv : AuxNs34 g M) (R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀)
    (h_step_39855 : aux_sym_3620.AuxNs3916 g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 31 R₀ ∧ ∀ (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_6522 g M)
    (τ τ' : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : aux_decl_822 g ℤ) (v' : ℕ → aux_decl_822 g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → aux_sym_6738 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → aux_sym_10006 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') O t) →
    aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR h_step_39855 hm₀
  obtain ⟨c', e₁, hc⟩ := aux_sym_3620.aux_sym_1315.ex <| ((((((aux_sym_3620.aux_sym_1315.const (m * (4 ^ g + 4))).mul ((aux_sym_3620.aux_sym_1315.aux_decl_6.pow 2).mul aux_sym_3620.aux_sym_1315.aux_decl_6)).add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow 2)).add aux_sym_3620.aux_sym_1315.aux_decl_6).add
    (aux_sym_3620.aux_sym_1315.const (M + 2 * g))).pow c).add ((aux_sym_3620.aux_sym_1315.const (m * 2)).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.pow 2))
  refine ⟨c', (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 30) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 30 hm₀)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 30 h_step_39855.1.aux_sym_1786)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 30 h_step_39855.1.le.1)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz aux_sym_5150 hpr aux_sym_3199 hk hN hy hQ => ?_⟩
  have hc := hc P aux_sym_3199
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (aux_sym_6694 (RingHom.id k) his PQ) hz aux_sym_5150 hpr (aux_sym_3199.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, aux_sym_10634, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, aux_sym_10634, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (aux_lem_30828 h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have aux_sym_4884 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left aux_sym_4884 n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end aux_sym_9078.aux_sym_6091.aux_sym_5345
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open Matrix Complex NumberField
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
variable {g M : ℕ}
theorem number_field_finrank_ne_zero_lem_8 (hC : auxDef_12792) (hH : finrankDef_7) (h1 : primeComplexDef_9) (aux_sym_5952 : complexDef_83) (aux_sym_4786 : aux_sym_8380) (lv : AuxNs34 g M) (R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀)
    (h_step_39855 : aux_sym_3620.AuxNs3916 g M R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 32 R₀ ∧ ∀ (τ : aux_sym_3628 g) (k : AuxStruct297)
    [NumberField k] (c₀ : aux_sym_6119 g M) (u : aux_sym_6119 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : aux_decl_822 g ℤ) (T : Finset (aux_sym_6119 g M))
    (φ : k →+* ℂ) (c₁ : aux_sym_6119 g M) (𝒬 : Finset ℕ) (H : ℝ), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = aux_sym_177 M c₀ τ c) → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, aux_sym_6736 k u T φ c₁ p) →
    aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := aux_eq_lem_12838 g M
  obtain ⟨c, b₁, hw⟩ := number_field_finrank_ne_zero_lem_2 hC hH g M m lv _ (hR.E 1) (h_step_39855.mono (aux_sym_3620.aux_le_lem_6896 1 R₀)) (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 h_step_39855.1.le.2)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))
  rw [aux_sym_3620.aux_eq_lem_9873] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H aux_sym_7472 n0 hu aux_sym_5150 hpr aux_sym_3199 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := aux_lt_lem_1122 lv
  obtain ⟨aux_sym_7014, aux_sym_6603⟩ := aux_eq_lem_1395 M0
  have h_step_30105 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, aux_sym_8036, h_step_7798, h_step_6419, O₁, σ₁, h_step_50528, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_step_22422 := eq_of_ring_hom_complex_lem_91 in₁ (aux_eq_lem_14526 O₁ h_step_50528 h_step_7798 fun h => ((Nat.Prime.dvd_mul h_step_7798).1 h).elim
    (fun h => h_step_6419 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_step_6419 (h_step_7798.dvd_of_dvd_pow h)) aux_sym_7014
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (aux_sym_4786 g M M0 lv.2.2.1).1 σ₁ (by rw [← aux_sym_6603, map_pow, h_step_22422]) τ aux_sym_7472.1
  have hs' : ∀ c, aux_sym_9136 M τ' c = s * σ₁ (aux_sym_9136 M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = aux_sym_177 M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, aux_sym_177, aux_sym_177, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := number_field_finrank_le_lem_31 k φ
  obtain ⟨y, yz, h_step_49825, h_step_46051, h_step_25030, aux_sym_7049, h_step_5015, h_step_37281, -, aux_sym_3246⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, aux_sym_7472.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => aux_sym_8036 (by rw [← hι, ← hι', e])
  have hat : aux_sym_6738 I c₀ τ τ' fun i => y i :=
    ⟨aux_sym_7472.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_step_49825, hι],
      fun c => ⟨by simp only [aux_sym_7049, hι, hu], by simp only [h_step_5015, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [h_step_46051, aux_sym_7049]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_step_25030, h_step_5015]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, aux_sym_7049, h_step_5015]
    · rw [yz, aux_sym_7049, h_step_5015, h_step_37281, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (aux_sym_6694 (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) aux_sym_5150 hpr
  have aux_sym_2935 : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul aux_sym_2935 (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) aux_sym_1247
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have aux_sym_1323 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have aux_sym_1492 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have aux_sym_4257 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_step_36665 : ι ⟨_, aux_sym_7472.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext aux_sym_7014
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) aux_sym_5150 hpr aux_sym_3199
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (aux_sym_3246 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [eq_zero_of_number_field_lem_13 h_step_30105 h_step_36665]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, aux_sym_10094 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, aux_sym_8025, hφ, un, mem, aux_sym_4537⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact aux_sym_8025 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have aux_sym_3558 : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have aux_sym_3782 : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have aux_sym_10634 : ∀ i, (y i : ℂ) ∈ O := by
    refine aux_sym_3246 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using aux_sym_3558 c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (aux_lem_18375 O h_step_30105 aux_sym_7014).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one aux_sym_3782]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (aux_sym_3558 c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (aux_sym_4537 c) zero_le
  refine ⟨pp, aux_ne_lem_37 lv pM, O.comap (algebraMap k' ℂ), (comap_iff_of_ring_hom_lem_22 _ O _).2 (by simpa using vp), aux_sym_10634,
    (comap_iff_of_ring_hom_lem_22 _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_step_38825, hσ'⟩ := aux_sym_5952 k' O O' σ e.symm aux_sym_8025
  have h_step_32071 : O'.valuation (p : ℂ) < 1 := by
    have := (comap_iff_of_ring_hom_lem_22 (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, comap_iff_of_ring_hom_lem_22] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (complex_eq_of_prime_lem_8 pp lp pM hl h_step_32071) (fun i => ?_) h_step_38825 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := aux_sym_10634 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [aux_sym_7049, h_step_5015, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem number_field_finrank_ne_zero_lem_11 (hC : auxDef_12792) (hH : finrankDef_7) (h2 : primeComplexDef_18) (lv : AuxNs34 g M) (R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀)
    (h_step_39855 : aux_sym_3620.AuxNs3916 g M R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 32 R₀ ∧ ∀ (τ : aux_sym_3628 g) (k : AuxStruct297)
    [NumberField k] (c₀ : aux_sym_6119 g M) (u : aux_sym_6119 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : aux_decl_822 g ℤ) (a : aux_sym_6119 g M → ℕ)
    (c₁ : aux_sym_6119 g M) (𝒬 : Finset ℕ) (H : ℝ), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = aux_sym_177 M c₀ τ c) → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, finsetCardDef_52 T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, aux_sym_7689 k u a c₁ p) → aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := aux_eq_lem_12838 g M
  obtain ⟨c, b₁, hw⟩ := number_field_finrank_ne_zero_lem_2 hC hH g M m lv _ (hR.E 1) (h_step_39855.mono (aux_sym_3620.aux_le_lem_6896 1 R₀)) (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 h_step_39855.1.le.2)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))
  rw [aux_sym_3620.aux_eq_lem_9873] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H aux_sym_7472 n0 hu aux_sym_5150 hpr aux_sym_3199 hk hN H0 hh ⟨T, hT, aux_sym_8380⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := aux_lt_lem_1122 lv
  obtain ⟨aux_sym_7014, -⟩ := aux_eq_lem_1395 M0
  have h_step_30105 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_step_49825, -, -, aux_sym_7049, h_step_5015, h_step_37281, h_step_9530, aux_sym_3246⟩ := hI k (u c₁) ⟨_, aux_sym_7472.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : aux_sym_6738 I c₀ τ τ fun i => y i :=
    ⟨aux_sym_7472.1, aux_sym_7472.1, n0, n0, by simp only [h_step_49825], fun c => ⟨by simp only [aux_sym_7049, hu], by simp only [h_step_5015, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, aux_sym_7049], fun c => by rw [aux_sym_7049, h_step_5015], fun c hc => by simpa [aux_sym_7049] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using aux_sym_8380 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [aux_sym_7049, yz, h_step_37281, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [h_step_37281, h_step_9530]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have aux_sym_918 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have aux_sym_1323 : H ≤ P * H := le_mul_of_one_le_left H0 aux_sym_918
  have aux_sym_1492 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have aux_sym_4257 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_36665 : (⟨_, aux_sym_7472.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext aux_sym_7014
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) aux_sym_5150 hpr aux_sym_3199
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (aux_sym_3246 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [eq_zero_of_number_field_lem_13 h_step_30105 h_step_36665]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, aux_sym_10094 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, aux_sym_10094 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, h_step_47251, h_step_31248, aux_sym_4537, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_step_31248.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 h_step_47251))
  refine ⟨pp, aux_ne_lem_37 lv pM, w, vp, aux_sym_3246 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (aux_lem_18375 w h_step_30105 h_step_36665).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_step_31248 a0.ne', fun O e l lp Pl aux_sym_9034 hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π aux_sym_7472 n0 aux_sym_5150 hpr lp aux_sym_9034
    (complex_eq_of_prime_lem_8 pp lp pM hl (by simpa using (comap_iff_of_ring_hom_lem_22 _ O _).1 vp)) π.2 (fun e => h_step_47251 (Subtype.ext e))
    ((comap_iff_of_ring_hom_lem_22 _ O _).1 h_step_31248) (fun x hx h => (comap_lem_5 _ O ⟨x, hx⟩ π).1 (aux_sym_4537 _ ((comap_iff_of_ring_hom_lem_22 _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((comap_lem_5 _ O _ _).1 e1.le) ((comap_lem_5 _ O _ _).1 e1.ge)
end aux_sym_9078.aux_sym_6091.aux_sym_5345
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open Matrix Complex NumberField
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
variable {g M : ℕ}
theorem aux_lem_27667 : auxDef_12792 → primeComplexDef_9 → primeComplexDef_18 → complexDef_83 → auxDef_10264 → finrankDef_7 → aux_sym_8380 → aux_sym_3740 → auxDef_11178 → auxDef_4151 := by
  intro hC h1 h2 aux_sym_5952 hB hH hT h5 _ g M lv R₀ hR h_step_39855
  classical
  obtain ⟨c1, b₁, aux_sym_7200⟩ := number_field_finrank_ne_zero_lem_8 hC hH h1 aux_sym_5952 hT lv R₀ hR h_step_39855
  obtain ⟨c2, b₂, aux_sym_5657⟩ := number_field_finrank_ne_zero_lem_11 hC hH h2 lv R₀ hR h_step_39855
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_6119 g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using h_step_39855.1.le.2
  have aux_sym_2443 : aux_sym_3620.aux_sym_1315 _ (aux_sym_1756 q) := (((aux_sym_3620.aux_sym_1315.const 3).mul aux_sym_3620.aux_sym_1315.aux_decl_6).mul (aux_sym_3620.aux_sym_1315.const _)).add (aux_sym_3620.aux_sym_1315.const 1)
  have aux_sym_1137 : aux_sym_3620.aux_sym_1315 _ (aux_sym_7757 q) := ((aux_sym_3620.aux_sym_1315.const q).mul ((aux_sym_3620.aux_sym_1315.const _).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.mul (aux_sym_3620.aux_sym_1315.const q)))).add
    ((aux_sym_3620.aux_sym_1315.const q).mul ((aux_sym_2443.pow q).mul (aux_sym_3620.aux_sym_1315.const q)))
  have aux_sym_5409 : aux_sym_3620.aux_sym_1315 _ (aux_sym_10767 q) := ((((aux_sym_3620.aux_sym_1315.const 3).mul aux_sym_3620.aux_sym_1315.aux_decl_6).mul aux_sym_1137).add aux_sym_2443).add aux_sym_3620.aux_sym_1315.aux_decl_6
  obtain ⟨c, e₁, hc⟩ := aux_sym_3620.aux_sym_1315.ex <| (aux_sym_1137.add (aux_sym_3620.aux_sym_1315.const 1)).mul (aux_sym_5409.pow (c1 + c2))
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 32) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 32) b₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 32 b₃)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 aux_sym_7472 n0 hy aux_sym_5150 hden aux_sym_3199 aux_sym_2105 AP hk hN hQ => or_iff_not_imp_left.2 fun aux_sym_1793 => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (aux_lem_4423 aux_sym_5150.1)).2.2.2.1 N).1 hden
  have hc' : ((aux_sym_7757 q P : ℝ) + 1) * (aux_sym_10767 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P aux_sym_3199
  have PQ : P ≤ aux_sym_10767 q P := Nat.le_add_left _ _
  have aux_sym_4464 : aux_sym_1756 q P ≤ aux_sym_10767 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have aux_sym_4884 : (1 : ℝ) ≤ aux_sym_10767 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < aux_sym_1756 q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have aux_sym_5737 : (0 : ℝ) ≤ (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (aux_sym_10767 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ aux_sym_7757 q P * (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (aux_sym_10767 q P : ℝ) ^ c1 ≤ (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ aux_sym_4884 (Nat.le_add_right _ _)
  have t2 : (aux_sym_10767 q P : ℝ) ^ c2 ≤ (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ aux_sym_4884 (Nat.le_add_left _ _)
  have aux_sym_821 : ∀ c, y c ≠ 0 ↔ aux_sym_9136 M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, aux_sym_177, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = aux_sym_177 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, aux_sym_177, aux_sym_177, aux_sym_177, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, aux_sym_8380⟩ : ∃ T₀, finsetCardDef_52 T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_step_12787⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.aux_sym_4076 τ aux_sym_7472.1
    exact ⟨T, (h_step_12787 T).1 hT, fun c hc => (aux_sym_821 c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := AuxNs334 (ι := (aux_sym_6119 g M × Finset (aux_sym_6119 g M) × (k →+* ℂ) × aux_sym_6119 g M) ⊕
      (aux_sym_6119 g M × (aux_sym_6119 g M → Fin (aux_sym_1756 q P)) × aux_sym_6119 g M) ⊕ aux_sym_6119 g M × aux_sym_6119 g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ aux_sym_6736 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ aux_sym_7689 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => aux_sym_4211 k (y i.2 / y i.1) (aux_sym_1756 q P) p))
    (Sum.elim (fun _ => Height.logHeight y / aux_sym_10767 q P + (aux_sym_10767 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / aux_sym_10767 q P + (aux_sym_10767 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / aux_sym_1756 q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, aux_sym_8025, c₂, mv⟩ := hQ p hp
      obtain ⟨c', aux_sym_3129, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := ne_zero_of_number_field_ring_hom_lem (aux_lt_lem_1122 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ aux_sym_8380 _ p A1 pp pM O σ vp aux_sym_8025 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), aux_sym_3129, h⟩, ⟨.inr (.inl (c', a, c₁)), aux_sym_3129, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((aux_sym_7200 τ k c' _ 𝔥 N (aux_sym_10767 q P) v T φ c₁ s _ aux_sym_7472 ((aux_sym_821 c').1 (hs p hp).1) (yr c') aux_sym_5150 hpr (aux_sym_3199.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => aux_sym_1793 (aux_lem_30828 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((aux_sym_5657 τ k c' _ 𝔥 N (aux_sym_10767 q P) v (fun c => a c) c₁ s _ aux_sym_7472 ((aux_sym_821 c').1 (hs p hp).1) (yr c') aux_sym_5150 hpr
          (aux_sym_3199.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (aux_sym_8380 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans aux_sym_4464) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => aux_sym_1793 (aux_lem_30828 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (aux_sym_1756 q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have aux_sym_8407 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (aux_sym_1756 q P ^ q * q) : ℕ) : ℝ) ≤ aux_sym_7757 q P :=
    Nat.cast_le.2 (by unfold aux_sym_7757; gcongr)
  have aux_sym_6691 := mul_le_mul_of_nonneg_right aux_sym_8407 (add_nonneg (div_nonneg h0 (zero_le_one.trans aux_sym_4884)) aux_sym_5737)
  have aux_sym_5404 := aux_sym_4326 (n := aux_sym_7757 q P) h0 P0 (zero_lt_one.trans_le aux_sym_4884)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have aux_sym_9087 := aux_sym_4326 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have aux_sym_7089 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 aux_sym_2105) (Nat.cast_le.2 AP)
  have aux_sym_4226 := div_nonneg h0 P0.le
  linarith
end aux_sym_9078.aux_sym_6091.aux_sym_5345
end

section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
theorem aux_lem_10386 : numberFieldFinrankLogDef_103 → auxDef_3853 → auxDef_4151 → aux_sym_2859.aux_sym_10335 → AuxNs5713 → aux_sym_3620.auxDef_9219 := by
  intro hD h_step_36433 h_step_27543 hF hL g M R₀ lv h_step_39855
  have hR := h_step_39855.1.aux_sym_7269
  have M0 := h_step_39855.1.aux_sym_233
  have h_step_6684 := lv.1
  have hQ := lv.2.1
  obtain ⟨aux_sym_2105, B, aux_sym_5053, aux_sym_5718, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (c₀ : aux_sym_6119 g M)
      (y : aux_sym_6119 g M → k), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = aux_sym_177 M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, h_step_39855.1.sz⟩
  obtain ⟨aux_sym_10316, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, h_step_27543⟩ := h_step_27543 g M lv R₀ hR h_step_39855
  obtain ⟨C, e₁, hC⟩ := aux_sym_3620.log_sum_lem_10 M
  refine aux_sym_3620.AuxNs4246.mono (c := 2 * ((aux_sym_2105 + 2 + (B + aux_sym_10316)) * (c + C + 2))) (fun τ k N aux_sym_7472 ⟨𝔥, aux_sym_5150, hden⟩ => ?_) (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 34 aux_sym_5053)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 34 aux_sym_5718)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 34) b₁)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 34) b₂)
    have aux_sym_9087 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 34 h_step_39855.1.le.1)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible exact aux_sym_9087 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.aux_sym_4076 τ aux_sym_7472.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : aux_sym_9136 M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : AuxStruct297 := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (aux_sym_177 M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [aux_sym_7472.2.2.1, aux_sym_7472.2.2.2 _ _])
  haveI := aux_sym_7472.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have aux_sym_5441 : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have aux_sym_3184 : ∀ i, aux_sym_177 M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have h_step_5343 : AuxStruct101 M k₀ τ := ⟨aux_sym_7472.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : aux_sym_177 M c' τ i = aux_sym_177 M c₀ τ i / aux_sym_177 M c₀ τ c' := by
      simp only [aux_sym_177]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (aux_sym_3184 _) (aux_sym_3184 _)⟩
  set y : aux_sym_6119 g M → k₀ := fun i => ⟨_, aux_sym_3184 i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have aux_sym_10678 : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have aux_sym_6987 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans aux_sym_5441
  have aux_sym_4170 : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have aux_sym_10278 : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have h_step_46635 : W ≤ n := Nat.le_ceil W
  have h_step_12962 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have aux_sym_6544 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have aux_sym_9054 : d ≤ n := aux_sym_5441.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (aux_sym_2105 + 2 + (B + aux_sym_10316)) with hP
  have aux_sym_8061 : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_3199 : 2 * n ≤ P := by nlinarith
  have AP : 2 * (aux_sym_2105 + 1) * (d ^ B * d ^ aux_sym_10316) ≤ P := by
    rw [hP, pow_add n (aux_sym_2105 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left aux_sym_9054 _)
    have := Nat.lt_two_pow_self (n := aux_sym_2105 + 1)
    calc 2 * (aux_sym_2105 + 1) ≤ 2 ^ (aux_sym_2105 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left aux_sym_6544 _
  have aux_sym_3900 : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) aux_sym_3199)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have aux_sym_2937 : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((aux_sym_2105 + 2 + (B + aux_sym_10316)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) h_step_12962 _
  classical
  rcases h_step_27543 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) h_step_5343 n0
    (fun _ => rfl) aux_sym_5150 hden (by omega) (by positivity) AP (by omega) aux_sym_3900 (fun p hp => by
      obtain ⟨hp, h_step_41104⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, aux_sym_8036⟩ := h_step_36433 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, h_step_41104, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have aux_sym_3979 : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 h_step_41104
      have aux_sym_4986 : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (aux_sym_3979.coprime_dvd_right (Dvd.dvd.trans (by norm_num) h_step_6684)) (aux_sym_3979.pow_right 2)
      have hz := hI.aux_sym_35 (eq_of_coprime_lem_5 O hO aux_sym_4986) (aux_eq_lem_9488 (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine aux_sym_8036 (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, aux_sym_8036, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, aux_sym_8036, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have aux_sym_2682 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y h_step_5343 n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := aux_le_lem_4266 (Height.logHeight_nonneg y) (Nat.cast_nonneg aux_sym_2105) (one_le_pow₀ aux_sym_2682) (one_le_pow₀ aux_sym_2682)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (aux_sym_2105 + 1) * (d ^ B * d ^ aux_sym_10316) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have aux_sym_8407 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have aux_sym_6691 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have aux_sym_3389 : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have aux_sym_3129 : y ≠ 0 := fun e => by
      have := congrArg (fun f : aux_sym_6119 g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, aux_sym_177, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y aux_sym_3129
    refine ⟨by positivity, s / aux_sym_9136 M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / aux_sym_9136 M τ c₀ * aux_sym_9136 M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, aux_sym_177, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end aux_sym_9078.aux_sym_6091
end
