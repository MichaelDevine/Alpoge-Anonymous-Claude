import Proofs.Valuation.ValuationMvpolyMatrix7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012 aux_lem_89 of_complex_lem_350)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)

section
variable {D : AuxStruct54} {C : D.AuxNs171} {m n m₀ l Y : ℕ} {ζ : ℂ} {I : AuxStruct7 C m} {g : AuxStruct92} {Λ : aux_sym_899 C ζ m₀ l Y} {R : aux_sym_7730 D g}
  {L : Type} [Field L] [CharZero L] (G : aux_sym_9917 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def aux_sym_5889 (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨i, rfl⟩))⟩
def aux_decl_181 (j : Bool) (a : Λ.A) : G.K T ξ :=
  ⟨G.U j a, IntermediateField.subset_adjoin _ _ (j.rec (.inl (.inr ⟨a, rfl⟩)) (.inr ⟨a, rfl⟩))⟩
def aux_sym_360 (O : ValuationSubring L) (ι : G.K T ξ →ₐ[AuxNs187 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem aux_iff_lem_792 {σ σ' : L ≃ₐ[AuxNs187 T] L} {p p' : aux_sym_4230 g n m} (h : complexDef_312 I G T ξ R (fun a => G.j (σ a)) p)
    (h' : complexDef_312 I G T ξ R (fun a => G.j (σ' a)) p') : aux_sym_81 (G.K T ξ) σ = aux_sym_81 (G.K T ξ) σ' ↔
      p.2.2 = p'.2.2 ∧ ∀ j, Λ.U I.c₀ (R.pt j p.2.1) = Λ.U I.c₀ (R.pt j p'.2.1) := by
  refine ⟨fun e => ?_, fun e => IntermediateField.adjoin_algHom_ext (AuxNs187 T) fun x hx => G.j.injective ?_⟩
  · have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    exact ⟨funext fun i => (h.2.1 i).trans ((e' (aux_sym_5889 G T ξ i)).trans (h'.2.1 i).symm),
      fun j => funext fun a => (h.2.2 j a).symm.trans ((e' (aux_decl_181 G T ξ j a)).trans (h'.2.2 j a))⟩
  have := fun j a => (h.2.2 j a).trans ((congrFun (e.2 j) a).trans (h'.2.2 j a).symm)
  rcases hx with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [(h.2.1 i).symm.trans ((congrFun e.1 i).trans (h'.2.1 i)), this _ a, this _ a]

variable (I) in
theorem iff_of_alg_hom_lem_9 (O : ValuationSubring L) (σ : L ≃ₐ[AuxNs187 T] L) (v v' : aux_sym_5046 D.n (ZMod l)) :
    ((aux_sym_360 G T ξ O (aux_sym_81 _ σ)).valuation (aux_sym_5889 G T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (∀ g, AuxNs297 Λ (aux_decl_181 G T ξ) (aux_sym_360 G T ξ O (aux_sym_81 _ σ)) g ↔ AuxNs297 Λ G.U (aux_sym_68 O σ) g) ∧
    (AuxStruct26 Λ v v' (aux_sym_5889 G T ξ) (aux_decl_181 G T ξ) (aux_sym_360 G T ξ O (aux_sym_81 _ σ)) I.t ↔ AuxStruct26 Λ v v' ξ G.U (aux_sym_68 O σ) I.t) :=
  ⟨(aux_sym_734 (Λ := Λ) (m := m) (aux_sym_81 (G.K T ξ) σ : G.K T ξ →+* L) O).1 _,
    ((aux_sym_734 (algebraMap (G.K T ξ) L) (aux_sym_68 O σ)).2 (aux_decl_181 G T ξ)).imp_right fun h => h v v' (aux_sym_5889 G T ξ) I.t⟩

theorem comap_iff_of_alg_hom_complex_lem (O : ValuationSubring ℂ) {σ : L ≃ₐ[AuxNs187 T] L} {p : aux_sym_4230 g n m} (h : complexDef_312 I G T ξ R (fun a => G.j (σ a)) p)
    (v v' : aux_sym_5046 D.n (ZMod l)) :
    ((aux_sym_360 G T ξ (O.comap G.j) (aux_sym_81 _ σ)).valuation (aux_sym_5889 G T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (∀ g, AuxNs297 Λ (aux_decl_181 G T ξ) (aux_sym_360 G T ξ (O.comap G.j) (aux_sym_81 _ σ)) g ↔ AuxNs297 Λ (fun j => Λ.U I.c₀ (R.pt j p.2.1)) O g) ∧
    (AuxStruct26 Λ v v' (aux_sym_5889 G T ξ) (aux_decl_181 G T ξ) (aux_sym_360 G T ξ (O.comap G.j) (aux_sym_81 _ σ)) I.t ↔
      AuxStruct26 Λ v v' p.2.2 (fun j => Λ.U I.c₀ (R.pt j p.2.1)) O I.t) := by
  rw [show (fun j => Λ.U I.c₀ (R.pt j p.2.1)) = _ from (funext₂ h.2.2).symm, show p.2.2 = _ from funext h.2.1]
  exact (aux_sym_734 (G.j.comp (aux_sym_81 (G.K T ξ) σ : G.K T ξ →+* L)) O).imp (· _) fun k =>
    (k (aux_decl_181 G T ξ)).imp_right fun k => k v v' (aux_sym_5889 G T ξ) I.t
end

set_option maxHeartbeats 800000 in
theorem aux_lem_22754 : auxDef_11581 := by
  intro h_step_48560 h_step_33585 h_step_18321 h_step_47218 h_step_1535 h_step_56148 aux_sym_4465 h_step_31777 h_step_18729 h_step_40258 h_step_11731 h_step_7039 h_step_38400 aux_sym_9870 D C ζ aux_sym_9820 m n aux_sym_6827
  classical
  obtain ⟨c1, h_step_33585⟩ := h_step_33585 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨c2, h_step_18321⟩ := h_step_18321 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨aux_sym_10146, h_step_48560⟩ := h_step_48560 D c2 (Fin n)
  obtain ⟨_, h_step_47218⟩ := h_step_47218 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, h_step_1535⟩ := h_step_1535 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, h_step_56148⟩ := h_step_56148 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, aux_sym_4465⟩ := aux_sym_4465 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, h_step_31777⟩ := h_step_31777 D C ζ aux_sym_9820 m n aux_sym_6827
  refine ⟨(c1 + 1) * aux_sym_10146 + 1 + (c1 + 1) + aux_sym_10146, ?_⟩
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD aux_sym_5944 aux_sym_5150 aux_sym_6589 hN
  have aux_sym_5471 := hD.two
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, aux_sym_3377, 𝒮, Γ, hC, s, hs, s1, rfl, aux_sym_9858⟩ := h_step_33585 L I T ξ x S X Z ev N hD ((aux_sym_9569 (by omega)).trans aux_sym_5944)
  replace hC := aux_lem_2223 hC (aux_sym_9569 (Nat.le_add_right c1 1))
  have h_step_27990 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, aux_sym_5201, M, hP, hG⟩ := h_step_48560 g R (Fin m) (X ^ (c1 + 1) : ℕ) (mvpolyOptionDef aux_sym_3377) 𝒮 Γ (by exact_mod_cast aux_sym_5471.trans h_step_27990)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) aux_sym_3377, by simp [mvpolyOptionDef]⟩ hC.aux_sym_5928.1 hC.aux_sym_5928.2.1 hC.aux_sym_5928.2.2.2 hC.aux_sym_5928.2.2.1
    (h_step_18321 L I T ξ S X Z ev N _ aux_sym_3377 g R 𝒮 Γ hD.mod aux_sym_5471 h_step_27990 hC)
  have hL := aux_sym_4465 L I T ξ X _ aux_sym_3377 g R 𝒮 Γ r y k β aux_sym_5201 M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) → I.t → complexDef_152 I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, aux_sym_10624⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := eq_of_complex_lem_1012 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, aux_sym_9078.aux_sym_3096.aux_lem_585 ev (aux_sym_10624 _) (aux_sym_9078.aux_sym_3096.aux_sym_8037 _ aux_sym_10624 Q), hD.mod.aux_sym_4299, e, zero_mul]
    exact (hC.aux_sym_5928.1.mem s hs).1 (by simp [mvpolyComplexDef_27, mvpolyOptionDef, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.aux_sym_4299, e, aux_sym_9078.aux_sym_3096.aux_sym_290])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_step_27990)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ aux_sym_5150 aux_sym_6589 hN' with aux_sym_4595 | ⟨aux_sym_2733, h_step_12163, h_step_46537, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := aux_sym_4595
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨aux_sym_3377, aux_sym_2733, hC.nd.1, hC.nd.2.2.trans (aux_sym_9569 (by omega)), h_step_12163, (aux_sym_9078.aux_sym_6091.le_of_exp_lem_10 aux_sym_5471 h_step_46537).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp aux_sym_9989 aux_sym_10151 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) →
      aux_sym_907 K aux_sym_10146 fun γ : Γ => lam R l (aux_sym_3555 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp aux_sym_9989 i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp aux_sym_9989 i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.aux_sym_4299, a, aux_sym_9078.aux_sym_3096.aux_lem_432 ev (aux_sym_10624 _) (aux_sym_10624 _), hD.mod.aux_sym_4299, hD.mod.aux_sym_4299, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (aux_lem_27303 _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, aux_sym_6996, aux_sym_7398, hO, h_step_12883⟩ := h_step_11731 n r y hP.pos hP.ind
  have uH := h_step_12883.1
  obtain ⟨q₀, hq₀⟩ := aux_sym_9870 _ _ _ _ 𝒮 Γ hC.aux_sym_5928.1 hC.aux_sym_5928.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, aux_sym_1600, hφ, hσ, aux_sym_6489⟩ := h_step_1535 L I T ξ _ aux_sym_3377 g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ aux_sym_6996
  obtain ⟨aux_sym_6025, e1⟩ := hφ s hs
  have eT : (fun j => val aux_sym_6025 (T j)) = fun j => val ev (T j) := funext fun j =>
    (eq_of_complex_lem_1012 (fun j => val aux_sym_6025 (T j)) j).symm.trans (by rw [← e1.1, s1, eq_of_complex_lem_1012])
  haveI := (h_step_47218 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod aux_sym_5471 ok).2.1
  have aux_sym_7136 : aux_sym_9078.aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) (aux_sym_7398.comap G.j) := fun x => by
    have e : G.j (aux_sym_1037 T x) = aux_sym_1037 (fun i => aux_sym_7026 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (aux_sym_1037 T) = aux_sym_1037 fun i => aux_sym_7026 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun aux_sym_1600.1 (finSuccEquiv n i)
        rw [eq_of_complex_lem_1012] at this
        simpa [aux_sym_1037] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(aux_sym_734 (Λ := Λ) (m := m) G.j aux_sym_7398).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (aux_sym_7026 r y u₀, aux_sym_5466 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.aux_sym_5928.1.aux_sym_940 _ γ.2 _ ((hP.aux_sym_1028 i).2 u₀ uH)
  choose σ σa h_step_20168 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), aux_sym_5466 (x * a).1 (β i u₀) = aux_sym_5466 x.1 (aux_sym_5466 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((aux_sym_298.aux_sym_4079 g _).2 a.1 (aux_mem_lem_406 hC ((hP.aux_sym_1028 i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), aux_sym_81 (G.K T ξ) (σ i a) = aux_sym_81 (G.K T ξ) (σ i' b) →
      aux_sym_81 (G.K T ξ) (σ i (x * a)) = aux_sym_81 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [aux_iff_lem_792 G T ξ (h_step_20168 _ _) (h_step_20168 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (aux_eq_lem_15893 hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (aux_eq_lem_15893 hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have h_step_54555 : ∀ i (a : Γ), ∀ h ∈ H, aux_sym_81 (G.K T ξ) (σ i (h * a)) = aux_sym_81 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [aux_iff_lem_792 G T ξ (h_step_20168 _ _) (h_step_20168 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (aux_eq_lem_15893 hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := aux_lem_89 fun ι : G.K T ξ →ₐ[AuxNs187 T] L =>
    ∃ σ : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = aux_sym_81 _ σ
  have hI' : (⋃ i, Set.range fun γ => aux_sym_81 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := aux_sym_6489 s' h1
      obtain rfl : aux_sym_7026 r y u₀ = w := aux_sym_1600.1.trans (by simpa only [aux_sym_9078.aux_sym_3096.eq_of_alg_hom_lem_170] using up.1.symm)
      obtain ⟨β', aux_sym_8407, rfl⟩ := hP.aux_sym_7575 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' aux_sym_8407
      exact ⟨i, ⟨γ, hγ⟩, (aux_iff_lem_792 G T ξ (h_step_20168 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨aux_sym_5369, aux_sym_4354⟩ := h_step_18729 n L T hb (G.K T ξ) _ I₀ aux_sym_7136 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_step_20168 i 1).2.1 I.z
    rw [this]; simpa using x0
  have aux_sym_9286 : ∀ i, aux_sym_7398.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s := fun i h => by
    have aux_sym_5436 := (hL i).1
    obtain ⟨s, -, h2⟩ := h_step_40258 _ r y _ aux_sym_5436 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_step_12883.2.2 _ _ _ _ (of_complex_lem_350 r y).1 aux_sym_5436 (of_complex_lem_350 r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have aux_sym_5532 := fun i (γ : Γ) v' (h : aux_sym_7398.valuation ((β i u₀).2 I.z) < 1) =>
    h_step_31777 L I T ξ _ aux_sym_3377 g R 𝒮 Γ r y (β i) (aux_sym_5201 i) (M i) γ (κ i) u₀ aux_sym_7398 m₀ l Y Λ (aux_sym_3555 l v) v' hC (hP.aux_sym_1028 i) h_step_12883 lp
      (hP.aux_sym_5201 i).2.2 (hP.aux_sym_3790 i false) (hκ i (aux_sym_9286 i h))
  refine ⟨G, aux_sym_6025, aux_sym_7398.comap G.j, { hD with mod := { hD.mod with
      aux_sym_4299 := fun i => by rw [← e1.2.1 i, aux_sym_9858]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    h_step_56148 L I T ξ _ S X Z ev N _ aux_sym_3377 g R 𝒮 Γ m₀ l Y Λ G hD hC aux_sym_10151 ok, aux_sym_7136, fun aux_sym_4070 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := aux_sym_5369 (aux_sym_81 _ s')
    have e : aux_sym_360 G T ξ (aux_sym_7398.comap G.j) (aux_sym_81 _ s') = aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := iff_of_alg_hom_lem_9 I G T ξ (aux_sym_7398.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_iff_of_alg_hom_complex_lem G T ξ aux_sym_7398 (h_step_20168 i γ) 1 1
    rw [e] at a
    exact ((aux_sym_5532 i γ 1 (b.1.1 (a.1.2 h))).1 aux_sym_4070).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := aux_lem_89 fun ι : G.K T ξ →ₐ[AuxNs187 T] L =>
      (aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι).valuation (aux_sym_5889 G T ξ I.z) < 1 ∧
        AuxStruct26 Λ (aux_sym_3555 l v) v' (aux_sym_5889 G T ξ) (aux_decl_181 G T ξ) (aux_sym_360 G T ξ (aux_sym_7398.comap G.j) ι) I.t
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
        · exact h_step_7039 Γ _ (fun γ => aux_sym_81 (G.K T ξ) (σ i γ)) (fun γ => lam R l (aux_sym_3555 l v) v' (κ i) (M i) γ I.t) B K aux_sym_10146 H (eqv i i)
            (h_step_54555 i) (fun a ha => (aux_sym_5532 i a v' h).2
            ((comap_iff_of_alg_hom_complex_lem G T ξ aux_sym_7398 (h_step_20168 i a) (aux_sym_3555 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (aux_sym_9286 i h))
        · have : ((B : Set _) ∩ Set.range fun γ => aux_sym_81 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_iff_of_alg_hom_complex_lem G T ξ aux_sym_7398 (h_step_20168 i a) (aux_sym_3555 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := iff_of_alg_hom_lem_9 I G T ξ (aux_sym_7398.comap G.j) s' (aux_sym_3555 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩

end aux_sym_6671.H.E
