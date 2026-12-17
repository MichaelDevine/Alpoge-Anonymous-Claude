import Proofs.Valuation.ValuationMvpolyMatrix7
import Proofs.MvPolynomial.MvpolyPolyComplex27
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly84

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.I (AuxNs2654 aux_sym_7939 aux_lem_18152 aux_mem_lem_80 norm_le_of_ring_hom_complex_lem_18 aux_sym_2988 eventually_filter_of_mvpoly_lem_7 of_mvpoly_lem_49 size mvpoly_aeval_eq_of_complex_lem_8)
open aux_sym_9078.aux_sym_5475 (AuxNs2290 aux_sym_7206)
open aux_sym_9078.aux_sym_3096 (auxDef_10730 aux_lem_585 aux_lem_531 aux_lem_14696 aux_sym_10227 aux_sym_290 aux_sym_8037)

theorem aux_decl_33 {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {ev : aux_sym_4464 T →+* ℂ} (aux_sym_6249 : auxDef_10730) (op : aux_sym_9078.aux_sym_6091.auxDef_13882) (h : AuxNs400 S X Z T ξ ev N) {Q : AuxNs2290 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : aux_sym_4464 T →+* ℂ) k, aux_sym_7206 (Q.P k) (aux_sym_4323 fun i => val φ (T i)) (val φ (ξ k)) = 0) {i} {F : Set ℂ} (hF : F.Finite)
    (hi : ∀ φ : aux_sym_4464 T →+* ℂ, val φ (ξ i) ∈ F) : AuxNs2654 Q ({x | x.2 i = S i} ∩ aux_sym_7939 T ξ) := by
  classical
  have a1 := aux_mem_lem_80 h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (aux_lem_18152 aux_sym_6249 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [aux_sym_4323])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds ((hF.diff (t := {S i})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 h0))))]
      with w ⟨ψ, p1, p2, aux_sym_838⟩
    exact ⟨_, p2, by_contra fun h => aux_sym_838 ⟨hi ψ, h⟩, ψ, funext fun o => by simp [aux_sym_4323, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_le_of_ring_hom_complex_lem_18 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, aux_sym_4323] using norm_le_pi_norm w (finSuccEquiv n l)

theorem aux_sym_5928 (aux_sym_6753 : aux_sym_298.auxDef_11976) (ub : aux_sym_298.aux_sym_9017) (c0 : aux_sym_9078.aux_sym_5475.AuxNs195) (aux_sym_741 : aux_sym_298.auxDef_13623) (c2 : aux_sym_298.auxDef_11752) (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (aux_sym_6249 : auxDef_10730) (eqn : mvpolyFinsetOptionDef_7)
    (re : aux_sym_9078.aux_sym_6091.auxDef_3761) (aux_sym_2835 : aux_sym_9078.aux_sym_6091.auxDef_8563) (op : aux_sym_9078.aux_sym_6091.auxDef_13882) : auxDef_10081 := fun D C ζ aux_sym_9820 m n _ => by
  classical
  choose 𝓔 aux_sym_10280 using eqn D C ζ aux_sym_9820
  obtain ⟨P, aux_sym_918, aux_sym_3199⟩ := aux_sym_9820.1
  obtain ⟨aux_sym_2847, R⟩ := re m
  obtain ⟨c, Eq⟩ := aux_sym_2835 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_filter_of_mvpoly_lem_7 (P.aeval (.X (none : Option (Fin (C.r 3)))))).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_filter_of_mvpoly_lem_7 f))
  obtain ⟨ch, hc⟩ := aux_sym_6753 D
  obtain ⟨a₀, ρ, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → aux_sym_5046 D.n (ZMod 4))ˣ = K
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * aux_sym_2847), fun L _ _ _ I T ξ x S X Z ev N dt aux_sym_5944 => ?_⟩
  have aux_sym_9368 := dt.two
  have aux_sym_1403 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * aux_sym_2847) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := aux_mem_lem_80 dt.mod
  obtain ⟨aux_sym_2778, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self aux_sym_9368).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (aux_sym_9368.trans xl) xl
    (pow_mul X _ aux_sym_2847 ▸ (aux_sym_1403 (by omega)).trans aux_sym_5944) _ (of_mvpoly_lem_49 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le aux_sym_9368 fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      aux_sym_2988 dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have aux_sym_10735 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_step_35026 := fun Y (h : X ^ (c + 1) ≤ Y) => ((aux_sym_4958.X 0).mul aux_sym_1492).mono (aux_sym_10735.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := aux_decl_33 aux_sym_6249 op dt.mod (Q := Q) (fun φ i => aux_sym_4065 φ i _ (by
    simp [aux_lem_585 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ aux_sym_2778 ((e S).trans (dt.loc.1 ▸ aux_sym_3199)))
      rw [aux_sym_10227 φ a1, e, aux_sym_290] at this
      exact aux_sym_918.mem_rootSet.2 this
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939, u4, -⟩ := ub D ch 3 a₀ ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 _ _ _ three_pos (aux_sym_151 C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ aux_sym_7939 T ξ, eval p.1 (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, mvpoly_aeval_eq_of_complex_lem_8, map_mul, aeval_X, e, aux_lem_585 φ (a1 _) (aux_sym_8037 _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← aux_lem_531 φ (a1 _), ← t2 j, aux_lem_585 φ (a1 _) (prod_mem fun _ _ => a1 _), aux_lem_14696 φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, aux_sym_138 (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, aux_sym_8753.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun aux_sym_10939 _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [aux_sym_2832.aux_sym_5475.aux_sym_8103, aux_sym_138, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (aux_sym_4323 fun i => val ev (T i), S) ∈ aux_sym_7939 T ξ := ⟨ev, rfl, fun i => (dt.mod.aux_sym_4299 i).symm⟩
  have p1' : eval (aux_sym_4323 fun i => val ev (T i)) (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 := fun h => aux_sym_1323 (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (h_step_35026 Z ((aux_sym_1403 (by omega)).trans aux_sym_5944)) ((mvpoly_aeval_eq_of_complex_lem_8 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.aux_sym_5807 3 →* aux_sym_5046 D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.aux_sym_5807 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651⟩ := card_le_of_mvpoly_poly_lem_2 c0 aux_sym_741 c2 b U u1 u4 (φ.compLeft Bool).toHomUnits aux_sym_4257 aux_sym_9620
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have aux_sym_5420 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (aux_sym_10280 I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (aux_sym_10280 I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [aux_sym_10227 φ a1, ← funext h2, aux_sym_290, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => aux_sym_5420 _).fun_inv this.1) fun c => aux_sym_5420 _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨aux_sym_273 ⟨_, _, _, _, a₀, ρ, aux_sym_4952, aux_sym_2464, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((aux_eq_lem_4444 γ h j).trans ((aux_sym_298.aux_eq_lem_5262 _ (h j)).trans (aux_sym_6690.1 _ _).1))).trans (ch.bij.2 _ (aux_mem_lem_833 _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (complex_analytic_lem_56 j v)).congr (((aux_sym_298.AuxStruct92.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨aux_sym_1323, size p1 (of_mvpoly_lem_49 (h_step_35026 _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self aux_sym_9368).le) (aux_sym_1403 (Nat.le_add_right _ _))), (p1 _ J _ _ aux_sym_1492).1.trans
        (aux_sym_1403 (by omega))⟩, ⟨aux_sym_8244, aux_sym_10718, fun w => (aux_sym_1654 w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(aux_sym_4651 p h).1.1.trans dt.loc.1, fun j => ?_⟩, (aux_sym_4651 p h).1.2⟩, aux_sym_3922⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self aux_sym_9368).le).trans ((pow_add X m K).ge.trans (aux_sym_1403 (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (aux_sym_8753.le ((aux_sym_4651 p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((aux_sym_4651 p h).2 j).2.symm.trans (congrFun aux_sym_10939 _)) (some c)⟩

end aux_sym_6671.H.E
