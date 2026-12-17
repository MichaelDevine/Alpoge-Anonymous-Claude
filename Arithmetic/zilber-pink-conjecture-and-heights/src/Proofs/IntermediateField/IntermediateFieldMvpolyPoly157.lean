import Proofs.Matrix.MatrixComplexNormLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq61
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly145
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix63
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly18

set_option autoImplicit false
set_option linter.all false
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
attribute [local irreducible] aux_sym_4729.A
def complexDef_506 {D : AuxStruct54} (C : D.AuxNs171) (ζ : ℂ) (m n : ℕ) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : auxDef_10081 ∧ aux_sym_2361 C ζ ∧ AuxNs6837 C => h.1 D C ζ h.2.1 m n h.2.2
def complexDef_317 {D : AuxStruct54} (C : D.AuxNs171) (ζ : ℂ) (m n : ℕ) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : auxDef_12049 ∧ aux_sym_2361 C ζ ∧ AuxNs6837 C => h.1 D C ζ h.2.1 m n h.2.2
theorem mvpoly_aeval_of_poly_lem {σ : Type} (i : σ) {P : Polynomial ℤ} {R : ℕ} (d : P.natDegree ≤ R) (c : ∀ i, |P.coeff i| ≤ R) :
    aux_sym_4958 (P.aeval (X i : MvPolynomial σ ℤ)) (2 * R) (2 ^ (2 * R)) := fun t ρ r h => by
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le_of_le _ (n := fun _ => R * ρ ^ (2 * R)) fun j m => ?_).trans ?_
  · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast c j) ((pow_le_pow_left₀ (norm_nonneg _) (h i) j).trans
      (pow_le_pow_right₀ r (by have := Finset.mem_range.1 m; omega))) (by positivity) (by positivity)
  · have := @Nat.lt_two_pow_self R
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (R + 1) * R ≤ 2 ^ (2 * R) by rw [two_mul, pow_add]; exact Nat.mul_le_mul this this.le)) (by positivity)
theorem zmod_card_le_lem_19 (n : ℕ) : Nat.card (Bool → aux_sym_5046 n (ZMod 4))ˣ ≤ ((4 ^ n) ^ n) ^ 2 :=
  (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    rw [Nat.card_fun, Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]; simp)
theorem aux_lem_9696 {aux_sym_6930 : ℕ} (aux_sym_6753 : aux_sym_298.auxDef_11976) (ub : aux_sym_298.aux_sym_9017) (c0 : aux_sym_9078.aux_sym_5475.AuxNs195) (aux_sym_741 : aux_sym_298.auxDef_13623) (c2 : aux_sym_298.auxDef_11752) (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (aux_sym_6249 : auxDef_10730)
    (re : aux_sym_9078.aux_sym_6091.auxDef_10561) (aux_sym_2835 : aux_sym_9078.aux_sym_6091.mvpolyPolyRingHomDef_14) (op : aux_sym_9078.aux_sym_6091.auxDef_13882) {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} (aux_sym_7755 : aux_sym_4729.H.aux_sym_3535 aux_sym_6930 C ζ) (m n : ℕ) (aux_sym_8407 : m ≤ aux_sym_6930) (aux_sym_6691 : n ≤ aux_sym_6930) :
    ∃ c ≤ aux_sym_4729.A 14 aux_sym_6930, complexDef_506 C ζ m n c := by
  classical
  have aux_sym_8675 := aux_sym_7755.aux_sym_9322.aux_sym_7269
  have aux_sym_9820 := aux_sym_7755.aux_sym_9820
  have q0 : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have aux_sym_521 := aux_sym_7755.aux_sym_9322.sz.1
  choose 𝓔 aux_sym_5432 aux_sym_10280 using aux_sym_7755.eqn
  obtain ⟨P, aux_sym_918, aux_sym_6279, aux_sym_8100, aux_sym_3199⟩ := aux_sym_7755.aux_sym_7755.2.2.1
  obtain ⟨aux_sym_2847, aux_sym_8297, R⟩ := aux_sym_4729.H.aux_decl_580 (re m aux_sym_6930 aux_sym_8675 aux_sym_8407)
  obtain ⟨c, qc, Eq⟩ := aux_sym_4729.H.aux_decl_580 (aux_sym_2835 n m aux_sym_6930 aux_sym_8675 aux_sym_6691 aux_sym_8407)
  obtain ⟨k, aux_sym_8633, hk⟩ : ∃ k ≤ aux_sym_4729.A 1 aux_sym_6930, ∀ b ≥ k, aux_sym_4958 (P.aeval (.X none : MvPolynomial (Option (Fin (C.r 3))) ℤ)) b (2 ^ b) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, aux_sym_4958 f b (2 ^ b) := ⟨2 * aux_sym_6930, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun b h => ⟨aux_sym_3620.aux_sym_2248 (mvpoly_aeval_of_poly_lem _ aux_sym_6279 aux_sym_8100) h, fun c₀ f m => aux_sym_3620.aux_sym_2248 (aux_sym_5432 c₀ f m) (by omega)⟩⟩
  obtain ⟨ch, hc⟩ := aux_sym_6753 D
  obtain ⟨a₀, ρ, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → aux_sym_5046 D.n (ZMod 4))ˣ = K
  have h_step_27540 : K ≤ aux_sym_4729.A 3 aux_sym_6930 := (eK ▸ Nat.card_eq_fintype_card.ge.trans (zmod_card_le_lem_19 D.n)).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * aux_sym_2847), by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun L _ _ _ I T ξ x S X Z ev N dt aux_sym_5944 => ?_⟩
  clear h_step_27540 aux_sym_8633 qc aux_sym_8297 aux_sym_521 q0 aux_sym_8407 aux_sym_6691 aux_sym_6279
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
      exact Polynomial.mem_rootSet.2 ⟨aux_sym_918, this⟩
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
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.R (aux_le_lem_2790 aux_sym_2988 aux_sym_8601)
attribute [local irreducible] aux_sym_4729.A
theorem aux_lem_28142 {aux_sym_6930 : ℕ} (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (h3 : aux_sym_9078.aux_sym_3096.aux_sym_5587) (f2 : aux_sym_2859.aux_sym_4354) {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} (aux_sym_7755 : aux_sym_4729.H.aux_sym_3535 aux_sym_6930 C ζ) (m n : ℕ) (aux_sym_8407 : m ≤ aux_sym_6930) :
    ∃ c ≤ aux_sym_4729.A 14 aux_sym_6930, complexDef_317 C ζ m n c := by
  have aux_sym_8675 := aux_sym_7755.aux_sym_9322.aux_sym_7269
  have aux_sym_9820 := aux_sym_7755.aux_sym_9820
  obtain ⟨ce, aux_sym_8398, aux_sym_6827⟩ := aux_sym_7755.aux_sym_6827
  obtain ⟨c, qc, hC⟩ : ∃ c : ℝ, ⌈|c| * (C.r 3 + 1)⌉₊ ≤ aux_sym_4729.A 2 aux_sym_6930 ∧ aux_sym_4729.H.auxDef_6905 C c := by
    obtain ⟨b, q, h⟩ := aux_sym_7755.aux_sym_2765
    have : C.r 3 ≤ aux_sym_6930 := le_self_add.trans aux_sym_7755.aux_sym_7755.2.1
    refine ⟨b, (Nat.ceil_le.2 (show _ ≤ ((b * (C.r 3 + 1) : ℕ) : ℝ) by rw [Nat.abs_cast]; norm_cast)).trans ?_, h⟩
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  obtain ⟨e, qq, he⟩ := aux_sym_9078.aux_sym_6091.R.aux_le_lem_5849 m ce (|c| * (C.r 3 + 1))
  refine ⟨e, by
    rw [qq]
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ aux_sym_5412 hX hY aux_sym_8690 W hW p hp ⟨q, a, q0, aux_sym_1323, ha⟩ => ?_⟩
  clear qq qc aux_sym_8398 aux_sym_8407
  obtain ⟨⟨hz, hr⟩, φ, f1, h_step_10618⟩ := aux_sym_8690.aux_sym_8060 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, eq_of_complex_lem_1012]
  have aux_sym_6589 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [aux_sym_9078.aux_sym_3096.aux_lem_585 φ (natCast_mem _ N) (aux_sym_8690.bas.2 i), aux_sym_9078.aux_sym_3096.aux_eq_lem_4, h_step_10618]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, aux_sym_6438⟩ := h3 _ L T aux_sym_5412.basis _ (aux_sym_5412.hs i).1
      have aux_sym_6135 := aux_sym_8601 φ (aux_sym_5412.hs i).aux_sym_6480 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, aux_sym_6589] at aux_sym_6135
      have := aux_sym_9078.AuxNs6879.poly_complex_le_of_mvpoly_lem a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (aux_sym_6438 _ _ (one_le_pow₀ one_le_two) (aux_sym_5412.hs i) k)).1) _ aux_sym_6135
      exact ⟨this.1, this.2.trans (a2 ▸ aux_sym_2988 aux_sym_5412 i)⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_9078.AuxNs6879.finrank_lem_8 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast aux_sym_5412.pos.ne')
  have aux_sym_9236 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (aux_sym_3657 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have aux_sym_7472 : C.AuxStruct101 k x := ⟨hτ, aux_sym_5336, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ aux_sym_9236 _) aux_sym_9820.2, fun c c₁ => by
    have := div_mem (aux_sym_9236 (I.u false c)) (aux_sym_9236 (I.u false c₁))
    rwa [hr c, hr c₁, aux_sym_138, aux_sym_138, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.AuxNs211 k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← aux_sym_138, ← hr c, mul_assoc]
    refine ⟨aux_sym_3657 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have aux_sym_8367 : ∀ x ∈ aux_sym_4464 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [aux_sym_9078.aux_sym_3096.aux_lem_9595 _ hx, aux_sym_9078.aux_sym_3096.aux_lem_9595 _ hx]; rfl
    have aux_sym_8407 := (aux_sym_5412.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [aux_sym_8367 _ (aux_sym_9078.aux_sym_3096.aux_sym_1568 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [aux_sym_8367 _ (aux_sym_5412.hs _).aux_sym_6480, aux_sym_6589] at aux_sym_8407
    have aux_sym_6691 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (aux_sym_8407.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, aux_sym_6544⟩ := he X Y _ W hX hY hW (by simpa using aux_sym_5555)
  refine ⟨(aux_sym_6827 _ k _ aux_sym_7472 ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨aux_sym_5940, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (aux_sym_151 C).model.aux_sym_4076 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (norm_prod_le_of_complex_lem_14 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (aux_sym_6544.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) aux_sym_5940 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((aux_sym_151 C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)
end aux_sym_6671.H.E
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012 aux_lem_89 of_complex_lem_350)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
attribute [local irreducible] aux_sym_4729.A
set_option maxHeartbeats 800000 in
theorem aux_lem_21025 : aux_sym_4729.H.auxDef_11581 := by
  intro aux_sym_6753 ub c0 aux_sym_741 aux_sym_8034 aux_sym_9870 p1 h3 aux_sym_6249 f2 re aux_sym_2835 op h_step_47218 h_step_1535 h_step_56148 aux_sym_4465 h_step_31777 h_step_18729 h_step_40258 h_step_11731 h_step_7039 h_step_38400 h_step_48560 D C ζ aux_sym_6930 m n aux_sym_7755 aux_sym_8407 aux_sym_6691
  classical
  have aux_sym_8675 := aux_sym_7755.aux_sym_9322.aux_sym_7269
  have aux_sym_9820 := aux_sym_7755.aux_sym_9820
  have aux_sym_6827 : AuxNs6837 C := aux_sym_7755.aux_sym_6827.imp fun _ h => h.2
  obtain ⟨c1, aux_sym_1323, h_step_33585⟩ := aux_lem_9696 aux_sym_6753 ub c0 aux_sym_741 aux_sym_8034 p1 aux_sym_6249 re aux_sym_2835 op aux_sym_7755 m n aux_sym_8407 aux_sym_6691
  obtain ⟨c2, aux_sym_1492, h_step_18321⟩ := aux_lem_28142 p1 h3 f2 aux_sym_7755 m n aux_sym_8407
  obtain ⟨aux_sym_10146, aux_sym_4257, h_step_48560⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 214) (h_step_48560 D _ c2 (Fin n) (aux_sym_7755.aux_sym_9322.up (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl)) aux_sym_1492)
  obtain ⟨_, h_step_47218⟩ := h_step_47218 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, h_step_1535⟩ := h_step_1535 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, h_step_56148⟩ := h_step_56148 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, aux_sym_4465⟩ := aux_sym_4465 D C ζ aux_sym_9820 m n aux_sym_6827
  obtain ⟨_, h_step_31777⟩ := h_step_31777 D C ζ aux_sym_9820 m n aux_sym_6827
  refine ⟨(c1 + 1) * aux_sym_10146 + 1 + (c1 + 1) + aux_sym_10146, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, ?_⟩
  clear aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_8407 aux_sym_6691 aux_sym_6753 ub c0 aux_sym_741 aux_sym_8034 p1 h3 aux_sym_6249 f2 re aux_sym_2835 op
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
