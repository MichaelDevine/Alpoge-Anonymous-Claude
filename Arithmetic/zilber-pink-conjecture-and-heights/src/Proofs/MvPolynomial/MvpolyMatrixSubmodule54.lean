import Proofs.MvPolynomial.MvpolyMatrixSubmodule92
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly166
import Proofs.Matrix.MatrixRingHomPrime3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_9049
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_10933 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K Filter Topology
open aux_sym_6671.aux_sym_4504.A hiding aux_sym_6537
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open MvPolynomial (eval aeval)
theorem aux_lem_13241 (ty : idealDef_53) (nat : idealRingHomDef_2) (fb : derivationIdealRingHomDef) (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_7314 : auxDef_6781) (red : aux_sym_4504.auxDef_6625) (aux_sym_3555 : auxDef_12687) (fd : F.auxDef_4529) (aux_sym_10256 : F.aux_sym_3740)
    (rk : AuxStruct23.auxDef_13554) : auxDef_11601 := by
  intro grp rat aux_sym_847 aux_sym_7426 aux_sym_4597 aux_sym_793 _ aux_sym_4186 pos line bal aux_sym_5542 aux_sym_837 D C g s
  obtain ⟨c1, c0, h1⟩ := aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c2, -, h2⟩ := grp D C g s
  obtain ⟨aux_sym_10146, -, h3⟩ := rat D C g s
  obtain ⟨aux_sym_10046, -, h4⟩ := aux_sym_847 D C g s
  obtain ⟨aux_sym_4544, -, h5⟩ := pos D C g s
  obtain ⟨aux_sym_6327, -, aux_sym_10106⟩ := line D C g s
  obtain ⟨aux_sym_6317, -, h7⟩ := bal D C g s
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317, by omega, fun p _ e q l U t Λ P b γ η j ge ad bs pp _ us => ?_⟩
  classical
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, -⟩ := h3 p e q (by omega) P b γ bs
  have aux_sym_10648 := (h4 p e q (by omega)).1
  obtain ⟨-, aux_sym_3398, aux_sym_1079⟩ := h5 p e q (by omega)
  obtain ⟨aux_sym_4565, aux_sym_5381⟩ := aux_lem_2307 E bs
  have aux_sym_1305 := (aux_sym_1079 P 1 aux_sym_4565).1 _ _ _ _ aux_sym_5381
  rw [inv_one, Matrix.one_mul] at aux_sym_1305
  obtain ⟨fl, aux_sym_3558, -⟩ := aux_sym_793 D e.toAuxStruct242 U t P.y Λ P.E ⟨ge, aux_sym_1305, ad⟩
  obtain ⟨i, G, gi, aux_sym_10261⟩ := h7 p e q (by omega) P 1 aux_sym_4565
  obtain ⟨J, aux_sym_6704, rfl⟩ := E.aux_sym_10449.1 ((r1 η j pp.1).2 pp.2.1).1
  have aux_sym_3718 : ∀ n, J ^ n * J⁻¹ ^ n = 1 ∧ auxDef_3608 e.H ⊤ (J ^ n) ∧ auxDef_3608 e.H ⊤ (J⁻¹ ^ n) := fun n =>
    have u := (E.aux_decl_416 (.id _) (pow_mem aux_sym_6704 n)).1
    inv_pow' J n ▸ ⟨mul_nonsing_inv _ (det_lem_27 u), u, aux_lem_28887 u⟩
  have st : ∀ n, 0 < n → AuxStruct23 P (η ^ n) (aux_sym_4323 e J ^ n) := fun n h => by
    induction n, h using Nat.le_induction with
    | base => simpa using pp.1
    | succ n _ ih => rw [pow_succ, pow_succ]; exact ((r1 _ _ ih).1 _ _ pp.1).1
  have : ∀ a b, (p : e.W) ∣ ((J - 1) ^ e.s.N) a b := fun a b => Ideal.mem_span_singleton.1 (E.aux_sym_4537 ▸ fun u => by
    have := pp.2.2 a b
    rw [← map_one (aux_sym_4323 e), ← map_sub, ← map_pow] at this
    exact this.not_ge ((map_one e.v.ν).ge.trans (aux_iff_lem_35.1 ((u.map e.ι).dvd (a := 1)))))
  choose M₀ m0 using this
  choose M₁ m1 using aux_sym_3790 (M := of M₀) (Matrix.ext m0)
  obtain ⟨ε, ε0, h_step_49238, M, hM⟩ : ∃ ε : ℕ → ℕ, (∀ n, 0 < ε n) ∧ StrictMono ε ∧ ∃ M : ℕ → aux_sym_5046 e.s.N e.w.V, ∀ n,
      1 + (p : e.w.V) ^ (n + 2) • M n = (J⁻¹ ^ ε n).map e.ι := ⟨fun n => p ^ (n + 1 + e.s.N * (n + 1 + 1)), fun _ => pow_pos aux_decl_168.pos _,
    fun a b h => Nat.pow_lt_pow_right aux_decl_168.one_lt (by nlinarith), fun n => (-(M₁ (n + 1) * J⁻¹ ^ p ^ (n + 1 + e.s.N * (n + 1 + 1)))).map e.ι,
    fun n => by
      have := (aux_sym_3718 (p ^ (n + 1 + e.s.N * (n + 1 + 1)))).1
      rw [m1, add_mul, one_mul, smul_mul_assoc] at this
      conv_rhs => rw [eq_sub_of_add_eq this]
      exact Matrix.ext fun a b => by simp [one_apply, apply_ite e.ι, sub_eq_add_neg]⟩
  have h_step_34153 := (E.K ⊤).aux_sym_1573 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
  have aux_sym_9307 := L.aux_lem_4423 ge.1
  obtain ⟨N, aux_sym_9054⟩ := (aux_sym_10256 D U P.y aux_sym_9307).1
  obtain ⟨v, aux_sym_2167⟩ := ((aux_sym_10256 D U P.y aux_sym_9307).2.1 N).1 aux_sym_9054
  obtain ⟨c, PP, cp, aux_sym_3555⟩ := aux_sym_3555 D
  have fin := PP.finite_toSet.biUnion fun P' _ => fd D P' c N cp
  have lv : aux_sym_7836.AuxNs34 p 3 := ⟨three_pos, dvd_rfl, K.aux_sym_10146 E.aux_lem_226⟩
  have lc : ∀ {Λ} {Z : aux_sym_3583 e.s.N e.w.V}, AuxNs1402 e.H e.μ Λ Z → AuxNs1402 e.H e.μ Λ (e.w.V.subtype ∘ Z) := fun h i n => h i fun z =>
    n (congrArg Subtype.val z)
  have ln : ∀ {Λ} {Z : aux_sym_3583 e.s.N e.w.V}, AuxNs1402 e.H e.μ Λ Z → auxDef_3608 e.H ⊤ (ex e.H Z) ∧ auxDef_3608 e.H ⊤ (ex e.H (-Z)) ∧ ex e.H Z * ex e.H (-Z) = 1 ∧
      aux_sym_3836 e (ex e.H Z) = ex e.H (e.w.V.subtype ∘ Z) ∧ aux_sym_3836 e (ex e.H (-Z)) = ex e.H (-(e.w.V.subtype ∘ Z)) := fun h =>
    ⟨aux_lem_33302 (h_step_34153.aux_lem_4144 h), aux_lem_33302 (h_step_34153.aux_lem_4144 fun i n => h i (neg_ne_zero.1 n)), mul_eq_one_comm.1 (h_step_34153.aux_eq_lem_14751 h), h_step_34153.aux_eq_lem_8174 _ _, h_step_34153.aux_eq_lem_8174 _ _⟩
  obtain ⟨n, n', lt, Z₀, t₀, z0, t0, H⟩ := aux_sym_105 aux_sym_5542 E.v h_step_34153 Λ G gi M (fun n => (hM n).symm ▸ of_ring_hom_lem_48 (aux_sym_3718 _).2.2 _) fun I => by
    choose R aux_sym_6612 r using rel (C := C) rk i I
    refine ⟨∏ V ∈ fin.toFinset, R V, Finset.prod_ne_zero_iff.2 fun V _ => aux_sym_6612 V, fun n Z ev z d f => ?_⟩
    rw [hM] at f
    have s := st _ (ε0 n)
    have ga := aux_mem_lem_378 s.1
    obtain ⟨d', β, cd, hk, k, aux_sym_5381⟩ : ∃ d β, Nat.Coprime d p ∧ aux_sym_10430 D D d β ∧ aux_sym_4055 p β * η ^ ε n ∈ aux_sym_8795 D p 3 ∧ ∃ P' ∈ PP, D.aux_sym_22 P' c (aux_sym_79 β P.y) := by
      obtain ⟨-, d, α, cd, u, k⟩ := (h2 p e q (by omega)).2.2.1 _ ga
      obtain ⟨γ', g, P', m, r⟩ := aux_sym_3555 _ ((aux_lem_33225 u).2.1.2 _ aux_sym_1305.1)
      exact ⟨1 * d, _, (one_mul d).symm ▸ cd, aux_lem_5129 (aux_lem_11085 g) (aux_lem_33225 u), by
        rw [aux_eq_lem_7517, mul_assoc, ← aux_eq_lem_13502 u]; exact aux_lem_15787 (aux_mem_lem_1566 E.aux_lem_226 (aux_mem_lem_2415 g)) k, P', m, by rw [aux_lem_12298, aux_eq_lem_2869]; exact r⟩
    obtain ⟨n1, aux_sym_6544, aux_sym_1186, -⟩ := L.aux_lem_25332 D D β U P.y (Q.aux_lem_9989 hk) aux_sym_9307
    have am : D.aux_sym_7570 (U.map β.mulVecLin) (aux_sym_79 β P.y) := ⟨n1.1, n1.2.1, aux_lem_7492 β ge.1.2.2⟩
    have h_step_53607 : aux_sym_10258 (P.aux_decl_212 (η ^ ε n)) 1 := by
      obtain ⟨-, ⟨h, m, -, f, mk⟩, -⟩ := bs
      obtain ⟨c, G, x, aux_sym_4542⟩ := E.aux_sym_4542 mk
      obtain ⟨⟨c', x', h', a⟩, b⟩ := E.hk P c _ _ aux_sym_4542.2.1 _ s.1
      obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := b _ _ _ a
      obtain ⟨w, j, G', rfl, aux_sym_7167, h_step_24176⟩ := E.aux_eq_lem_11867 aux_sym_4542 s.1 a
      obtain rfl := (E.aux_sym_4737 a h_step_24176.2.1 aux_sym_2934.aux_sym_169).2
      obtain ⟨h, m', rfl⟩ := E.aux_sym_10449.1 m
      rw [← map_mul] at a aux_sym_3657
      exact ⟨isUnit_one, c', _, (h * j).map e.ι, (of_ring_hom_lem_48 (E.aux_decl_416 (.id _) (mul_mem m' aux_sym_7167)).1 _).1, fun u v o => Subtype.ext (of_det_lem_7 (k := aux_sym_3549 e (aux_sym_4323 e (h * j))) aux_sym_5555
        (det_lem_27 (E.aux_decl_416 (e.K.subtype.comp e.W.subtype) (aux_sym_2467 aux_sym_5336)).1).isRegular (by rw [← aux_sym_3657]; exact aux_decl_667 f e.K.subtype) u v o), by rwa [one_mul]⟩
    have rp' : aux_sym_8586 3 1 (P.aux_decl_212 (η ^ ε n)) (aux_sym_79 β P.y) (P.E * aux_decl_38 β⁻¹) := ⟨aux_mem_lem_2615, aux_sym_4055 p β * (P.a * η ^ ε n), by rwa [bs.1, one_mul], by
      rw [mul_one]; exact aux_sym_5763 _ cd hk⟩
    choose Y hY using d
    have y : AuxNs1402 e.H e.μ Λ ((p : e.w.V) • Y) := fun i n => z i (hY i ▸ mul_ne_zero (pow_ne_zero 2 aux_decl_421) (right_ne_zero_of_mul n))
    have aux_sym_10448 : ∀ {Z : aux_sym_3583 e.s.N e.w.V}, AuxNs1402 e.H e.μ Λ Z → (∀ i, (p : e.w.V) ∣ Z i) → aux_sym_10453 e 1 (e.w.V.subtype ∘ Z) := fun h d =>
      ⟨(pow_three _).trans ((h_step_34153.map e.w.V.subtype).aux_sym_9805 (lc h) (lc h) (lc h)), fun i => (aux_iff_lem_35.1 (d i)).trans_eq (aux_lem_102.trans (pow_one _).symm)⟩
    have aux_sym_4960 := aux_sym_10448 y fun i => dvd_mul_right _ _
    obtain ⟨T, aux_sym_9366⟩ := ((aux_sym_1079 _ 1 h_step_53607).2 _ (aux_sym_10448 z fun i => hY i ▸ (dvd_pow_self _ two_ne_zero).mul_right _)).1
    obtain ⟨y', F', aux_sym_816⟩ := (aux_sym_3398 3 1 _ _ _ lv rp').2.1 T aux_sym_9366.1.1 (let ⟨_, _, _, _, _, _, a, _⟩ := aux_exists_lem_96 aux_sym_9366.1; a.2.1)
    obtain ⟨w, lw⟩ := ((aux_sym_4597 D _ _ _ ((aux_sym_1079 _ 1 h_step_53607).1 _ _ _ _ rp')).2.2.2.2 _ aux_sym_4960.1).1
    obtain ⟨i₀, -, li⟩ := aux_sym_10106 p e q (by omega) 3 1 _ 1 _ _ _ w lv h_step_53607 rp' aux_sym_4960 lw
    choose S s1 s2 using fun a => li 1 (C.θ 3 · a) ⟨(C.base 3 three_pos dvd_rfl).1.aux_sym_5811 a, fun y _ => (Q.aux_le_lem_2832 e.v y a).trans_eq (pow_one _).symm,
      fun _ _ _ _ s h => (congrFun h a).trans (by simp)⟩
    obtain ⟨h_step_44703, v1⟩ := Q.power_series_alg_hom_eq_lem_3 aux_sym_4186 e.toLoc 0
    replace s2 := fun a => s2 a h_step_44703 T y' F' (by
      rwa [show (h_step_44703 .X).1 • e.w.V.subtype ∘ ((p : e.w.V) • Y) = e.w.V.subtype ∘ Z from funext fun i =>
        show (h_step_44703 .X).1 * ((p : e.w.V) * Y i).1 = (Z i).1 by rw [v1, hY, zero_add, pow_one, sq, mul_assoc]; rfl]) aux_sym_816
    have ws : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.aux_sym_179 (U.map β.mulVecLin) 0 := lw.2.mono fun a u => (aux_sym_6544.trans (aux_sym_8219 am)).subset
      ⟨aux_sym_79 β⁻¹ (w a), fl ⟨_, fun i n => lc y i (right_ne_zero_of_mul n), aux_sym_1498.1 ((aux_sym_4597 D _ _ _ (aux_sym_1498.2 u)).2.2.2.1 _ _
        (ex e.H (-(a • e.w.V.subtype ∘ ((p : e.w.V) • Y))) * P.E) (aux_lem_33225 hk) (by
        rw [inv_one, Matrix.one_mul]; exact Matrix.mul_assoc _ _ _))⟩, (aux_lem_12298 _ _ _).symm.trans (by rw [aux_eq_lem_8832 hk, aux_lem_7875])⟩
    have t0 := (s2 i₀).1.2.1
    have aux_sym_3329 := aux_lem_28061 (e := e.toLoc) (Λ := ⊤) (w := fun k => p * ev (.X k)) fun _ _ => trivial
    obtain ⟨t1, t2⟩ := aux_sym_10261 ev (T.aux_sym_53 (aux_sym_4323 e (J⁻¹ ^ ε n))) y' (aux_sym_3549 e (aux_sym_4323 e (J⁻¹ ^ ε n)) * F') ⟨by
      have := (aux_sym_10648 _ _ s.2.2).2.2.2.1 (aux_sym_4323 e (J⁻¹ ^ ε n))
      rw [aux_eq_lem_15775, ← map_pow, ← map_mul, mul_eq_one_comm.1 (aux_sym_3718 _).1, map_one, aux_eq_lem_13736] at this
      exact E.trans (aux_sym_10648 _ _ this).1 ((aux_sym_10648 _ _ aux_sym_9366.1).2.2.2.1 _), by
      have := aux_sym_1498.1 ((aux_sym_4597 D _ _ _ (aux_sym_1498.2 aux_sym_9366.2)).2.1 (aux_sym_3836 e _) (of_ring_hom_lem_48 (aux_lem_31527 (aux_lem_31527 (ln aux_sym_3329).2.1 (of_ring_hom_lem_48 (aux_sym_3718 _).2.2 _)) (ln z).1) _).1 (aux_decl_667 f _))
      have id : aux_sym_3836 e (ex e.H (-aux_sym_240 e.toLoc fun k => p * ev (.X k)) * (J⁻¹ ^ ε n).map e.ι * ex e.H Z) * ex e.H (-(e.w.V.subtype ∘ Z)) =
          ex e.H (-(e.w.V.subtype ∘ aux_sym_240 e.toLoc fun k => p * ev (.X k))) * aux_sym_3549 e (aux_sym_4323 e (J⁻¹ ^ ε n)) := by
        rw [← (ln z).2.2.2.2, ← map_mul, mul_assoc, (ln z).2.2.1, mul_one, map_mul, (ln aux_sym_3329).2.2.2.2]
        rfl
      rw [inv_one, Matrix.one_mul] at this
      rw [inv_one, Matrix.one_mul, show (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1 : aux_sym_3583 e.s.N ℂ) = _ from
        aux_eq_lem_6075 (e := e.toLoc) (lc aux_sym_3329) fun k => congrArg Subtype.val (aux_eq_lem_2991 (w := fun k => p * ev (.X k)) k).symm]
      exact ⟨this.1, (congrArg (AuxNs6498.Frame e.s T.y) ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * T.E) id).trans
        (Matrix.mul_assoc _ _ _)))).mp this.2⟩⟩ ⟨aux_mem_lem_2615, aux_sym_816.2.imp fun a u => ⟨u.1, aux_lem_30535 u.2 _⟩⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (fin.mem_toFinset.2 (aux_sym_5381.elim fun P' u => Set.mem_biUnion u.1 ⟨den E.aux_lem_226 aux_sym_2167 hk cd ga k fun a m => ?_, _, u.2, n1⟩))
      ((congrArg (eval · _) (funext fun j => (t2 _).symm)).trans (r _ _ am (aux_sym_1186.trans (aux_sym_3558.symm.trans (Nat.card_congr ?_))) _ t1 fun F m s s0 => ?_))
    · induction ε n with
      | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span ⟨a, m, rfl⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact Submodule.span_le (p := (Submodule.span (aux_sym_1633 p) (aux_sym_10311 p '' (U : Set (aux_sym_3583 D.n ℚ)))).comap η.mulVecLin).2
          (Set.forall_mem_image.2 fun a m => us a m) ih
    · exact ((e.s.low.subtypeEquiv (q := fun a => e.H.wt a.1 ∈ Λ) fun _ => Iff.rfl).trans ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (e.H.wt · ∈ Λ)).trans (Equiv.subtypeEquivRight fun _ => and_congr_left' (aux_iff_lem_952 (e := e.toLoc)).symm))).symm
    have := Q.rel h_step_44703 s1 (.X i₀ * aeval (fun a => .C (s * C.θ 3 y' i₀) * .X a) F) (ws.mono fun a u => by
      rw [map_mul, MvPolynomial.eval_X, aux_sym_5536]
      by_cases z : C.θ 3 (w a) i₀ = 0
      · simp [z]
      · exact mul_eq_zero_of_right _ (m _ ⟨_, div_ne_zero (mul_ne_zero s0 t0) z, w a, u, fun b => by simp; ring⟩))
    simp only [← fun a => (s2 a).2] at this
    rw [map_mul, MvPolynomial.eval_X, aux_sym_5536, pow_one, div_self t0, one_mul] at this
    refine (congrArg (eval · F) (funext fun a => ?_)).trans this
    simp [mul_assoc, mul_div_cancel₀ _ t0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (h_step_49238 lt)
  have aux_sym_8398 : e.C (aux_sym_4323 e J) ^ (m + 1) = aux_sym_3836 e ((J ^ (m + 1)).map e.ι) := (map_pow ((aux_sym_3549 e).comp (aux_sym_4323 e)) J _).symm
  refine ⟨m + 1, m.succ_pos, aux_sym_837 e.toAuxStruct242 Λ _ _ (aux_sym_8398 ▸ (of_ring_hom_lem_48 (of_ring_hom_lem_48 (aux_sym_3718 _).2.1 _) _).1) (fun _ => id) fun P h => aux_lem_168 z0 t0 P fun Z z d => ?_⟩
  obtain ⟨Z', W, z', w, f, f'⟩ := H Z z d
  rw [hM] at f f'
  have u := det_lem_27 (aux_lem_31527 (aux_lem_31527 (ln w).2.1 (of_ring_hom_lem_48 (aux_sym_3718 (ε n')).2.2 e.ι)) (ln z').1)
  refine h _ ⟨lc z, _, lc z', ?_⟩
  rw [aux_sym_8398, ← (ln z).2.2.2.1, ← (ln z').2.2.2.2, ← map_mul, ← map_mul, ← nonsing_inv_mul_cancel_left _ (_ * _) u]
  refine aux_decl_667 (aux_sym_3805 (aux_lem_100 f' u) ?_) _
  rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex _ Z'), (ln z').2.2.1, mul_one, mul_assoc (ex _ _), ← Matrix.map_mul, hm, add_assoc, pow_add,
    mul_assoc (J⁻¹ ^ _), mul_eq_one_comm.1 (aux_sym_3718 _).1, mul_one]
end aux_sym_6671.aux_sym_5162.aux_sym_9049
