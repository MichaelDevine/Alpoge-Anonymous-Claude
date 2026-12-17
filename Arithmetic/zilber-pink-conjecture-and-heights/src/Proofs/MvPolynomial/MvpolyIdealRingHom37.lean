import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe25
import Proofs.Matrix.MatrixDetSubgroupNeZero3
import Proofs.MvPolynomial.MvpolyPolyComplex28
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6211.AuxNs2388
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial aux_sym_4729.aux_sym_6412
open AuxNs6332 (aux_sym_10149)
open K (aux_sym_2733 aux_sym_7622 aux_sym_10768 aux_sym_10488 aux_sym_5)

theorem aux_lem_17312 (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_6886 : AuxStruct23.auxDef_11677) (aux_sym_407 : K.auxDef_9569) (fl : K.auxDef_9620) (aux_sym_1298 : K.ringHomComplexNormDef) : complexDef_479 := fun b B => by
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := fl _ {z | aux_sym_1701 ((aux_sym_10768 B).aux_sym_326 14) z} ((aux_sym_10768 B).aux_sym_8675 14) fun _ h => h
  refine ⟨ζ, fun D Γ le w ι _ Z r e aux_sym_5270 l ⟨aux_sym_4243, sep, ⟨S, s1, s2⟩, aux_sym_7769⟩ reg => ?_⟩
  have aux_sym_1009 := fun G : MvPolynomial (Fin r) ℂ => aux_sym_1009 (c := (aux_sym_10768 B).aux_sym_326 15) (G := G) aux_sym_1298 a3 (aux_sym_5 (aux_sym_10768 B) _ 20) (aux_sym_5 (aux_sym_10768 B) _ 20)
  have : aux_sym_2733 (aux_sym_10768 B) (Fintype.card ι) 0 := ⟨((Fintype.card_congr e).symm.trans (Fintype.card_fin r)).trans_le (le_of_add_le_right l)⟩
  have d' : aux_sym_7604 ((aux_sym_10768 B).aux_sym_326 5) fun p : Unit × (ι → ℂ) => p.2 ∈ aux_sym_10149 D.X Z :=
    (((aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) aux_sym_7769).comp (Unit × (ι → ℂ)) (·.2) _).up (by decide)).h
  have I : vanishingIdeal ℂ (aux_sym_10149 D.X Z) = Ideal.span {f ∈ vanishingIdeal ℂ (aux_sym_10149 D.X Z) | AuxNs30 ((aux_sym_10768 B).aux_sym_326 14) f} :=
    ((aux_sym_407 Unit ι _ _ () ((aux_sym_10768 B).aux_sym_8675 5) (aux_sym_5 (aux_sym_10768 B) _ 5) (aux_sym_5 (aux_sym_10768 B) _ 5) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  obtain ⟨d, d0, aux_sym_3501, up, aux_sym_9054⟩ := AuxStruct23.aux_sym_6412.aux_sym_7086 lv fr ho le
  choose θ f1 f2 using fun s => aux_sym_9054 _ _ (aux_sym_4243 (e s)).1 (aux_sym_4243 (e s)).2.1 (aux_sym_4243 (e s)).2.2
  have res : ∀ y (t : ℂ), (t • Z y ∘ e) ∘ e.symm = t • Z y := fun y t => funext fun i => congrArg (t * Z y ·) (e.apply_symm_apply i)
  have aux_sym_6643 := fun y F h => pow_ne_zero w (d0 y F h)
  have aux_sym_2616 : ∀ y F, AuxNs564 D.L D.y₀ y F → (θ · F) = (d F ^ w)⁻¹ • Z y ∘ e := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ aux_decl_194 D.L D.y₀ θ W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Z y ∘ e := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (aux_sym_6643 y F h)), by rw [mul_smul, ← aux_sym_2616 y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (aux_sym_3501 y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (aux_sym_6643 y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (aux_sym_6643 y F h)]; rfl⟩⟩
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p ∈ S, (t • Z y ∘ e) (e.symm p) ≠ 0 := fun y u t t0 => (s1 y u).imp fun p h =>
    ⟨h.1, (congrFun (res y t) p).trans_ne (mul_ne_zero t0 h.2)⟩
  choose H h1 h2 using fun s => aux_sym_1009 (X s) (AuxNs924.aux_sym_10128 (aux_sym_4729.K.P.aux_sym_105 ((aux_sym_10768 B).aux_sym_8675 14)) s)
  have aux_sym_3452 := AuxNs924.aux_le_lem_2368 20 b
  refine ⟨θ, ⟨(le_of_add_le_right l).trans aux_sym_3452, ⟨w, aux_sym_5270, (le_of_add_le_left l).trans aux_sym_3452, f1, fun j f hf x hx => ?_⟩, fun h => ?_,
    fun J a J' a' h => ?_, aux_sym_8209 (AuxNs924.aux_sym_8505 a1 ((aux_sym_10768 B).up (i := 15) (j := 20))),
    {H | aux_sym_1601 (A 20 b) H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ (t • Z y ∘ e)) H = 0}, (H ∘ e.symm) '' S, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun y u => Set.ext fun x => (cn _ x).trans
      ⟨fun ⟨y, a, _, k⟩ => ⟨y, a, k⟩, fun ⟨y, a, k⟩ => ⟨y, a, a.symm ▸ u, k⟩⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨i, P, Q, p, q, n, h⟩ := reg j φ ((aux_sym_6886 D _ le).1 ⟨_, a⟩) a.2.1 y u
    refine ⟨i, rename e.symm P, rename e.symm Q, p.rename_isHomogeneous, q.rename_isHomogeneous, ?_, fun J F hF => ?_⟩
    · rw [eval_rename, res, aux_sym_2832.aux_lem_5346 q]
      exact mul_ne_zero (pow_ne_zero _ t0) n
    have v := aux_sym_6643 J F hF
    rw [aux_sym_2616 J F hF, eval_rename, eval_rename, res, aux_sym_2832.aux_lem_5346 p, aux_sym_2832.aux_lem_5346 q, ← h J hF.1, ← c J F hF, pow_mul, pow_add, inv_pow _ j]
    generalize d F ^ w = z at v ⊢
    field_simp
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, -, n⟩ := nz y u t t0
    exact n (congrFun e0 _).symm
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    exact sep J a J' a' ⟨t, t0, (one_smul ℂ _).symm.trans ((res J' 1).symm.trans ((congrArg (· ∘ e.symm) e1).trans (res J t)))⟩
  · rintro _ (h | ⟨i, -, rfl⟩)
    exacts [h.1, h1 _]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, n.1, rfl⟩, (h2 _ _).not.2 ((eval_X _).trans_ne n.2)⟩⟩
  · rintro ⟨h, _, ⟨p, m, rfl⟩, n⟩
    have g : vanishingIdeal ℂ (aux_sym_10149 D.X Z) ≤ RingHom.ker (eval (x ∘ e.symm)) := I.trans_le (Ideal.span_le.2 fun f v =>
      let ⟨H, s, k⟩ := aux_sym_1009 _ (AuxNs924.of_mvpoly_lem_49 e.symm.injective v.2)
      (eval_rename _ _ _).symm.trans ((k x).1 (h H ⟨s, fun y u t t0 => (k _).2 (by
        rw [eval_rename, res]; exact v.1 _ ⟨y, u, t, t0, rfl⟩)⟩)))
    obtain ⟨y, u, t, t0, k⟩ := s2 (x ∘ e.symm) ⟨p, m, (eval_X (f := x) (e.symm p)).symm.trans_ne ((h2 (e.symm p) x).not.1 n)⟩ fun i P q z => g (by
      rintro _ ⟨y, u, t, -, rfl⟩
      exact (aux_sym_2832.aux_lem_5346 q t _).trans (mul_eq_zero_of_right _ (z y u)))
    exact ⟨y, u, u, t, t0, funext fun s => (congrArg x (e.symm_apply_apply s)).symm.trans (congrFun k (e s))⟩

theorem aux_sym_23 : AuxNs4361 := by
  classical
  rintro n L J r θ Λ R ζ Γ V ⟨-, ⟨k, aux_sym_5270, -, -, h⟩, -⟩ le ⟨T, t, e⟩
  obtain ⟨𝒢, g⟩ : (vanishingIdeal ℂ (aux_decl_194 L J θ V)).FG := IsNoetherian.noetherian _
  obtain ⟨d, K, aux_sym_5336, aux_sym_5555⟩ := AuxNs6332.IntermediateFieldMvpolyNs32.mem_of_complex_finset_lem_2 (insert ζ (𝒢.biUnion coeffs))
  refine ⟨𝒢.sup totalDegree, d, K, aux_sym_5336, aux_sym_5555 _ (Finset.mem_insert_self _ _), 𝒢, fun G m =>
    ⟨Nat.cast_le.2 (Finset.le_sup (f := totalDegree) m), fun ν => ?_⟩, Set.ext fun y => ⟨fun w => ⟨(e.subset w).1, ?_⟩,
      fun w => e.superset ⟨w.1, fun f m B u => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact aux_sym_5555 _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩))
  · rintro G m x ⟨_, rfl, v⟩
    exact g.le (Ideal.subset_span m) x ⟨_, w, v⟩
  obtain ⟨j, a⟩ := t f m
  obtain ⟨C, c⟩ := a.bdd
  have x : (θ · B) = fun i => 1 * θ i B := funext fun _ => (one_mul _).symm
  obtain ⟨i, P, Q, p, -, z, q⟩ := h j (f ^ k) ⟨a.holo.pow k, fun J B u g d => by
      rw [pow_mul']; exact (mul_pow _ _ _).symm.trans (congrArg (· ^ k) (a.wt J B u g d)), fun γ v J B u => congrArg (· ^ k) (a.inv γ (le v) J B u),
    C ^ k, fun J B u => by
      rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (c J B u) k⟩ (θ · B) ⟨y, w.1, B, u, 1, one_ne_zero, x⟩
  have : P ∈ RingHom.ker (eval (θ · B)) := (g.ge.trans (Ideal.span_le.2 fun G m => w.2 G m _ ⟨y, rfl, B, u, 1, one_ne_zero, x⟩)) (by
    rintro _ ⟨y', v, B', u', s, -, rfl⟩
    refine (aux_sym_2832.aux_lem_5346 p s (θ · B')).trans (mul_eq_zero_of_right _ ?_)
    rw [← q y' B' u', Pi.pow_apply, (e.subset v).2 f m B' u', zero_pow aux_sym_5270.ne', zero_mul])
  exact pow_eq_zero_iff aux_sym_5270.ne' |>.1 ((mul_eq_zero.1 ((q y B u).trans this)).resolve_right z)
end aux_sym_4729.AuxNs6211.AuxNs2388
