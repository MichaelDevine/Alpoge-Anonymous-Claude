import Proofs.MvPolynomial.MvpolyPolyMatrix250
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom7
import Proofs.Matrix.MatrixIdealRingHom12
import Proofs.Matrix.MatrixIdealSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_6650
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 MvPowerSeries
open Lie (AuxNs120)
open Ideal (mem_span_singleton)
def ringHomDef_73 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 23)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => ∀ N, ringHomDef_123 e (4 * N + 1) fun {L a U _} I =>
  (∀ ψ, AuxNs6498.Lift a ψ → IsUnit (aux_decl_814 e.H e.μ ((e.Φ a ψ).map I.x))) ∧ ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' g θ,
    AuxNs120 e.H.L g → ringHomDef_130 N a' κ (z.comp I.x) x' (g * n * I.e.map z) → U.aux_sym_2678 z θ → ∃ y, ∃ k : aux_sym_5046 e.s.N (aux_sym_4504.aux_sym_4890 e.s.m e.W), constantCoeff.comp y = x' ∧ k.map constantCoeff = g ∧
      AuxNs120 e.H.L k ∧ AuxNs6441 e.H e.μ (k * n.map C * I.e.map θ) ∧ aux_sym_6424 a a' (θ.comp I.x) y (k * n.map C * I.e.map θ)
theorem aux_lem_6102 (w : auxDef_6781) (aux_sym_6886 : powerSeriesIdealRingHomDef) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_7331 : subringDef_25) (h : ringHomDef_170) (aux_sym_3549 : ringHomDef_30) (fb : derivationIdealRingHomDef) (cm : ringHomDef_61) (lw : ringHomDef_125) (aux_sym_4233 : idealRingHomDef_8) (nb : ringHomDef_161) (ty : idealDef_53)
    (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (aux_sym_638 : auxDef_7714) : ringHomDef_73 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 (aux_lem_19660 aux_sym_7331) <| aux_lem_13796 h <| aux_lem_13796 aux_sym_3549 <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 fb)) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 cm)) <|
    aux_lem_13796 (aux_lem_19660 (aux_lem_30201 lw)) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 aux_sym_4233)) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 nb)) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 (aux_sym_10933.aux_lem_14530 ty nat aux_sym_7426))) <| aux_lem_13796 aux_sym_638 <|
    of_prime_lem_150 fun D C p _ e _ h3 _ ⟨E₀, aux_sym_638⟩ _ K _ nb _ aux_sym_4233 _ lw _ cm _ fb _ aux_sym_3549 _ h _ aux_sym_7331 N M c a m U φ I l _ => by
  obtain ⟨-, aux_sym_9569, -, h_step_45741, -⟩ := w.2 p e.toLoc
  have ok := ((aux_sym_3549 _ a m).2 _ l).1
  obtain ⟨⟨⟨u, aux_sym_1524⟩, -⟩, aux_sym_7073, aux_sym_5959, G, aux_sym_8144, g2⟩ := I.fr
  refine ⟨fun ψ k => ?_, fun n hn a' m' κ z x' g θ aux_sym_4870 ⟨α, y, o, t⟩ ⟨x1, aux_sym_9368, _⟩ => ?_⟩
  · obtain ⟨v, v1, -, v2⟩ := I.ok.2.2
    exact h _ a m _ _ _ G ψ U.pad I.ok.1.pad.2 k ⟨φ, l, aux_sym_8144⟩ (aux_lem_23276 (aux_sym_8164 e.toAuxStruct242) U.pad.1
      ((fb _ _ _ ok _ _ _ U.pad I.ok.1.pad.2).2 G aux_sym_8144).1 (aux_lem_16016 u aux_sym_7073 (v2 ▸ aux_sym_3805 (aux_lem_29681 _) fun i j q => by_contra fun r =>
        q.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v1.2 i j r).2))) g2))
  subst aux_sym_9368
  obtain ⟨⟨φ', l'⟩, k'⟩ := aux_sym_3549 _ a' m'
  have h_step_33489 := (k' _ l').1
  obtain ⟨⟨ψ, pl, -⟩, aux_sym_4565, pd, -⟩ := aux_sym_6886 p e.s.m e.W e.ringHomDef_149 aux_decl_168 aux_sym_9569 h_step_45741
  replace aux_sym_4565 := aux_sym_4565 ψ pl
  have cc := eq_of_ring_hom_lem_23 aux_sym_6886 aux_decl_168 pl
  obtain ⟨⟨Gc, gc, -⟩, -⟩ := fb _ _ _ I.ok.1 _ ψ θ pd aux_sym_4565
  obtain ⟨⟨aux_sym_10526, ga, -⟩, -⟩ := fb _ _ _ ok _ ψ (θ.comp I.x) pd aux_sym_4565
  obtain ⟨⟨G₀, aux_sym_6713, -⟩, -⟩ := fb _ _ _ h_step_33489 _ e.ringHomDef_149 x' aux_sym_9569 h_step_45741
  have c1 := cm _ _ _ I.ok.1 _ _ _ _ ⊤ I.x I.e⁻¹ G ok (fun i => aux_lem_9328 u (aux_sym_5959 _)) aux_sym_8144 (aux_lem_28022 u g2) ψ θ Gc aux_sym_10526 pd aux_sym_4565 gc ga
  have ae := of_ring_hom_lem_48 (aux_decl_274 ⟨u, aux_sym_1524⟩) θ
  rw [aux_lem_25977 (aux_sym_1904 u)] at c1
  replace c1 := aux_lem_28022 (aux_lem_28887 ae).1.1 c1
  rw [nonsing_inv_nonsing_inv _ (det_lem_27 ae)] at c1
  obtain ⟨G', wn, c2⟩ := (lw _ _ _ ok _ rfl _ U (aux_sym_8840 w _) h_step_45741 _ I _ ψ θ Gc pd aux_sym_4565 gc).2 N (Nat.lt_succ_self _) n hn
  rw [x1] at c2
  replace c2 := aux_lem_2262 c1 c2
  obtain ⟨un, fn⟩ := aux_sym_7331.2.2 N n hn
  have aux_sym_3782 := aux_lem_9223 un (aux_lem_9638 (of_ring_hom_lem_48 ae constantCoeff))
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, aux_sym_7858, ⟨a1, a2, a3⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_decl_638 aux_sym_638 c m m' o t
  obtain rfl : constantCoeff.comp (θ.comp I.x) = x₀ := RingHom.ext fun f => aux_injective_lem_273 _ (DFunLike.congr_fun e1 f)
  obtain rfl : x' = x₁ := RingHom.ext fun f => aux_injective_lem_273 _ (DFunLike.congr_fun e2 f)
  replace aux_sym_7858 : g * (n * (I.e.map θ).map constantCoeff) = _ := (mul_assoc _ _ _).symm.trans (Matrix.map_injective (aux_injective_lem_273 e.toLoc) aux_sym_7858)
  have aux_sym_10146 := aux_lem_2262 (aux_lem_2262 (a3 _ ⟨_, l, aux_lem_18129 ga cc⟩) (aux_lem_21888 (N := N) (ν := ν) hr)) (aux_lem_28022 aux_sym_8407.1 (aux_sym_5404 _ ⟨_, l', aux_sym_6713⟩))
  have fg : AuxNs6441 e.H e.μ g := of_det_lem_7 (aux_sym_3805 fn (aux_decl_667 (aux_decl_667 aux_sym_7073 θ) _)) (aux_sym_5810 aux_sym_9569.1 aux_sym_3782) (by
    obtain ⟨r, rfl⟩ := aux_eq_lem_5265 hr.1
    rw [aux_sym_7858]; exact aux_sym_3805 (aux_lem_100 aux_sym_6691 (aux_sym_1904 aux_sym_8407.1)) (aux_sym_3805 (aux_sym_3805 (aux_lem_29681 _) (aux_lem_29681 _)) a2))
  have aux_sym_10046 : AuxNs4985 e.ringHomDef_149 (G'.map constantCoeff) G₀ g := aux_eq_lem_3120 aux_sym_9569.1 aux_sym_3782 (by
    have := of_ring_hom_lem_214 c2 cc
    rw [Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _] at this
    rw [← aux_sym_7858] at aux_sym_10146
    rw [mul_assoc, aux_sym_10146, mul_assoc, this, Matrix.map_mul, mul_assoc])
  haveI := (aux_sym_8840 w e.toLoc).2.2.1
  obtain ⟨⟨y, k⟩, ⟨aux_sym_5336, aux_sym_5555, ⟨G₁, g₁, aux_sym_4544⟩, Y, t1, t2⟩, -⟩ := aux_sym_4233 _ _ _ h_step_33489 _ _ _ ψ x' G₀ G' g⁻¹ pl inferInstance aux_sym_6713 wn (aux_lem_28887 (aux_decl_274 aux_sym_4870))
    (aux_lem_28022 aux_sym_4870.1 aux_sym_10046)
  have pp := aux_sym_10933.ideal_of_prime_lem_6 aux_decl_168 h3 aux_sym_9569
  have aux_sym_5270 := of_ring_hom_lem_48 aux_sym_5336 constantCoeff
  obtain rfl : x' = constantCoeff.comp y := K.aux_sym_2534 h_step_33489 pp t1.1 t1 (by
    rw [← nonsing_inv_mul_cancel_left _ Y (det_lem_27 aux_sym_5270), t2]; exact aux_sym_3805 (aux_lem_100 (aux_decl_667 aux_sym_5555 _) (det_lem_27 aux_sym_5270)) (aux_lem_100 fg (aux_sym_1904 aux_sym_4870.1)))
  rw [(K.ty _ _ _ h_step_33489 _ _ _ _ _ pp t1.1).1.unique t1 (K.aux_sym_62 h_step_33489 pp _), mul_one] at t2
  refine ⟨y, k⁻¹, rfl, by rw [aux_lem_25977 (det_lem_27 aux_sym_5336), t2, nonsing_inv_nonsing_inv _ (aux_sym_1904 aux_sym_4870.1)], (aux_lem_28887 aux_sym_5336).1,
    aux_sym_3805 (aux_sym_3805 (aux_lem_100 aux_sym_5555 (det_lem_27 aux_sym_5336)) (aux_decl_667 fn _)) (aux_decl_667 aux_sym_7073 _), fun _ _ d => ?_⟩
  rw [mul_assoc]
  exact nb _ _ _ ok _ _ _ _ ⊤ _ _ ψ _ y aux_sym_10526 G₁ _ h_step_33489 pl ga g₁ (aux_lem_2262 c2 (aux_lem_28022 aux_sym_5336.1.1 aux_sym_4544)) d fun r =>
    DFunLike.congr_fun x1 r ▸ aux_sym_6987 (aux_sym_8840 w _) aux_sym_4847 θ pd.2.toIsHausdorff d r)
theorem aux_lem_20189 (w : auxDef_6781) (aux_sym_6886 : powerSeriesIdealRingHomDef) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (e2 : auxDef_13114) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_5086 : aux_sym_7947) (ga : auxDef_7142) (aux_sym_7331 : subringDef_25) (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23)
    (aux_sym_1028 : polyRingHomEvalDef_4) (aux_sym_1323 : auxDef_4943) (aux_sym_1492 : ringHomDef_73) : auxDef_6879 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 (aux_lem_19660 aux_sym_7331) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 (aux_sym_10933.aux_lem_14530 ty nat aux_sym_7426))) <| aux_lem_13796 aux_sym_1028 <| aux_lem_13796 aux_sym_1323 <| aux_lem_13796 aux_sym_1492 <|
    of_prime_lem_150 fun D C p _ e _ h3 _ aux_sym_1492 _ aux_sym_1323 _ aux_sym_1028 _ K _ aux_sym_7331 N M c a m U φ I l nb aux_sym_3558 n hn => by
  obtain ⟨-, aux_sym_9569, -, h_step_45741, -⟩ := w.2 p e.toLoc
  have aux_sym_8840 := aux_sym_8840 w e.toLoc
  have pd := (aux_sym_6886 p e.s.m e.W e.ringHomDef_149 aux_decl_168 aux_sym_9569 h_step_45741).2.2.1
  obtain ⟨a', m', κ, h_step_42506, aux_sym_9054⟩ := aux_sym_1323 N M c a m U φ I l nb aux_sym_3558 n hn
  obtain ⟨hs, aux_sym_1492⟩ := aux_sym_1492 N M c a m U φ I l nb
  obtain ⟨P, p0, aux_sym_1028⟩ := aux_sym_1028 M c a m a' m' N κ
  haveI := (e.fld_1150.phi _ a m).1
  obtain ⟨h, V, π, y, h0, hπ, ga⟩ := ga p _ _ U aux_sym_8840 aux_sym_3558 (P.map I.x) ((Polynomial.map_ne_zero_iff
    (injective_of_ring_hom_lem_12 (of_mvpoly_ring_hom_lem_10 aux_sym_8840 aux_sym_3558 nb.1 a.aux_sym_4369) ⟨a.aux_sym_6746, a.aux_sym_7045⟩ U.pad.1)).2 p0)
  obtain ⟨T, τ, ρ, hτ, -, aux_sym_1940⟩ := aux_lem_17590 aux_sym_8840 aux_sym_10091 aux_sym_4847 (ι := Fin e.s.m ⊕ Fin e.s.N × Fin e.s.N) (fun _ => V) (fun _ => π) (fun _ => hπ) .univ
  obtain ⟨B, _, i, x', aux_sym_8407, aux_sym_6691, -, aux_sym_9087⟩ := aux_sym_10091 p _ a'.R T.S _ aux_decl_168 ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ (aux_sym_3403 a'.aux_sym_4369)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => ρ (.inl j) (Finset.mem_univ _) y) T.pad.1
  obtain ⟨s, ε, V', π', c1, c2⟩ := ring_hom_eq_lem_53 aux_sym_8840 e1 (T.up i aux_sym_8407 aux_sym_6691)
  let 𝒮 := fun (V : aux_sym_1547 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (Γ : aux_sym_5046 e.s.N V.S) => {z : V.S →+* e.W | ∃ θ k, V.aux_sym_2678 z θ ∧ AuxNs120 e.H.L k ∧
    Γ.map θ = k * n.map MvPowerSeries.C * (I.e.map π).map θ ∧ aux_sym_6424 a a' (θ.comp (π.comp I.x)) (θ.comp x') (Γ.map θ) ∧
    ringHomDef_130 N a' κ (z.comp (π.comp I.x)) (z.comp x') (Γ.map z)}
  have fin : ∀ V π x' Γ, aux_sym_10576 U V π → V.aux_sym_9049 → V.aux_sym_10647 (𝒮 V π x' Γ) → ∃ g, AuxStruct242 N a' κ I n V π x' g := fun V π x' Γ hm d u => by
    obtain ⟨z, z0, θ, k, x1, aux_sym_1197, aux_sym_9368, aux_sym_9616, -⟩ := aux_mem_lem_2670 d u
    have st := aux_lem_6850 aux_sym_8840 e2 d z0 x1
    have inj := injective_of_ring_hom_lem_12 st V.pad pd.1
    obtain ⟨Y, hY⟩ := (aux_lem_9223 (of_ring_hom_lem_14 (aux_sym_7331.2.2 N n hn).1 V.j) (aux_lem_9638 (of_ring_hom_lem_48 (aux_decl_274 I.fr.1.1) π))).2.1
    rw [← x1.1, RingHom.coe_comp, ← Matrix.map_map, mul_assoc, ← Matrix.map_mul] at aux_sym_9368
    have e : (Γ * Y).map θ = (p : aux_sym_4504.aux_sym_4890 e.s.m e.W) ^ (2 * (2 * N + 0)) • k := by
      rw [Matrix.map_mul, aux_sym_9368, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul θ),
        Matrix.map_one _ (map_zero θ) (map_one θ), mul_smul_comm, mul_one, map_pow, map_natCast]
    choose g hg using fun i j => aux_lem_2370 st pd.1 _ ((Γ * Y) i j) ⟨_, congrFun₂ e i j⟩
    obtain rfl : (of g).map θ = k := Matrix.ext fun i j => (pd.1.pow _).1 (by
      have := congrFun₂ e i j
      rwa [map_apply, hg, map_mul, map_pow, map_natCast] at this)
    rw [← Matrix.map_mul, ← mul_assoc] at aux_sym_9368
    obtain rfl := Matrix.map_injective inj aux_sym_9368
    refine ⟨of g, m', h_step_42506, hm, aux_lem_11536 (K.aux_sym_1573 _ _ V.pad.2 (Ideal.mem_span_singleton_self _)) inj aux_sym_1197, ⟨nb.pull hm, fun ψ r => ?_⟩,
      u.mono fun z _ ⟨_, _, _, _, _, _, o⟩ => o, fun φ φ' d => ?_⟩
    · rw [RingHom.coe_comp, ← Matrix.map_map, eq_of_ring_hom_lem_158]; exact (hs ψ r).map π
    · obtain ⟨d', k⟩ := aux_eq_lem_11666 aux_sym_8840 aux_sym_4847 θ pd.2.toIsHausdorff aux_sym_5200.aux_decl_266 (fun i l => by
        rw [x1.2.2, map_add, aux_sym_5200.aux_eq_zero_lem_644, zero_add]
        show pderiv i (X l) = _
        simp [pderiv_X, Pi.single_apply, eq_comm]) d
      exact aux_lem_6258 inj k (aux_sym_9616 φ φ' d')
  have hm : ∀ j, aux_sym_10576 U (V' j) ((π' j).comp (i.comp τ)) := fun j => (hτ.comp (T := T.up i aux_sym_8407 aux_sym_6691) ⟨rfl, fun _ => rfl⟩).comp (c2 j).1
  obtain ⟨j, u⟩ := aux_sym_6291 aux_sym_3558 (aux_mem_lem_102 aux_sym_8840 aux_sym_3558 aux_sym_9054 h0) (fun j => (·.comp ((π' j).comp (i.comp τ))) '' 𝒮 (V' j) ((π' j).comp (i.comp τ))
    ((π' j).comp x') (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y)))) fun z z0 ⟨⟨x₀, g, aux_sym_4870, o⟩, aux_sym_2648⟩ => by
    obtain ⟨θ, x1, -⟩ := (e2 p _ _ U aux_sym_8840 z z0).1
    obtain ⟨Y, k, rfl, rfl, aux_sym_1197, aux_sym_3939, fl⟩ := aux_sym_1492 n hn a' m' κ z x₀ g θ aux_sym_4870 o x1
    obtain rfl := x1.2.1
    have e0 : k.map constantCoeff * n * I.e.map (constantCoeff.comp θ) = (k * n.map MvPowerSeries.C * I.e.map θ).map constantCoeff := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _]
      rfl
    rw [e0] at o
    generalize hΓ : k * n.map MvPowerSeries.C * I.e.map θ = Γ at o aux_sym_3939 fl
    obtain ⟨r1, r2⟩ := o.elim fun α o => o.elim fun y o => aux_sym_1028 α y (θ.comp I.x) Y Γ
      (fun j => ⟨_, (congrArg θ (nb.1 j)).trans (x1.2.2 j)⟩) aux_sym_3939 fl o.2
    choose v v1 v2 using fun j => ga _ z0 aux_sym_2648 θ (Sum.elim (fun j => Y (a'.t j)) (fun j : _ × _ => Γ j.1 j.2) j) x1 (by
      rw [Polynomial.eval₂_map]; rcases j with j | j; exacts [r1 j, r2 _ _])
    obtain ⟨θ₁, rfl, t1⟩ := aux_sym_1940 _ θ v pd.2 v1
    obtain ⟨θ₂, ⟨rfl, rfl⟩, -⟩ := aux_sym_9087 _ θ₁ Y pd.2 (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact ((DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inl j))).symm)
    obtain ⟨j, u⟩ := c1 _ (constantCoeff.comp θ₂) aux_sym_9569 aux_sym_8840.2.2.1
    obtain ⟨h_step_11160, rfl⟩ := (c2 j).2.2 _ θ₂ pd.2 (isUnit_iff_constantCoeff.2 u)
    obtain rfl : (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y))).map h_step_11160 = Γ :=
      Matrix.ext fun r s => (DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inr (r, s)))
    exact ⟨j, constantCoeff.comp h_step_11160, ⟨h_step_11160, k, ⟨((hm j).aux_sym_4775 h_step_11160).symm.trans x1.1, rfl, fun r => (hm j).2 r ▸ x1.2.2 r⟩, aux_sym_1197, hΓ.symm, fl, o⟩, rfl⟩
  obtain ⟨g, r⟩ := fin _ _ _ _ (hm j) (c2 j).2.1 (((aux_sym_5086 p _ _ U aux_sym_8840).2 _ _ (hm j)).2.1 _ (c2 j).2.1 u)
  exact ⟨_, _, _, _, _, g, r, (c2 j).2.1⟩)
theorem aux_lem_20801 (w : auxDef_6781) (rel : aux_sym_5566.subringDef_24) (aux_sym_6886 : powerSeriesIdealRingHomDef) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (e2 : auxDef_13114) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_5086 : aux_sym_7947) (ga : auxDef_7142) (ty : idealDef_53) (nat : idealRingHomDef_2)
    (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (aux_sym_4233 : idealRingHomDef_8) (nb : ringHomDef_161) (aux_sym_3549 : ringHomDef_30) (aux_sym_8744 : coprimeDef_27) (cm : ringHomDef_61) (lw : ringHomDef_125) (aux_sym_1028 : polyRingHomEvalDef_4) (aux_sym_638 : auxDef_7714) (aux_sym_6690 : auxDef_3143) : auxDef_6879 :=
  aux_lem_20189 w aux_sym_6886 aux_sym_10091 e1 e2 aux_sym_4847 aux_sym_5086 ga (aux_lem_4660 w rel) ty nat aux_sym_7426 aux_sym_1028 (aux_sym_8144 w (aux_lem_4660 w rel) aux_sym_638 aux_sym_6690 aux_sym_8744)
    (aux_lem_6102 w aux_sym_6886 aux_sym_4847 (aux_lem_4660 w rel) (aux_lem_30100 ty aux_sym_3549) aux_sym_3549 fb cm lw aux_sym_4233 nb ty nat aux_sym_7426 aux_sym_638)
end aux_sym_6671.aux_sym_6390.aux_sym_6650
