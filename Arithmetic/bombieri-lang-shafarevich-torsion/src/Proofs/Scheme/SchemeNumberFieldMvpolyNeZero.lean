import Proofs.NumberField.NumberFieldFinrankRingHom
import Proofs.General.AuxLemmas578
import Proofs.Matrix.MatrixLinearMapComplex19
import Proofs.Computability.Computable18
import Proofs.NumberField.NumberFieldMatrixLinearMapInjective
import Proofs.NumberField.NumberFieldMatrixDetNeZero3

namespace AuxNs4304

open SchemeGaloisNs AuxNs2092.K MvPolynomial CategoryTheory AlgebraicGeometry Matrix NumberField

open private AuxNs5872.exists_of_matrix_complex_lem from Proofs.NumberField.NumberFieldMatrixDetNeZero3 in
theorem AuxNs4899.aux_lem_31044 {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e g} (F : AuxNs4899 A e g) {χ}
    (hχ : AuxNs947 χ) : ∃ E k, k ≠ 0 ∧ AuxNs1974 F.complex E k ∧ ∀ s, AuxNs3118 (F.law s) (χ s) E E := by
  obtain rfl := F.dim_eq
  have x : AuxNs372.RingHomComplexDerivStruct (X := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) F.parameter F.exp := ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
  obtain ⟨H, pos, int⟩ := aux_sym_2950.T.aux_sym_2536 x (AuxNs372.aux_lem_14224 _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := AuxNs5872.exists_of_matrix_complex_lem F.fld_501 pos fun a b => int _ (mem a) _ (mem b)
  exact (aux_lem_27006 K A e _ F χ hχ E 0 hE).aux_lem_31044

theorem aux_lem_15236 : numberFieldRingHomAlgHomDef_8 := by
  refine ⟨fun g hg => ⟨16 * aux_sym_5756 g, hg, by omega, dvd_mul_right _ _⟩, fun K _ A e => ?_⟩
  obtain ⟨⟨χ, hχ⟩, h⟩ := aux_lem_23764 K
  obtain ⟨F⟩ := (h A e).1
  obtain ⟨D, k, k₀, hD, inv⟩ := F.aux_lem_31044 hχ
  exact ⟨k, fun N => aux_lem_27732 K A e _ F χ D k N hχ hD k₀ inv⟩

variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {e : aux_sym_4014 →+* ℂ} {g k N m : ℕ}

private theorem aux_eq_lem_195 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : K →+* R} {i' : K →+* R'}
    {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''} (w : ψ'.comp ψ = χ) (h : ψ.comp i = i')
    (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : aux_sym_3628 A i) :
    aux_sym_3628.map A ψ' h' (aux_sym_3628.map A ψ h P) = aux_sym_3628.map A χ h'' P := aux_sym_4240.aux_sym_4831.eq_of_ring_hom_lem_227 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) w h h' h'' P

private theorem aux_eq_lem_220 (P : aux_sym_3628 A σ) : aux_sym_3628.map A (RingHom.id ℂ) σ.id_comp P = P := aux_sym_3628.ext (by
  change schemeRingHomDef_27 (RingHom.id ℂ) ≫ P.aux_decl_92 = _
  simp [schemeRingHomDef_27])

private theorem AuxNs1145.eval_of_mvpoly_ring_hom_lem (X : AuxNs1145 A σ g k N m) {τ : ℂ →+* ℂ} {h : τ.comp σ = σ} {x x'}
    (move : aux_sym_3628.map A τ h (X.AuxNs334 x) = X.AuxNs334 x') {Q : MvPolynomial (Fin m) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    eval (X.form · x') (map τ Q) = 0 ↔ eval (X.form · x) Q = 0 := by
  obtain ⟨κ, aux_sym_6518, q⟩ := (X.iff_of_ring_hom_complex_lem_7 τ h (P := X.AuxNs334 x) (X.aux_sym_9165 x) x').1 move
  rw [q, eval_eq_lem_43 (hQ.map τ), mul_eq_zero_iff_left (pow_ne_zero n aux_sym_6518), ← map_eval, map_eq_zero]

open private le_of_scheme_mvpoly_lem from Proofs.Scheme.SchemeIntermediateFieldNumberFieldMem in
private theorem AuxNs1145.of_number_field_ring_hom_lem_15 [NumberField K] (X : AuxNs1145 A (e.comp (algebraMap K aux_sym_4014)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {P : aux_sym_3628 A (RingHom.id K)} (off : ringHomAlgHomDef_65 P) : ringHomDef_20 P := by
  intro O h_step_47882
  obtain ⟨a, ha⟩ := X.aux_surjective_lem_79 (aux_sym_3628.map A _ (RingHom.comp_id _) P)
  let c := X.aux_sym_10633
  refine (le_of_scheme_mvpoly_lem ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (u := fun x => (X.AuxNs334 x).hom)
    X.aux_surjective_lem_79 X.aux_sym_9165 (z := (· • a)) (fun Q n hQ zero w => by_contra fun ne => ?_) h_step_47882).imp fun j hj => ?_
  swap
  · rw [map_nsmul, ha, ← map_nsmul] at hj
    exact fun x _ => Subsingleton.elim (schemeRingHomDef_27 (e.comp (algebraMap K aux_sym_4014)) default) x ▸
      hj (Set.mem_univ (default : Spec (.of ℂ)))
  have n₀ : n ≠ 0 := by
    rintro rfl
    have e (x) : eval x Q = eval 0 Q := by simpa using (eval_eq_lem_43 hQ 0 x).symm
    exact ne ((e _).trans ((e _).symm.trans (zero 0)))
  let S := (fun Q x => eval (X.form · x) Q) '' {Q | Q.IsHomogeneous n ∧ ∀ j : ℕ, eval (X.form · (j • a)) Q = 0}
  have fix (τ : ℂ →+* ℂ) (h) : aux_sym_3628.map A τ h (X.AuxNs334 a) = X.AuxNs334 a := by
    rw [ha]
    exact aux_eq_lem_195 h _ _ _ P
  have key {τ : ℂ →+* ℂ} {h x x'} (move : aux_sym_3628.map A τ h (X.AuxNs334 x) = X.AuxNs334 x') (z : ∀ F ∈ S, F x' = 0) :
      ∀ F ∈ S, F x = 0 := by
    rintro _ ⟨G, ⟨hG, G₀⟩, rfl⟩
    exact (X.eval_of_mvpoly_ring_hom_lem move hG).1 (z _ ⟨_, ⟨hG.map τ, fun j => (X.eval_of_mvpoly_ring_hom_lem (h := h)
      (by rw [map_nsmul, map_nsmul, fix]) hG).2 (G₀ j)⟩, rfl⟩)
  have k₀ := X.ne_zero
  have aux_sym_5944 (x) : X.AuxNs334 x ∈ X.AuxNs334 '' {x | ∀ F ∈ S, F x = 0} ↔ ∀ F ∈ S, F x = 0 :=
    ⟨fun ⟨_, z, q⟩ => key ((aux_eq_lem_220 _).trans q.symm) z, fun z => ⟨x, z, rfl⟩⟩
  obtain ⟨p, δ, hp, p₁, δ₀, aux_sym_1762, ⟨x, hx⟩, aux_sym_940⟩ := linear_map_iff_of_matrix_complex_lem X.aux_sym_5808 (even_two_mul k)
    (by positivity) (S := S) (q := n * N ^ 2) (by
      rintro _ ⟨G, hG, rfl⟩
      exact AuxNs6166.eval_lem_4 X.aux_lem_157 hG.1) (by positivity) ⟨_, ⟨Q, ⟨hQ, zero⟩, rfl⟩, Function.ne_iff.2 ⟨w, ne⟩⟩
    (a := a) (by
      rintro _ ⟨G, hG, rfl⟩
      exact hG.2) X.aux_surjective_lem_79 (fun l => by
      rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, X.aux_eq_zero_lem_1691, smul_zero]) aux_sym_5944
  obtain ⟨B, φ, sub, lt, mem⟩ := X.lt_of_number_field_linear_map_lem N₀ hN hp p₁ δ₀ aux_sym_1762 fun τ h => by
    have h' : (τ.symm : ℂ →+* ℂ).comp _ = _ := RingHom.ext fun z => τ.symm_apply_eq.2 (RingHom.congr_fun h z).symm
    have left (y) := (aux_eq_lem_195 (A := A) τ.symm_comp h h' _ y).trans (aux_eq_lem_220 y)
    refine aux_sym_940 ((aux_sym_3628.map A _ h).toAddEquiv (aux_sym_3628.map A _ h') (AddMonoidHom.ext left) (AddMonoidHom.ext fun y =>
      (aux_eq_lem_195 τ.comp_symm h' h _ y).trans (aux_eq_lem_220 y))) (fix _ h) fun y => ?_
    obtain ⟨y, rfl⟩ := X.aux_surjective_lem_79 y
    obtain ⟨y', q⟩ := X.aux_surjective_lem_79 (aux_sym_3628.map A _ h (X.AuxNs334 y))
    rw [AddMonoidHom.toAddEquiv_apply, ← q, aux_sym_5944, aux_sym_5944]
    exact ⟨key q.symm, key ((congrArg (aux_sym_3628.map A _ h') q).trans (left _))⟩
  exact off B φ δ sub (lt.trans_eq X.dim_eq.symm) δ₀ (mem _ x (by rw [aux_eq_lem_195 rfl _ _ (RingHom.comp_id _), map_nsmul, ← ha, hx]))

theorem aux_lem_9579 : numberFieldRingHomDef_5 := by
  intro K _ A P
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  refine ⟨fun off => ?_, fun simple infinite B φ n sub lt n₀ ⟨Q, hQ⟩ => ?_⟩
  · obtain ⟨k, h⟩ := aux_lem_15236.2 K A e
    obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
    exact X.of_number_field_ring_hom_lem_15 (by decide) (by decide) off
  obtain ⟨U, t, u, hu⟩ := of_ring_hom_complex_lem_76 B (e.comp (algebraMap K aux_sym_4014))
  have : IsEmpty (Fin (dim B)) := simple B φ sub lt ▸ inferInstance
  obtain rfl : Q = 0 := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 B) e rfl (hu.surj.subsingleton.elim _ _)
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n₀.bot_lt, AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A)
    (algebraMap K aux_sym_4014) rfl (hQ.symm.trans ((map_zero φ).trans (map_zero _).symm))⟩)

open AuxNs237 in
theorem alg_hom_exists_of_number_field_finrank_lem {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : AuxNs2565.AuxNs2475 e C) {b n : ℕ} [NumberField K]
    (deg : Module.finrank ℚ K ≤ min b n) (aux_sym_8326 : (discr K).natAbs ≤ n) (good : auxDef_3244 b n A) (i : aux_sym_4014 →+* ℂ)
    (N₀ : N ≠ 0) (hN : 16 ∣ N) : ∃ m, Nonempty (AuxNs1145 A (i.comp (algebraMap K aux_sym_4014)) (dim A)
      (auxDef_9525 b (auxDef_5756 b n (auxDef_1357 e C b))).factorial N m) := by
  obtain ⟨⟨χ, hχ⟩, frames⟩ := aux_lem_23764 K
  obtain ⟨F⟩ := (frames A i).1
  obtain ⟨E, hE, inv⟩ := (aux_lem_4666 e C h b n _ le_rfl).aux_sym_7840 K A i _ F (le_min_iff.1 deg).1 good.1
    ⟨(le_min_iff.1 deg).2, aux_sym_8326⟩ good.2 χ hχ
  exact aux_lem_27732 K A i _ F χ E _ N hχ hE (Nat.factorial_ne_zero _) inv N₀ hN

end AuxNs4304
