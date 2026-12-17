import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs
import Proofs.IntermediateField.IntermediateFieldMod5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq8
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyIff2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixMem
import Proofs.Galois.GaloisIntermediateFieldPlaceNeZero
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2504.N.K
open MvPolynomial IntermediateField Set Function Submodule aux_sym_10583 Filter
noncomputable section
variable {Ω R σ : Type} [Field Ω] [Field R] [Algebra Ω R]
section
variable [Fintype σ] {x : σ → R} {O : ValuationSubring R}
theorem aux_iff_lem_1021 (O : ValuationSubring R) {a b : R} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
theorem aux_le_lem_2220 (i : σ) : O.valuation (x i) ≤ aux_sym_9734 O x := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem aux_le_lem_5155 {c} (h : ∀ i, O.valuation (x i) ≤ c) : aux_sym_9734 O x ≤ c := Finset.sup_le fun i _ => h i
theorem aux_lem_351 (o : Over Ω O) {n : ℕ} {g : R} (h : g ∈ span Ω (range x) ^ n) : O.valuation g ≤ aux_sym_9734 O x ^ n := by
  have c := fun r => (O.valuation_le_one_iff _).2 (o r)
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (c r).trans_eq (pow_zero _).symm
  | add _ _ _ _ _ u v => exact O.valuation.map_add_le u v
  | mem_mul a m _ _ _ u =>
    rw [map_mul, pow_succ']
    refine mul_le_mul' ?_ u
    induction m using span_induction with
    | mem a m => obtain ⟨i, rfl⟩ := m; exact aux_le_lem_2220 i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ u v => exact O.valuation.map_add_le u v
    | smul r _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (c r) u
theorem _root_.AuxNs5267.aux_sym_2504.N.aux_sym_4937.aeval_le_of_mvpoly_ideal_lem_2 {I : Ideal (MvPolynomial σ Ω)} {κ : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω} (h : aux_sym_4937 I ℓ) (n : aux_sym_4689 I ℓ x) (o : Over Ω O) :
    aux_sym_9734 O x ≤ aux_sym_9734 O fun a => aeval x (ℓ a) := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (aeval x (ℓ a))) Finset.univ_nonempty
  have z : aeval x (ℓ a) ≠ 0 := fun z => by simpa [z, n.2] using m 0 (Finset.mem_univ _)
  let := ((algebraMap Ω R).codRestrict O o).toAlgebra
  have : IsScalarTower Ω O R := .of_algebraMap_eq fun _ => rfl
  refine aux_le_lem_5155 fun j => le_trans ((aux_iff_lem_1021 O z).2 ?_) (aux_le_lem_2220 (x := fun a => aeval x (ℓ a)) a)
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.int O (h.smul n.1 (aeval x (ℓ a))⁻¹) (fun b =>
    ⟨⟨_, (aux_iff_lem_1021 O z).1 (m b (Finset.mem_univ b))⟩, by rw [h.aux_sym_378]; exact div_eq_inv_mul _ _⟩) j)
  rw [div_eq_inv_mul]
  exact (congrArg (· ∈ O) e).mp c.2
end
theorem aux_lem_8402 (w : σ → R) (i : σ) : IsAlgebraic (Algebra.adjoin Ω (range w)) (w i) :=
  isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Ω (range w))
theorem aux_sym_3945 {α β : Type} (w : α → β) : range (uncurry fun _ : Fin 1 => w) = range w :=
  Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p.2, e⟩, fun ⟨p, e⟩ => ⟨(0, p), e⟩⟩
class aux_sym_7723 (K : Type) [Field K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
def auxDef_899 : Prop := ∀ (E L σ : Type) [Field E] [aux_sym_7723 E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), aux_sym_2504 (k := ℚ) Z D₀ → AuxNs6671 ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, AuxNs2529 ℚ O u → auxDef_7729 D u ≠ 0 ∧ ∃ u' i D', aux_sym_2504 (k := ℚ) u' D' ∧ aux_sym_2504.aux_sym_4569 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (aux_sym_211 D' Z * u' i) * auxDef_7729 D u)
theorem aux_sym_8472 : auxDef_899 := by
  intro E L σ _ aux_sym_5923 _ _ _ _ _ ψ Z D₀ n D y aux_sym_5944 cr hy
  let _ := ψ.toAlgebra
  have := aux_sym_5944.fin
  have aux_sym_1990 : IsTranscendenceBasis ℚ Z := aux_sym_5944.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, aux_sym_3336, hj⟩ := IntermediateFieldValuationNs11.aux_sym_4392 aux_sym_1990 aux_sym_5944.dual cr.tb cr.dual hy
  refine ⟨j, aux_sym_3336, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have aux_sym_8463 := IntermediateFieldValuationNs11.of_mvpoly_aeval_lem_4 cr.tb u0 ht hw
  obtain ⟨u', h_step_37429, h1, h2, pr⟩ := IntermediateFieldValuationNs11.aux_sym_357 aux_sym_1990 e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (aux_lem_16291 E σ u' aux_sym_5923.fg h_step_37429).1
  refine ⟨IntermediateFieldValuationNs11.aux_ne_zero_lem_526 aux_sym_8463 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (IntermediateFieldValuationNs11.aux_decl_348 aux_sym_8463 hk u0 ht hw (fun N K h c hc => ?_) e h_step_37429 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.aux_sym_939 (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

theorem aux_sym_5923 [aux_sym_7723 Ω] [Finite σ] {w : σ → R} (t : adjoin Ω (range w) = ⊤) : aux_sym_7723 R :=
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  { fg := by
      have := fg_top_iff.1 (aux_sym_7723.fg (K := Ω))
      have := fg_top_iff.1 (t ▸ IntermediateField.fg_adjoin_of_finite (F := Ω) (finite_range w))
      exact fg_top_iff.2 (.comp ℚ Ω R) }
variable [aux_sym_7723 Ω] (Φ : S.AuxStruct302 ℚ Ω)
structure aux_sym_9917 (ℓ : Fin (Φ.κ + 1) → AuxStruct153 Φ.M Ω) (x : Fin (Φ.M + 1) → R) : Prop where
  aux_sym_4826 : aux_sym_4937 Φ.I ℓ
  rat : ∀ a, ∃ c : Fin (Φ.M + 1) → ℚ, ℓ a = ∑ i, C (c i : Ω) * X i
  aux_sym_10535 : aux_sym_4689 Φ.I ℓ x
  ind : AlgebraicIndependent Ω (aux_sym_6666 ℓ x)
  top : adjoin Ω (range x) = ⊤
  ker : ∀ (P : AuxStruct153 Φ.M Ω) d, P.IsHomogeneous d → aeval x P = 0 → P ∈ Φ.I
theorem aux_exists_lem_207 : ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (ℓ : _) (x : _ → R), aux_sym_9917 Φ ℓ x := by
  have : Φ.I.IsPrime := by
    have := Φ.aux_sym_3431 Ω
    rwa [show MvPolynomial.map (algebraMap Ω Ω) = RingHom.id _ from RingHom.ext fun P => MvPolynomial.map_id P, Ideal.map_id] at this
  obtain ⟨K, _, _, ξ, k, t, d⟩ := aux_decl_194 Φ.I
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Ω K).injective
  rw [Φ.dim] at d
  obtain ⟨c, -, i⟩ := aux_sym_3263 (k := ℚ) (K := Ω) ξ (Φ.κ + 1) (by rw [aux_sym_79, t, topEquiv.trdeg_eq, d]) 1 one_ne_zero
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Φ.κ + 1) → AuxStruct153 Φ.M Ω, ∀ a, ℓ a = ∑ i, C (c (a, i) : Ω) * X i := ⟨_, fun _ => rfl⟩
  rw [show (fun a => ∑ i, c (a, i) • ξ i) = fun a => aeval ξ (ℓ a) from _root_.funext fun a => by simp [hℓ, Rat.smul_def]] at i
  have h : aux_sym_4937 Φ.I ℓ := ⟨Φ.hom, Φ.aux_sym_3431, fun a => hℓ a ▸ IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun j =>
    (aux_lem_11960 (i j)).imp fun p q => ⟨q.1, (k _).1 ((Polynomial.hom_eval₂ p _ (aeval (R := Ω) ξ).toRingHom _).trans (by
      rw [← q.2, show (aeval (R := Ω) ξ).toRingHom.comp (aeval ℓ).toRingHom = (aeval fun a => aeval ξ (ℓ a)).toRingHom from
        ringHom_ext (fun c => by simp) fun i => by simp]
      exact congrArg (p.eval₂ _) (aeval_X ξ j)))⟩⟩
  have := aux_lem_24894 _ t fun j => (i j).isAlgebraic
  have z : aeval ξ (ℓ 0) ≠ 0 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω (fun a => aeval ξ (ℓ a))
    (by simp [d])).1.linearIndependent.ne_zero 0
  have n : aux_sym_4689 Φ.I ℓ ((aeval ξ (ℓ 0))⁻¹ • ξ) := ⟨h.smul (fun P p => (k P).2 p) _, by rw [h.aux_sym_378, inv_mul_cancel₀ z]⟩
  have e := smul_inv_smul₀ z ξ
  generalize (aeval ξ (ℓ 0))⁻¹ • ξ = ζ at n e
  generalize aeval ξ (ℓ 0) = u at e
  subst e
  obtain ⟨v, v0, v1⟩ : ∃ v : Fin (Φ.κ + 1) → K, v 0 = u ∧ v ∘ Fin.succ = aux_sym_6666 ℓ ζ :=
    ⟨Fin.cons u (aux_sym_6666 ℓ ζ), Fin.cons_zero _ _, _root_.funext (Fin.cons_succ _ _)⟩
  have := aux_lem_24894 (Algebra.adjoin Ω (range v)) t fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← v0]
    exact (aux_lem_8402 v 0).mul (h.aux_sym_3811 (Algebra.adjoin Ω (range v)) n
      (fun k => ⟨⟨_, Algebra.subset_adjoin (mem_range_self k.succ)⟩, congrFun v1 k⟩) j).isAlgebraic
  have a := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω v (by simp [d])).1.comp _ (Fin.succ_injective _)
  rw [v1] at a
  obtain ⟨x, hx, s⟩ := aux_eq_lem_5778 Ω ζ
  generalize adjoin Ω (range ζ) = E at x hx s
  subst hx
  exact ⟨E, _, _, ℓ, x, h, fun a => ⟨_, hℓ a⟩, (iff_of_alg_hom_lem_18 E.val.injective).1 n, .of_comp E.val (by rwa [← eq_of_alg_hom_lem_101]), s,
    fun P d p q => (k P).1 (by rw [aux_sym_4595 p, aux_sym_5461, q, map_zero, mul_zero])⟩
variable {Φ} {ℓ : Fin (Φ.κ + 1) → AuxStruct153 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem aux_lem_8101 (z : aux_sym_5085 Φ.I x) : aux_sym_5085 Φ.I (aux_sym_387 Φ.F x) := fun P p => (aeval_bind₁ x Φ.F P).symm.trans (z _ (Φ.maps P p))
theorem aux_mem_lem_680 (x : Fin (Φ.M + 1) → R) (j) : aux_sym_387 Φ.F x j ∈ span Ω (range x) ^ Φ.δ := aux_lem_22980.2 ⟨_, Φ.aux_sym_2222 j, rfl⟩
variable (g : aux_sym_9917 Φ ℓ x)
include g
theorem aux_sym_9917.aux_sym_62 : 1 ≤ span Ω (range x) := one_le.2 (g.aux_sym_10535.2 ▸ pow_one (span Ω (range x)) ▸ aux_lem_22980.2 ⟨_, g.aux_sym_4826.one 0, rfl⟩)
theorem aux_sym_9917.aux_decl_19 : IsTranscendenceBasis Ω (aux_sym_6666 ℓ x) := g.ind.isTranscendenceBasis_iff_isAlgebraic.2 (aux_lem_24894 _ g.top fun j =>
  (g.aux_sym_4826.aux_sym_3811 _ g.aux_sym_10535 (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic)
theorem aux_sym_9917.hom {L : Type} [Field L] [Algebra Ω L] {w : _ → L} (n : aux_sym_4689 Φ.I ℓ w) (i : AlgebraicIndependent Ω (aux_sym_6666 ℓ w)) :
    ∃ ψ : R →ₐ[Ω] L, ψ ∘ x = w :=
  (aux_lem_16080 g.top fun _ => ⟨g.aux_sym_4826.aux_lem_22422 g.aux_sym_10535 g.ind n, g.aux_sym_4826.aux_lem_22422 n i g.aux_sym_10535⟩).imp fun _ => _root_.funext
theorem aux_sym_9917.aux_decl_305 (c : R) : IsAlgebraic Ω c → c ∈ (⊥ : IntermediateField Ω R) := g.aux_sym_4826.aux_decl_305 (z := fun _ : Fin 1 => x)
  ⟨fun _ => g.aux_sym_10535, g.ind.comp Prod.snd Prod.snd_injective⟩ (by rw [aux_sym_3945, g.top])
theorem aux_sym_9917.aux_decl_26 : ∃ (φ : R →ₐ[Ω] R) (c : R), c ≠ 0 ∧ (fun i => c * φ (x i)) = aux_sym_387 Φ.F x := by
  have v : ∀ O, Over Ω O → ∀ u ∈ span Ω (range x), O.valuation u ≤ aux_sym_9734 O (aux_sym_387 Φ.F x) := fun O o u m =>
    (aux_lem_351 o (le_self_pow g.aux_sym_62 (by have := Φ.two; omega) m)).trans_eq (Φ.aux_sym_5331 R O x (fun _ => o _) (fun _ => o _) g.aux_sym_10535.1).symm
  obtain ⟨j, z⟩ : ∃ j, aux_sym_387 Φ.F x j ≠ 0 := by_contra fun c => by
    simpa using (v ⊤ (fun _ => trivial) 1 (one_le.1 g.aux_sym_62)).trans (aux_le_lem_5155 (c := 0) fun i => by rw [not_not.1 (not_exists.1 c i), map_zero])
  have a : ∀ u ∈ span Ω (range x), IsAlgebraic (adjoin Ω (range ((aux_sym_387 Φ.F x j)⁻¹ • aux_sym_387 Φ.F x))) (u / aux_sym_387 Φ.F x j) := fun u m =>
    (aux_lem_21646 (Ω := adjoin Ω (range ((aux_sym_387 Φ.F x j)⁻¹ • aux_sym_387 Φ.F x))) fun O o =>
      (aux_iff_lem_1021 O z).1 ((v O (fun c => o (algebraMap Ω _ c)) u m).trans (aux_le_lem_5155 fun i => (aux_iff_lem_1021 O z).2 (by
      rw [div_eq_inv_mul]; exact o ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)))).isAlgebraic
  have := aux_lem_24894 _ g.top fun i => (div_div_div_cancel_right₀ z (x i) 1).trans (div_one _) ▸ (div_eq_mul_inv (x i / _) _).symm ▸
    (a _ (subset_span ⟨i, rfl⟩)).mul (a 1 (one_le.1 g.aux_sym_62)).inv
  have d := trdeg_add_eq Ω (adjoin Ω (range ((aux_sym_387 Φ.F x j)⁻¹ • aux_sym_387 Φ.F x))) (A := R)
  rw [trdeg_eq_zero (A := R), add_zero, ← g.aux_decl_19.cardinalMk_eq_trdeg, Cardinal.mk_fin] at d
  obtain ⟨c, w, e, p, -⟩ := g.aux_sym_4826.aux_sym_294 Φ.pos (x := fun _ : Fin 1 => (aux_sym_387 Φ.F x j)⁻¹ • aux_sym_387 Φ.F x)
    (fun _ => ⟨⟨g.aux_sym_4826.smul (aux_lem_8101 g.aux_sym_10535.1) _, j, inv_mul_cancel₀ z⟩, d⟩) (by rw [aux_sym_3945, d, one_mul])
  obtain ⟨ψ, q⟩ := g.hom (p.1 0) (p.aux_sym_62 0)
  refine ⟨(IntermediateField.val _).comp ψ, aux_sym_387 Φ.F x j * c 0, mul_ne_zero z fun t => (e 0).1 (Subtype.ext t), _root_.funext fun i => ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ z, AlgHom.comp_apply, show ψ (x i) = _ from congrFun q i]
  exact (congrFun (e 0).2 i).symm
theorem aux_sym_9917.sd (fx : auxDef_13417) (nu : auxDef_6409) (aux_sym_7125 : traceAlgHomDef_2) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [aux_sym_7723 R] {Y : Type} [Field Y] [aux_sym_7723 Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = aux_sym_6666 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : aux_sym_2788 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.AuxNs149 ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x := by
  obtain ⟨φ, u, u0, e⟩ := g.aux_decl_26
  obtain ⟨_, D, d, m, m1⟩ := aux_decl_33 Y g.top (g.aux_sym_4826.aux_sym_3811 Y g.aux_sym_10535 fun k => ⟨y k, congrFun hy k⟩) g.aux_sym_62
  have h_step_42991 : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have aux_sym_8407 := N.aux_decl_19 ht (h_step_42991.isTranscendenceBasis_iff_isAlgebraic.2 (aux_lem_24894 _ ty (aux_lem_8402 y)))
  have aux_sym_6691 : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.aux_decl_19 ht g.aux_decl_19 using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at aux_sym_6691
  have aux_sym_5404 : IsTranscendenceBasis ℚ (φ ∘ z) := (aux_sym_6691.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    aux_sym_6691.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z aux_sym_7723.fg aux_sym_6691).1
  obtain ⟨⟨E', f'⟩, aux_sym_3336⟩ := fx R _ _ aux_sym_7723.fg aux_sym_5404
  replace aux_sym_3336 := aux_sym_3336 z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.aux_sym_10535.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.aux_sym_4826.aeval_le_of_mvpoly_ideal_lem_2 g.aux_sym_10535 o))
    fun a => aux_lem_22980.2 ⟨_, g.aux_sym_4826.one a, rfl⟩).and (nu Ω R _ _ x (aux_sym_387 Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.aux_sym_5331 R O x (fun _ => o _) (fun _ => o _) g.aux_sym_10535.1).ge) (aux_mem_lem_680 x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => traceRingHomDef (φ : R →+* R) (a / aux_sym_211 E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change traceRingHomDef _ (s • a / _) = s • traceRingHomDef _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← aux_eq_lem_15291]
    exact congrArg (fun w => traceRingHomDef (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t aux_sym_7723.fg ht).1, (fx Y _ _ aux_sym_7723.fg aux_sym_8407).1, E, f, aux_sym_3336, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ aux_mem_lem_680 x i), c2⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (aux_sym_7125 Ω Y R _ y a j h_step_42991 ty fun O o => (aux_lem_351 o s).trans
      (pow_le_pow_left' ((g.aux_sym_4826.aeval_le_of_mvpoly_ideal_lem_2 g.aux_sym_10535 o).trans (aux_le_lem_5155 (Fin.cases (by rw [g.aux_sym_10535.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact aux_le_lem_2220 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @aux_lem_7875 R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self aux_sym_3336]
    exact LinearMap.congr_fun s _
end
end AuxNs5267.aux_sym_2504.N.K
