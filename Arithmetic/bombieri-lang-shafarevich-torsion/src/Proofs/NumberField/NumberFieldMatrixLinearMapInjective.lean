import Proofs.Matrix.MatrixSubmoduleRingHom2
import Proofs.NumberField.NumberFieldRingHomAlgHom5
import Proofs.MvPolynomial.MvpolyMatrixSubmodule7
import Proofs.NumberField.NumberFieldLinearMapRingHomIff
import Proofs.Scheme.SchemeLocalRingRingHomEq

namespace AuxNs4304

open AuxNs2092.K SchemeGaloisNs CategoryTheory
open private aux_lem_83 from Proofs.Scheme.SchemeLocalRingRingHomEq

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k N m : ℕ}

section
variable {c δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

open Matrix in
private theorem AuxNs5788.aux_lem_266 (h : AuxNs5788 Ω Ω' T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a e => ?_
  have e' := h.form a (-a.2, a.1)
  rw [e] at e'
  simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
  have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

private theorem AuxNs1145.complex_iff_of_ring_hom_lem {σ : K →+* ℂ} (X : AuxNs1145 A σ g k N m) (N₀ : N ≠ 0)
    (hN : Even N) (h : AuxNs5788 X.Ω Ω' T) (δ₀ : δ ≠ 0) (exponent : ∀ l, δ • aux_sym_5846 l ∈ linearMapComapDef T) :
    ∃ f Λ, AuxNs1173 f Λ ∧ (∀ a, aux_sym_5201 Ω' a ∈ Λ ↔ X.AuxNs334 (T a) = 0) ∧
      ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · (T a)) = κ • f (aux_sym_5201 Ω' a) := by
  obtain ⟨f, Λ, E, mem, value⟩ := X.complex_iff_lem_49 N₀ hN
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  obtain ⟨Q, hQ⟩ := h.aux_sym_5808.aux_lem_29120
  obtain ⟨M, hM⟩ := h.linear
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := M.mulVecLin.toContinuousLinearMap
  have hB (a) : B (aux_sym_5201 Ω' a) = aux_sym_5201 X.Ω (T a) := (hM a).symm
  have mem' (a) : B (aux_sym_5201 Ω' a) ∈ Λ ↔ X.AuxNs334 (T a) = 0 := hB a ▸ mem _
  refine ⟨f ∘ B, Λ.comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ q => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (k * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem',
    fun a => by simpa only [Function.comp_apply, hB] using value (T a)⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at q
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.complex_fld_17 _ _ _ q
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, map_eq_zero_iff _ h.aux_lem_266] at e
    rw [e, map_zero]
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < k * δ := by have := X.ne_zero; positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((k : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((k : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      refine mul_le_of_le_one_right p.le (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le
    · obtain ⟨l, hl⟩ := aux_iff_lem_1738.1 (exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      have e : a - (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)) =
          aux_sym_5846 (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋) := by ext <;> simp [aux_sym_5846]
      rw [← map_sub, ← smul_sub, e, hQ]
      refine (mem' _).2 ?_
      rw [mul_smul, map_smul, Nat.cast_smul_eq_nsmul ℝ δ, hl, X.aux_eq_zero_lem_1691]

end

private theorem AuxNs1145.aux_lem_593 (X : AuxNs1145 A (e.comp (algebraMap K aux_sym_4014)) g k N m) {y : Fin m → aux_sym_4014} {x}
    (h : AuxNs352 e y (X.form · x)) : ∃ P : AuxStruct92 A, X.aux_sym_10633.AuxNs2941 P.aux_decl_92 y := by
  obtain ⟨u, u₀, q⟩ := h
  let c := X.aux_sym_10633
  let d : aux_sym_1701.AuxStruct9 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  exact (aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_188 d (algebraMap K aux_sym_4014) e (P := (X.AuxNs334 x).hom) ((aux_sym_1701.AuxStruct9.aux_sym_6738.smul d (X.aux_sym_9165 x)).2
    ⟨Units.mk0 u⁻¹ (inv_ne_zero u₀), (eq_inv_smul_iff₀ u₀).2 q.symm⟩)).imp fun _ => And.left

theorem AuxNs1145.lt_of_number_field_linear_map_lem [NumberField K] (X : AuxNs1145 A (e.comp (algebraMap K aux_sym_4014)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {p : V (Fin g) →ₗ[ℝ] V (Fin g)} {δ : ℕ} (hp : AuxNs5517 X.Ω p) (ne : p ≠ LinearMap.id)
    (δ₀ : δ ≠ 0) (aux_sym_1762 : ∀ l, ∃ l', δ • p (aux_sym_5846 l) = aux_sym_5846 l')
    (aux_sym_940 : ∀ (τ : RingAut ℂ) h x, ∃ x', aux_sym_3628.map A (τ : ℂ →+* ℂ) h (X.AuxNs334 (p x)) = X.AuxNs334 (p x')) :
    ∃ (B : AuxNs4256 K) (φ : AuxStruct92 B →+ AuxStruct92 A), auxDef_915 φ ∧ dim B < g ∧
      ∀ (Q : AuxStruct92 A) x, aux_sym_3628.map A e rfl Q = X.AuxNs334 (p x) → Q ∈ φ.range := by
  obtain ⟨c, le, Ω', T, hT, range⟩ := hp.matrix_linear_map_le_lem X.aux_sym_5808 δ₀ aux_sym_1762
  have lt : c < g := le.lt_of_ne fun q => by
    subst q
    refine ne (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range p := range ▸ LinearMap.injective_iff_surjective.1 hT.aux_lem_266 x
    exact hp.idempotent y
  obtain ⟨f, Λ, embeds, mem, value⟩ := X.complex_iff_of_ring_hom_lem N₀ hN hT δ₀ (hT.eq_of_linear_map_lem_36 hp δ₀ aux_sym_1762 range).1
  obtain ⟨W, hW⟩ := hT.aux_sym_5808.aux_lem_29120
  rw [← hW] at mem value
  have rep {y : Fin m → aux_sym_4014} (a) : AuxNs352 e y (X.form · (T a)) ↔ AuxNs352 e y (f (W a)) := by
    obtain ⟨κ, aux_sym_6518, q⟩ := value a
    exact ⟨fun ⟨u, u₀, r⟩ => ⟨κ⁻¹ * u, by positivity, by rw [mul_smul, ← r, q, inv_smul_smul₀ aux_sym_6518]⟩,
      fun ⟨u, u₀, r⟩ => ⟨κ * u, by positivity, by rw [mul_smul, ← r, q]⟩⟩
  have point (P : AuxStruct92 A) (a) (h : aux_sym_3628.map A e rfl P = X.AuxNs334 (T a)) : ∃ y, AuxNs352 e y (f (W a)) :=
    (X.aux_lem_29750 P).imp fun y k => (rep a).1 ((X.iff_of_ring_hom_complex_lem_7 e rfl k _).1 h)
  have conj {τ : RingAut ℂ} {h} {a a'} (q : aux_sym_3628.map A (τ : ℂ →+* ℂ) h (X.AuxNs334 (T a)) = X.AuxNs334 (T a')) :
      ∃ t : ℂ, τ ∘ f (W a) = t • f (W a') := by
    obtain ⟨u, u₀, r⟩ := (X.iff_of_ring_hom_complex_lem_7 _ h (P := X.AuxNs334 (T a)) (X.aux_sym_9165 (T a)) _).1 q
    obtain ⟨κ, aux_sym_6518, s⟩ := value a
    obtain ⟨κ', -, s'⟩ := value a'
    have := (map_ne_zero τ).2 aux_sym_6518
    refine ⟨κ' / (u * τ κ), funext fun i => ?_⟩
    have := congrFun (s'.symm.trans (r.trans (congrArg (u • τ ∘ ·) s))) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at this ⊢
    rw [div_mul_eq_mul_div, this]
    field_simp
  obtain ⟨B, F, ch, S, ker, aux_sym_3431, coord, -⟩ := linear_map_complex_iff_of_number_field_lem K (e := e) embeds (fun n z n₀ q => by
      obtain ⟨a, rfl⟩ := W.surjective z
      rw [← map_nsmul, mem, map_nsmul, map_nsmul] at q
      obtain ⟨P, hP⟩ := AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (AuxNs372.aux_lem_16877 aux_sym_1701.aux_sym_199) rfl n₀ q
      exact point P a hP) fun σ => by
    have h : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K aux_sym_4014)) = e.comp (algebraMap K aux_sym_4014) :=
      RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩
    refine ⟨map_zero W ▸ conj (h := h) (by simp only [map_zero]), fun z => ?_⟩
    obtain ⟨a, rfl⟩ := W.surjective z
    obtain ⟨x, hx⟩ : T a ∈ LinearMap.range p := range ▸ ⟨a, rfl⟩
    obtain ⟨x', q⟩ := aux_sym_940 σ.1 h x
    obtain ⟨a', ha'⟩ : p x' ∈ LinearMap.range T := range ▸ ⟨x', rfl⟩
    exact ⟨W a', conj (hx ▸ ha' ▸ q)⟩
  have inj (C : AuxNs4256 K) : Function.Injective (aux_sym_3628.map C (i := algebraMap K aux_sym_4014) e rfl) :=
    AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 C) e rfl
  have param (R : AuxStruct92 B) : ∃ a, aux_sym_3628.map B e rfl R = F.exp (S (W a)) :=
    ((F.exp_fld_19.surj.comp (S.surjective.comp W.surjective)) _).imp fun _ => Eq.symm
  obtain ⟨u, hu⟩ := aux_lem_83 ch X.aux_sym_10633 fun y R k => (param R).elim fun a ha =>
    X.aux_lem_593 ((rep a).2 ((coord R y _ ha).1 k))
  let φ (R : AuxStruct92 B) : AuxStruct92 A := Additive.ofMul (R.hom ≫ u)
  have key {R : AuxStruct92 B} {a} (h : aux_sym_3628.map B e rfl R = F.exp (S (W a))) : aux_sym_3628.map A e rfl (φ R) = X.AuxNs334 (T a) := by
    obtain ⟨y, k⟩ : ∃ y, ch.AuxNs2941 R.aux_decl_92 y :=
      aux_sym_1701.AuxStruct9.aux_sym_4273 ⟨ch.1, ch.2, ch.3, ch.4, ch.5, ch.6, ch.7, ch.8⟩ R.aux_decl_92
    have r := (rep a).2 ((coord R y _ h).1 k)
    obtain ⟨P, k'⟩ := X.aux_lem_593 r
    rw [show φ R = P from hu y R P k k']
    exact (X.iff_of_ring_hom_complex_lem_7 e rfl k' _).2 r
  refine ⟨B, .mk' φ fun R R' => inj A ?_, ⟨(injective_iff_map_eq_zero _).2 fun R q => inj B ?_, u, fun _ => rfl⟩,
    F.dim_eq ▸ lt, fun P x h => ?_⟩
  · obtain ⟨a, ha⟩ := param R
    obtain ⟨a', ha'⟩ := param R'
    rw [map_add, key ha, key ha', key (a := a + a') (by simp only [map_add, ha, ha']), map_add, map_add]
  · obtain ⟨a, ha⟩ := param R
    rw [ha, map_zero, ker, mem, ← key ha]
    exact (congrArg _ q).trans (map_zero _)
  · obtain ⟨a, ha⟩ : p x ∈ LinearMap.range T := range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := point P a (ha ▸ h)
    obtain ⟨R, hR⟩ := aux_sym_3431 y _ hy
    exact ⟨R, inj A ((key hR).trans (ha ▸ h.symm))⟩

end AuxNs4304
