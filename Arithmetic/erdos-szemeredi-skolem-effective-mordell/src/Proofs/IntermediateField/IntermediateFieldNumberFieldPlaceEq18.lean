module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace67
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq10
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe37
public import Proofs.Polynomial.PolyRingHomSubringEq3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω ψ φ : Type}

theorem AuxNs4972.eq_of_ring_hom_lem_330 (c : AuxNs4972 s ψ φ) {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (q aux_sym_4614 : R) (f : φ) (j : auxDef_12251 s.σ.g) : g (c.aux_sym_226 q aux_sym_4614 f j) = c.aux_sym_226 (g q) (g aux_sym_4614) f j := by
  rcases j with i | (_ | _)
  · simp only [AuxNs4972.aux_sym_226]
    split_ifs <;> simp
  · simp [AuxNs4972.aux_sym_226]
  · simp [AuxNs4972.aux_sym_226]

private theorem AuxNs3311.AuxNs6870.aux_sym_1894 {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
    {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {c : AuxNs4972 s ψ φ}
    {lam : auxDef_13761 s.σ.g → ℝ} {B : ℝ} (F : C.AuxNs6870 c lam B) :
    Real.log (F.q : ℝ) ≤ B := by
  have hg : 1 ≤ 8 * (8 * s.σ.g - 8) := by have := s.σ.two_le; omega
  have hq : (2 : ℝ) ≤ F.q := by exact_mod_cast F.aux_sym_2305
  have h0 : 0 ≤ Real.log (F.q : ℝ) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_log (by positivity) F.pow_le
  rw [Real.log_pow, Real.log_exp] at h1
  have h2 : (1 : ℝ) ≤ ((8 * (8 * s.σ.g - 8) : ℕ) : ℝ) := by exact_mod_cast hg
  nlinarith

private theorem AuxNs3311.AuxNs6870.aux_sym_4943 {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
    {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {c : AuxNs4972 s ψ φ}
    {lam : auxDef_13761 s.σ.g → ℝ} {B : ℝ} (F : C.AuxNs6870 c lam B) (hB : 0 ≤ B) :
    Real.log (F.U : ℝ) ≤ B := by
  have hU : (2 : ℝ) ≤ F.U := by exact_mod_cast F.aux_sym_8324
  have h0 : 0 ≤ Real.log (F.U : ℝ) := Real.log_nonneg (by linarith)
  have h1 := F.aux_sym_5421
  have h2 : 0 ≤ B / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) := by positivity
  linarith [F.aux_sym_1894]

theorem AuxNs1083.aux_lem_28343 (hs : s.AuxNs670) (V : AuxNs1083 hT s d Ω) (c : AuxNs4972 s ψ φ)
    (hp : c.power = s.auxDef_6500) {δ : ℝ} (hδ : 0 < δ) (F : ∀ o, (V.C o).AuxNs6870 c (V.lam o) (δ * V.J o)) :
    ∃ t : AuxNs4206 s ψ φ V.AuxNs109, ∀ o, (t.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5487 c ∧
      (V.C o).AuxNs6 c (V.f o) (F o).U (F o).q (t.ringHomDef_94 (V.aux_sym_42 o)) := by
  classical
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (zero_le_one.trans (V.aux_sym_95 o))
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let aux_sym_8272 : V.AuxNs109 := ⟨fun o => ((F o).U : (V.X o).F),
    AuxNs2579.aux_lem_297 (fun o => (F o).U) δ fun o => ((F o).aux_sym_4943 (hB o)).trans (hmax o)⟩
  let h_step_17315 : V.AuxNs109 := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, AuxNs2579.aux_lem_242 aux_sym_8272.2⟩
  let aux_sym_4062 : V.AuxNs109 := ⟨fun o => ((F o).q : (V.X o).F),
    AuxNs2579.aux_lem_297 (fun o => (F o).q) δ fun o => (F o).aux_sym_1894.trans (hmax o)⟩
  let h_step_51840 : V.AuxNs109 := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, AuxNs2579.aux_lem_242 aux_sym_4062.2⟩
  have hU : aux_sym_8272 * h_step_17315 = 1 := AuxNs2579.ring_hom_lem_12.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).aux_sym_8324; omega))
  have hq : aux_sym_4062 * h_step_51840 = 1 := AuxNs2579.ring_hom_lem_12.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).aux_sym_2305; omega))
  obtain ⟨b, h_step_5851, h_step_48800, hbq, h_step_6359, hb⟩ := V.aux_eq_lem_6636 hs hU hq
  obtain ⟨cls, aux_sym_9897, h_step_35614, hcan⟩ := V.aux_eq_lem_7793 hb fun f => c.aux_sym_226 aux_sym_4062 h_step_51840 f
  choose P hP using fun p => V.aux_lem_28477 hb (c.first p) (c.second p) fun o => (F o).used p
  let aux_sym_10448 : φ → V.AuxNs109 := fun f => if c.ε f = 0 then aux_sym_8272 else h_step_17315
  let h_step_41117 : φ → V.AuxNs109 := fun f => if c.ε f = 0 then h_step_17315 else aux_sym_8272
  let ar : Fin s.β.r → V.AuxNs109 := fun i => ⟨fun o => (V.C o).a i, V.aux_sym_1144 i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.AuxNs109 := fun f i j =>
    (ar j - ar i) * aux_sym_10448 f ^ c.raise f i j * h_step_41117 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.AuxNs109 := fun f i j =>
    aux_sym_10448 f * ⟨fun o => ((pt f i j).1 o)⁻¹, AuxNs2579.aux_lem_242 (pt f i j).2⟩
  set t : AuxNs4206 s ψ φ V.AuxNs109 := ⟨b, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.aux_sym_42 o with aux_sym_6589
  have aux_sym_4595 : ∀ f, (t.ringHomDef_94 v).small c f = v (aux_sym_10448 f) := fun f => by
    rw [AuxNs4206.eq_of_ring_hom_lem_274]
    show v (if c.ε f = 0 then b.U else b.aux_sym_7085) = v (if c.ε f = 0 then aux_sym_8272 else h_step_17315)
    rw [h_step_5851, h_step_48800]
  have hinv : ∀ f, v (aux_sym_10448 f) * v (h_step_41117 f) = 1 := fun f => by
    show v (if c.ε f = 0 then aux_sym_8272 else h_step_17315) * v (if c.ε f = 0 then h_step_17315 else aux_sym_8272) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have h_step_53172 : ∀ f, v (h_step_41117 f) = (v (aux_sym_10448 f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (b.aux_sym_42 i) = (V.C o).a i := fun i => congrFun (hb o).value i
  have aux_sym_2202 : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (aux_sym_10448 f) ^ c.raise f i j * v (h_step_41117 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * aux_sym_10448 f ^ c.raise f i j * h_step_41117 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (aux_sym_10448 f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (aux_sym_10448 f * _) = _
    rw [map_mul]
    rfl
  have h_step_40779 : ∀ l, FinitePlace.mk l (v b.U) ≤ 1 := fun l => by
    rw [h_step_5851, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(hb o).aux_sym_4513, h_step_35614 o c.toAuxStruct161, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hb o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.auxDef_4502)) = v b.q ^ _
    rw [aux_sym_9897, hbq]
    simp [AuxNs4972.aux_sym_226]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v b.aux_sym_4614 ^ _
    have aux_sym_8036 : i ≠ c.auxDef_4502 := by
      rintro rfl
      simp [AuxNs175.aux_decl_225] at hi
    rw [aux_sym_9897, h_step_6359]
    simp [AuxNs4972.aux_sym_226, aux_sym_8036]
  · intro f i j hij
    rw [aux_sym_4595]
    show (v (b.aux_sym_42 j) - v (b.aux_sym_42 i)) * _ = _ * v (pt f i j)
    rw [hva, hva, aux_sym_2202]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (aux_sym_10448 f) ^ c.raise f i j * (v (aux_sym_10448 f) * v (h_step_41117 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [aux_sym_4595]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (aux_sym_10448 f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (h_step_41117 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have aux_sym_8036 : v (pt f i j) ≠ 0 := by
      rw [aux_sym_2202]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ aux_sym_8036, mul_one]
  · show v b.U = _
    rw [h_step_5851]
    rfl
  · show v b.aux_sym_7085 = _
    rw [h_step_48800]
    rfl
  · show v b.q = _
    rw [hbq]
    rfl
  · show v b.aux_sym_4614 = _
    rw [h_step_6359]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.eq_of_ring_hom_lem_330] at h
    exact h
  · intro f i j
    rw [aux_sym_4595]
    show v (pt f i j) = _
    rw [aux_sym_2202, auxDef_12258, div_eq_mul_inv, h_step_53172, inv_pow]
  · intro f i j
    rw [aux_sym_4595]
    show v (cp f i j) = v (aux_sym_10448 f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl aux_sym_7039 z hz
    have hz' : z ∈ ((P p).ringHomDef_94 v).aux_sym_69 (b.ringHomDef_94 v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2 l hl aux_sym_7039 (h_step_40779 l) z hz'

end aux_sym_5167.aux_sym_3096
