module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe32
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe30
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq18

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type} {ψ φ : Type}

theorem AuxNs1083.AuxNs5898.aux_lem_28343 (hG : aux_sym_8606 G) (hs : s.AuxNs670) (hb : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxNs1083 hT s d Ω} (hV : V.AuxNs5898 b) (c : AuxNs4972 s ψ φ) (hp : c.power = s.auxDef_6500) {δ : ℝ}
    (hδ : 0 < δ) (aux_sym_5513 : δ ≤ 1) (F : ∀ o, (V.C o).AuxNs6870 c (V.lam o) (δ * V.J o)) :
    ∃ t : AuxNs4206 s ψ φ V.AuxNs109, ∀ o, (t.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5487 c ∧
      (V.C o).AuxNs6 c (V.f o) (F o).U (F o).q (t.ringHomDef_94 (V.aux_sym_42 o)) ∧
      (t.ringHomDef_94 (V.aux_sym_42 o)).base.AuxNs5898 (auxDef_12916 _) (aux_sym_1727^[6] G b) ∧
      (∀ p, ((t.ringHomDef_94 (V.aux_sym_42 o)).pair p).AuxNs5898 (auxDef_12916 _) (aux_sym_1727^[6] G b)) ∧
      ∀ p, ∀ z ∈ (t.ringHomDef_94 (V.aux_sym_42 o)).aux_sym_69 c (.inl p),
        (auxDef_6454 (V.X o).F (V.J o)).size z ≤ aux_sym_1727^[6] G b := by
  classical
  have hB1 : ∀ o, 0 ≤ V.J o := fun o => zero_le_one.trans (V.aux_sym_95 o)
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (hB1 o)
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
  obtain ⟨e, h_step_5851, h_step_48800, hbq, h_step_6359, he, aux_sym_2136⟩ := V.aux_eq_lem_14677 hG hs hb hU hq
  obtain ⟨cls, aux_sym_9897, h_step_35614, hcan⟩ := V.aux_eq_lem_7793 he fun f => c.aux_sym_226 aux_sym_4062 h_step_51840 f
  have h1 : 1 ≤ b := by have := s.σ.two_le; have := hb.model.aux_sym_2928; omega
  have hUs : ∀ o, (auxDef_6454 (V.X o).F (V.J o)).size (V.aux_sym_42 o e.U) ≤ b := fun o => by
    rw [h_step_5851]
    exact ((F o).aux_lem_23 (hB o) (mul_le_of_le_one_left (hB1 o) aux_sym_5513)).1.trans h1
  choose P hP using fun p => hV.aux_lem_28477 hG hb hd he hUs (c.first p) (c.second p) fun o => (F o).used p
  let aux_sym_10448 : φ → V.AuxNs109 := fun f => if c.ε f = 0 then aux_sym_8272 else h_step_17315
  let h_step_41117 : φ → V.AuxNs109 := fun f => if c.ε f = 0 then h_step_17315 else aux_sym_8272
  let ar : Fin s.β.r → V.AuxNs109 := fun i => ⟨fun o => (V.C o).a i, V.aux_sym_1144 i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.AuxNs109 := fun f i j =>
    (ar j - ar i) * aux_sym_10448 f ^ c.raise f i j * h_step_41117 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.AuxNs109 := fun f i j =>
    aux_sym_10448 f * ⟨fun o => ((pt f i j).1 o)⁻¹, AuxNs2579.aux_lem_242 (pt f i j).2⟩
  set t : AuxNs4206 s ψ φ V.AuxNs109 := ⟨e, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.aux_sym_42 o with aux_sym_6589
  have aux_sym_4595 : ∀ f, (t.ringHomDef_94 v).small c f = v (aux_sym_10448 f) := fun f => by
    rw [AuxNs4206.eq_of_ring_hom_lem_274]
    show v (if c.ε f = 0 then e.U else e.aux_sym_7085) = v (if c.ε f = 0 then aux_sym_8272 else h_step_17315)
    rw [h_step_5851, h_step_48800]
  have hinv : ∀ f, v (aux_sym_10448 f) * v (h_step_41117 f) = 1 := fun f => by
    show v (if c.ε f = 0 then aux_sym_8272 else h_step_17315) * v (if c.ε f = 0 then h_step_17315 else aux_sym_8272) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have h_step_53172 : ∀ f, v (h_step_41117 f) = (v (aux_sym_10448 f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (e.aux_sym_42 i) = (V.C o).a i := fun i => congrFun (he o).value i
  have aux_sym_2202 : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (aux_sym_10448 f) ^ c.raise f i j * v (h_step_41117 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * aux_sym_10448 f ^ c.raise f i j * h_step_41117 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (aux_sym_10448 f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (aux_sym_10448 f * _) = _
    rw [map_mul]
    rfl
  have h_step_40779 : ∀ l, FinitePlace.mk l (v e.U) ≤ 1 := fun l => by
    rw [h_step_5851, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(he o).aux_sym_4513, h_step_35614 o c.toAuxStruct161, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨he o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (aux_sym_2136 o).mono (hG.aux_le_lem_8421 le_rfl (by norm_num)),
    fun p => (hP p o).2.2.1, fun p z hz => ?_⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.auxDef_4502)) = v e.q ^ _
    rw [aux_sym_9897, hbq]
    simp [AuxNs4972.aux_sym_226]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v e.aux_sym_4614 ^ _
    have aux_sym_8036 : i ≠ c.auxDef_4502 := by
      rintro rfl
      simp [AuxNs175.aux_decl_225] at hi
    rw [aux_sym_9897, h_step_6359]
    simp [AuxNs4972.aux_sym_226, aux_sym_8036]
  · intro f i j hij
    rw [aux_sym_4595]
    show (v (e.aux_sym_42 j) - v (e.aux_sym_42 i)) * _ = _ * v (pt f i j)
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
  · show v e.U = _
    rw [h_step_5851]
    rfl
  · show v e.aux_sym_7085 = _
    rw [h_step_48800]
    rfl
  · show v e.q = _
    rw [hbq]
    rfl
  · show v e.aux_sym_4614 = _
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
    have hz' : z ∈ ((P p).ringHomDef_94 v).aux_sym_69 (e.ringHomDef_94 v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.1 l hl aux_sym_7039 (h_step_40779 l) z hz'
  · have hz' : z ∈ ((P p).ringHomDef_94 v).aux_sym_69 (e.ringHomDef_94 v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.2.2 z hz'

end aux_sym_5167.aux_sym_3096
