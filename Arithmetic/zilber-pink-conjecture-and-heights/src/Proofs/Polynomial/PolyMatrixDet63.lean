import Proofs.Valuation.ValuationPolyMatrix3
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412
variable {T : aux_sym_6157} {a : Fin (T.n + 1) → T.R} {J : T.R}

def aux_sym_1681 (a : Fin (T.n + 1) → T.R) (J : T.R) : Prop := (∀ b, T.aux_sym_235 1 (a b)) ∧ ∀ t : Fin T.n → T.F,
  (∀ b, T.φ (t b) = T.ι (a b.succ) / T.ι (a 0)) → T.ι J = T.ι (a 0) ^ (T.k * (T.n + 1)) * T.aux_sym_10069 t
theorem aux_sym_1681.map (h : aux_sym_1681 a J) {σ Φ} (s : T.AuxNs6449 σ Φ) : aux_sym_1681 (fun b => Φ (a b)) (Φ J) := ⟨fun b => s.2.1 _ _ (h.1 b), fun t' e => by
  choose t ht using fun b : Fin T.n => aux_sym_177 (h.1 b.succ) (h.1 0)
  rw [← aux_eq_lem_9955, h.2 t ht, map_mul, map_pow, aux_eq_lem_9955, s.2.2 t t' fun b => by rw [e, ht, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955]]⟩
theorem aux_sym_1681.eq (h : aux_sym_1681 a J) {a' J'} (h' : aux_sym_1681 a' J') (n : a 0 ≠ 0) (n' : a' 0 ≠ 0) (e : ∀ b, a b * a' 0 = a' b * a 0) :
    J' * a 0 ^ (T.k * (T.n + 1)) = J * a' 0 ^ (T.k * (T.n + 1)) := aux_injective_lem_259 (by
  choose t ht using fun b : Fin T.n => aux_sym_177 (h.1 b.succ) (h.1 0)
  rw [map_mul, map_mul, h.2 t ht, h'.2 t fun b => by
    rw [ht, div_eq_div_iff ((map_ne_zero_iff _ aux_injective_lem_259).2 n) ((map_ne_zero_iff _ aux_injective_lem_259).2 n'), ← map_mul, ← map_mul, e], map_pow, map_pow]
  ring)
theorem aux_sym_1681.aux_sym_92 (h : aux_sym_1681 a J) : T.aux_sym_235 (T.k * (T.n + 1) + 1) J := by
  choose t ht using fun b : Fin T.n => aux_sym_177 (h.1 b.succ) (h.1 0)
  have q := h.2 t ht
  obtain ⟨j, f, g, u, v, e⟩ := (T.aux_sym_1453 _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [aux_sym_10069, e] at q
  by_cases c : g = 0
  · rw [aux_injective_lem_259 (q.trans (by simp [c] : _ = T.ι 0))]; exact fun _ _ => by simp
  have d := aux_lem_10103 (aux_lem_10103 (aux_lem_17953 (h.1 0) (T.k * (T.n + 1))) T.aux_sym_5277.2) u
  rw [one_mul, ← aux_injective_lem_259 (show T.ι (J * g) = T.ι (a 0 ^ _ * T.ν * f) by
    rw [map_mul, q, map_mul, map_mul, map_pow, mul_assoc, mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 c), mul_assoc])] at d
  have := aux_eq_lem_15515 d
  rw [map_mul, aux_eq_lem_15515 v, ← Polynomial.monomial_mul_monomial, mul_left_inj' (by simpa using c)] at this
  simpa [this] using coeff_lem_24 J (T.k * (T.n + 1) + 1)

theorem aux_sym_3708 (fn : auxDef_5492) : aux_sym_3000.auxDef_8215 := by
  rintro D C M T o m p t is σ y y' u Ψ g g' k - ⟨aux_sym_3644, aux_sym_403, mk⟩ li
  obtain ⟨d, h⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  obtain ⟨d', h'⟩ := (o.inj.2 _).1 ⟨g', rfl⟩
  obtain ⟨u', w, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u k).1
  have p2 := Nat.mul_pos p p
  have lv : ∀ g, ∀ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1 → g ∈ m.Γ := fun g γ a e => (is.aux_sym_5807 g).2 ⟨γ, a, by rw [e, one_mul, mul_one]⟩
  have key : ∀ y, ∃ s : ℂ, s ≠ 0 ∧ ∀ j, ∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 j f → Ψ f = f → T.ev y (T.ρ g' (Ψ (T.ρ g⁻¹ f))) = s ^ j * T.ev y f := fun y => by
    obtain ⟨_, v, n, e⟩ := aux_mem_lem_1806 aux_lem_419 (T := auxDef_13783 C) k (Nat.mul_pos p2 (pow_pos h.1 2)) ((t.mul_right _).mul_right _) _
      (o.im.1.le ⟨g'⁻¹ • y, rfl⟩)
    obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
    obtain ⟨_, v', n', e'⟩ := (auxDef_13783 C).tot _ σ _ _ u p2 (t.mul_right _) k _ (h.2.1.2 _ (C.wf _ _ _ _ n).1)
    obtain ⟨r, q, -, c⟩ := aux_sym_192 fn h h' p2 (t.mul_right _) w.c w.symm.c w.i ((aux_iff_lem_888 w.c w.c).1 li) n n' e
      (aux_lem_30736 (aux_sym_6724 e' aux_sym_6933) (w.inv _ p2).2)
    rw [← o.eqv, ← o.eqv, smul_inv_smul] at q
    obtain ⟨s₂, q₂⟩ := mk M m.Γ p lv _ _ r q (aux_lem_30736 c e')
    obtain ⟨s₁, q₁⟩ := mk (M * d ^ 2) (m.Γ.comap (MulAut.conj g).toMonoidHom) (Nat.mul_pos p (pow_pos h.1 2)) (fun a γ b z =>
      let ⟨γ', b', z'⟩ := aux_lem_11085 h b
      lv (g * a * g⁻¹) γ' b' (by rw [map_mul, map_mul, z, z', mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])) _ _ v n
      (mul_assoc M M _ ▸ e)
    refine ⟨s₂ / s₁, by simp, fun j f b dg z => ?_⟩
    have e1 := (aux_sym_3644.2.1 _ _ (aux_lem_8148 (g := g⁻¹) dg) s₁ _).symm.trans (q₁ _ fun a r => by
      rw [← aux_eq_lem_12397, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, aux_eq_lem_12397, b (g * a * g⁻¹) r])
    rw [aux_eq_lem_303 g⁻¹, inv_inv, ← q₂ f b, z, show T.ev _ f = _ from dg s₂ y] at e1
    rw [aux_eq_lem_303, div_pow, div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ (by simp)]
  have aux_sym_8706 := fun y i => (key y).choose_spec.2 1 _ (m.aux_sym_961 i) (m.aux_sym_7014 i) (aux_sym_403 i)
  refine fun i => (T.ρ g').injective ((aux_eq_lem_11073 fun y => ?_).trans (aux_eq_lem_28 g' _).symm)
  obtain ⟨I, n, -⟩ := m.aux_sym_8220 y
  rw [map_mul, mul_ne_zero_iff] at n
  have n0 : m.z (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
  have j : aux_sym_1681 (fun b => m.z (I b)) (m.J I) := ⟨fun b => m.aux_sym_7014 _, m.jac I⟩
  have aux_sym_7167 := j.map aux_sym_3644
  simp only [aux_sym_403] at aux_sym_7167
  have e := congrArg (T.ev y) (j.eq (((j.map (o.can.1 g⁻¹)).map aux_sym_3644).map (o.can.1 g')) n0 (by simpa using n0) fun b => aux_eq_lem_11073 fun x =>
    (map_mul _ _ _).trans (((congrArg _ (aux_sym_8706 x _)).trans (by ring)).trans ((congrArg (· * _) (aux_sym_8706 x _)).symm.trans (map_mul _ _ _).symm)))
  rw [map_mul, map_mul, map_pow, map_pow] at e
  replace e := (congrArg (· * _) ((key y).choose_spec.2 _ _ (m.aux_sym_4195 I) j.aux_sym_92 (mul_right_cancel₀ (pow_ne_zero _ n0)
    (j.eq aux_sym_7167 n0 n0 fun _ => rfl)))).symm.trans (e.trans (congrArg (_ * · ^ _) (aux_sym_8706 y _)))
  rw [aux_sym_8706, pow_one, mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (T.k * (T.n + 1)) (key y).choose_spec.1) n.2)
    (pow_ne_zero (T.k * (T.n + 1)) n.1)) (show _ * (key y).choose = _ * 1 by linear_combination e), one_mul]

theorem aux_lem_21259 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (p1 : aux_sym_9078.F.aux_sym_918) (aux_sym_6713 : aux_sym_9078.F.mvpolyIdealComplexDef_41) (aux_sym_1033 : F.auxDef_6035) (c2 : F.aux_sym_2246) (aux_sym_9575 : F.AuxNs4347) (ib : mvpolyPolyIdealDef_3) (aux_sym_4494 : auxDef_3731)
    (aux_sym_9439 : auxDef_13342) (sg : auxDef_5076) (aux_sym_6691 : complexDef_137) : AuxNs6498.auxDef_4636 := fun ⟨_, _, _, _, fn, aux_sym_7413, _, dep, _, _, _, _, _, sp, _⟩ =>
  have aux_sym_6786 := aux_lem_22867 aux_sym_1524 aux_sym_1033 aux_sym_9575 (aux_lem_9959 c2) aux_sym_7413 (aux_sym_196 sp)
  aux_lem_11717 aux_sym_1524 aux_sym_1033 (aux_lem_9959 c2) aux_sym_9439 sg aux_decl_202 aux_sym_939 aux_lem_1706 aux_sym_969 aux_lem_29370 aux_sym_6691 (move fn) aux_sym_6786 (aux_lem_9811 aux_sym_1524 aux_sym_9575 aux_sym_1033 aux_sym_9439 sg aux_decl_202 aux_sym_939 star aux_sym_1704 aux_lem_29370 aux_lem_21257 aux_sym_6786)
    (aux_lem_20677 aux_sym_1524 (move fn) (aux_lem_11872 dep aux_sym_4494 aux_sym_9439 aux_sym_1704 (aux_sym_4440 p1 aux_sym_6713 ib) aux_lem_29370))

end aux_sym_6671.aux_sym_7922
