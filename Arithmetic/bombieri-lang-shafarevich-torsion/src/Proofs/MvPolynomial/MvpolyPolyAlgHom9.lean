import Proofs.Derivation.DerivationMvpolyMatrix23
import Proofs.Submodule.SubmoduleIdealAlgHomNeZero
set_option autoImplicit false

noncomputable section
open MvPolynomial aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459
namespace aux_sym_7646

theorem aux_lem_28216 : AuxNs2882 → mvpolyPolyComplexDef_46 → aux_sym_4033.derivationSumDef_9 → derivationMatrixDetDef_19 → aux_sym_4033.AuxNs1162 → aux_sym_4033.AuxNs836 →
    derivationAlgHomSubalgebraDef_2 := by
  intro aux_sym_9531 aux_sym_2926 aux_sym_1783 h_step_19051 h_step_1276 sys k E J _ _ _ _ _ p A _ τ δ W κ _ a b p0 fg tb du ex pos hb
  have := (algebraMap k ℂ).charZero
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨1, 1, one_pos, one_ne_zero, fun _ _ _ j => isEmptyElim j⟩
  have := (Subalgebra.fg_iff_finiteType A).1 fg
  obtain ⟨q, z, Y, T, z0, gen, hx, up, back⟩ := sys k E J p A τ κ a b fg fun j => ⟨(hb j).1, by_contra fun n => by
    obtain ⟨φ, h⟩ := aux_sym_4033.aux_sym_6276.aux_sym_296 (k := k) (hb j).1
    obtain ⟨B, l⟩ := (hb j).2
    have e : ∀ β, a j β = 0 := fun β => not_not.1 fun r => n ⟨β, r⟩
    exact ((l φ).trans_eq (by simp [e])).not_gt (mul_pos (pos.1 φ) (pow_pos (norm_pos_iff.2 h) 2))⟩
  have aux_sym_7014 : (z 0 : E) ≠ 0 := fun e => z0 (Subtype.ext e)
  have aux_sym_8380 : (T 0 : E) ≠ 0 := fun e => Y.x_ne 0 (by rw [hx, e, div_zero])
  obtain ⟨ζ, sp, h_step_3633, h_step_19790, dom⟩ := aux_sym_9531 k E _ p (fun i => (z i : E)) 0 ⟨_, tb⟩ aux_sym_7014 gen
  obtain ⟨ξ, h_step_9543, cs⟩ : ∃ ξ : Fin p → E, IsTranscendenceBasis k ξ ∧ ∀ j, (Fin.cons 1 ξ : Fin (p + 1) → E) j = ζ j / ζ 0 := ⟨_, h_step_19790, aux_sym_4033.aux_sym_6276.aux_decl_83 h_step_3633⟩
  obtain ⟨B, hB⟩ := up W (fun φ => (pos.1 φ).le) fun j => (hb j).2
  obtain ⟨t, Δ, Z, R, h, ev, aux_sym_5928, hu, aux_sym_398, sh⟩ := aux_sym_1783 k E _ p A τ δ ξ
    (Sum.elim Y.x (Sum.elim (fun i => (z i : E) / ζ 0) ![(ζ 0)⁻¹, ζ 0 / T 0])) ⟨Y⟩ fg tb du ex h_step_9543
  choose mem S hS using hu
  have aux_sym_9098 : ∀ P : MvPolynomial (Fin p) k, auxDef_7241 ξ t (Polynomial.C P) = aeval ξ P := fun P => Polynomial.eval₂_C _ _
  have aux_sym_2158 : ∀ (P : MvPolynomial (Fin p) k) y, aux_sym_636 (aux_sym_4501 (Polynomial.C P)) y = eval y.1 (map (algebraMap k ℂ) P) := fun P y => by
    rw [aux_sym_4501, Polynomial.map_C, aux_sym_636, Polynomial.eval₂_C]
  have key : ∀ (F : Polynomial (MvPolynomial (Fin p) k)) (r : R), auxDef_7241 ξ t F = aeval ξ Δ * (r : E) →
      ∀ y ∈ Z.aux_sym_8060, aux_sym_636 (aux_sym_4501 F) y = eval y.1 Z.aux_sym_8326 * ev y r := fun F r e y m => by
    obtain ⟨_, e1⟩ := aux_sym_398 F
    obtain ⟨_, e2⟩ := aux_sym_398 (Polynomial.C Δ)
    rw [← e1 y m, aux_sym_5928.1, ← aux_sym_2158, ← e2 y m, ← map_mul]
    exact congrArg (ev y) (Subtype.ext (e.trans (congrArg (· * (r : E)) (aux_sym_9098 Δ).symm)))
  obtain ⟨Q, aux_sym_9284, hQ⟩ : ∃ Q : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k), Q 0 = Polynomial.C Δ ∧ ∀ b, auxDef_7241 ξ t (Q b) = aeval ξ Δ * Y.x b :=
    ⟨Fin.cons (Polynomial.C Δ) fun i => S (.inl i.succ), rfl, Fin.cases (by rw [Y.x_zero, mul_one]; exact aux_sym_9098 Δ) fun i => hS (.inl i.succ)⟩
  obtain ⟨G, g1, g2⟩ : ∃ G : Fin (p + 1) → MvPolynomial (Fin p) k, (∀ j, aeval ξ (G j) = ζ j / ζ 0) ∧
      ∀ (y : Fin p → ℂ) j, eval y (map (algebraMap k ℂ) (G j)) = (Fin.cons 1 y : Fin (p + 1) → ℂ) j :=
    ⟨Fin.cons 1 X, fun j => by rw [← cs]; refine Fin.cases ?_ (fun i => ?_) j <;> simp, fun y j => by refine Fin.cases ?_ (fun i => ?_) j <;> simp⟩
  obtain ⟨c, hc⟩ : ∃ c : R, (c : E) = (ζ 0)⁻¹ := ⟨⟨_, mem (.inr (.inr 0))⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : R, (c' : E) = ζ 0 / T 0 := ⟨⟨_, mem (.inr (.inr 1))⟩, rfl⟩
  obtain ⟨x, aux_sym_4502⟩ : ∃ x : Fin (Y.M + 1) → R, ∀ b, (x b : E) = Y.x b := ⟨fun b => ⟨_, mem (.inl b)⟩, fun _ => rfl⟩
  let ι := Subalgebra.inclusion h
  have aux_sym_6713 : ∀ y, ev y (ι (T 0) * c) ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (b := ev y c') (by
    rw [← map_mul, show ι (T 0) * c * c' = 1 from Subtype.ext (by
      show (T 0 : E) * c * c' = 1
      rw [hc, hc']
      field_simp), map_one])
  choose D hD using fun i => aux_sym_2926 k E _ p ξ t Δ Z (S (.inr (.inl i))) (fun j => Polynomial.C (Δ * G j)) aux_sym_5928 fun O o => (dom i O o).imp fun j l => by
    have e : auxDef_7241 ξ t (Polynomial.C (Δ * G j)) = aeval ξ Δ * (ζ j / ζ 0) := by rw [aux_sym_9098, map_mul, g1]
    show O.valuation (auxDef_7241 ξ t (S _)) ≤ O.valuation (auxDef_7241 ξ t (Polynomial.C (Δ * G j)))
    rw [hS, e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    show O.valuation ((z i : E) / ζ 0) ≤ _
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul]
    exact mul_le_mul' l le_rfl
  obtain ⟨m, s, s0, sec⟩ := h_step_1276 k E p Y ξ t Δ Z Q (fun y => Real.log (W ((ev y).comp ι) * ‖ev y (ι (T 0) * c)‖ ^ 2)) (|B| * ∑ i, D i) p0 h_step_9543 aux_sym_5928 aux_sym_9284 hQ
    (fun U σ u => by
      obtain ⟨aux_sym_5420, V, -, hV⟩ := sh U σ u
      exact h_step_19051 k A p δ W U (fun y => (ev (y, σ y)).comp ι) (fun y => ev (y, σ y) (ι (T 0) * c)) V p0 pos u.1 (fun a => aux_sym_5420 (ι a)) (aux_sym_5420 _)
        fun y m => ⟨aux_sym_6713 _, hV y m⟩) fun y m => by
      have r : Z.aux_sym_177 (fun b => aux_sym_4501 (Q b)) 1 y = fun b => ev y (x b) := funext fun b => by
        show aux_sym_636 (aux_sym_4501 (Q b)) y / eval y.1 Z.aux_sym_8326 ^ 1 = _
        rw [key _ (x b) ((hQ b).trans (by rw [aux_sym_4502])) y m, pow_one, mul_div_cancel_left₀ _ m.2]
      rw [r]
      refine aux_sym_4033.aux_sym_6276.bound (o := 0) (c := ev y c) (x := fun b => ev y (x b)) (X := fun b => ev y (ι (T b))) (z := fun i => ev y (ι (z i))) (pos.1 _) (aux_sym_6713 y)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ (fun b => ?_) (hB ((ev y).comp ι)) fun i => aux_sym_4033.aux_sym_6276.aux_lem_114 (ξ := y.1) m.2 ?_
      · show ev y (x 0) ≠ 0
        rw [show x 0 = 1 from Subtype.ext ((aux_sym_4502 0).trans Y.x_zero), map_one]
        exact one_ne_zero
      · show _ * ev y (x b) = ev y (ι (T b)) * _
        rw [← map_mul, ← map_mul]
        refine congrArg (ev y) (Subtype.ext ?_)
        show (T 0 : E) * c * x b = T b * c
        rw [aux_sym_4502, hx]
        field_simp
      · have := hD i y m
        rw [key _ (ι (z i) * c) ((hS _).trans (by
          show _ * ((z i : E) / ζ 0) = _ * ((z i : E) * c)
          rw [hc, div_eq_mul_inv])) y m] at this
        simp only [aux_sym_1914, aux_sym_2158] at this
        simp only [map_mul, g2, ← aux_sym_5928.1] at this
        exact this
  refine ⟨m + 1, s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * z 0, m.succ_pos,
    mul_ne_zero (div_ne_zero (mul_ne_zero s0 (pow_ne_zero _ h_step_3633)) (pow_ne_zero _ aux_sym_8380)) aux_sym_7014, fun O o => back O m _ fun i => ?_⟩
  obtain ⟨i', l⟩ := aux_sym_4033.aux_sym_6276.aux_decl_369 O o fun i => (z i : E)
  obtain ⟨j, n⟩ := sec i O o
  have n' : O.valuation (s * Y.x i ^ (m + 1)) ≤ O.valuation ((ζ j / ζ 0) ^ m) := by rw [← cs]; exact n
  refine ⟨i', le_trans ?_ (pow_le_pow_left' (l _ (sp j)) m)⟩
  rw [← map_pow, show s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * (T i : E) ^ (m + 1) = ζ 0 ^ m * (s * Y.x i ^ (m + 1)) by rw [hx, div_pow]; ring,
    show ζ j ^ m = ζ 0 ^ m * (ζ j / ζ 0) ^ m by rw [div_pow]; field_simp, map_mul, map_mul _ (ζ 0 ^ m)]
  exact mul_le_mul' le_rfl n'

end aux_sym_7646
