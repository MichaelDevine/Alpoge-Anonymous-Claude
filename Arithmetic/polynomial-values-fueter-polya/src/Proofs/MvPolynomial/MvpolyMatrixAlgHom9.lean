import Proofs.MvPolynomial.MvpolyPolyMatrixNe

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs3954
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518 aux_sym_5167.AuxNs288.AuxNs3840 MvpolyDetNs2
  MvpolyPolyNs24

namespace MvpolyMatrixNs44

def coeffDef_27 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : aux_sym_3199 :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem eval_eq_of_mvpoly_lem_48 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (coeffDef_27 φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [coeffDef_27, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eval_eq_lem_51 (g : aux_sym_3199) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

theorem aux_eq_lem_13750 (z : ℤ × ℤ) :
    (fun i => ((![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) = ![(z.1 : ℝ), (z.2 : ℝ)] := by
  funext i
  fin_cases i <;> simp

def mvpolyDef_157 (p : AuxStruct203) (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  aux_sym_378 (((p.a : ℝ) * p.d - p.b * p.c) * p.d) (((p.a : ℝ) * p.d - p.b * p.c) * (p.d * k - p.b))
    (-(((p.a : ℝ) * p.d - p.b * p.c) * p.c)) (((p.a : ℝ) * p.d - p.b * p.c) * (p.a - p.c * k))

theorem eval_lem_27 (p : AuxStruct203) (k x y : ℕ) :
    (fun i => eval ![(x : ℝ), (y : ℝ)] (mvpolyDef_157 p k i)) =
      ![((aux_sym_7090 p k x y).1 : ℝ), ((aux_sym_7090 p k x y).2 : ℝ)] := by
  funext i
  fin_cases i <;> simp [mvpolyDef_157, aux_sym_7090, auxDef_712] <;> ring

theorem eval_eq_lem_19 (p : AuxStruct203) (k : ℕ) (y : Fin 2 → ℝ) :
    (fun i => eval ![((p.a : ℝ) - k * p.c) * y 0 + ((p.b : ℝ) - k * p.d) * y 1,
      (p.c : ℝ) * y 0 + p.d * y 1] (mvpolyDef_157 p k i)) = y := by
  funext i
  fin_cases i <;> simp [mvpolyDef_157]
  · linear_combination y 0 * aux_eq_lem_7088 (R := ℝ) p
  · linear_combination y 1 * aux_eq_lem_7088 (R := ℝ) p

theorem aux_eq_zero_lem_1360 (p : AuxStruct203) (k : ℕ) (D : MvPolynomial (Fin 2) ℝ)
    (hD : ∀ x y : ℕ, eval ![((aux_sym_7090 p k x y).1 : ℝ), ((aux_sym_7090 p k x y).2 : ℝ)] D = 0) : D = 0 := by
  set E := aeval (mvpolyDef_157 p k) D with hE
  have h_step_4308 : E = 0 := by
    set d := E.totalDegree
    refine eq_zero_of_eval_zero_at_prod_finset E
      ![(Finset.range (d + 1)).image (fun i : ℕ => (i : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => (j : ℝ))] ?_ ?_
    · intro i
      have hcard : ((Finset.range (d + 1)).image fun i : ℕ => (i : ℝ)).card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree E 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        omega
      · have hle := degreeOf_le_totalDegree E 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![(i : ℝ), (j : ℝ)] := by
        funext m
        fin_cases m
        · simpa using hxi.symm
        · simpa using hxj.symm
      rw [hx', hE, aux_sym_4309, eval_lem_27]
      exact hD i j
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, ← eval_eq_lem_19 p k y, ← aux_sym_4309, ← hE, h_step_4308, map_zero]

end MvpolyMatrixNs44

open MvpolyMatrixNs44 in
theorem aux_lem_28799 : auxDef_7356 := by
  intro h_step_5210 aux_sym_812 s t f hst hf
  have hS := h_step_5210 s t hst
  set S : Set (ℚ × ℚ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ aux_decl_645 s t} with h_step_38171
  have h_step_5151 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ↔ ((z.1 : ℝ), (z.2 : ℝ)) ∈ aux_decl_645 s t := by
    intro z
    simp only [h_step_38171, Set.mem_ofPred_eq, Rat.cast_intCast]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := coeffDef_27 φ f with h_step_29193
  have aux_sym_1515 : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ aux_decl_645 s t →
      (val F z : ℝ) = eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hf.mapsTo hz
    simp only at hn
    rw [val, ev, h_step_29193, eval_eq_of_mvpoly_lem_48, aux_eq_lem_13750, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  obtain ⟨P, aux_sym_8036, h_step_32314⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P aux_sym_8036
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have h_step_33441 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have h_step_20863 : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    refine aux_eq_zero_lem_1360 p k _ fun x y => ?_
    have hz := (h_step_5151 _).1 ((h_step_32314 _).2 ⟨p, hpP, aux_mem_lem_864 h_step_33441 x y⟩)
    have hm := eval_eq_lem_51 F ![((aux_sym_7090 p k x y).1 : ℚ), ((aux_sym_7090 p k x y).2 : ℚ)]
    rw [aux_eq_lem_13750] at hm
    rw [map_sub, hm, ← aux_sym_1515 _ hz, val, ev, sub_self]
  have h_step_53005 : auxDef_6045 F S := by
    refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hf.mapsTo ((h_step_5151 z).1 hz)
      refine ⟨n, ?_⟩
      have h := aux_sym_1515 z ((h_step_5151 z).1 hz)
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · have h : eval ![(z.1 : ℝ), (z.2 : ℝ)] f = eval ![(w.1 : ℝ), (w.2 : ℝ)] f := by
        rw [← aux_sym_1515 z ((h_step_5151 z).1 hz), ← aux_sym_1515 w ((h_step_5151 w).1 hw), hzw]
      exact hf.injOn ((h_step_5151 z).1 hz) ((h_step_5151 w).1 hw) h
    · rintro y ⟨n, rfl⟩
      obtain ⟨z, hz, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨z, (h_step_5151 z).2 hz, ?_⟩
      have h := aux_sym_1515 z hz
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [h_step_20863, hm, aux_sym_812 F S hS h_step_53005]

end aux_sym_5167.AuxNs288.AuxNs3954
