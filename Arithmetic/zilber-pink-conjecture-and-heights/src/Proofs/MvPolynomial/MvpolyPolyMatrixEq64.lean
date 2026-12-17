import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6211.AuxNs4969
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial
open aux_sym_10665 (aux_sym_120 aux_sym_364)
open aux_sym_10665.P (aux_sym_8275 aux_sym_9938 aux_sym_10662 aux_sym_1428 aux_sym_4150 aux_sym_10006 aux_sym_5526)
open AuxStruct23 (aux_sym_4778)
variable {D : AuxStruct54} {M N w : ℕ} {Γ : Subgroup (aux_sym_5527 D.n)} {α β γ δ : aux_sym_5527 D.n} {μ : Type} {u : aux_sym_3583 D.n ℝ → Fin N → μ → ℂ}
  {o q q' : Fin N}

theorem aux_decl_365 {ι : Type} {e : ℕ} {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, aux_sym_2832.aux_lem_5346 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]

theorem aux_lem_20678 {κ ν ι : Type} (Ψ : MvPolynomial (κ ⊕ Option ν) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : ν → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp

theorem aux_lem_29333 (cn : aux_sym_10665.auxDef_10560) (a : auxDef_4889 D.L D.y₀ β) (h : aux_sym_8306 D w u α o q) (h' : aux_sym_8306 D w u β q q') : aux_sym_8306 D w u (α * β) o q' := fun y m => by
  rw [aux_sym_10662, h _ (aux_sym_9938 a m), h' y m, aux_sym_1428, (aux_sym_8275 cn a m).2.1, smul_smul, mul_pow]

theorem aux_eq_lem_5977 (cn : aux_sym_10665.auxDef_10560) (a : auxDef_4889 D.L D.y₀ β) (i : Function.Injective (u D.y₀)) (h : aux_sym_8306 D w u β o q) (h' : aux_sym_8306 D w u β o q') :
    q = q' :=
  i (smul_right_injective _ (pow_ne_zero w (aux_sym_8275 cn a aux_sym_4150).1) ((h _ aux_sym_4150).symm.trans (h' _ aux_sym_4150)))

theorem eq_of_complex_lem_854 (cn : aux_sym_10665.auxDef_10560) {φ : aux_sym_3583 D.n ℝ → ℂ} (l : aux_sym_4778 D Γ w φ) (d : δ ∈ Γ) (e : δ * β = α * γ) (a : auxDef_4889 D.L D.y₀ α)
    (b : auxDef_4889 D.L D.y₀ β) (c : auxDef_4889 D.L D.y₀ γ) {y : aux_sym_3583 D.n ℝ} (m : y ∈ D.X) :
    aux_sym_120 D α w φ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w * aux_sym_120 D β w φ y := by
  have j := (aux_sym_8275 cn b m).2.1 (aux_sym_364 D δ)
  have a0 := (aux_sym_8275 cn a (aux_sym_9938 c m)).1
  have aux_sym_3389 := (aux_sym_8275 cn b m).1
  rw [← aux_sym_1428, e, aux_sym_1428, (aux_sym_8275 cn c m).2.1] at j
  rw [aux_sym_120, aux_sym_120, ← aux_sym_10662, ← e, aux_sym_10662, l δ d _ (aux_sym_9938 b m), eq_div_of_mul_eq aux_sym_3389 j.symm, div_pow, mul_pow]
  field_simp

theorem aux_mem_lem_890 (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (aux_sym_3836 : aux_sym_8690 D M w u Γ o) (a : α ∈ D.aux_sym_5807 M) (b : β ∈ D.aux_sym_5807 M) (h : aux_sym_8306 D w u α o q)
    (h' : aux_sym_8306 D w u β o q) : α * β⁻¹ ∈ Γ := by
  have d := mul_mem a (inv_mem b)
  have i := aux_sym_3836.2.1 _ aux_sym_4150
  have B := (((lv D M).1 _).1 b).1
  obtain ⟨e, he⟩ := aux_sym_3836.1.2 _ d
  obtain ⟨f, hf⟩ := aux_sym_3836.1.2 _ b
  have v := aux_lem_29333 cn B (he o) (hf _)
  rw [inv_mul_cancel_right] at v
  have := he o
  rw [f.injective ((aux_eq_lem_5977 cn (((lv D M).1 _).1 a).1 i v h).trans (aux_eq_lem_5977 cn B i h' (hf o)))] at this
  exact (aux_sym_3836.2.2.2.1 _ d).2 this

theorem aux_sym_4316 [Fintype μ] (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (lv : F.aux_sym_3085) {k j i : ℕ} (aux_sym_3836 : aux_sym_8690 D M (k * j) u Γ o) {χ φ : aux_sym_3583 D.n ℝ → ℂ}
    (c : D.AuxStruct153 M (k * 1) χ) (m : φ ∈ D.aux_sym_4913) (l : aux_sym_4778 D Γ (k * (j + 1) * i) φ) (t : μ → ℂ) : ∃ U : _ → Fin N → Fin 2 → ℂ,
      AuxStruct242 D M (k * ((j + 1) * (i + 1))) U ∧ ∀ y ∈ D.X, U y o 1 = χ y ^ (j + 1) * φ y ∧
        ∀ q, U y q 0 = χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q := by
  have aux_sym_1524 : ∀ {γ}, γ ∈ D.aux_sym_5807 M → auxDef_4889 D.L D.y₀ γ := fun h => (((lv D M).1 _).1 h).1
  choose ρ r1 r2 using aux_sym_3836.2.2.2.2
  refine ⟨fun y q => ![χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q, χ y ^ (j + 1) * aux_sym_120 D (ρ q) (k * (j + 1) * i) φ y],
    ⟨fun q => Fin.forall_fin_two.2 ⟨(aux_sym_10006 D).mul_mem ((aux_sym_10006 D).pow_mem c.1 _) (aux_sym_5526 _ fun a => (aux_sym_10006 D).smul_mem (aux_sym_3836.1.1 q a) (t a)),
      (aux_sym_10006 D).mul_mem ((aux_sym_10006 D).pow_mem c.1 _) (((h_step_5116 D).2.2 _ _ _ (aux_sym_1524 (r1 q))).1 m)⟩, fun γ g => ?_⟩, fun y hy => ⟨?_, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := aux_sym_3836.1.2 γ g
    refine ⟨e, fun q y hy => ?_⟩
    have c2 : χ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ (k * 1) * χ y := c.2 γ g y hy
    simp only [c2, he q y hy, eq_of_complex_lem_854 cn l (aux_mem_lem_890 cn lv aux_sym_3836 (mul_mem (r1 q) g) (r1 _) (aux_lem_29333 cn (aux_sym_1524 g) (r2 q) (he q)) (r2 _))
      (inv_mul_cancel_right _ _) (aux_sym_1524 (r1 q)) (aux_sym_1524 (r1 _)) (aux_sym_1524 g) hy, dotProduct_smul, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  · show _ * aux_sym_120 D _ _ _ _ = _
    rw [aux_sym_120, l _ ((aux_sym_3836.2.2.2.1 _ (r1 o)).2 (r2 o)) y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_sym_1524 (r1 o)) hy).1)]

theorem aux_sym_60 {κ : Type} [Fintype μ] {𝒯 : Finset (Finset κ)} (p : {p // {p} ∈ 𝒯}) (j i : ℕ) (t : μ → ℂ)
    (Q : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ) : ∃ P : MvPolynomial ({p // {p} ∈ 𝒯} × (κ ⊕ μ)) ℂ, ∀ (x : κ → ℂ) v (s a : ℂ),
      a = x p ^ ((j + 1) * i + 1) * t ⬝ᵥ v →
        eval (s • aux_sym_529 𝒯 j x v) P = ev Q ((s * x p ^ j) • x) ((s * x p ^ j) ^ ((j + 1) * (i + 1)) * a) ![1, 0] := by
  refine ⟨aeval (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim ((∑ a, C (t a) * X (p, .inr a)) * X (p, .inl p) ^ ((j + 1) * i + j))
    fun a => C (![1, 0] a)) Q, fun x v s a e => ?_⟩
  have e1 : (s • aux_sym_529 𝒯 j x v) ∘ (fun i => (p, .inl i)) = (s * x p ^ j) • x := funext fun i => (mul_assoc _ _ _).symm
  have e2 : ∑ a, t a * (s * (x p * v a)) = s * x p * t ⬝ᵥ v := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [aux_lem_20678 Q fun i => (p, Sum.inl i), e1, e]
  refine congrArg (ev Q _ · _) ?_
  simp only [map_mul, map_sum, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, aux_sym_529, Sum.elim_inl, Sum.elim_inr, e2]
  ring

theorem aux_decl_453 (aux_sym_1508 : auxDef_13631) {κ ι : Type} {Ψ : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ} {J : ℕ} {x : κ → ℂ} {U : Fin N → Fin 2 → ℂ}
    (f : aux_sym_3475 Ψ J x U) {c : ℂ} (c0 : c ≠ 0) {z : ι → ℂ} {aux_sym_6682 : _ → MvPolynomial ι ℂ}
    (hs : ∀ Q (s : ℂ), eval (s • z) (aux_sym_6682 Q) = ev Q ((s * c) • x) ((s * c) ^ J * U o 0) ![1, 0]) :
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card) (aux_sym_6682 (pderiv (.inr none) Ψ))) =
      ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) ∧
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card + J) (aux_sym_6682 (pderiv (.inr (some 1)) Ψ))) =
      -(c ^ J * U o 1 * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0)) := by
  have e : ∀ (a : ℂ) q, ![1, 0] ⬝ᵥ (a • U) q = a * U q 0 := fun a q => by simp [dotProduct, Fin.sum_univ_two]
  have d := fun s (s0 : s ≠ 0) => (aux_sym_1508 _ _ N Ψ _ _ (f _ (mul_ne_zero s0 c0))).2.2 ![1, 0] o
  simp only [e] at d
  have b : ∀ s : ℂ, ∏ q ∈ Finset.univ.erase o, ((s * c) ^ J * U o 0 - (s * c) ^ J * U q 0) =
      s ^ (J * (Finset.univ.erase o).card) * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) := fun s => by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  refine ⟨aux_decl_365 fun s s0 => by rw [hs, (d s s0).1, b], aux_decl_365 fun s s0 => ?_⟩
  rw [hs, (d s s0).2, (d s s0).1, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_decl_305 (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (lv : F.aux_sym_3085) (sym : auxDef_3028) (aux_sym_1508 : auxDef_13631) : auxDef_9754 := by
  intro D M k r θ 𝒯 _ _ bs wt h1 j N m u Γ o _ aux_sym_3836 i φ φm h_step_39228 x hx
  obtain ⟨T, T1, aux_sym_1183⟩ := bs.model.aux_sym_4076 x hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (h1 T T1)
  rw [Finset.prod_singleton] at aux_sym_1183
  obtain ⟨Φ, -, aux_sym_1305⟩ := sym D M k _ _ θ j N u wt aux_sym_3836.1
  obtain ⟨t, ht⟩ := ((aux_sym_1508 _ _ N Φ (θ x) (u x) (by simpa using aux_sym_1305 x hx 1 one_ne_zero)).2.1 (aux_sym_3836.2.1 x hx)).1
  obtain ⟨U, sU, hU⟩ := aux_sym_4316 cn h_step_5116 lv aux_sym_3836 ((wt.2 1 (θ · p)).2 ⟨X p, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩) φm h_step_39228 t
  obtain ⟨Ψ, -, f⟩ := sym D M k _ _ θ _ N U wt sU
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = (j + 1) * (i + 1) := ⟨_, rfl⟩
  rw [← aux_sym_5952] at f
  choose aux_sym_6682 hs using aux_sym_60 (𝒯 := 𝒯) ⟨p, T1⟩ j i t
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.erase o).card := ⟨_, rfl⟩
  have key := fun y hy aux_sym_3129 => hn ▸ aux_decl_453 aux_sym_1508 (f y hy) (pow_ne_zero j aux_sym_3129) fun Q s => aux_sym_5952 ▸ hs Q (θ y) (u y o) s _ ((hU y hy).2 o)
  have z : ∀ y, aux_sym_529 𝒯 j (θ y) (u y o) (⟨p, T1⟩, .inl p) = θ y p ^ j * θ y p := fun _ => rfl
  refine ⟨j * i + j + 2 + J * n, X (⟨p, T1⟩, .inl p) * -homogeneousComponent (J * n + J) (aux_sym_6682 (pderiv (.inr (some 1)) Ψ)),
    X (⟨p, T1⟩, .inl p) ^ (j * i + j + 2) * homogeneousComponent (J * n) (aux_sym_6682 (pderiv (.inr none) Ψ)), ?_,
    (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _), ?_, fun y hy => ?_⟩
  · rw [show j * i + j + 2 + J * n + i = 1 + (J * n + J) by rw [aux_sym_5952]; ring]
    exact (isHomogeneous_X _ _).mul (homogeneousComponent_isHomogeneous _ _).neg
  · beta_reduce
    rw [map_mul, map_pow, eval_X, z, (key x hx aux_sym_1183).1]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ aux_sym_1183) aux_sym_1183)) (Finset.prod_ne_zero_iff.2 fun q hq =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ aux_sym_1183)) (sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hq).symm (ht ?_)))
    rw [(hU x hx).2, (hU x hx).2] at e
    exact mul_left_cancel₀ (pow_ne_zero _ aux_sym_1183) e
  · beta_reduce
    rw [map_mul, map_mul, map_pow, map_neg, eval_X, z]
    by_cases aux_sym_3129 : θ y p = 0
    · simp [aux_sym_3129]
    rw [(key y hy aux_sym_3129).1, (key y hy aux_sym_3129).2, (hU y hy).1, aux_sym_5952]
    ring

end aux_sym_4729.AuxNs6211.AuxNs4969
